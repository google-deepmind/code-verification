/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertDefs
public import ProofLib.X86.Lowering.CertAvxBase
import ProofLib.X86.Lowering.CertLemmas
import ProofLib.X86.Lowering.CertSimd
import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Logic.Core

/-!
# Shared Memory-Operand & Relocated SSE/SSSE3/VEX/AVX2 Soundness (`ProofLib.X86.Lowering.CertAvxMem`)

- **Layer / Role**: Untrusted x86-64 lowering soundness module (`prooflib-x86`, `Role::Proof`).
- **Purpose**: Proves single-instruction L0 → L1 refinement (`X86L1StepSimG` over
  `X86.codeAt pc bs ∗ cpuRes cpu`) for all shared memory-operand SSE/SSSE3/VEX/AVX2 lowering
  templates (consumed by both normal SIB instructions in `CertAvx.lean` and relocated `disp32`
  instructions via `stepRelocDisp32ExtAvx?_sound`).
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open _root_.X86 (Reg64 XmmReg OpSize X86Regs VexWidth VexMoveKind SseBitOp SsePackedIntOp
  SsePackedIntExtOp SseShiftOp VexBlendImmOp VexBroadcastOp VexPermOp)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. CPU Guard, Address Simulation, & `envGet` Helpers -/

public abbrev AvxAddrSim (ctx : X86L1Ctx x86V4Arch) (pc : BitVec 64) (bsLen : Nat)
    (addr : X86.MemAddr) (m : SymLocs) (aOps : List Op) (nA : Nat)
    (guard : X86Regs → List Val → Prop) : Prop :=
  ∀ rb env rest k, guard rb env → x86EnvAgrees m.toMap env rb →
    ∃ (eff : BitVec 64) (xsA : List Val),
      xsA.length + 1 = nA ∧
      (wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k =
        wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
          (.int .w64 eff :: (xsA ++ env)) k) ∧
      ∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb → X86.evalAddr s addr bsLen = eff

public theorem cpuGuard_avx {reqCpu : X86CpuReq} {cpu : Option X86.CpuProfile} {s : X86.State}
    (hal : reqCpu.allowsAvx = true) (hcpu : reqCpu.holds cpu) (hgc : cpuGuard cpu s) :
    s.cpu.avxEnabled = true := by
  obtain ⟨c, rfl, havx⟩ := X86CpuReq.avx_of_allows hal hcpu
  rw [hgc.2]; exact havx

public theorem cpuGuard_avx2 {reqCpu : X86CpuReq} {cpu : Option X86.CpuProfile} {s : X86.State}
    (hal : reqCpu.allowsAvx2 = true) (hcpu : reqCpu.holds cpu) (hgc : cpuGuard cpu s) :
    s.cpu.avx2Enabled = true := by
  obtain ⟨c, rfl, havx2⟩ := X86CpuReq.avx2_of_allows hal hcpu
  rw [hgc.2]; exact havx2

public theorem cpuGuard_requireAvxForWidth {reqCpu : X86CpuReq} {cpu : Option X86.CpuProfile}
    {w : VexWidth} {isInt : Bool} {s : X86.State}
    (hal : (if isInt && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) = true)
    (hcpu : reqCpu.holds cpu) (hgc : cpuGuard cpu s) :
    X86.requireAvxForWidth w isInt s.cpu = true := by
  unfold X86.requireAvxForWidth
  split at hal
  · rename_i hC; simp only [hC, ↓reduceIte]; exact cpuGuard_avx2 hal hcpu hgc
  · rename_i hC; simp only [hC]; exact cpuGuard_avx hal hcpu hgc

public theorem cpuGuard_ssePackedExt {reqCpu : X86CpuReq} {cpu : Option X86.CpuProfile}
    {op : SsePackedIntExtOp} {rid : RawId} {s : X86.State}
    (hrid : ssePackedExtRawIdV4? op = some rid)
    (hal : ssePackedExtAllowed reqCpu op = true) (hcpu : reqCpu.holds cpu)
    (hgc : cpuGuard cpu s) : op.isEnabled s.cpu = true :=
  ssePackedExt_isEnabled_of_allowed hrid hal hcpu s
    (by cases cpu with | none => trivial | some _ => exact hgc.2)

public theorem avx_envGet_lookup_shift {m : SymLocs} {env xs : List Val} {rb : X86Regs}
    {loc : X86Loc} {v k : VarId}
    (hag : x86EnvAgrees m.toMap env rb) (hlk : m.lookup loc = some v) (hlen : xs.length = k) :
    envGet (xs ++ env) (v + k) = x86LocEnv rb loc := by
  rw [← hlen, envGet_append_shift]
  exact hag loc v hlk

public theorem avx_envAgrees_shift {m : SymLocs} {env xs : List Val} {rb : X86Regs} {n : Nat}
    (hag : x86EnvAgrees m.toMap env rb) (hlen : xs.length = n) :
    x86EnvAgrees (m.shift n).toMap (xs ++ env) rb := by
  rw [SymLocs.toMap_shift, ← hlen]
  exact x86EnvAgrees_push_list hag xs

public theorem addrSim_of_memAddrOps (ctx : X86L1Ctx x86V4Arch)
    {pc : BitVec 64} {bsLen : Nat} {m : SymLocs} {rspAllocaOff? : Option Int}
    {addr : X86.MemAddr} {aOps : List Op} {nA : Nat}
    (hAddr : memAddrOps m rspAllocaOff? addr = some (aOps, nA)) :
    AvxAddrSim ctx pc bsLen addr m aOps nA
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off) := by
  intro rb env rest k hRsp hag
  obtain ⟨hSeg, hRip, hA32, xs, hLen, hWp⟩ := wpOps_memAddrOps ctx hag hRsp hAddr
  refine ⟨addrEff rb addr, xs, hLen, hWp, fun s _ hrb => ?_⟩
  simp only [X86.evalAddr, X86.evalEffectiveOffset, hSeg, hRip, hA32, Bool.false_eq_true,
    ↓reduceIte, addrEff]
  have hReg : ∀ r, s.readReg64 r = rb.readReg64 r := fun r => by rw [← hrb]; rfl
  cases addr.base <;> cases addr.index <;> simp [hReg]

public theorem regs_ofState_writeVexXmm {s : X86.State} {rb : X86Regs}
    (hrb : X86Regs.ofState s = rb) (dst : XmmReg) (v : BitVec 128) :
    X86Regs.ofState (s.writeVexXmm dst v) = rb.writeVexXmm dst v := by
  apply X86Regs.ext <;> simp [X86Regs.ofState, X86Regs.writeVexXmm, X86.CpuState.writeVexXmm, ← hrb]

public theorem regs_ofState_writeYmm {s : X86.State} {rb : X86Regs}
    (hrb : X86Regs.ofState s = rb) (dst : XmmReg) (v : BitVec 256) :
    X86Regs.ofState (s.writeYmm dst v) = rb.writeYmm dst v := by
  apply X86Regs.ext <;> simp [X86Regs.ofState, X86Regs.writeYmm, X86.CpuState.writeYmm, ← hrb]

public theorem regs_ofState_writeXmm {s : X86.State} {rb : X86Regs}
    (hrb : X86Regs.ofState s = rb) (dst : XmmReg) (v : BitVec 128) :
    X86Regs.ofState (s.writeXmm dst v) = rb.writeXmm dst v := by
  apply X86Regs.ext <;> simp [X86Regs.ofState, X86Regs.writeXmm, X86.CpuState.writeXmm, ← hrb]

public theorem bv256_split_concat (v : BitVec 256) :
    v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h128 : i < 128
  · simp [h128]
  · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]

/-- Simplify `f <$> Except.ok x` during AVX 128-bit memory-read evaluation. -/
public theorem avx_except_map_ok {ε α β : Type} (f : α → β) (x : α) :
    (f <$> (Except.ok x : Except ε α)) = .ok (f x) := rfl

public theorem bv256_xor_concat (aHi aLo bHi bLo : BitVec 128) :
    (aHi ++ aLo) ^^^ (bHi ++ bLo) = (aHi ^^^ bHi) ++ (aLo ^^^ bLo) :=
  bv256_bitop_concat .pxor aHi aLo bHi bLo

public theorem bv256_or_concat (aHi aLo bHi bLo : BitVec 128) :
    (aHi ++ aLo) ||| (bHi ++ bLo) = (aHi ||| bHi) ++ (aLo ||| bLo) :=
  bv256_bitop_concat .por aHi aLo bHi bLo

public theorem bv256_and_concat (aHi aLo bHi bLo : BitVec 128) :
    (aHi ++ aLo) &&& (bHi ++ bLo) = (aHi &&& bHi) ++ (aLo &&& bLo) :=
  bv256_bitop_concat .pand aHi aLo bHi bLo

public theorem bv256_andn_concat (aHi aLo bHi bLo : BitVec 128) :
    (~~~(aHi ++ aLo)) &&& (bHi ++ bLo) = ((~~~aHi) &&& bHi) ++ ((~~~aLo) &&& bLo) :=
  bv256_bitop_concat .pandn aHi aLo bHi bLo

/-! ## 2. Shared Memory-Address Step Soundness Lemmas (Normal + Relocated) -/

/-- Shared soundness for relocated `movq xmm, m64` (`Disp32ExtOp.sseMovqLoad`). -/
private theorem stepSseMovqLoadMemOps_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : XmmReg} {addr : X86.MemAddr} {m : SymLocs} {aOps : List Op} {nA : Nat}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movqXmm (.xmm dst) (.mem addr), bs.length))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      m.toMap ((m.shift (nA + 2)).set (.xmm dst) 0).toMap
      (aOps ++ [.load .w64 0, .isaRaw rawZext64ToV128 [0]]) := by
  refine reachesWith_lift_load1_at (mw := .w64) (vAddr := 0) (preOps := aOps)
    (postOps := [.isaRaw rawZext64ToV128 [0]]) hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
  obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
  refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
  · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
  · let v64 := AsmCore.word64OfBytesLE memBs 0
    refine ⟨rb.writeXmm dst (v64.zeroExtend 128),
      .v128 (v64.zeroExtend 128) :: .int .w64 v64 :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
    · simp only [Val.decodeLE]
      refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawZext64ToV128 .v128 [0]
          (.v128 (v64.zeroExtend 128)) [] _ k rfl rfl) ?_
      rw [cert_wpOps_nil]; exact X86.Entails.rfl
    · exact avx_envAgrees_xmm (xs := .v128 (v64.zeroExtend 128) :: .int .w64 v64 :: .int .w64 eff :: xsA)
        hag (by simp; omega) rfl
    · intro s hrun hrip hrb _ hCr hRd
      simp only [MemW.bytes] at hlen hCr
      have hRd64 : X86.readOpSize s.mem .Q64 eff = some v64 := by
        simp [X86.readOpSize, hCr, cert_read64_of_memBs hlen hRd, v64]
      have hEv : X86.execInstPure (.movqXmm (.xmm dst) (.mem addr)) bs.length s =
          X86.EvalResult.pure ((s.writeXmm dst (v64.zeroExtend 128)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
        dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalMovqXmm, X86.readXmmRm64,
          hEvalA s hrip hrb, hRd64]
      simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeXmm,
        hrun, hrip, true_and, and_true]
      exact regs_ofState_writeXmm hrb dst (v64.zeroExtend 128)

/-- Shared soundness for legacy aligned 16B binary SSE memory ops (`ssePackedInt` and `ssePackedIntExt`). -/
public theorem stepSseAlign16BinMemOps_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : X86.Instr} {dst : XmmReg} {addr : X86.MemAddr}
    {m : SymLocs} {aOps : List Op} {nA : Nat} {vD : VarId} {rid : RawId}
    {f128 : BitVec 128 → BitVec 128 → BitVec 128}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hLkD : m.lookup (.xmm dst) = some vD)
    (hRaw : ∀ a b, x86RawTable rid = some (.pureDet, .ditSafe, [.v128]) ∧
      x86RawRel ctx.v4Cfg rid [.v128 a, .v128 b] [.v128 (f128 a b)])
    (hExec : ∀ (s : X86.State) (eff : BitVec 64) (v : BitVec 128),
      cpuGuard cpu s → X86.evalAddr s addr bs.length = eff →
      (eff &&& 15#64 == 0#64) = true → s.mem.canRead eff 16 = true → s.mem.read128 eff = v →
      X86.execInstPure inst bs.length s =
        X86.EvalResult.pure ((s.writeXmm dst (f128 (s.readXmm dst) v)).setRip (s.rip + BitVec.ofNat 64 bs.length)))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    let alignTail : List Op :=
      [ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
        .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
        .assert 0, .load .w128 4, .isaRaw rid [vD + nA + 5, 0] ]
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      m.toMap ((m.shift (nA + 6)).set (.xmm dst) 0).toMap (aOps ++ alignTail) := by
  dsimp only
  let preOps := aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
    .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0]
  rw [show aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
      .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
      .assert 0, .load .w128 4, .isaRaw rid [vD + nA + 5, 0]] =
      preOps ++ .load .w128 4 :: [.isaRaw rid [vD + nA + 5, 0]] by simp [preOps, List.append_assoc]]
  refine reachesWith_lift_load1_at (mw := .w128) (vAddr := 4) (preOps := preOps)
    (postOps := [.isaRaw rid [vD + nA + 5, 0]]) hext hpos hle15 hdec hdet hnoHi32
    (hnoLdmxcsr := hnoLdmxcsr) fun rb env k hG hag => ?_
  obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
  let xsAl : List Val :=
    [.bool (eff &&& 15#64 == 0#64), .int .w64 0#64, .int .w64 (eff &&& 15#64),
     .int .w64 15#64, .int .w64 eff] ++ xsA
  refine ⟨eff, xsAl, (eff &&& 15#64 == 0#64) = true, ?_, fun _ => rfl, fun hAl memBs hlen => ?_⟩
  · dsimp only [preOps]
    rw [List.append_assoc, hWpA]
    simp only [List.cons_append, List.nil_append]
    rw [cert_wpOps_align16_peel]
    exact X86.Entails.rfl
  · let v := AsmCore.word128OfBytesLE memBs 0
    let res := f128 (rb.readXmm dst) v
    have hGetD : envGet (.v128 v :: (xsAl ++ env)) (vD + nA + 5) = .v128 (rb.readXmm dst) := by
      have h := avx_envGet_lookup_shift (xs := .v128 v :: xsAl) hag hLkD (k := nA + 5) (by simp [xsAl]; omega)
      simpa [Nat.add_assoc, x86LocEnv] using h
    refine ⟨rb.writeXmm dst res, .v128 res :: .v128 v :: (xsAl ++ env), ?_, ?_, ?_⟩
    · simp only [Val.decodeLE]
      obtain ⟨hT, hR⟩ := hRaw (rb.readXmm dst) v
      have hStep := wpOps_isaRaw_ditSafe_det ctx rid .v128 [vD + nA + 5, 0] (.v128 res) []
        (.v128 v :: (xsAl ++ env)) k hT
        (by rw [envGetList, List.map, List.map, List.map, hGetD, cert_envGet_cons_zero]; exact hR)
      exact X86.Entails.trans hStep (by rw [cert_wpOps_nil]; exact X86.Entails.rfl)
    · exact avx_envAgrees_xmm (xs := .v128 res :: .v128 v :: xsAl) hag (by simp [xsAl]; omega) rfl
    · intro s hrun hrip hrb hGc hCr hRd
      simp only [MemW.bytes] at hlen hCr
      have hEv := hExec s eff v hGc (hEvalA s hrip hrb) hAl hCr (avx_read128_of_memBs hlen hRd)
      have hReadD : s.readXmm dst = rb.readXmm dst := by rw [← hrb]; rfl
      rw [hReadD] at hEv
      simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeXmm,
        hrun, hrip, true_and, and_true]
      exact regs_ofState_writeXmm hrb dst res

/-- Shared soundness for `stepVexMoveLoadMemOps` (128/256-bit, aligned/unaligned). -/
public theorem stepVexMoveLoadMemOps_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc : BitVec 64} {bs : List (BitVec 8)} {w : VexWidth} {kind : VexMoveKind}
    {dst : XmmReg} {addr : X86.MemAddr} {m : SymLocs} {aOps : List Op} {nA : Nat}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.vexMoveLoad w kind dst (.mem addr), bs.length))
    (hOkCpu : (if kind == .vmovntdqa && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) = true)
    (hcpu : reqCpu.holds cpu)
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard) :
    let r := stepVexMoveLoadMemOps w kind.requiresAligned aOps nA dst m
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap r.2.2.toMap r.1 := by
  have hEn : ∀ s : X86.State, cpuGuard cpu s → X86.vexMoveEnabled w kind s.cpu = true := by
    intro s hsc; unfold X86.vexMoveEnabled
    split at hOkCpu
    · rename_i hC; simp only [hC, ↓reduceIte]; exact cpuGuard_avx2 hOkCpu hcpu hsc
    · rename_i hC; simp only [hC]; exact cpuGuard_avx hOkCpu hcpu hsc
  cases w with
  | w128 =>
      cases hAl : kind.requiresAligned with
      | false =>
          dsimp only [stepVexMoveLoadMemOps, hAl]
          refine reachesWith_lift_load1_at (mw := .w128) (vAddr := 0) (preOps := aOps)
            (postOps := [.pure (.const128 0#128) []]) hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let v := AsmCore.word128OfBytesLE memBs 0
            refine ⟨rb.writeVexXmm dst v, .v128 0#128 :: .v128 v :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
              exact X86.Entails.rfl
            · rw [writeVexXmm_eq_writeYmm_zero]
              exact cert_envAgrees_vexWrite (xs := .v128 0#128 :: .v128 v :: .int .w64 eff :: xsA) hag
                (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hEv : X86.execInstPure (.vexMoveLoad .w128 kind dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeVexXmm dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]
                cases kind <;> simp only [VexMoveKind.requiresAligned] at hAl <;> (try cases hAl) <;>
                  simp [X86.evalVexMoveLoad, hEn s hGc, X86.readVecRm, X86.VexWidth.is256,
                    VexMoveKind.requiresAligned, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                    hEvalA s hrip hrb, hCr, avx_read128_of_memBs hlen hRd, X86.writeVexWidth,
                    bv256_extract_lo_zext, v]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeVexXmm hrb dst v
      | true =>
          dsimp only [stepVexMoveLoadMemOps, hAl]
          let preOps := aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
            .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0]
          rw [show aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0,
              .load .w128 4, .pure (.const128 0#128) []] =
              preOps ++ .load .w128 4 :: [.pure (.const128 0#128) []] by simp [preOps, List.append_assoc]]
          refine reachesWith_lift_load1_at (mw := .w128) (vAddr := 4) (preOps := preOps)
            (postOps := [.pure (.const128 0#128) []]) hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          let xsAl : List Val :=
            [.bool (eff &&& 15#64 == 0#64), .int .w64 0#64, .int .w64 (eff &&& 15#64),
             .int .w64 15#64, .int .w64 eff] ++ xsA
          refine ⟨eff, xsAl, (eff &&& 15#64 == 0#64) = true, ?_, fun _ => rfl, fun hAl16 memBs hlen => ?_⟩
          · dsimp only [preOps]; rw [List.append_assoc, hWpA]; simp only [List.cons_append, List.nil_append]; rw [cert_wpOps_align16_peel]; exact X86.Entails.rfl
          · let v := AsmCore.word128OfBytesLE memBs 0
            refine ⟨rb.writeVexXmm dst v, .v128 0#128 :: .v128 v :: (xsAl ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
              exact X86.Entails.rfl
            · rw [writeVexXmm_eq_writeYmm_zero]
              exact cert_envAgrees_vexWrite (xs := .v128 0#128 :: .v128 v :: xsAl) hag
                (by simp [xsAl]; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hNe : (eff &&& 0xf#64 != 0#64) = false := by
                simp only [bne, beq_iff_eq] at hAl16 ⊢; simp [hAl16]
              have hEv : X86.execInstPure (.vexMoveLoad .w128 kind dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeVexXmm dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]
                cases kind <;> simp only [VexMoveKind.requiresAligned] at hAl <;> (try cases hAl) <;>
                  simp [X86.evalVexMoveLoad, hEn s hGc, X86.readVecRm, X86.VexWidth.is256,
                    avx_except_map_ok, X86.readXmmRm128, X86.readMem128, hEvalA s hrip hrb, hNe, hCr,
                    avx_read128_of_memBs hlen hRd, X86.writeVexWidth, bv256_extract_lo_zext, v]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeVexXmm hrb dst v
  | w256 =>
      cases hAl : kind.requiresAligned with
      | false =>
          dsimp only [stepVexMoveLoadMemOps, hAl]
          refine reachesWith_lift_load2 (vAddr1 := 0) (vAddr2 := 2) (preOps := aOps) (postOps := [])
            hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => ⟨rfl, fun _ => rfl⟩,
            fun _ bs1 bs2 _ _ => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let lo := AsmCore.word128OfBytesLE bs1 0
            let hi := AsmCore.word128OfBytesLE bs2 0
            refine ⟨rb.writeYmm dst (hi ++ lo), _, by rw [cert_wpOps_nil]; exact X86.Entails.rfl, ?_, ?_⟩
            · exact cert_envAgrees_vexWrite
                (xs := .v128 hi :: .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .v128 lo :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr32 hLo hHi
              have hEv : X86.execInstPure (.vexMoveLoad .w256 kind dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeYmm dst (hi ++ lo)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]
                cases kind <;> simp only [VexMoveKind.requiresAligned] at hAl <;> (try cases hAl) <;>
                  simp [X86.evalVexMoveLoad, hEn s hGc, X86.readVecRm, X86.VexWidth.is256,
                    VexMoveKind.requiresAligned, X86.readXmmRm256, X86.readMem256, hEvalA s hrip hrb,
                    hCr32, hLo, hHi, X86.writeVexWidth, lo, hi]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeYmm hrb dst (hi ++ lo)
      | true =>
          dsimp only [stepVexMoveLoadMemOps, hAl]
          let preOps := aOps ++ [.pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0],
            .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0]
          rw [show aOps ++ [.pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0,
              .load .w128 4, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [6, 0], .load .w128 0] =
              preOps ++ .load .w128 4 :: .pure (.const .w64 0x10#64) [] ::
                .pure (.bin .add .w64) [6, 0] :: .load .w128 0 :: [] by simp [preOps, List.append_assoc]]
          refine reachesWith_lift_load2 (vAddr1 := 4) (vAddr2 := 6) (preOps := preOps) (postOps := [])
            hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          let xsAl : List Val :=
            [.bool (eff &&& 31#64 == 0#64), .int .w64 0#64, .int .w64 (eff &&& 31#64),
             .int .w64 31#64, .int .w64 eff] ++ xsA
          refine ⟨eff, xsAl, (eff &&& 31#64 == 0#64) = true, ?_, fun _ => ⟨rfl, fun _ => rfl⟩,
            fun hAl32 bs1 bs2 _ _ => ?_⟩
          · dsimp only [preOps]; rw [List.append_assoc, hWpA]; simp only [List.cons_append, List.nil_append]; rw [cert_wpOps_align32_peel]; exact X86.Entails.rfl
          · let lo := AsmCore.word128OfBytesLE bs1 0
            let hi := AsmCore.word128OfBytesLE bs2 0
            refine ⟨rb.writeYmm dst (hi ++ lo), _, by rw [cert_wpOps_nil]; exact X86.Entails.rfl, ?_, ?_⟩
            · exact cert_envAgrees_vexWrite
                (xs := .v128 hi :: .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .v128 lo :: xsAl)
                hag (by simp [xsAl]; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr32 hLo hHi
              have hNe : (eff &&& 0x1f#64 != 0#64) = false := by
                simp only [bne, beq_iff_eq] at hAl32 ⊢; simp [hAl32]
              have hEv : X86.execInstPure (.vexMoveLoad .w256 kind dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeYmm dst (hi ++ lo)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]
                cases kind <;> simp only [VexMoveKind.requiresAligned] at hAl <;> (try cases hAl) <;>
                  simp [X86.evalVexMoveLoad, hEn s hGc, X86.readVecRm, X86.VexWidth.is256,
                    X86.readXmmRm256, X86.readMem256, hEvalA s hrip hrb, hNe, hCr32, hLo, hHi,
                    X86.writeVexWidth, lo, hi]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeYmm hrb dst (hi ++ lo)

/-- Shared soundness for `stepVexMoveStoreMemOps?` (128/256-bit, aligned/unaligned). -/
public theorem stepVexMoveStoreMemOps?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc : BitVec 64} {bs : List (BitVec 8)} {w : VexWidth} {kind : VexMoveKind}
    {src : XmmReg} {addr : X86.MemAddr} {m m' : SymLocs} {aOps ops : List Op} {nA n : Nat}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.vexMoveStore w kind addr src, bs.length))
    (hOkCpu : reqCpu.allowsAvx = true) (hcpu : reqCpu.holds cpu)
    (hStep : stepVexMoveStoreMemOps? w kind.requiresAligned aOps nA src m = some (ops, n, m'))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  unfold stepVexMoveStoreMemOps? at hStep
  cases hLo : m.lookup (.xmm src) with
  | none => simp [hLo] at hStep
  | some vLo =>
      simp only [hLo] at hStep
      cases w with
      | w128 =>
          cases hAl : kind.requiresAligned with
          | false =>
              simp only [hAl, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl⟩
              refine reachesWith_lift_store128 (vAddr := 0) (vVal := vLo + nA) (preOps := aOps)
                hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
              obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
              refine ⟨eff, rb.readXmm src, .int .w64 eff :: xsA, True, ?_, ?_, ?_, ?_⟩
              · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
              · intro _
                have hV := avx_envGet_lookup_shift (xs := .int .w64 eff :: xsA) hag hLo (by simp; omega)
                exact ⟨rfl, by simpa [x86LocEnv] using hV⟩
              · intro _; exact avx_envAgrees_shift (xs := .int .w64 eff :: xsA) hag (by simp; omega)
              · intro _ s hrun hrip hrb hGc hCw
                have hEv : X86.execInstPure (.vexMoveStore .w128 kind addr src) bs.length s =
                    X86.EvalResult.pure ((s.setMem (s.mem.writeBytes eff (AsmCore.leBytes128 (rb.readXmm src)))).setRip
                      (s.rip + BitVec.ofNat 64 bs.length)) := by
                  have hAvx := cpuGuard_avx hOkCpu hcpu hGc
                  have hRd : s.readXmm src = rb.readXmm src := by rw [← hrb]; rfl
                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexMoveStore, hAvx, hAl,
                    hEvalA s hrip hrb, X86.writeMem128, hCw, hRd, X86.mem_write128_eq_writeBytes]
                simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem,
                  hrun, hrip, true_and, and_true]
                exact hrb
          | true =>
              simp only [hAl, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl⟩
              let preOps := aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
                .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0]
              rw [show aOps ++ [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
                  .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0,
                  .store .w128 4 (vLo + nA + 4)] =
                  preOps ++ [.store .w128 4 (vLo + nA + 4)] by simp [preOps, List.append_assoc]]
              refine reachesWith_lift_store128 (vAddr := 4) (vVal := vLo + nA + 4) (preOps := preOps)
                hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
              obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
              let xsAl : List Val :=
                [.bool (eff &&& 15#64 == 0#64), .int .w64 0#64, .int .w64 (eff &&& 15#64),
                 .int .w64 15#64, .int .w64 eff] ++ xsA
              refine ⟨eff, rb.readXmm src, xsAl, (eff &&& 15#64 == 0#64) = true, ?_, ?_, ?_, ?_⟩
              · dsimp only [preOps]; rw [List.append_assoc, hWpA]; simp only [List.cons_append, List.nil_append]; rw [cert_wpOps_align16_peel]; exact X86.Entails.rfl
              · intro _
                have hV := avx_envGet_lookup_shift (xs := xsAl) hag hLo (k := nA + 4) (by simp [xsAl]; omega)
                exact ⟨rfl, by simpa [Nat.add_assoc, x86LocEnv] using hV⟩
              · intro _; exact avx_envAgrees_shift (xs := xsAl) hag (by simp [xsAl]; omega)
              · intro hAl16 s hrun hrip hrb hGc hCw
                have hNe : (eff &&& 0xf#64 != 0#64) = false := by
                  simp only [bne, beq_iff_eq] at hAl16 ⊢; simp [hAl16]
                have hAvx := cpuGuard_avx hOkCpu hcpu hGc
                have hRd : s.readXmm src = rb.readXmm src := by rw [← hrb]; rfl
                have hEv : X86.execInstPure (.vexMoveStore .w128 kind addr src) bs.length s =
                    X86.EvalResult.pure ((s.setMem (s.mem.writeBytes eff (AsmCore.leBytes128 (rb.readXmm src)))).setRip
                      (s.rip + BitVec.ofNat 64 bs.length)) := by
                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexMoveStore, hAvx, hAl,
                    hEvalA s hrip hrb, X86.writeMem128, hNe, hCw, hRd, X86.mem_write128_eq_writeBytes]
                simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem,
                  hrun, hrip, true_and, and_true]
                exact hrb
      | w256 =>
          cases hHi : m.lookup (.ymmHi src) with
          | none => cases hAl : kind.requiresAligned <;> simp [hAl, hHi] at hStep
          | some vHi =>
              cases hAl : kind.requiresAligned with
              | false =>
                  simp only [hAl, hHi, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl, rfl⟩
                  refine reachesWith_lift_store256 (vAddr1 := 0) (vLo := vLo + nA) (vAddr2 := 1)
                    (vHi := vHi + nA + 2) (preOps := aOps) hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
                  obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
                  refine ⟨eff, rb.readXmm src, rb.readYmmHi src, .int .w64 eff :: xsA, True, ?_, ?_, ?_, ?_⟩
                  · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
                  · intro _
                    have hV1 := avx_envGet_lookup_shift (xs := .int .w64 eff :: xsA) hag hLo (by simp; omega)
                    have hV2 := avx_envGet_lookup_shift
                      (xs := .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .int .w64 eff :: xsA)
                      hag hHi (k := nA + 2) (by simp; omega)
                    exact ⟨rfl, by simpa [x86LocEnv] using hV1, rfl, by simpa [Nat.add_assoc, x86LocEnv] using hV2⟩
                  · intro _
                    exact avx_envAgrees_shift (xs := .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .int .w64 eff :: xsA)
                      hag (by simp; omega)
                  · intro _ s hrun hrip hrb hGc hCw
                    have hAvx := cpuGuard_avx hOkCpu hcpu hGc
                    have hYmm : s.readYmm src = rb.readYmmHi src ++ rb.readXmm src := by
                      rw [cpuState_readYmm_eq, hrb]
                    have hEv : X86.execInstPure (.vexMoveStore .w256 kind addr src) bs.length s =
                        X86.EvalResult.pure ((s.setMem ((s.mem.write128 eff (rb.readXmm src)).write128
                          (eff + 16#64) (rb.readYmmHi src))).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                      dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexMoveStore, hAvx, hAl,
                        hEvalA s hrip hrb, X86.writeMem256, hCw, hYmm,
                        bv256_extract_lo_concat, bv256_extract_hi_concat]
                    simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem,
                      hrun, hrip, true_and, and_true]
                    exact hrb
              | true =>
                  simp only [hAl, hHi, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl, rfl⟩
                  let preOps := aOps ++ [.pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0],
                    .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0]
                  rw [show aOps ++ [.pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0],
                      .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0,
                      .store .w128 4 (vLo + nA + 4), .pure (.const .w64 0x10#64) [],
                      .pure (.bin .add .w64) [5, 0], .store .w128 0 (vHi + nA + 6)] =
                      preOps ++ [.store .w128 4 (vLo + nA + 4), .pure (.const .w64 0x10#64) [],
                        .pure (.bin .add .w64) [5, 0], .store .w128 0 (vHi + nA + 6)] by simp [preOps, List.append_assoc]]
                  refine reachesWith_lift_store256 (vAddr1 := 4) (vLo := vLo + nA + 4) (vAddr2 := 5)
                    (vHi := vHi + nA + 6) (preOps := preOps) hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
                  obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
                  let xsAl : List Val :=
                    [.bool (eff &&& 31#64 == 0#64), .int .w64 0#64, .int .w64 (eff &&& 31#64),
                     .int .w64 31#64, .int .w64 eff] ++ xsA
                  refine ⟨eff, rb.readXmm src, rb.readYmmHi src, xsAl, (eff &&& 31#64 == 0#64) = true, ?_, ?_, ?_, ?_⟩
                  · dsimp only [preOps]; rw [List.append_assoc, hWpA]; simp only [List.cons_append, List.nil_append]; rw [cert_wpOps_align32_peel]; exact X86.Entails.rfl
                  · intro _
                    have hV1 := avx_envGet_lookup_shift (xs := xsAl) hag hLo (k := nA + 4) (by simp [xsAl]; omega)
                    have hV2 := avx_envGet_lookup_shift
                      (xs := .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: xsAl)
                      hag hHi (k := nA + 6) (by simp [xsAl]; omega)
                    exact ⟨rfl, by simpa [Nat.add_assoc, x86LocEnv] using hV1, rfl,
                      by simpa [Nat.add_assoc, x86LocEnv] using hV2⟩
                  · intro _
                    exact avx_envAgrees_shift (xs := .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: xsAl)
                      hag (by simp [xsAl]; omega)
                  · intro hAl32 s hrun hrip hrb hGc hCw
                    have hNe : (eff &&& 0x1f#64 != 0#64) = false := by
                      simp only [bne, beq_iff_eq] at hAl32 ⊢; simp [hAl32]
                    have hAvx := cpuGuard_avx hOkCpu hcpu hGc
                    have hYmm : s.readYmm src = rb.readYmmHi src ++ rb.readXmm src := by
                      rw [cpuState_readYmm_eq, hrb]
                    have hEv : X86.execInstPure (.vexMoveStore .w256 kind addr src) bs.length s =
                        X86.EvalResult.pure ((s.setMem ((s.mem.write128 eff (rb.readXmm src)).write128
                          (eff + 16#64) (rb.readYmmHi src))).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                      dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexMoveStore, hAvx, hAl,
                        hEvalA s hrip hrb, X86.writeMem256, hNe, hCw, hYmm,
                        bv256_extract_lo_concat, bv256_extract_hi_concat]
                    simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem,
                      hrun, hrip, true_and, and_true]
                    exact hrb

/-- Shared soundness for `stepVexBinaryMemOps?` (`vexBitwise`, `vexPackedInt`, `vexPackedIntExt`). -/
public theorem stepVexBinaryMemOps?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : X86.Instr} {w : VexWidth} {rid : RawId} {dst src1 : XmmReg}
    {addr : X86.MemAddr} {m m' : SymLocs} {aOps ops : List Op} {nA n : Nat}
    {f128 : BitVec 128 → BitVec 128 → BitVec 128}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hStep : stepVexBinaryMemOps? w rid aOps nA dst src1 m = some (ops, n, m'))
    (hRaw : ∀ a b, x86RawTable rid = some (.pureDet, .ditSafe, [.v128]) ∧
      x86RawRel ctx.v4Cfg rid [.v128 a, .v128 b] [.v128 (f128 a b)])
    (hExec128 : w = .w128 → ∀ (s : X86.State) (eff : BitVec 64) (v : BitVec 128),
      cpuGuard cpu s → X86.evalAddr s addr bs.length = eff →
      s.mem.canRead eff 16 = true → s.mem.read128 eff = v →
      X86.execInstPure inst bs.length s =
        X86.EvalResult.pure ((s.writeVexXmm dst (f128 (s.readXmm src1) v)).setRip (s.rip + BitVec.ofNat 64 bs.length)))
    (hExec256 : w = .w256 → ∀ (s : X86.State) (eff : BitVec 64) (lo hi : BitVec 128),
      cpuGuard cpu s → X86.evalAddr s addr bs.length = eff →
      s.mem.canRead eff 32 = true → s.mem.read128 eff = lo → s.mem.read128 (eff + 16#64) = hi →
      X86.execInstPure inst bs.length s =
        X86.EvalResult.pure ((s.writeYmm dst
          (f128 ((X86Regs.ofState s).readYmmHi src1) hi ++ f128 ((X86Regs.ofState s).readXmm src1) lo)).setRip
          (s.rip + BitVec.ofNat 64 bs.length)))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  unfold stepVexBinaryMemOps? at hStep
  cases h1Lo : m.lookup (.xmm src1) with
  | none => simp [h1Lo] at hStep
  | some v1Lo =>
      simp only [h1Lo] at hStep
      cases w with
      | w128 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load1_at (mw := .w128) (vAddr := 0) (preOps := aOps)
            (postOps := [.isaRaw rid [v1Lo + nA + 1, 0], .pure (.const128 0#128) []])
            hext hpos hle15 hdec hdet hnoHi32 (hnoLdmxcsr := hnoLdmxcsr) fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let v := AsmCore.word128OfBytesLE memBs 0
            let res := f128 (rb.readXmm src1) v
            have hGet1 : envGet (.v128 v :: .int .w64 eff :: (xsA ++ env)) (v1Lo + nA + 1) = .v128 (rb.readXmm src1) := by
              have h := avx_envGet_lookup_shift (xs := .v128 v :: .int .w64 eff :: xsA) hag h1Lo (k := nA + 1) (by simp; omega)
              simpa [Nat.add_assoc, x86LocEnv] using h
            refine ⟨rb.writeVexXmm dst res, .v128 0#128 :: .v128 res :: .v128 v :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, List.cons_append]
              obtain ⟨hT, hR⟩ := hRaw (rb.readXmm src1) v
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Lo + nA + 1, 0]
                  (.v128 res) [.pure (.const128 0#128) []] (.v128 v :: .int .w64 eff :: (xsA ++ env)) k hT
                  (by rw [envGetList, List.map, List.map, List.map, hGet1, cert_envGet_cons_zero]; exact hR)) ?_
              simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
              exact X86.Entails.rfl
            · rw [writeVexXmm_eq_writeYmm_zero]
              exact cert_envAgrees_vexWrite
                (xs := .v128 0#128 :: .v128 res :: .v128 v :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hEv := hExec128 rfl s eff v hGc (hEvalA s hrip hrb) hCr (avx_read128_of_memBs hlen hRd)
              have hRd1 : s.readXmm src1 = rb.readXmm src1 := by rw [← hrb]; rfl
              rw [hRd1] at hEv
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeVexXmm hrb dst res
      | w256 =>
          cases h1Hi : m.lookup (.ymmHi src1) with
          | none => simp [h1Hi] at hStep
          | some v1Hi =>
              simp only [h1Hi, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl⟩
              refine reachesWith_lift_load2 (vAddr1 := 0) (vAddr2 := 2) (preOps := aOps)
                (postOps := [.isaRaw rid [v1Lo + nA + 4, 3], .isaRaw rid [v1Hi + nA + 5, 1]])
                hext hpos hle15 hdec hdet hnoHi32 (hnoLdmxcsr := hnoLdmxcsr) fun rb env k hG hag => ?_
              obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
              refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => ⟨rfl, fun _ => rfl⟩,
                fun _ bs1 bs2 _ _ => ?_⟩
              · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
              · let lo := AsmCore.word128OfBytesLE bs1 0
                let hi := AsmCore.word128OfBytesLE bs2 0
                let rLo := f128 (rb.readXmm src1) lo
                let rHi := f128 (rb.readYmmHi src1) hi
                let xs2 : List Val := .v128 hi :: .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .v128 lo :: .int .w64 eff :: xsA
                have hGet1Lo : envGet (xs2 ++ env) (v1Lo + nA + 4) = .v128 (rb.readXmm src1) := by
                  have h := avx_envGet_lookup_shift (xs := xs2) hag h1Lo (k := nA + 4) (by simp [xs2]; omega)
                  simpa [Nat.add_assoc, x86LocEnv] using h
                have hGet1Hi : envGet (.v128 rLo :: (xs2 ++ env)) (v1Hi + nA + 5) = .v128 (rb.readYmmHi src1) := by
                  have h := avx_envGet_lookup_shift (xs := .v128 rLo :: xs2) hag h1Hi (k := nA + 5) (by simp [xs2]; omega)
                  simpa [Nat.add_assoc, x86LocEnv] using h
                refine ⟨rb.writeYmm dst (rHi ++ rLo), .v128 rHi :: .v128 rLo :: (xs2 ++ env), ?_, ?_, ?_⟩
                · simp only [List.cons_append]
                  obtain ⟨hT1, hR1⟩ := hRaw (rb.readXmm src1) lo
                  obtain ⟨hT2, hR2⟩ := hRaw (rb.readYmmHi src1) hi
                  refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Lo + nA + 4, 3]
                      (.v128 rLo) [.isaRaw rid [v1Hi + nA + 5, 1]] (xs2 ++ env) k hT1
                      (by rw [envGetList, List.map, List.map, List.map, hGet1Lo]
                          simpa [xs2, cert_envGet_cons_zero, cert_envGet_cons_succ] using hR1)) ?_
                  refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Hi + nA + 5, 1]
                      (.v128 rHi) [] (.v128 rLo :: (xs2 ++ env)) k hT2
                      (by rw [envGetList, List.map, List.map, List.map, hGet1Hi]
                          simpa [xs2, cert_envGet_cons_zero, cert_envGet_cons_succ] using hR2)) ?_
                  rw [cert_wpOps_nil]; exact X86.Entails.rfl
                · exact cert_envAgrees_vexWrite (xs := .v128 rHi :: .v128 rLo :: xs2)
                    hag (by simp [xs2]; omega) rfl rfl
                · intro s hrun hrip hrb hGc hCr32 hLo hHi
                  have hEv := hExec256 rfl s eff lo hi hGc (hEvalA s hrip hrb) hCr32 hLo hHi
                  rw [hrb] at hEv
                  simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                    hrun, hrip, true_and, and_true]
                  exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)

/-- Helper proving `x86RawTable`/`x86RawRel` for both `vpblendw` and `vpblendd` low/high 128-bit lanes. -/
public theorem x86Raw_vexBlend (cfg : X86CallCfg) (op : VexBlendImmOp) (rid : RawId)
    (hRid : vexBlendRawIdV4? op = some rid) (a b : BitVec 128) (imm : BitVec 8) :
    let immLo : BitVec 64 := match op with | .vpblendw => imm.zeroExtend 64 | _ => (imm &&& 0x0F#8).zeroExtend 64
    let immHi : BitVec 64 := match op with | .vpblendw => imm.zeroExtend 64 | _ => ((imm >>> 4) &&& 0x0F#8).zeroExtend 64
    let fLo := match op with | .vpblendw => X86.computeBlendImm128 .pblendw a b imm | _ => X86.computeBlendImm128 .blendps a b imm
    let fHi := match op with | .vpblendw => X86.computeBlendImm128 .pblendw a b imm | _ => X86.computeBlendImm128 .blendps a b (imm >>> 4)
    x86RawTable rid = some (.pureDet, .ditSafe, [.v128]) ∧
    x86RawRel cfg rid [.v128 a, .v128 b, .int .w64 immLo] [.v128 fLo] ∧
    x86RawRel cfg rid [.v128 a, .v128 b, .int .w64 immHi] [.v128 fHi] := by
  cases op with
  | vblendps | vblendpd => simp [vexBlendRawIdV4?] at hRid
  | vpblendw =>
      simp only [vexBlendRawIdV4?, Option.some.injEq] at hRid; subst hRid
      refine ⟨rfl, ?_, ?_⟩
      · change [Val.v128 (X86.computeBlendImm128 .pblendw a b imm)] =
          [Val.v128 (X86.computeBlendImm128 .pblendw a b ((imm.zeroExtend 64).truncate 8))]
        rw [bv64_trunc_zext_eq (n := 8) (by omega)]
      · change [Val.v128 (X86.computeBlendImm128 .pblendw a b imm)] =
          [Val.v128 (X86.computeBlendImm128 .pblendw a b ((imm.zeroExtend 64).truncate 8))]
        rw [bv64_trunc_zext_eq (n := 8) (by omega)]
  | vpblendd =>
      simp only [vexBlendRawIdV4?, Option.some.injEq] at hRid; subst hRid
      refine ⟨rfl, ?_, ?_⟩
      · change [Val.v128 (X86.computeBlendImm128 .blendps a b imm)] =
          [Val.v128 (X86.computeBlendImm128 .blendps a b (((imm &&& 0x0F#8).zeroExtend 64).truncate 8))]
        rw [vpblendd_imm_lo_eq]
      · change [Val.v128 (X86.computeBlendImm128 .blendps a b (imm >>> 4))] =
          [Val.v128 (X86.computeBlendImm128 .blendps a b ((((imm >>> 4) &&& 0x0F#8).zeroExtend 64).truncate 8))]
        rw [vpblendd_imm_hi_eq]

/-- Core parametric soundness for 128/256-bit `vpblendw`/`vpblendd` with a memory operand. -/
private theorem stepVexBlendImmMemOps_aux (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile}
    {pc : BitVec 64} {bs : List (BitVec 8)} {w : VexWidth} {op : VexBlendImmOp} {imm : BitVec 8}
    {rid : RawId} {immLo immHi : BitVec 64} {fLo fHi : BitVec 128 → BitVec 128 → BitVec 128}
    {dst src1 : XmmReg} {addr : X86.MemAddr} {m m' : SymLocs} {aOps ops : List Op} {nA n : Nat}
    {v1Lo : VarId} {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.vexBlendImm w op dst src1 (.mem addr) imm, bs.length))
    (h1Lo : m.lookup (.xmm src1) = some v1Lo)
    (hRaw : ∀ a b,
      x86RawTable rid = some (.pureDet, .ditSafe, [.v128]) ∧
      x86RawRel ctx.v4Cfg rid [.v128 a, .v128 b, .int .w64 immLo] [.v128 (fLo a b)] ∧
      x86RawRel ctx.v4Cfg rid [.v128 a, .v128 b, .int .w64 immHi] [.v128 (fHi a b)])
    (hStep : (match (generalizing := false) w with
      | .w128 =>
          some (aOps ++ [.load .w128 0, .pure (.const .w64 immLo) [],
            .isaRaw rid [v1Lo + nA + 2, 1, 0], .pure (.const128 0#128) []],
            nA + 4, ((m.shift (nA + 4)).set (.xmm dst) 1).set (.ymmHi dst) 0)
      | .w256 =>
          match m.lookup (.ymmHi src1) with
          | none => none
          | some v1Hi =>
              some (aOps ++ [.load .w128 0, .pure (.const .w64 0x10#64) [],
                .pure (.bin .add .w64) [2, 0], .load .w128 0,
                .pure (.const .w64 immLo) [], .isaRaw rid [v1Lo + nA + 5, 4, 0],
                .pure (.const .w64 immHi) [], .isaRaw rid [v1Hi + nA + 7, 3, 0]],
                nA + 8, ((m.shift (nA + 8)).set (.xmm dst) 2).set (.ymmHi dst) 0)) = some (ops, n, m'))
    (hExec128 : w = .w128 → ∀ s eff v, cpuGuard cpu s →
      X86.evalAddr s addr bs.length = eff → s.mem.canRead eff 16 = true → s.mem.read128 eff = v →
      X86.execInstPure (.vexBlendImm w op dst src1 (.mem addr) imm) bs.length s =
        .pure ((s.writeVexXmm dst (fLo (s.readXmm src1) v)).setRip (s.rip + BitVec.ofNat 64 bs.length)))
    (hExec256 : w = .w256 → ∀ s eff lo hi, cpuGuard cpu s →
      X86.evalAddr s addr bs.length = eff → s.mem.canRead eff 32 = true →
      s.mem.read128 eff = lo → s.mem.read128 (eff + 16#64) = hi →
      X86.execInstPure (.vexBlendImm w op dst src1 (.mem addr) imm) bs.length s =
        .pure ((s.writeYmm dst (fHi ((X86Regs.ofState s).readYmmHi src1) hi ++
          fLo ((X86Regs.ofState s).readXmm src1) lo)).setRip (s.rip + BitVec.ofNat 64 bs.length)))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  cases w with
  | w128 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      refine reachesWith_lift_load1_at (mw := .w128) (vAddr := 0) (preOps := aOps)
        hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
      obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
      refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
      · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
      · let v := AsmCore.word128OfBytesLE memBs 0
        let res := fLo (rb.readXmm src1) v
        have hGet1 : envGet (.int .w64 immLo :: .v128 v :: .int .w64 eff :: (xsA ++ env)) (v1Lo + nA + 2) =
            .v128 (rb.readXmm src1) := by
          have h := avx_envGet_lookup_shift (xs := .int .w64 immLo :: .v128 v :: .int .w64 eff :: xsA)
            hag h1Lo (k := nA + 2) (by simp; omega)
          simpa [Nat.add_assoc, x86LocEnv] using h
        refine ⟨rb.writeVexXmm dst res,
          .v128 0#128 :: .v128 res :: .int .w64 immLo :: .v128 v :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
        · obtain ⟨hT, hRLo, _⟩ := hRaw (rb.readXmm src1) v
          simp only [Val.decodeLE, List.cons_append, cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
          refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Lo + nA + 2, 1, 0]
              (.v128 res) [.pure (.const128 0#128) []]
              (.int .w64 immLo :: .v128 v :: .int .w64 eff :: (xsA ++ env)) k hT
              (by rw [envGetList, List.map, List.map, List.map, List.map, hGet1]
                  simpa [cert_envGet_cons_zero, cert_envGet_cons_succ] using hRLo)) ?_
          simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
          exact X86.Entails.rfl
        · rw [writeVexXmm_eq_writeYmm_zero]
          exact cert_envAgrees_vexWrite
            (xs := .v128 0#128 :: .v128 res :: .int .w64 immLo :: .v128 v :: .int .w64 eff :: xsA)
            hag (by simp; omega) rfl rfl
        · intro s hrun hrip hrb hGc hCr hRd
          simp only [MemW.bytes] at hlen hCr
          have hEv := hExec128 rfl s eff v hGc (hEvalA s hrip hrb) hCr (avx_read128_of_memBs hlen hRd)
          have hRd1 : s.readXmm src1 = rb.readXmm src1 := by rw [← hrb]; rfl
          rw [hRd1] at hEv
          simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
            hrun, hrip, true_and, and_true]
          exact regs_ofState_writeVexXmm hrb dst res
  | w256 =>
      cases h1Hi : m.lookup (.ymmHi src1) with
      | none => simp [h1Hi] at hStep
      | some v1Hi =>
          simp only [h1Hi, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load2 (vAddr1 := 0) (vAddr2 := 2) (preOps := aOps)
            hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => ⟨rfl, fun _ => rfl⟩,
            fun _ bs1 bs2 _ _ => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let lo := AsmCore.word128OfBytesLE bs1 0
            let hi := AsmCore.word128OfBytesLE bs2 0
            let rLo := fLo (rb.readXmm src1) lo
            let rHi := fHi (rb.readYmmHi src1) hi
            let xs2 : List Val := .v128 hi :: .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .v128 lo :: .int .w64 eff :: xsA
            have hGet1Lo : envGet (.int .w64 immLo :: (xs2 ++ env)) (v1Lo + nA + 5) = .v128 (rb.readXmm src1) := by
              have h := avx_envGet_lookup_shift (xs := .int .w64 immLo :: xs2) hag h1Lo (k := nA + 5) (by simp [xs2]; omega)
              simpa [Nat.add_assoc, x86LocEnv] using h
            have hGet1Hi : envGet (.int .w64 immHi :: .v128 rLo :: .int .w64 immLo :: (xs2 ++ env)) (v1Hi + nA + 7) =
                .v128 (rb.readYmmHi src1) := by
              have h := avx_envGet_lookup_shift (xs := .int .w64 immHi :: .v128 rLo :: .int .w64 immLo :: xs2)
                hag h1Hi (k := nA + 7) (by simp [xs2]; omega)
              simpa [Nat.add_assoc, x86LocEnv] using h
            refine ⟨rb.writeYmm dst (rHi ++ rLo),
              .v128 rHi :: .int .w64 immHi :: .v128 rLo :: .int .w64 immLo :: (xs2 ++ env), ?_, ?_, ?_⟩
            · simp only [List.cons_append, cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
              obtain ⟨hT, hRLo, _⟩ := hRaw (rb.readXmm src1) lo
              obtain ⟨_, _, hRHi⟩ := hRaw (rb.readYmmHi src1) hi
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Lo + nA + 5, 4, 0]
                  (.v128 rLo) _ (.int .w64 immLo :: (xs2 ++ env)) k hT
                  (by rw [envGetList, List.map, List.map, List.map, List.map, hGet1Lo]
                      simpa [xs2, cert_envGet_cons_zero, cert_envGet_cons_succ] using hRLo)) ?_
              simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rid .v128 [v1Hi + nA + 7, 3, 0]
                  (.v128 rHi) [] (.int .w64 immHi :: .v128 rLo :: .int .w64 immLo :: (xs2 ++ env)) k hT
                  (by rw [envGetList, List.map, List.map, List.map, List.map, hGet1Hi]
                      simpa [xs2, cert_envGet_cons_zero, cert_envGet_cons_succ] using hRHi)) ?_
              rw [cert_wpOps_nil]; exact X86.Entails.rfl
            · exact cert_envAgrees_vexWrite
                (xs := .v128 rHi :: .int .w64 immHi :: .v128 rLo :: .int .w64 immLo :: xs2)
                hag (by simp [xs2]; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr32 hLo hHi
              have hEv := hExec256 rfl s eff lo hi hGc (hEvalA s hrip hrb) hCr32 hLo hHi
              rw [hrb] at hEv
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)

/-- Shared soundness for `stepVexBlendImmMemOps?` (`vpblendw`, `vpblendd`). -/
public theorem stepVexBlendImmMemOps?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc : BitVec 64} {bs : List (BitVec 8)} {w : VexWidth} {op : VexBlendImmOp} {imm : BitVec 8}
    {dst src1 : XmmReg} {addr : X86.MemAddr} {m m' : SymLocs} {aOps ops : List Op} {nA n : Nat}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.vexBlendImm w op dst src1 (.mem addr) imm, bs.length))
    (hOkCpu : (match op with
      | .vpblendd => reqCpu.allowsAvx2
      | .vpblendw => if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      | _ => false) = true)
    (hcpu : reqCpu.holds cpu)
    (hStep : stepVexBlendImmMemOps? w op imm aOps nA dst src1 m = some (ops, n, m'))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  unfold stepVexBlendImmMemOps? at hStep
  cases op with
  | vblendps | vblendpd => simp at hOkCpu
  | vpblendw =>
      cases h1Lo : m.lookup (.xmm src1) with
      | none => simp [vexBlendRawIdV4?, h1Lo] at hStep
      | some v1Lo =>
          simp only [vexBlendRawIdV4?, h1Lo] at hStep
          cases w <;>
            exact stepVexBlendImmMemOps_aux ctx
              (rid := rawSsePblendw) (immLo := imm.zeroExtend 64) (immHi := imm.zeroExtend 64)
              (fLo := fun a b => X86.computeBlendImm128 .pblendw a b imm)
              (fHi := fun a b => X86.computeBlendImm128 .pblendw a b imm)
              hext hpos hle15 hdec h1Lo
              (fun a b => x86Raw_vexBlend ctx.v4Cfg .vpblendw rawSsePblendw rfl a b imm)
              (by dsimp only at hStep ⊢; exact hStep)
              (fun hw s eff v hGc hEvA hCr hRd => by
                cases hw <;>
                (have hEn : X86.vexBlendImmEnabled .w128 .vpblendw s.cpu = true :=
                  cpuGuard_requireAvxForWidth (isInt := true) hOkCpu hcpu hGc
                 dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBlendImm, hEn,
                   X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                   hEvA, hCr, hRd, X86.readVexReg, bv256_extract_lo_zext, X86.writeVexWidth, bv256_extract_lo_concat]))
              (fun hw s eff lo hi hGc hEvA hCr hLo hHi => by
                cases hw <;>
                (have hEn : X86.vexBlendImmEnabled .w256 .vpblendw s.cpu = true :=
                  cpuGuard_requireAvxForWidth (isInt := true) hOkCpu hcpu hGc
                 dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBlendImm, hEn,
                   X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                   hEvA, hCr, hLo, hHi, X86.readVexReg, cpuState_readYmm_eq,
                   bv256_extract_lo_concat, bv256_extract_hi_concat, X86.writeVexWidth]))
              hAddrSim
  | vpblendd =>
      cases h1Lo : m.lookup (.xmm src1) with
      | none => simp [vexBlendRawIdV4?, h1Lo] at hStep
      | some v1Lo =>
          simp only [vexBlendRawIdV4?, h1Lo] at hStep
          cases w <;>
            exact stepVexBlendImmMemOps_aux ctx
              (rid := rawSsePblendd)
              (immLo := (imm &&& 0x0F#8).zeroExtend 64) (immHi := ((imm >>> 4) &&& 0x0F#8).zeroExtend 64)
              (fLo := fun a b => X86.computeBlendImm128 .blendps a b imm)
              (fHi := fun a b => X86.computeBlendImm128 .blendps a b (imm >>> 4))
              hext hpos hle15 hdec h1Lo
              (fun a b => x86Raw_vexBlend ctx.v4Cfg .vpblendd rawSsePblendd rfl a b imm)
              (by dsimp only at hStep ⊢; exact hStep)
              (fun hw s eff v hGc hEvA hCr hRd => by
                cases hw <;>
                (have hEn : X86.vexBlendImmEnabled .w128 .vpblendd s.cpu = true :=
                  cpuGuard_avx2 hOkCpu hcpu hGc
                 dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBlendImm, hEn,
                   X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                   hEvA, hCr, hRd, X86.readVexReg, bv256_extract_lo_zext, X86.writeVexWidth, bv256_extract_lo_concat]))
              (fun hw s eff lo hi hGc hEvA hCr hLo hHi => by
                cases hw <;>
                (have hEn : X86.vexBlendImmEnabled .w256 .vpblendd s.cpu = true :=
                  cpuGuard_avx2 hOkCpu hcpu hGc
                 dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBlendImm, hEn,
                   X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                   hEvA, hCr, hLo, hHi, X86.readVexReg, cpuState_readYmm_eq,
                   bv256_extract_lo_concat, bv256_extract_hi_concat, X86.writeVexWidth]))
              hAddrSim

/-- Shared soundness for `stepVexBroadcastMemOps?` (`vpbroadcast{b,w,d}`). -/
public theorem stepVexBroadcastMemOps?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc : BitVec 64} {bs : List (BitVec 8)} {w : VexWidth} {op : VexBroadcastOp}
    {dst : XmmReg} {addr : X86.MemAddr} {m m' : SymLocs} {aOps ops : List Op} {nA n : Nat}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.vexBroadcast w op dst (.mem addr), bs.length))
    (hOkCpu : reqCpu.allowsAvx2 = true) (hcpu : reqCpu.holds cpu)
    (hStep : stepVexBroadcastMemOps? w op aOps nA dst m = some (ops, n, m'))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  unfold stepVexBroadcastMemOps? at hStep
  cases op with
  | vbroadcastss | vbroadcastsd | vbroadcastf128 | vbroadcasti128 | vpbroadcastq =>
      simp [vexBroadcastInfoV4?] at hStep
  | vpbroadcastb =>
      cases w with
      | w128 =>
          simp only [vexBroadcastInfoV4?, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load1_at (mw := .w8) (vAddr := 0) (preOps := aOps) hext hpos hle15 hdec rfl rfl
            fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let v8 := memBs.getD 0 0#8
            let res := X86.packLanes 8 (fun _ => v8) 16 0#128
            refine ⟨rb.writeVexXmm dst res,
              .v128 0#128 :: .v128 res :: .int .w64 (v8.zeroExtend 64) :: .int .w8 v8 :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
                cert_envGet_cons_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                Option.getD_some, Val.asInt, ↓reduceDIte]
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastB .v128 [0] (.v128 res)
                  [.pure (.const128 0#128) []] _ k rfl
                  (by simp [x86RawRel, rawBroadcastB, envGetList, List.map, argAt, Val.as64, bv64_trunc_zext_eq (n := 8) (by omega), res, v8])) ?_
              simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
              exact X86.Entails.rfl
            · rw [writeVexXmm_eq_writeYmm_zero]
              exact cert_envAgrees_vexWrite
                (xs := .v128 0#128 :: .v128 res :: .int .w64 (v8.zeroExtend 64) :: .int .w8 v8 :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hAvx2 := cpuGuard_avx2 hOkCpu hcpu hGc
              have hR8 : X86.readOpSize s.mem .B8 eff = some (v8.zeroExtend 64) := by
                simp [X86.readOpSize, hCr, cert_read8_of_memBs hlen hRd, v8]
              have hEv : X86.execInstPure (.vexBroadcast .w128 .vpbroadcastb dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                  hAvx2, X86.readXmmRm8, hEvalA s hrip hrb, hR8, bv64_trunc_zext_eq (n := 8) (by omega),
                  X86.writeVexWidth, show (VexWidth.w128 == VexWidth.w256) = false from rfl,
                  packLanes256_const_lo 8 16 (by omega) rfl, res]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeVexXmm hrb dst res
      | w256 =>
          simp only [vexBroadcastInfoV4?, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load1_at (mw := .w8) (vAddr := 0) (preOps := aOps) hext hpos hle15 hdec rfl rfl
            fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let v8 := memBs.getD 0 0#8
            let res := X86.packLanes 8 (fun _ => v8) 16 0#128
            refine ⟨rb.writeYmm dst (res ++ res),
              .v128 res :: .int .w64 (v8.zeroExtend 64) :: .int .w8 v8 :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
                cert_envGet_cons_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                Option.getD_some, Val.asInt, ↓reduceDIte]
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastB .v128 [0] (.v128 res)
                  [] _ k rfl
                  (by simp [x86RawRel, rawBroadcastB, envGetList, List.map, argAt, Val.as64, bv64_trunc_zext_eq (n := 8) (by omega), res, v8])) ?_
              rw [cert_wpOps_nil]; exact X86.Entails.rfl
            · exact cert_envAgrees_vexWrite
                (xs := .v128 res :: .int .w64 (v8.zeroExtend 64) :: .int .w8 v8 :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hAvx2 := cpuGuard_avx2 hOkCpu hcpu hGc
              have hR8 : X86.readOpSize s.mem .B8 eff = some (v8.zeroExtend 64) := by
                simp [X86.readOpSize, hCr, cert_read8_of_memBs hlen hRd, v8]
              have hEv : X86.execInstPure (.vexBroadcast .w256 .vpbroadcastb dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeYmm dst (res ++ res)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                  hAvx2, X86.readXmmRm8, hEvalA s hrip hrb, hR8, bv64_trunc_zext_eq (n := 8) (by omega),
                  X86.writeVexWidth, show (VexWidth.w256 == VexWidth.w256) = true from rfl,
                  show (32 : Nat) = 2 * 16 from rfl,
                  packLanes256_const_double 8 16 (by omega) rfl, res]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeYmm hrb dst (res ++ res)
  | vpbroadcastw =>
      cases w with
      | w128 =>
          simp only [vexBroadcastInfoV4?, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load1_at (mw := .w16) (vAddr := 0) (preOps := aOps) hext hpos hle15 hdec rfl rfl
            fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let v16 := AsmCore.word16OfBytesLE memBs 0
            let res := X86.packLanes 16 (fun _ => v16) 8 0#128
            refine ⟨rb.writeVexXmm dst res,
              .v128 0#128 :: .v128 res :: .int .w64 (v16.zeroExtend 64) :: .int .w16 v16 :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
                cert_envGet_cons_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                Option.getD_some, Val.asInt, ↓reduceDIte]
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastW .v128 [0] (.v128 res)
                  [.pure (.const128 0#128) []] _ k rfl
                  (by simp [x86RawRel, rawBroadcastW, envGetList, List.map, argAt, Val.as64, bv64_trunc_zext_eq (n := 16) (by omega), res, v16])) ?_
              simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
              exact X86.Entails.rfl
            · rw [writeVexXmm_eq_writeYmm_zero]
              exact cert_envAgrees_vexWrite
                (xs := .v128 0#128 :: .v128 res :: .int .w64 (v16.zeroExtend 64) :: .int .w16 v16 :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hAvx2 := cpuGuard_avx2 hOkCpu hcpu hGc
              have hR16 : X86.readOpSize s.mem .W16 eff = some (v16.zeroExtend 64) := by
                simp [X86.readOpSize, hCr, cert_read16_of_memBs hlen hRd, v16]
              have hEv : X86.execInstPure (.vexBroadcast .w128 .vpbroadcastw dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                  hAvx2, X86.readXmmRm16, hEvalA s hrip hrb, hR16, bv64_trunc_zext_eq (n := 16) (by omega),
                  X86.writeVexWidth, show (VexWidth.w128 == VexWidth.w256) = false from rfl,
                  packLanes256_const_lo 16 8 (by omega) rfl, res]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeVexXmm hrb dst res
      | w256 =>
          simp only [vexBroadcastInfoV4?, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load1_at (mw := .w16) (vAddr := 0) (preOps := aOps) hext hpos hle15 hdec rfl rfl
            fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let v16 := AsmCore.word16OfBytesLE memBs 0
            let res := X86.packLanes 16 (fun _ => v16) 8 0#128
            refine ⟨rb.writeYmm dst (res ++ res),
              .v128 res :: .int .w64 (v16.zeroExtend 64) :: .int .w16 v16 :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
                cert_envGet_cons_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                Option.getD_some, Val.asInt, ↓reduceDIte]
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastW .v128 [0] (.v128 res)
                  [] _ k rfl
                  (by simp [x86RawRel, rawBroadcastW, envGetList, List.map, argAt, Val.as64, bv64_trunc_zext_eq (n := 16) (by omega), res, v16])) ?_
              rw [cert_wpOps_nil]; exact X86.Entails.rfl
            · exact cert_envAgrees_vexWrite
                (xs := .v128 res :: .int .w64 (v16.zeroExtend 64) :: .int .w16 v16 :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hAvx2 := cpuGuard_avx2 hOkCpu hcpu hGc
              have hR16 : X86.readOpSize s.mem .W16 eff = some (v16.zeroExtend 64) := by
                simp [X86.readOpSize, hCr, cert_read16_of_memBs hlen hRd, v16]
              have hEv : X86.execInstPure (.vexBroadcast .w256 .vpbroadcastw dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeYmm dst (res ++ res)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                  hAvx2, X86.readXmmRm16, hEvalA s hrip hrb, hR16, bv64_trunc_zext_eq (n := 16) (by omega),
                  X86.writeVexWidth, show (VexWidth.w256 == VexWidth.w256) = true from rfl,
                  show (16 : Nat) = 2 * 8 from rfl,
                  packLanes256_const_double 16 8 (by omega) rfl, res]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeYmm hrb dst (res ++ res)
  | vpbroadcastd =>
      cases w with
      | w128 =>
          simp only [vexBroadcastInfoV4?, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load1_at (mw := .w32) (vAddr := 0) (preOps := aOps) hext hpos hle15 hdec rfl rfl
            fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let v32 := AsmCore.word32OfBytesLE memBs 0
            let res := X86.packLanes 32 (fun _ => v32) 4 0#128
            refine ⟨rb.writeVexXmm dst res,
              .v128 0#128 :: .v128 res :: .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
                cert_envGet_cons_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                Option.getD_some, Val.asInt, ↓reduceDIte]
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastD .v128 [0] (.v128 res)
                  [.pure (.const128 0#128) []] _ k rfl
                  (by simp [x86RawRel, rawBroadcastD, envGetList, List.map, argAt, Val.as64, bv64_trunc_zext_eq (n := 32) (by omega), res, v32])) ?_
              simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
              exact X86.Entails.rfl
            · rw [writeVexXmm_eq_writeYmm_zero]
              exact cert_envAgrees_vexWrite
                (xs := .v128 0#128 :: .v128 res :: .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hAvx2 := cpuGuard_avx2 hOkCpu hcpu hGc
              have hR32 : X86.readOpSize s.mem .D32 eff = some (v32.zeroExtend 64) := by
                simp [X86.readOpSize, hCr, cert_read32_of_memBs hlen hRd, v32]
              have hEv : X86.execInstPure (.vexBroadcast .w128 .vpbroadcastd dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                  hAvx2, X86.readXmmRm32, hEvalA s hrip hrb, hR32, bv64_trunc_zext_eq (n := 32) (by omega),
                  X86.writeVexWidth, show (VexWidth.w128 == VexWidth.w256) = false from rfl,
                  packLanes256_const_lo 32 4 (by omega) rfl, res]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeVexXmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeVexXmm hrb dst res
      | w256 =>
          simp only [vexBroadcastInfoV4?, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load1_at (mw := .w32) (vAddr := 0) (preOps := aOps) hext hpos hle15 hdec rfl rfl
            fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let v32 := AsmCore.word32OfBytesLE memBs 0
            let res := X86.packLanes 32 (fun _ => v32) 4 0#128
            refine ⟨rb.writeYmm dst (res ++ res),
              .v128 res :: .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
                cert_envGet_cons_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                Option.getD_some, Val.asInt, ↓reduceDIte]
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det ctx rawBroadcastD .v128 [0] (.v128 res)
                  [] _ k rfl
                  (by simp [x86RawRel, rawBroadcastD, envGetList, List.map, argAt, Val.as64, bv64_trunc_zext_eq (n := 32) (by omega), res, v32])) ?_
              rw [cert_wpOps_nil]; exact X86.Entails.rfl
            · exact cert_envAgrees_vexWrite
                (xs := .v128 res :: .int .w64 (v32.zeroExtend 64) :: .int .w32 v32 :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hAvx2 := cpuGuard_avx2 hOkCpu hcpu hGc
              have hR32 : X86.readOpSize s.mem .D32 eff = some (v32.zeroExtend 64) := by
                simp [X86.readOpSize, hCr, cert_read32_of_memBs hlen hRd, v32]
              have hEv : X86.execInstPure (.vexBroadcast .w256 .vpbroadcastd dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.writeYmm dst (res ++ res)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBroadcast, X86.vexBroadcastEnabled,
                  hAvx2, X86.readXmmRm32, hEvalA s hrip hrb, hR32, bv64_trunc_zext_eq (n := 32) (by omega),
                  X86.writeVexWidth, show (VexWidth.w256 == VexWidth.w256) = true from rfl,
                  show (8 : Nat) = 2 * 4 from rfl,
                  packLanes256_const_double 32 4 (by omega) rfl, res]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                hrun, hrip, true_and, and_true]
              exact regs_ofState_writeYmm hrb dst (res ++ res)

/-- Shared soundness for `stepVexPermMemOps?` (`vpermd`, `vpermq`). -/
public theorem stepVexPermMemOps?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : VexPermOp} {imm immInstr : BitVec 8}
    {dst src1 src1Instr : XmmReg} {addr : X86.MemAddr} {m m' : SymLocs} {aOps ops : List Op} {nA n : Nat}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.vexPerm .w256 op dst src1Instr (.mem addr) immInstr, bs.length))
    (hSrc1 : op = .vpermd → src1Instr = src1)
    (hImm : op = .vpermq → immInstr = imm)
    (hOkCpu : reqCpu.allowsAvx2 = true) (hcpu : reqCpu.holds cpu)
    (hStep : stepVexPermMemOps? op imm aOps nA dst src1 m = some (ops, n, m'))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  unfold stepVexPermMemOps? at hStep
  cases op with
  | vpermps | vpermpd | vpermilpsImm | vpermilpdImm | vpermilpsVar | vpermilpdVar => simp at hStep
  | vpermd =>
      have hS1 := hSrc1 rfl; rw [hS1] at hdec
      cases h1Lo : m.lookup (.xmm src1) with
      | none => simp [h1Lo] at hStep
      | some v1Lo =>
          cases h1Hi : m.lookup (.ymmHi src1) with
          | none => simp [h1Lo, h1Hi] at hStep
          | some v1Hi =>
              simp only [h1Lo, h1Hi, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl⟩
              refine reachesWith_lift_load2 (vAddr1 := 0) (vAddr2 := 2) (preOps := aOps)
                (postOps := [.isaRaw rawAvxVpermd [v1Lo + nA + 4, v1Hi + nA + 4, 3, 0]])
                hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
              obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
              refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => ⟨rfl, fun _ => rfl⟩,
                fun _ bs1 bs2 _ _ => ?_⟩
              · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
              · let lo := AsmCore.word128OfBytesLE bs1 0
                let hi := AsmCore.word128OfBytesLE bs2 0
                let a : BitVec 256 := rb.readYmmHi src1 ++ rb.readXmm src1
                let b : BitVec 256 := hi ++ lo
                let res : BitVec 256 := X86.packLanes256 32 (fun i =>
                  X86.ymmLane b 32 (X86.ymmLane a 32 i &&& 7#32).toNat) 8 0#256
                let rLo := res.extractLsb' 0 128
                let rHi := res.extractLsb' 128 128
                let xs2 : List Val := .v128 hi :: .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .v128 lo :: .int .w64 eff :: xsA
                have hGet1Lo : envGet (xs2 ++ env) (v1Lo + nA + 4) = .v128 (rb.readXmm src1) := by
                  have h := avx_envGet_lookup_shift (xs := xs2) hag h1Lo (k := nA + 4) (by simp [xs2]; omega)
                  simpa [Nat.add_assoc, x86LocEnv] using h
                have hGet1Hi : envGet (xs2 ++ env) (v1Hi + nA + 4) = .v128 (rb.readYmmHi src1) := by
                  have h := avx_envGet_lookup_shift (xs := xs2) hag h1Hi (k := nA + 4) (by simp [xs2]; omega)
                  simpa [Nat.add_assoc, x86LocEnv] using h
                refine ⟨rb.writeYmm dst (rHi ++ rLo), .v128 rHi :: .v128 rLo :: (xs2 ++ env), ?_, ?_, ?_⟩
                · simp only [List.cons_append]
                  refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det2 ctx rawAvxVpermd .v128 .v128
                      [v1Lo + nA + 4, v1Hi + nA + 4, 3, 0] (.v128 rLo) (.v128 rHi) [] (xs2 ++ env) k rfl
                      (by rw [envGetList, List.map, List.map, List.map, List.map, List.map, hGet1Lo, hGet1Hi]
                          simp [x86RawRel, rawAvxVpermd, 
                            xs2, argAt, Val.as128, a, b, res, rLo, rHi])) ?_
                  rw [cert_wpOps_nil]; exact X86.Entails.rfl
                · exact cert_envAgrees_vexWrite (xs := .v128 rHi :: .v128 rLo :: xs2)
                    hag (by simp [xs2]; omega) rfl rfl
                · intro s hrun hrip hrb hGc hCr32 hLo hHi
                  have hAvx2 := cpuGuard_avx2 hOkCpu hcpu hGc
                  have hY1 : s.readYmm src1 = a := by rw [cpuState_readYmm_eq, hrb]
                  have hEv : X86.execInstPure (.vexPerm .w256 .vpermd dst src1 (.mem addr) immInstr) bs.length s =
                      X86.EvalResult.pure ((s.writeYmm dst (rHi ++ rLo)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                    dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPerm, X86.vexPermEnabled,
                      hAvx2, X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                      hEvalA s hrip hrb, hCr32, hLo, hHi, X86.readVexReg, hY1, X86.writeVexWidth,
                      bv256_split_concat, b, res, rLo, rHi, lo, hi]
                  simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
                    hrun, hrip, true_and, and_true]
                  exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)
  | vpermq =>
      have hIm := hImm rfl; rw [hIm] at hdec
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      refine reachesWith_lift_load2 (vAddr1 := 0) (vAddr2 := 2) (preOps := aOps)
        (postOps := [.pure (.const .w64 (imm.zeroExtend 64)) [], .isaRaw rawAvxVpermq [4, 1, 0]])
        hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
      obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
      refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => ⟨rfl, fun _ => rfl⟩,
        fun _ bs1 bs2 _ _ => ?_⟩
      · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
      · let lo := AsmCore.word128OfBytesLE bs1 0
        let hi := AsmCore.word128OfBytesLE bs2 0
        let b : BitVec 256 := hi ++ lo
        let res : BitVec 256 := X86.packLanes256 64 (fun i =>
          X86.ymmLane b 64 ((imm >>> (2 * i)) &&& 3#8).toNat) 4 0#256
        let rLo := res.extractLsb' 0 128
        let rHi := res.extractLsb' 128 128
        let xs2 : List Val := .v128 hi :: .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .v128 lo :: .int .w64 eff :: xsA
        refine ⟨rb.writeYmm dst (rHi ++ rLo), .v128 rHi :: .v128 rLo :: .int .w64 (imm.zeroExtend 64) :: (xs2 ++ env), ?_, ?_, ?_⟩
        · simp only [List.cons_append, cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
          refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det2 ctx rawAvxVpermq .v128 .v128
              [4, 1, 0] (.v128 rLo) (.v128 rHi) [] (.int .w64 (imm.zeroExtend 64) :: (xs2 ++ env)) k rfl
              (by simp [x86RawRel, rawAvxVpermq, envGetList, List.map, 
                    xs2, argAt, Val.as128, Val.as64, bv64_trunc_zext_eq (n := 8) (by omega), b, res, rLo, rHi, lo, hi])) ?_
          rw [cert_wpOps_nil]; exact X86.Entails.rfl
        · exact cert_envAgrees_vexWrite (xs := .v128 rHi :: .v128 rLo :: .int .w64 (imm.zeroExtend 64) :: xs2)
            hag (by simp [xs2]; omega) rfl rfl
        · intro s hrun hrip hrb hGc hCr32 hLo hHi
          have hAvx2 := cpuGuard_avx2 hOkCpu hcpu hGc
          have hEv : X86.execInstPure (.vexPerm .w256 .vpermq dst src1Instr (.mem addr) imm) bs.length s =
              X86.EvalResult.pure ((s.writeYmm dst (rHi ++ rLo)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
            dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPerm, X86.vexPermEnabled,
              hAvx2, X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
              hEvalA s hrip hrb, hCr32, hLo, hHi, X86.writeVexWidth, bv256_split_concat, b, res, rLo, rHi, lo, hi]
          simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeYmm,
            hrun, hrip, true_and, and_true]
          exact regs_ofState_writeYmm hrb dst (rHi ++ rLo)

/-- Shared soundness for `stepVexTestMemOps?` (`vptest` 128/256-bit). -/
public theorem stepVexTestMemOps?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc : BitVec 64} {bs : List (BitVec 8)} {w : VexWidth}
    {dst : XmmReg} {addr : X86.MemAddr} {m m' : SymLocs} {aOps ops : List Op} {nA n : Nat}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.vexTest w .vptest dst (.mem addr), bs.length))
    (hOkCpu : reqCpu.allowsAvx = true) (hcpu : reqCpu.holds cpu)
    (hStep : stepVexTestMemOps? w aOps nA dst m = some (ops, n, m'))
    (hAddrSim : AvxAddrSim ctx pc bs.length addr m aOps nA guard) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  unfold stepVexTestMemOps? at hStep
  cases hALo : m.lookup (.xmm dst) with
  | none => simp [hALo] at hStep
  | some vaLo =>
      simp only [hALo] at hStep
      cases w with
      | w128 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl, rfl⟩
          refine reachesWith_lift_load1_at (mw := .w128) (vAddr := 0) (preOps := aOps)
            (postOps := [.pure (.const128 0#128) [],
              .isaRaw rawAvxVptest256 [vaLo + nA + 2, 0, 1, 0], .pure (.constBool false) []])
            hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
          obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
          refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => rfl, fun _ memBs hlen => ?_⟩
          · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
          · let bLo := AsmCore.word128OfBytesLE memBs 0
            let aLo := rb.readXmm dst
            let zfV := ((0#128 ++ aLo) &&& (0#128 ++ bLo)) == 0#256
            let cfV := ((~~~(0#128 ++ aLo)) &&& (0#128 ++ bLo)) == 0#256
            let fl' : X86.RFlags := { cf := cfV, pf := false, af := false, zf := zfV, sf := false, of := false, df := rb.rflags.df }
            have hGetA : envGet (.v128 0#128 :: .v128 bLo :: .int .w64 eff :: (xsA ++ env)) (vaLo + nA + 2) =
                .v128 aLo := by
              have h := avx_envGet_lookup_shift (xs := .v128 0#128 :: .v128 bLo :: .int .w64 eff :: xsA)
                hag hALo (k := nA + 2) (by simp; omega)
              simpa [Nat.add_assoc, x86LocEnv, aLo] using h
            refine ⟨rb.setRFlags fl', .bool false :: .bool cfV :: .bool zfV :: .v128 0#128 :: .v128 bLo :: .int .w64 eff :: (xsA ++ env), ?_, ?_, ?_⟩
            · simp only [Val.decodeLE, List.cons_append, cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp]
              refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det2 ctx rawAvxVptest256 .bool .bool
                  [vaLo + nA + 2, 0, 1, 0] (.bool zfV) (.bool cfV) [.pure (.constBool false) []]
                  (.v128 0#128 :: .v128 bLo :: .int .w64 eff :: (xsA ++ env)) k rfl
                  (by rw [envGetList, List.map, List.map, List.map, List.map, List.map, hGetA]
                      simp [x86RawRel, rawAvxVptest256, 
                        argAt, Val.as128, zfV, cfV])) ?_
              simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
              exact X86.Entails.rfl
            · exact cert_envAgrees_vptest
                (xs := .bool false :: .bool cfV :: .bool zfV :: .v128 0#128 :: .v128 bLo :: .int .w64 eff :: xsA)
                hag (by simp; omega) rfl rfl rfl
            · intro s hrun hrip hrb hGc hCr hRd
              simp only [MemW.bytes] at hlen hCr
              have hAvx := cpuGuard_avx hOkCpu hcpu hGc
              have hRdA : s.readXmm dst = aLo := by dsimp only [aLo]; rw [← hrb]; rfl
              have hDf : s.rflags.df = rb.rflags.df := by rw [← hrb]; rfl
              have hEv : X86.execInstPure (.vexTest .w128 .vptest dst (.mem addr)) bs.length s =
                  X86.EvalResult.pure ((s.setRFlags fl').setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexTest, hAvx, X86.readVecRm,
                  X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128, hEvalA s hrip hrb, hCr,
                  avx_read128_of_memBs hlen hRd, X86.readVexReg, hRdA, hDf,
                  ← vptest_w128_and_eq aLo bLo, ← vptest_w128_andn_eq aLo bLo, fl', zfV, cfV, bLo]
              simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setRFlags,
                hrun, hrip, true_and, and_true]
              apply X86Regs.ext <;> simp [X86Regs.ofState, X86Regs.setRFlags, ← hrb]
      | w256 =>
          cases hAHi : m.lookup (.ymmHi dst) with
          | none => simp [hAHi] at hStep
          | some vaHi =>
              simp only [hAHi, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl⟩
              refine reachesWith_lift_load2 (vAddr1 := 0) (vAddr2 := 2) (preOps := aOps)
                (postOps := [.isaRaw rawAvxVptest256 [vaLo + nA + 4, vaHi + nA + 4, 3, 0], .pure (.constBool false) []])
                hext hpos hle15 hdec rfl rfl fun rb env k hG hag => ?_
              obtain ⟨eff, xsA, hLenA, hWpA, hEvalA⟩ := hAddrSim rb env _ k hG hag
              refine ⟨eff, .int .w64 eff :: xsA, True, ?_, fun _ => ⟨rfl, fun _ => rfl⟩,
                fun _ bs1 bs2 _ _ => ?_⟩
              · rw [hWpA]; exact X86.pure_sepConj_intro_left trivial X86.Entails.rfl
              · let bLo := AsmCore.word128OfBytesLE bs1 0
                let bHi := AsmCore.word128OfBytesLE bs2 0
                let a : BitVec 256 := rb.readYmmHi dst ++ rb.readXmm dst
                let b : BitVec 256 := bHi ++ bLo
                let zfV := (a &&& b) == 0#256
                let cfV := ((~~~a) &&& b) == 0#256
                let fl' : X86.RFlags := { cf := cfV, pf := false, af := false, zf := zfV, sf := false, of := false, df := rb.rflags.df }
                let xs2 : List Val := .v128 bHi :: .int .w64 (eff + 0x10#64) :: .int .w64 0x10#64 :: .v128 bLo :: .int .w64 eff :: xsA
                have hGetALo : envGet (xs2 ++ env) (vaLo + nA + 4) = .v128 (rb.readXmm dst) := by
                  have h := avx_envGet_lookup_shift (xs := xs2) hag hALo (k := nA + 4) (by simp [xs2]; omega)
                  simpa [Nat.add_assoc, x86LocEnv] using h
                have hGetAHi : envGet (xs2 ++ env) (vaHi + nA + 4) = .v128 (rb.readYmmHi dst) := by
                  have h := avx_envGet_lookup_shift (xs := xs2) hag hAHi (k := nA + 4) (by simp [xs2]; omega)
                  simpa [Nat.add_assoc, x86LocEnv] using h
                refine ⟨rb.setRFlags fl', .bool false :: .bool cfV :: .bool zfV :: (xs2 ++ env), ?_, ?_, ?_⟩
                · simp only [List.cons_append]
                  refine X86.Entails.trans (wpOps_isaRaw_ditSafe_det2 ctx rawAvxVptest256 .bool .bool
                      [vaLo + nA + 4, vaHi + nA + 4, 3, 0] (.bool zfV) (.bool cfV) [.pure (.constBool false) []]
                      (xs2 ++ env) k rfl
                      (by rw [envGetList, List.map, List.map, List.map, List.map, List.map, hGetALo, hGetAHi]
                          simp [x86RawRel, rawAvxVptest256, 
                            xs2, argAt, Val.as128, a, b, zfV, cfV])) ?_
                  simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, cert_wpOps_nil]
                  exact X86.Entails.rfl
                · exact cert_envAgrees_vptest (xs := .bool false :: .bool cfV :: .bool zfV :: xs2)
                    hag (by simp [xs2]; omega) rfl rfl rfl
                · intro s hrun hrip hrb hGc hCr32 hLo hHi
                  have hAvx := cpuGuard_avx hOkCpu hcpu hGc
                  have hYA : s.readYmm dst = a := by rw [cpuState_readYmm_eq, hrb]
                  have hDf : s.rflags.df = rb.rflags.df := by rw [← hrb]; rfl
                  have hEv : X86.execInstPure (.vexTest .w256 .vptest dst (.mem addr)) bs.length s =
                      X86.EvalResult.pure ((s.setRFlags fl').setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
                    dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexTest, hAvx, X86.readVecRm,
                      X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256, hEvalA s hrip hrb,
                      hCr32, hLo, hHi, X86.readVexReg, hYA, hDf, fl', b, zfV, cfV, bLo, bHi]
                  simp only [hEv, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setRFlags,
                    hrun, hrip, true_and, and_true]
                  apply X86Regs.ext <;> simp [X86Regs.ofState, X86Regs.setRFlags, ← hrb]

/-! ## 3. Soundness Theorem for Relocated `disp32Ext` SSE / SSSE3 / VEX / AVX2 Ops -/

/-- Soundness for all 12 SSE/SSSE3/VEX/AVX2 `Disp32ExtOp` variants in `stepRelocDisp32ExtInsn?`. -/
public theorem stepRelocDisp32ExtAvx?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {m m' : SymLocs} {rspAllocaOff? : Option Int} {symId : SymId}
    {info : Disp32ExtInfo} {aOps ops : List Op} {nA n : Nat}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (info.mkInstr disp, bs.length))
    (hcpu : reqCpu.holds cpu)
    (hAddrEq : (if info.ripRel then some ([.pure (.symAddr symId 0) []], 1)
                else memAddrSymOps m rspAllocaOff? symId info.base? info.index?) = some (aOps, nA))
    (hStep : stepRelocDisp32ExtInsn? ctx.lm m rspAllocaOff? symId info reqCpu = some (ops, n, m'))
    (hAddrSim : AvxAddrSim ctx pc bs.length (info.mkAddr disp) m aOps nA guard)
    (hAvxOp : match info.op with
      | .sseMovqLoad | .ssePackedIntMem _ | .ssePackedIntExtMem _
      | .vexMoveLoad _ _ | .vexMoveStore _ _ | .vexBitwiseMem _ _
      | .vexPackedIntMem _ _ | .vexPackedIntExtMem _ _ | .vexBlendImmMem _ _ _
      | .vexBroadcastMem _ _ | .vexPermMem _ _ | .vexTestMem _ => True
      | _ => False) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap m'.toMap ops := by
  unfold stepRelocDisp32ExtInsn? at hStep
  rw [hAddrEq] at hStep
  dsimp only at hStep
  cases hOp : info.op with
  | sseMovqLoad =>
      simp only [hOp, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      exact stepSseMovqLoadMemOps_sound ctx hext hpos hle15 hdec hAddrSim
  | ssePackedIntMem pop =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hRid : ssePackedRawIdV4? pop with
      | none => simp [hRid] at hStep
      | some rid =>
          cases hD : m.lookup (.xmm info.regXmm) with
          | none => simp [hRid, hD] at hStep
          | some vD =>
              simp only [hRid, hD, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl, rfl⟩
              refine stepSseAlign16BinMemOps_sound ctx hext hpos hle15 hdec hD
                (fun a b => x86Raw_ssePacked ctx.v4Cfg pop rid hRid a b)
                (fun s eff v _ hEvA hAl16 hCr hRd => by
                  have hNe : (eff &&& 0xf#64 != 0#64) = false := by
                    simp only [bne, beq_iff_eq] at hAl16 ⊢; simp [hAl16]
                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedInt,
                    X86.readXmmRm128, X86.readMem128, hEvA, hNe, hCr, hRd])
                hAddrSim
  | ssePackedIntExtMem pop =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hAl : ssePackedExtAllowed reqCpu pop with
      | false => simp [hAl] at hStep
      | true =>
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hRid : ssePackedExtRawIdV4? pop with
          | none => simp [hRid] at hStep
          | some rid =>
              cases hD : m.lookup (.xmm info.regXmm) with
              | none => simp [hRid, hD] at hStep
              | some vD =>
                  simp only [hRid, hD, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl, rfl⟩
                  refine stepSseAlign16BinMemOps_sound ctx hext hpos hle15 hdec hD
                    (fun a b => x86Raw_ssePackedExt ctx.v4Cfg pop rid hRid a b)
                    (fun s eff v hGc hEvA hAl16 hCr hRd => by
                      have hEn := cpuGuard_ssePackedExt hRid hAl hcpu hGc
                      have hNe : (eff &&& 0xf#64 != 0#64) = false := by
                        simp only [bne, beq_iff_eq] at hAl16 ⊢; simp [hAl16]
                      dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSsePackedIntExt,
                        hEn, X86.readXmmRm128, X86.readMem128, hEvA, hNe, hCr, hRd])
                    hAddrSim
  | vexMoveLoad w kind =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hOk : (if kind == .vmovntdqa && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
      | false => rw [hOk] at hStep; simp at hStep
      | true =>
          rw [hOk] at hStep
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
          have hSim := stepVexMoveLoadMemOps_sound ctx hext hpos hle15 hdec hOk hcpu hAddrSim
          rw [hStep] at hSim; exact hSim
  | vexMoveStore w kind =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hAvx : reqCpu.allowsAvx with
      | false => simp [hAvx] at hStep
      | true =>
          simp only [hAvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          exact stepVexMoveStoreMemOps?_sound ctx hext hpos hle15 hdec hAvx hcpu hStep hAddrSim
  | vexBitwiseMem w sop =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hOk : (if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
      | false => rw [hOk] at hStep; simp at hStep
      | true =>
          rw [hOk] at hStep
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          refine stepVexBinaryMemOps?_sound ctx hext hpos hle15 hdec hStep
            (fun a b => x86Raw_sseBit ctx.v4Cfg sop a b)
            (fun hw s eff v hGc hEvA hCr hRd => by
              subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
              cases sop <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBitwise, hEn,
                X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                hEvA, hCr, hRd, X86.readVexReg, bv256_zext_eq_concat, bv256_xor_concat,
                bv256_or_concat, bv256_and_concat, bv256_andn_concat,
                X86.writeVexWidth, bv256_extract_lo_concat, evalSseBitV4]))
            (fun hw s eff lo hi hGc hEvA hCr hLo hHi => by
              subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
              cases sop <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexBitwise, hEn,
                X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                hEvA, hCr, hLo, hHi, X86.readVexReg, cpuState_readYmm_eq, bv256_xor_concat,
                bv256_or_concat, bv256_and_concat, bv256_andn_concat, X86.writeVexWidth, evalSseBitV4]))
            hAddrSim
  | vexPackedIntMem w pop =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hOk : (if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
      | false => rw [hOk] at hStep; simp at hStep
      | true =>
          rw [hOk] at hStep
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hRid : ssePackedRawIdV4? pop with
          | none => simp [hRid] at hStep
          | some rid =>
              simp only [hRid] at hStep
              refine stepVexBinaryMemOps?_sound ctx hext hpos hle15 hdec hStep
                (fun a b => x86Raw_ssePacked ctx.v4Cfg pop rid hRid a b)
                (fun hw s eff v hGc hEvA hCr hRd => by
                  subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedInt, hEn,
                    X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                    hEvA, hCr, hRd, X86.readVexReg, X86.liftLane256, bv256_extract_lo_zext,
                    X86.writeVexWidth, bv256_extract_lo_concat])
                (fun hw s eff lo hi hGc hEvA hCr hLo hHi => by
                  subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedInt, hEn,
                    X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                    hEvA, hCr, hLo, hHi, X86.readVexReg, X86.liftLane256, cpuState_readYmm_eq,
                    bv256_extract_lo_concat, bv256_extract_hi_concat, X86.writeVexWidth])
                hAddrSim
  | vexPackedIntExtMem w pop =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hOk : (if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
      | false => rw [hOk] at hStep; simp at hStep
      | true =>
          rw [hOk] at hStep
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hRid : ssePackedExtRawIdV4? pop with
          | none => simp [hRid] at hStep
          | some rid =>
              simp only [hRid] at hStep
              refine stepVexBinaryMemOps?_sound ctx hext hpos hle15 hdec hStep
                (fun a b => x86Raw_ssePackedExt ctx.v4Cfg pop rid hRid a b)
                (fun hw s eff v hGc hEvA hCr hRd => by
                  subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedIntExt, hEn,
                    X86.readVecRm, X86.VexWidth.is256, avx_except_map_ok, X86.readXmmRm128, X86.readMem128,
                    hEvA, hCr, hRd, X86.readVexReg, X86.liftLane256, bv256_extract_lo_zext,
                    X86.writeVexWidth, bv256_extract_lo_concat])
                (fun hw s eff lo hi hGc hEvA hCr hLo hHi => by
                  subst hw; have hEn := cpuGuard_requireAvxForWidth (isInt := true) hOk hcpu hGc
                  dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalVexPackedIntExt, hEn,
                    X86.readVecRm, X86.VexWidth.is256, X86.readXmmRm256, X86.readMem256,
                    hEvA, hCr, hLo, hHi, X86.readVexReg, X86.liftLane256, cpuState_readYmm_eq,
                    bv256_extract_lo_concat, bv256_extract_hi_concat, X86.writeVexWidth])
                hAddrSim
  | vexBlendImmMem w bop imm =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases bop with
      | vblendps | vblendpd => simp at hStep
      | vpblendd =>
          cases hOk : reqCpu.allowsAvx2 with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              exact stepVexBlendImmMemOps?_sound ctx hext hpos hle15 hdec hOk hcpu hStep hAddrSim
      | vpblendw =>
          cases hOk : (if w == VexWidth.w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx) with
          | false => rw [hOk] at hStep; simp at hStep
          | true =>
              rw [hOk] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
              exact stepVexBlendImmMemOps?_sound ctx hext hpos hle15 hdec hOk hcpu hStep hAddrSim
  | vexBroadcastMem w bop =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hOk : reqCpu.allowsAvx2 with
      | false => simp [hOk] at hStep
      | true =>
          simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          exact stepVexBroadcastMemOps?_sound ctx hext hpos hle15 hdec hOk hcpu hStep hAddrSim
  | vexPermMem pop imm =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hOk : reqCpu.allowsAvx2 with
      | false => simp [hOk] at hStep
      | true =>
          simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          cases pop with
          | vpermd =>
              exact stepVexPermMemOps?_sound ctx hext hpos hle15 hdec (fun _ => rfl) (fun h => by cases h)
                hOk hcpu hStep hAddrSim
          | vpermq =>
              exact stepVexPermMemOps?_sound ctx hext hpos hle15 hdec (fun h => by cases h) (fun _ => rfl)
                hOk hcpu hStep hAddrSim
          | vpermps | vpermpd | vpermilpsImm | vpermilpdImm | vpermilpsVar | vpermilpdVar =>
              simp [stepVexPermMemOps?] at hStep
  | vexTestMem w =>
      simp only [hOp] at hStep
      simp only [Disp32ExtInfo.mkInstr, hOp] at hdec
      cases hAvx : reqCpu.allowsAvx with
      | false => simp [hAvx] at hStep
      | true =>
          simp only [hAvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          exact stepVexTestMemOps?_sound ctx hext hpos hle15 hdec hAvx hcpu hStep hAddrSim
  | _ => simp [hOp] at hAvxOp

end ProofLib.X86.Lowering
