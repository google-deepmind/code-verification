/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Arm64.CT
public import ProofLib.Arm64.V5.CtLift

/-!
# Functional-to-Constant-Time Lifting Regression Suite (`ProofLib.Arm64.Testing.CT.CtLiftTests`)

Positive and negative regression tests covering:
1. ISA-level `checkCtAuto` + end-to-end lifted `Specs.Dsl.ComputesCT` across all 4 leakage models
   (`.armFeatDit .callerEnabled`, `.armFeatDit .selfEnabled`, `.armFeatDitPlusFmov .callerEnabled`,
   and `.classicCt`) via `computesCt_of_subroutine_ok_ct_lift`.
2. Real AArch64 `memset` (65-word) and `memcpy` (99-word) machine-word smoke tests (including
   catching the secret-`c` branch leak in `memset`).
3. Fail-closed negative ISA checker tests (`CBZ`, `B.NE`, `LDR`/`STR` addr, `UDIV`, missing
   `MSR DIT, #1`, `FDIV`, `STXR`, `SVC #0`, `PRFM`, `LSLV`, non-DIT `SQADD`, `LR` touch).
4. V5 IR-level `checkV4FnCt` positive and negative tests (`condBr`, `load`, `store`, `udiv`,
   `.varTime` `isaRaw`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.CT.CtLiftTests

open _root_.Arm64 _root_.Arm64.Process AsmCore Specs.Dsl
open ProofLib.Arm64.CT ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open scoped Specs.Dsl

/-! ## 1. Shared Raw-Code, Fetch, & `TotalOnSecrets` Helpers -/

private def wordsToBytes : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => leBytes32 w ++ wordsToBytes ws

private def mkRxMem (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  ⟨fun a => match bs[(a - base).toNat]? with
    | some b => some (some (Perm.rx, VmMeta.defaultMeta), b)
    | none => none⟩

private theorem mkRxMem_loaded (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length < 2 ^ 64) :
    CodeBytesLoaded base bs (mkRxMem base bs) := by
  intro i hi
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hget : bs[(base + BitVec.ofNat 64 i - base).toNat]? = some (bs[i]'hi) := by
    rw [hsub, List.getElem?_eq_getElem hi]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mkRxMem, Mem.perm, AsmCore.Mem.isLazyFree, Mem.read8, hget, VmMeta.defaultMeta]

private theorem mkRxMem_userVa (base : BitVec 64) (bs : List (BitVec 8))
    (hbound : base.toNat + bs.length ≤ USER_VA_LIMIT) : UserVaMapped (mkRxMem base bs) := by
  intro a hmap; simp only [mkRxMem, Mem.perm] at hmap
  cases hget : bs[(a - base).toNat]? with
  | none => rw [hget] at hmap; cases hmap
  | some _ =>
    have hlt : (a - base).toNat < bs.length := by
      by_cases h : (a - base).toNat < bs.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hsub : (a - base).toNat = (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 := by simp [BitVec.toNat_sub]
    have hbase := base.isLt; have ha := a.isLt; have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl; omega

private theorem sat_pure_sep_emp (m : Memory) {φ : Prop} (hφ : φ) : m ⊨ (⌜φ⌝ : SepProp) ∗ emp :=
  ⟨Heap.empty, ⟨Heap.empty, Heap.empty, by simp [Heap.Disjoint, Heap.empty],
    by simp [Heap.union, Heap.empty], ⟨rfl, hφ⟩, rfl⟩,
    by simp [Heap.Matches, Heap.GhostValid, Heap.empty]⟩

private theorem sat_pure_sep_elim {m : Memory} {φ ψ : Prop} {R : SepProp}
    (h : m ⊨ (⌜φ⌝ : SepProp) ∗ R) (hψ : ψ) : φ ∧ (m ⊨ (⌜ψ⌝ : SepProp) ∗ R) := by
  rcases h with ⟨hp, ⟨h1, h2, hdisj, heq, ⟨hh1, hφ⟩, hR⟩, hmat⟩
  exact ⟨hφ, hp, ⟨h1, h2, hdisj, heq, ⟨hh1, hψ⟩, hR⟩, hmat⟩

private theorem fetchState_word {prog : Program} {s : State} {bs : List (BitVec 8)}
    {off : Nat} {w : BitVec 32}
    (hcode : CodeBytesLoaded 0x1000#64 bs s.mem)
    (hic : CodeIcacheSynced (CodeBytesLoaded 0x1000#64 bs) s.icache)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 off)
    (halign : (0x1000#64 + BitVec.ofNat 64 off).toNat % 4 = 0) (h0 : off + 3 < bs.length)
    (hw : bs[off + 3]'(by omega) ++ bs[off + 2]'(by omega) ++
          bs[off + 1]'(by omega) ++ bs[off]'(by omega) = w) :
    prog.fetchState s = decode w := by
  have ha : ∀ a k : Nat, 0x1000#64 + BitVec.ofNat 64 a + BitVec.ofNat 64 k =
      0x1000#64 + BitVec.ofNat 64 (a + k) := fun _ _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hb : ∀ k, k < 4 → s.icache (0x1000#64 + BitVec.ofNat 64 (off + k)) = .synced := fun k hk =>
    hic _ fun m hm => by rw [(hm (off + k) (by omega)).1]; rfl
  have hb0 : s.icache (0x1000#64 + BitVec.ofNat 64 off) = .synced := by simpa using hb 0 (by omega)
  have hall : s.allIcacheSynced (0x1000#64 + BitVec.ofNat 64 off) 4 = true := by
    simp only [CpuState.allIcacheSynced, ha, hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      beq_self_eq_true, Bool.and_self]
  have hc0 := hcode off (by omega); have hc1 := hcode (off + 1) (by omega)
  have hc2 := hcode (off + 2) (by omega); have hc3 := hcode (off + 3) (by omega)
  have hcan : s.mem.canExec (0x1000#64 + BitVec.ofNat 64 off) 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, ha, hc0.1, hc1.1, hc2.1, hc3.1]; rfl
  have hread : s.mem.read32 (0x1000#64 + BitVec.ofNat 64 off) = w := by
    simp only [Mem.read32, ha, Nat.add_zero, hc0.2.2, hc1.2.2, hc2.2.2, hc3.2.2, hw]
  simp only [CpuProgram.fetchState, hpc, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    CpuProgram.fetchMem, halign, ne_eq, not_true_eq_false, hcan, hread]

private theorem step_exec {s : State} {inst : Instr} {P : State → Prop}
    (hrun : s.status = .Running) (hf : Program.noSyscalls.fetchState s = some inst)
    (hns : inst ≠ .system false 0#16) (hk : StepReaches Program.noSyscalls P (execInstPure inst s))
    (hmov : s.sve.pendingMovprfx = none := by first | assumption | rfl)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    StepReaches Program.noSyscalls P s :=
  .step hrun ⟨execInstPure inst s, .exec hrun hf hns (by simp [execInst, hmov, hdet, ExecResult.Rel])⟩ fun _ hs => by
    cases hs with
    | exec _ hf' _ hrel =>
      rw [hf] at hf'; cases hf'
      simp only [execInst, hmov, hdet, ExecResult.Rel] at hrel
      subst hrel; exact hk
    | exec_svc _ hf' _ _ => rw [hf] at hf'; cases hf'; exact absurd rfl hns
    | exec_svc_movprfx _ hf' _ => rw [hf] at hf'; cases hf'; exact absurd rfl hns
    | halt_unmapped _ hf' => rw [hf] at hf'; cases hf'

private def mkState2 (m : Memory) (cenv : CallEnv) (x0 x1 : BitVec 64) : State :=
  ({ pc := 0x1000#64, sp := cenv.sp, tpidrEl0 := cenv.tpidrEl0, dit := cenv.dit,
     exclFails := cenv.exclFails, fpcr := cenv.fpcr, fpsr := cenv.fpsr,
     cpu := cenv.cpu, mem := m, os := {} } : State)
    |>.writeReg64 .x0 x0 |>.writeReg64 .x1 x1 |>.writeReg64 .lr cenv.lr

private theorem mkState2_entryOk {model : LeakageModel} {bs : List (BitVec 8)} {cenv : CallEnv}
    (hlen : bs.length < 2 ^ 64) (hbound : (0x1000#64 : BitVec 64).toNat + bs.length ≤ USER_VA_LIMIT)
    (hsp : (cenv.sp &&& 0b1111#64) = 0#64) (hdit : model.entryDit cenv.dit)
    (hcpu : model.entryCpu cenv.cpu)
    (hfpcr : cenv.fpcr = 0#32) (x0 x1 : BitVec 64) :
    CtEntryOk model (CodeBytesLoaded 0x1000#64 bs) 0x1000#64 WellFormedEntry cenv
      (mkState2 (mkRxMem 0x1000#64 bs) cenv x0 x1) := by
  refine ⟨⟨rfl, rfl, ?_, rfl⟩, ?_, ⟨hdit, hcpu⟩,
    ⟨mkRxMem_userVa _ _ hbound, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, ?_⟩,
    mkRxMem_loaded _ _ hlen, fun _ _ => rfl⟩
  · simp [CpuState.spAligned, mkState2, CpuState.writeReg64, hsp]
  · cases cenv; simp [CallEnv.ofState, mkState2, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  · simp [mkState2, CpuState.writeReg64, hfpcr]

private theorem mkState2_regs (m : Memory) (cenv : CallEnv) (x0 x1 : BitVec 64) :
    (mkState2 m cenv x0 x1).readReg64 .x0 = x0 ∧ (mkState2 m cenv x0 x1).readReg64 .x1 = x1 := by
  simp [mkState2, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]

private theorem mk_total {Pub : Type} {Sec Out : Pub → Type} {enc : FnEncoding Unit Pub Sec Out}
    {model : LeakageModel} {bs : List (BitVec 8)} (p0 : Pub) (s0v : ∀ p, Sec p)
    (rx0 rx1 : ∀ p, Sec p → BitVec 64) (hvl : ∀ sp p, enc.validLayout sp () p)
    (hlen : bs.length < 2 ^ 64) (hbound : (0x1000#64 : BitVec 64).toNat + bs.length ≤ USER_VA_LIMIT)
    (hpre : ∀ cenv p (s : Sec p),
      (mkRxMem 0x1000#64 bs) ⊨ enc.pre () p s (mkState2 (mkRxMem 0x1000#64 bs) cenv (rx0 p s) (rx1 p s)) ∗ emp) :
    enc.TotalOnSecrets model .noSyscalls (CodeBytesLoaded 0x1000#64 bs) 0x1000#64 := by
  refine ⟨⟨p0⟩, fun p => ⟨s0v p⟩, ⟨(), trivial⟩, fun p => ⟨0x2000#64, (), by decide, hvl _ p⟩, ?_, ?_⟩
  · intro sp () p hsp _
    let cpu0 : CpuProfile := { CpuProfile.baseline with dit := true }
    have hcpu0 : model.entryCpu cpu0 := by
      cases model
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
      · exact (by decide : cpu0.Valid)
    exact ⟨0#64, 0#32, cpu0, (), fun lr dit ef fpsr hdit s =>
      ⟨mkState2 (mkRxMem 0x1000#64 bs) { sp, lr, tpidrEl0 := 0#64, dit, exclFails := ef, fpcr := 0#32, fpsr, cpu := cpu0 } (rx0 p s) (rx1 p s), emp,
        mkState2_entryOk hlen hbound hsp hdit hcpu0 rfl _ _, rfl, hpre _ p s⟩⟩
  · intro cenv () () p _ _ s0₁ _ ⟨⟨_, _, hsp, _⟩, hcenv, ⟨hdit, hcpu⟩, hwf, _, _⟩ _ _ s₂
    have hsp' : (cenv.sp &&& 0b1111#64) = 0#64 := by
      have : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv; simpa [CpuState.spAligned, this] using hsp
    have hdit' : model.entryDit cenv.dit := by
      have : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv; rwa [← this]
    have hcpu' : model.entryCpu cenv.cpu := by
      have : s0₁.cpu = cenv.cpu := congrArg CallEnv.cpu hcenv; rwa [← this]
    have hfpcr' : cenv.fpcr = 0#32 := by
      have : s0₁.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv; rw [← this]; exact hwf.2.2.2
    exact ⟨mkState2 (mkRxMem 0x1000#64 bs) cenv (rx0 p s₂) (rx1 p s₂), emp,
      mkState2_entryOk hlen hbound hsp' hdit' hcpu' hfpcr' _ _, rfl, hpre cenv p s₂⟩

/-! ## 2. ISA-Level Positive `checkCtAuto` & End-to-End Lifted `ComputesCT` (All 4 Models) -/

public def pairEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  pre _ p s s0 := ⌜s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = s⌝
  post _ _ _ y _ sf := ⌜sf.readReg64 .x0 = y⌝
public def secX0Enc : FnEncoding Unit Unit (fun _ => BitVec 64) (fun _ => BitVec 64) where
  pre _ _ s s0 := ⌜s0.readReg64 .x0 = s⌝
  post _ _ _ y _ sf := ⌜sf.readReg64 .x0 = y⌝

/-- 4-insn secret-mixing kernel (`EOR; ADD; MUL; RET`), `.selfEnabled` prefix, bitwise `FMOV`, & load/store kernel. -/
public def mixWords : List (BitVec 32) := [0xca010000#32, 0x8b010000#32, 0x9b017c00#32, 0xd65f03c0#32]
public def mixBytes : List (BitVec 8) := wordsToBytes mixWords
public def mixSelfDitWords : List (BitVec 32) := 0xd503415f#32 :: mixWords
public def mixSelfDitBytes : List (BitVec 8) := wordsToBytes mixSelfDitWords
public def fmovWords : List (BitVec 32) := [0x9e670000#32, 0x9e660000#32, 0xd65f03c0#32]
public def fmovBytes : List (BitVec 8) := wordsToBytes fmovWords
public def memMixWords : List (BitVec 32) := [0xf9400002#32, 0xca010042#32, 0xf9000002#32, 0xd65f03c0#32]
public def mixFn (p s : BitVec 64) : BitVec 64 := ((p ^^^ s) + s) * s

public theorem checkCtAuto_mix_callerEnabled :
    checkCtAuto (.armFeatDit .callerEnabled) mixWords 0 (AbsState.mkEntry [0] [] (some true)) = true := by decide
public theorem checkCtAuto_mix_selfEnabled :
    checkCtAuto (.armFeatDit .selfEnabled) mixSelfDitWords 0 (AbsState.mkEntry [0] [] none) = true := by decide
public theorem checkCtAuto_mix_classicCt :
    checkCtAuto .classicCt mixWords 0 (AbsState.mkEntry [0] [] none) = true := by decide
public theorem checkCtAuto_memMix_callerEnabled :
    checkCtAuto (.armFeatDit .callerEnabled) memMixWords 0 (AbsState.mkEntry [0] [] (some true)) = true := by decide
public theorem checkCtAuto_fmov_callerEnabled_false :
    checkCtAuto (.armFeatDit .callerEnabled) fmovWords 0 (AbsState.mkEntry [] [] (some true)) = false := by decide
public theorem checkCtAuto_fmov_plusFmov_true :
    checkCtAuto (.armFeatDitPlusFmov .callerEnabled) fmovWords 0 (AbsState.mkEntry [] [] (some true)) = true := by decide

private theorem mix_erased_step {s0 : State} {d : Bool} {off : Nat} {p sVal : BitVec 64} {R : SepProp}
    (hrun : s0.status = .Running) (hmov : s0.sve.pendingMovprfx = none) (hPre : s0.mem ⊨ pairEnc.pre () p sVal s0 ∗ R)
    (hf0 : Program.noSyscalls.fetchState { s0 with dit := d, pc := 0x1000#64 + BitVec.ofNat 64 off } =
        some (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0))
    (hf1 : ∀ s1 : State, s1.mem = s0.mem → s1.icache = s0.icache → s1.pc = 0x1000#64 + BitVec.ofNat 64 (off + 4) →
        Program.noSyscalls.fetchState s1 = some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0))
    (hf2 : ∀ s2 : State, s2.mem = s0.mem → s2.icache = s0.icache → s2.pc = 0x1000#64 + BitVec.ofNat 64 (off + 8) →
        Program.noSyscalls.fetchState s2 = some (.dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .xzr))
    (hf3 : ∀ s3 : State, s3.mem = s0.mem → s3.icache = s0.icache → s3.pc = 0x1000#64 + BitVec.ofNat 64 (off + 12) →
        Program.noSyscalls.fetchState s3 = some (.ret .lr)) :
    StepReaches Program.noSyscalls (SubroutineOutcomeWith .sysv (pairEnc.toSpec mixFn) ((), ⟨p, sVal⟩) R s0)
      { s0 with dit := d, pc := 0x1000#64 + BitVec.ofNat 64 off } := by
  rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
  have hpcStep : ∀ k : Nat, (0x1000#64 + BitVec.ofNat 64 k) + 4#64 = 0x1000#64 + BitVec.ofNat 64 (k + 4) :=
    fun _ => by rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have hr1 : s0.regs.regs 1#5 = sVal := by simpa [CpuState.readReg64, RegFile.read] using hx1
  refine step_exec hrun hf0 (by decide) ?_
  have h1 : execInstPure (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0)
      { s0 with dit := d, pc := 0x1000#64 + BitVec.ofNat 64 off } =
      ({ s0 with dit := d, pc := 0x1000#64 + BitVec.ofNat 64 off }.writeReg64 .x0 (p ^^^ sVal)).advancePC := by
    simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg,
      CpuState.writeReg, CpuState.readReg64, Reg.x0, show s0.regs.read 0#5 = p from hx0,
      show s0.regs.read 1#5 = sVal from hx1]
  rw [h1]
  refine step_exec hrun (hf1 _ rfl rfl (by simp only [CpuState.advancePC, CpuState.writeReg64, hpcStep])) (by decide) ?_
  have h2 : execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0)
      ({ s0 with dit := d, pc := 0x1000#64 + BitVec.ofNat 64 off }.writeReg64 .x0 (p ^^^ sVal)).advancePC =
      (({ s0 with dit := d, pc := 0x1000#64 + BitVec.ofNat 64 off }.writeReg64 .x0 (p ^^^ sVal)).advancePC.writeReg64
        .x0 ((p ^^^ sVal) + sVal)).advancePC := by
    have hadd : BitVec.setWidth 64 (BitVec.setWidth 65 sVal + (BitVec.setWidth 65 p ^^^ BitVec.setWidth 65 sVal)) = (p ^^^ sVal) + sVal := by
      rw [← BitVec.setWidth_xor, BitVec.add_comm]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 64 < 2 ^ 65)),
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
    simp [execInstPure, execAddSubShift, shiftVal, evalAddSub, AddWithCarry64, shift64, CpuState.readReg,
      CpuState.writeReg, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write,
      RegFile.read, hr1, hadd]
  rw [h2]
  refine step_exec hrun (hf2 _ rfl rfl (by simp only [CpuState.advancePC, CpuState.writeReg64, hpcStep])) (by decide) ?_
  have h3 : execInstPure (.dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .xzr)
      (({ s0 with dit := d, pc := 0x1000#64 + BitVec.ofNat 64 off }.writeReg64 .x0 (p ^^^ sVal)).advancePC.writeReg64
        .x0 ((p ^^^ sVal) + sVal)).advancePC =
      ((({ s0 with dit := d, pc := 0x1000#64 + BitVec.ofNat 64 off }.writeReg64 .x0 (p ^^^ sVal)).advancePC.writeReg64
        .x0 ((p ^^^ sVal) + sVal)).advancePC.writeReg64 .x0 (mixFn p sVal)).advancePC := by
    simp [execInstPure, execDataProc3, CpuState.writeReg, CpuState.advancePC, CpuState.writeReg64,
      CpuState.readReg64, RegFile.write, RegFile.read, hr1, mixFn]
  rw [h3]
  refine step_exec hrun (hf3 _ rfl rfl (by simp only [CpuState.advancePC, CpuState.writeReg64, hpcStep])) (by decide) ?_
  refine .here (.inl ⟨⟨?_, rfl, hrun⟩, ⟨⟨rfl, ?_⟩, trivial, trivial⟩, ?_⟩)
  · simp [execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  · simp [CalleeSavedPreserved, calleeSavedVRegs, execInstPure, CpuState.setPC, CpuState.advancePC,
      CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
  · exact (sat_pure_sep_elim hPre (by simp [execInstPure, CpuState.setPC, CpuState.advancePC,
      CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read])).2

private theorem lift_pairEnc {model : LeakageModel} {bs : List (BitVec 8)}
    (hlen : bs.length < 2 ^ 64) (hbound : (0x1000#64 : BitVec 64).toNat + bs.length ≤ USER_VA_LIMIT)
    (hchk : checkCtBytes model bs 0 (AbsState.mkEntry [0] [] (AbsState.ditOfModel model)) = true)
    (hOk : subroutine_ok_with .sysv Program.noSyscalls (CodeBytesLoaded 0x1000#64 bs)
      0x1000#64 (pairEnc.toSpec mixFn) WellFormedEntry) :
    ComputesCT model .noSyscalls (CodeBytesLoaded 0x1000#64 bs) 0x1000#64 mixFn pairEnc .sysv WellFormedEntry :=
  computesCt_of_subroutine_ok_ct_lift (bs := bs) (entryIdx := 0) (pubGprs := [0]) (pubVregs := [])
    (mk_total 0#64 (fun _ => 0#64) (fun p _ => p) (fun _ s => s) (fun _ _ => trivial) hlen hbound
      (fun _ _ _ => sat_pure_sep_emp _ (mkState2_regs ..)))
    hchk (by decide) (by decide) (fun _ h => h) envNonSvcDet_noSyscalls
    (fun _ _ _ _ => by simp [pairEnc, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read])
    (fun _ _ _ _ _ => by simp [pairEnc, CpuState.setPC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read])
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 =>
      ⟨fun i hi _ => by simp at hi; subst hi; exact (sat_pure_sep_elim h1 trivial).1.1.trans (sat_pure_sep_elim h2 trivial).1.1.symm,
       fun _ hi _ => by simp at hi⟩)
    hOk

private theorem mix_subroutine_ok :
    subroutine_ok_with .sysv Program.noSyscalls (CodeBytesLoaded 0x1000#64 mixBytes)
      0x1000#64 (pairEnc.toSpec mixFn) WellFormedEntry := by
  rintro ⟨_, p, sVal⟩ R s0 ⟨hpc, hrun, _, hmov⟩ _ hcode hic hPre
  have hst : ({ s0 with dit := s0.dit, pc := 0x1000#64 + BitVec.ofNat 64 0 } : State) = s0 := by
    cases s0; simp at hpc ⊢; exact hpc.symm
  have hf0 : Program.noSyscalls.fetchState { s0 with dit := s0.dit, pc := 0x1000#64 + BitVec.ofNat 64 0 } =
      some (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) :=
    (fetchState_word (s := { s0 with dit := s0.dit, pc := 0x1000#64 + BitVec.ofNat 64 0 }) (off := 0)
      (w := 0xca010000#32) hcode hic rfl (by decide) (by decide) (by decide)).trans (by decide)
  have hreach := mix_erased_step (d := s0.dit) (off := 0) hrun hmov hPre hf0
    (fun s1 hm hi hp => (fetchState_word (off := 4) (w := 0x8b010000#32) (hm ▸ hcode) (hi ▸ hic) hp (by decide) (by decide) (by decide)).trans (by decide))
    (fun s2 hm hi hp => (fetchState_word (off := 8) (w := 0x9b017c00#32) (hm ▸ hcode) (hi ▸ hic) hp (by decide) (by decide) (by decide)).trans (by decide))
    (fun s3 hm hi hp => (fetchState_word (off := 12) (w := 0xd65f03c0#32) (hm ▸ hcode) (hi ▸ hic) hp (by decide) (by decide) (by decide)).trans (by decide))
  rwa [hst] at hreach

/-- End-to-end lifted `ComputesCT` under `.armFeatDit .callerEnabled` via `computesCt_of_subroutine_ok_ct_lift`. -/
public theorem mix_computesCT_callerEnabled :
    ComputesCT (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 mixBytes) 0x1000#64 mixFn pairEnc .sysv WellFormedEntry :=
  lift_pairEnc (by decide) (by decide) (by decide) mix_subroutine_ok

/-- End-to-end lifted `ComputesCT` under `.classicCt` reusing the exact same `.erased` proof. -/
public theorem mix_computesCT_classicCt :
    ComputesCT .classicCt .noSyscalls
      (CodeBytesLoaded 0x1000#64 mixBytes) 0x1000#64 mixFn pairEnc .sysv WellFormedEntry :=
  lift_pairEnc (by decide) (by decide) (by decide) mix_subroutine_ok

private theorem mixSelfDit_subroutine_ok :
    subroutine_ok_with .sysv Program.noSyscalls (CodeBytesLoaded 0x1000#64 mixSelfDitBytes)
      0x1000#64 (pairEnc.toSpec mixFn) (fun s0 => WellFormedEntry s0 ∧ s0.cpu.dit = true) := by
  rintro ⟨_, p, sVal⟩ R s0 ⟨hpc, hrun, _, hmov⟩ ⟨_, hcpuDit⟩ hcode hic hPre
  have hfDit : Program.noSyscalls.fetchState s0 = some (.msrDitImm 1#4) :=
    (fetchState_word (off := 0) (w := 0xd503415f#32) hcode hic (by simpa using hpc) (by decide) (by decide) (by decide)).trans (by decide)
  refine step_exec hrun hfDit (by decide) ?_
  have h1 : execInstPure (.msrDitImm 1#4) s0 = { s0 with dit := true, pc := 0x1000#64 + BitVec.ofNat 64 4 } := by
    simp [execInstPure, hcpuDit, CpuState.setDit, CpuState.advancePC, hpc]
  rw [h1]
  have hf0 : Program.noSyscalls.fetchState { s0 with dit := true, pc := 0x1000#64 + BitVec.ofNat 64 4 } =
      some (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) :=
    (fetchState_word (s := { s0 with dit := true, pc := 0x1000#64 + BitVec.ofNat 64 4 }) (off := 4)
      (w := 0xca010000#32) hcode hic rfl (by decide) (by decide) (by decide)).trans (by decide)
  exact mix_erased_step (d := true) (off := 4) hrun hmov hPre hf0
    (fun s2 hm hi hp => (fetchState_word (off := 8) (w := 0x8b010000#32) (hm ▸ hcode) (hi ▸ hic) hp (by decide) (by decide) (by decide)).trans (by decide))
    (fun s3 hm hi hp => (fetchState_word (off := 12) (w := 0x9b017c00#32) (hm ▸ hcode) (hi ▸ hic) hp (by decide) (by decide) (by decide)).trans (by decide))
    (fun s4 hm hi hp => (fetchState_word (off := 16) (w := 0xd65f03c0#32) (hm ▸ hcode) (hi ▸ hic) hp (by decide) (by decide) (by decide)).trans (by decide))

private theorem ctEntryOk_selfEnabled_iff {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {cenv : CallEnv} {s0 : State} :
    CtEntryOk (.armFeatDit .selfEnabled) codeLoaded entry_pc
      (fun s => WellFormedEntry s ∧ s.cpu.dit = true) cenv s0 ↔
    CtEntryOk (.armFeatDit .selfEnabled) codeLoaded entry_pc WellFormedEntry cenv s0 :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4.1, h5, h6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, ⟨h4, h3.2.2⟩, h5, h6⟩⟩

/-- End-to-end lifted `ComputesCT` under `.armFeatDit .selfEnabled` (`MSR DIT, #1` prefix). -/
public theorem mixSelfDit_computesCT_selfEnabled :
    ComputesCT (.armFeatDit .selfEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 mixSelfDitBytes) 0x1000#64 mixFn pairEnc .sysv WellFormedEntry := by
  have htotWf : pairEnc.TotalOnSecrets (.armFeatDit .selfEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 mixSelfDitBytes) 0x1000#64 WellFormedEntry :=
    mk_total 0#64 (fun _ => 0#64) (fun p _ => p) (fun _ s => s) (fun _ _ => trivial) (by decide) (by decide)
      (fun _ _ _ => sat_pure_sep_emp _ (mkState2_regs ..))
  have htotDit : pairEnc.TotalOnSecrets (.armFeatDit .selfEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 mixSelfDitBytes) 0x1000#64 (fun s => WellFormedEntry s ∧ s.cpu.dit = true) := by
    rcases htotWf with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, fun sp loc p hsp hvl => ?_, fun cenv ep loc p s₁ R₁ s0₁ hvl hct hep hpre s₂ => ?_⟩
    · rcases h5 sp loc p hsp hvl with ⟨tp, fpcr, cpu, ep, hall⟩
      exact ⟨tp, fpcr, cpu, ep, fun lr dit ef fpsr hdit s =>
        let ⟨s0, R, hct, hep, hpre⟩ := hall lr dit ef fpsr hdit s
        ⟨s0, R, ctEntryOk_selfEnabled_iff.mpr hct, hep, hpre⟩⟩
    · rcases h6 cenv ep loc p s₁ R₁ s0₁ hvl (ctEntryOk_selfEnabled_iff.mp hct) hep hpre s₂ with
        ⟨s0₂, R₂, hct₂, hep₂, hpre₂⟩
      exact ⟨s0₂, R₂, ctEntryOk_selfEnabled_iff.mpr hct₂, hep₂, hpre₂⟩
  have hctDit : ComputesCT (.armFeatDit .selfEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 mixSelfDitBytes) 0x1000#64 mixFn pairEnc .sysv
      (fun s => WellFormedEntry s ∧ s.cpu.dit = true) :=
    computesCt_of_subroutine_ok_with (bs := mixSelfDitBytes) (entryIdx := 0)
      (entryAbs := AbsState.mkEntry [0] [] (AbsState.ditOfModel (.armFeatDit .selfEnabled)))
      htotDit (by decide) (by decide) (by decide) (fun _ h => h) envNonSvcDet_noSyscalls
      (fun s0 ⟨hwf, hdit⟩ => ⟨wellFormedEntry_writeReg64_lr s0 1#64 hwf, hdit⟩)
      (fun _ _ _ _ => by simp [pairEnc, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read])
      (fun _ _ _ _ _ => by simp [pairEnc, CpuState.setPC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read])
      (fun cenv _ _ _ _ _ _ _ s0₁ s0₂ _ hct₁ hct₂ _ _ h1 h2 =>
        lowEqv_mkEntry_of_ctEntryOk (ctEntryOk_selfEnabled_iff.mp hct₁) (ctEntryOk_selfEnabled_iff.mp hct₂)
          (fun i hi _ => by simp at hi; subst hi; exact (sat_pure_sep_elim h1 trivial).1.1.trans (sat_pure_sep_elim h2 trivial).1.1.symm)
          (fun _ hi _ => by simp at hi))
      mixSelfDit_subroutine_ok
  refine ⟨htotWf, fun oracle horacle cenv envPub loc p hvl => ?_⟩
  rcases hctDit.2 oracle horacle cenv envPub loc p hvl with ⟨tr, eenv, estat, hall⟩
  exact ⟨tr, eenv, estat, fun s R s0 hct hep hpre => hall s R s0 (ctEntryOk_selfEnabled_iff.mpr hct) hep hpre⟩

private theorem fmov_subroutine_ok :
    subroutine_ok_with .sysv Program.noSyscalls (CodeBytesLoaded 0x1000#64 fmovBytes)
      0x1000#64 (secX0Enc.toSpec (fun _ s => s)) WellFormedEntry := by
  rintro ⟨_, _, sVal⟩ R s0 ⟨hpc, hrun, _, hmov⟩ _ hcode hic hPre
  rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨hx0, _⟩
  have hf0 : Program.noSyscalls.fetchState s0 = some (.fmovGprVec true 0b01#2 0b00#2 0b111#3 0#5 0#5) :=
    (fetchState_word (off := 0) (w := 0x9e670000#32) hcode hic (by simpa using hpc) (by decide) (by decide) (by decide)).trans (by decide)
  refine step_exec hrun hf0 (by decide) ?_
  have h1 : execInstPure (.fmovGprVec true 0b01#2 0b00#2 0b111#3 0#5 0#5) s0 = (s0.writeVReg64 0#5 sVal).advancePC := by
    simp [execInstPure, Reg.fromZRBits, show s0.readReg64 (.gpr 0#5) = sVal from hx0]
  rw [h1]
  have hf1 : Program.noSyscalls.fetchState (s0.writeVReg64 0#5 sVal).advancePC =
      some (.fmovGprVec true 0b01#2 0b00#2 0b110#3 0#5 0#5) :=
    (fetchState_word (s := (s0.writeVReg64 0#5 sVal).advancePC) (off := 4) (w := 0x9e660000#32) hcode hic
      (by simp [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hpc]) (by decide) (by decide) (by decide)).trans (by decide)
  refine step_exec hrun hf1 (by decide) ?_
  have h2 : execInstPure (.fmovGprVec true 0b01#2 0b00#2 0b110#3 0#5 0#5) (s0.writeVReg64 0#5 sVal).advancePC =
      ((s0.writeVReg64 0#5 sVal).advancePC.writeReg64 .x0 sVal).advancePC := by
    simp [execInstPure, Reg.fromZRBits, CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128,
      CpuState.readVReg64, CpuState.readVReg128, VRegFile.write, VRegFile.read, Reg.x0]
  rw [h2]
  have hf2 : Program.noSyscalls.fetchState ((s0.writeVReg64 0#5 sVal).advancePC.writeReg64 .x0 sVal).advancePC = some (.ret .lr) :=
    (fetchState_word (s := ((s0.writeVReg64 0#5 sVal).advancePC.writeReg64 .x0 sVal).advancePC) (off := 8) (w := 0xd65f03c0#32)
      hcode hic (by simp [CpuState.advancePC, CpuState.writeReg64, CpuState.writeVReg64, CpuState.writeVReg128, hpc])
      (by decide) (by decide) (by decide)).trans (by decide)
  refine step_exec hrun hf2 (by decide) ?_
  refine .here (.inl ⟨⟨?_, rfl, hrun⟩, ⟨⟨rfl, ?_⟩, trivial, trivial⟩, ?_⟩)
  · simp [execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64, CpuState.writeVReg64,
      CpuState.writeVReg128, CpuState.readReg64, RegFile.write, RegFile.read]
  · simp [CalleeSavedPreserved, calleeSavedVRegs, execInstPure, CpuState.setPC, CpuState.advancePC,
      CpuState.writeReg64, CpuState.writeVReg64, CpuState.writeVReg128, CpuState.readReg64,
      RegFile.write, RegFile.read, VRegFile.write, VRegFile.read]
  · exact (sat_pure_sep_elim hPre (by simp [execInstPure, CpuState.setPC, CpuState.advancePC,
      CpuState.writeReg64, CpuState.writeVReg64, CpuState.writeVReg128, CpuState.readReg64,
      RegFile.write, RegFile.read])).2

/-- End-to-end lifted `ComputesCT` under `.armFeatDitPlusFmov .callerEnabled` on `FMOV D0, X0; FMOV X0, D0; RET`. -/
public theorem fmov_computesCT_plusFmov :
    ComputesCT (.armFeatDitPlusFmov .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 fmovBytes) 0x1000#64 (fun _ s => s) secX0Enc .sysv WellFormedEntry :=
  computesCt_of_subroutine_ok_ct_lift (bs := fmovBytes) (entryIdx := 0) (pubGprs := []) (pubVregs := [])
    (mk_total () (fun _ => 0#64) (fun _ s => s) (fun _ _ => 0#64) (fun _ _ => trivial) (by decide) (by decide)
      (fun _ _ _ => sat_pure_sep_emp _ (mkState2_regs ..).1))
    (by decide) (by decide) (by decide) (fun _ h => h) envNonSvcDet_noSyscalls
    (fun _ _ _ _ => by simp [secX0Enc, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read])
    (fun _ _ _ _ _ => by simp [secX0Enc, CpuState.setPC, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read])
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ h _ => by simp at h, fun _ h _ => by simp at h⟩)
    fmov_subroutine_ok

/-! ## 3. Real AArch64 `memset` & `memcpy` Machine-Word Checker Smoke Tests -/

/-- Canonical 65-word AArch64 `memset` and 99-word `memcpy` instruction sequences. -/
public def memsetSampleWords : List (BitVec 32) :=
  [ 0x4e010c20#32, 0x8b020004#32, 0xf101805f#32, 0x540003a8#32, 0xf100405f#32, 0x54000202#32, 0x4e083c01#32, 0x361800a2#32, 0xf9000001#32, 0xf81f8081#32, 0xd65f03c0#32, 0xd503201f#32, 0x36100082#32,
    0xb9000001#32, 0xb81fc081#32, 0xd65f03c0#32, 0xb4000082#32, 0x39000001#32, 0x36080042#32, 0x781fe081#32, 0xd65f03c0#32, 0x3d800000#32, 0x373000c2#32, 0x3c9f0080#32, 0x36280062#32, 0x3d800400#32,
    0x3c9e0080#32, 0xd65f03c0#32, 0x3d800400#32, 0xad010000#32, 0xad3f0080#32, 0xd65f03c0#32, 0x12001c21#32, 0x927cec03#32, 0x3d800000#32, 0xf102805f#32, 0x7a402820#32, 0x54000241#32, 0xd53b00e5#32,
    0x924010a5#32, 0xf10010bf#32, 0x540001c1#32, 0x3d800460#32, 0xad010060#32, 0x927ae463#32, 0xcb030082#32, 0xd1020042#32, 0xd503201f#32, 0x91010063#32, 0xd50b7423#32, 0xf1010042#32, 0x54ffffa8#32,
    0xad3e0080#32, 0xad3f0080#32, 0xd65f03c0#32, 0xcb030082#32, 0xd1004063#32, 0xd1014042#32, 0xad010060#32, 0xad820060#32, 0xf1010042#32, 0x54ffffa8#32, 0xad3e0080#32, 0xad3f0080#32, 0xd65f03c0#32 ]
public def memcpySampleWords : List (BitVec 32) :=
  [ 0x8b020024#32, 0x8b020005#32, 0xf102005f#32, 0x540007a8#32, 0xf100805f#32, 0x540003e8#32, 0xf100405f#32, 0x540000c3#32, 0xa9401c26#32, 0xa97f348c#32, 0xa9001c06#32, 0xa93f34ac#32, 0xd65f03c0#32, 0x361800e2#32,
    0xf9400026#32, 0xf85f8087#32, 0xf9000006#32, 0xf81f80a7#32, 0xd65f03c0#32, 0xd503201f#32, 0x361000c2#32, 0xb9400026#32, 0xb85fc088#32, 0xb9000006#32, 0xb81fc0a8#32, 0xd65f03c0#32, 0xb4000102#32, 0xd341fc4e#32,
    0x39400026#32, 0x385ff08a#32, 0x386e6828#32, 0x39000006#32, 0x382e6808#32, 0x381ff0aa#32, 0xd65f03c0#32, 0xd503201f#32, 0xa9401c26#32, 0xa9412428#32, 0xa97e2c8a#32, 0xa97f348c#32, 0xf101005f#32, 0x540000e8#32,
    0xa9001c06#32, 0xa9012408#32, 0xa93e2caa#32, 0xa93f34ac#32, 0xd65f03c0#32, 0xd503201f#32, 0xa9423c2e#32, 0xa9434430#32, 0xf101805f#32, 0x540000a9#32, 0xa97c0c82#32, 0xa97d1081#32, 0xa93c0ca2#32, 0xa93d10a1#32,
    0xa9001c06#32, 0xa9012408#32, 0xa9023c0e#32, 0xa9034410#32, 0xa93e2caa#32, 0xa93f34ac#32, 0xd65f03c0#32, 0xd503201f#32, 0xa940342c#32, 0x92400c0e#32, 0x927cec03#32, 0xcb0e0021#32, 0x8b0e0042#32, 0xa9411c26#32,
    0xa900340c#32, 0xa9422428#32, 0xa9432c2a#32, 0xa9c4342c#32, 0xf1024042#32, 0x54000169#32, 0xa9011c66#32, 0xa9411c26#32, 0xa9022468#32, 0xa9422428#32, 0xa9032c6a#32, 0xa9432c2a#32, 0xa984346c#32, 0xa9c4342c#32,
    0xf1010042#32, 0x54fffee8#32, 0xa97c3c8e#32, 0xa9011c66#32, 0xa97d1c86#32, 0xa9022468#32, 0xa97e2488#32, 0xa9032c6a#32, 0xa97f2c8a#32, 0xa904346c#32, 0xa93c3cae#32, 0xa93d1ca6#32, 0xa93e24a8#32, 0xa93f2caa#32, 0xd65f03c0#32 ]

public theorem checkCtAuto_memset_pubDstCN :
    checkCtAuto (.armFeatDit .callerEnabled) memsetSampleWords 0 (AbsState.mkEntry [0, 1, 2] [] (some true)) = true := by decide
public theorem checkCtAuto_memset_secretC_false :
    checkCtAuto (.armFeatDit .callerEnabled) memsetSampleWords 0 (AbsState.mkEntry [0, 2] [] (some true)) = false := by decide
public theorem checkCtAuto_memcpy_pubDstSrcN :
    checkCtAuto (.armFeatDit .callerEnabled) memcpySampleWords 0 (AbsState.mkEntry [0, 1, 2] [] (some true)) = true := by decide

/-! ## 4. Fail-Closed Negative ISA Checker Tests (`checkCtAuto ... = false`) -/

public theorem neg_secret_cbz :
    checkCtAuto (.armFeatDit .callerEnabled) [0xb4000020#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [] (some true)) = false := by decide
public theorem neg_secret_bCond :
    checkCtAuto (.armFeatDit .callerEnabled) [0xf100001f#32, 0x54000021#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [] (some true)) = false := by decide
public theorem neg_secret_ldr_addr :
    checkCtAuto (.armFeatDit .callerEnabled) [0xf9400001#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [] (some true)) = false := by decide
public theorem neg_secret_str_addr :
    checkCtAuto (.armFeatDit .callerEnabled) [0xf9000001#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [] (some true)) = false := by decide
public theorem neg_secret_udiv :
    checkCtAuto (.armFeatDit .callerEnabled) [0x9ac10800#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [0] [] (some true)) = false := by decide
public theorem neg_missing_dit_selfEnabled :
    checkCtAuto (.armFeatDit .selfEnabled) [0x8b010000#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [0] [] none) = false := by decide
public theorem neg_vartime_fdiv :
    checkCtAuto (.armFeatDit .callerEnabled) [0x1e611800#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [0, 1] (some true)) = false := by decide
public theorem neg_stxr :
    checkCtAuto (.armFeatDit .callerEnabled) [0xc8027c01#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [0, 1] [] (some true)) = false := by decide
public theorem neg_svc :
    checkCtAuto (.armFeatDit .callerEnabled) [0xd4000001#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [] (some true)) = false := by decide
public theorem neg_prfm :
    checkCtAuto (.armFeatDit .callerEnabled) [0xf9800000#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [0] [] (some true)) = false := by decide
public theorem pos_secret_lslv_callerEnabled :
    checkCtAuto (.armFeatDit .callerEnabled) [0x9ac12000#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [0] [] (some true)) = true := by decide
public theorem neg_secret_lslv_selfEnabled_noDit :
    checkCtAuto (.armFeatDit .selfEnabled) [0x9ac12000#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [0] [] none) = false := by decide
public theorem neg_secret_sqadd_callerEnabled :
    checkCtAuto (.armFeatDit .callerEnabled) [0x4e210c00#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [] (some true)) = false := by decide
public theorem neg_secret_sqadd_classicCt :
    checkCtAuto .classicCt [0x4e210c00#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [] none) = false := by decide
public theorem pos_pub_sqadd_classicCt :
    checkCtAuto .classicCt [0x4e210c00#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [] [0, 1] none) = true := by decide
public theorem neg_lr_touch :
    checkCtAuto (.armFeatDit .callerEnabled) [0xaa0003fe#32, 0xd65f03c0#32] 0 (AbsState.mkEntry [0] [] (some true)) = false := by decide

/-! ## 5. V5 IR-Level CT Checker Tests (`ProofLib.Arm64.V5.CtLift`) -/

/-- Positive V5 IR fixture: public pointer `arg0`, secret value `arg1`; loads, XORs, stores, returns. -/
public def v5PosLoadStoreFn : V4Fn :=
  { cc := 0, entry := 0, blocks :=
    [{ params := [.int .w64, .int .w64], ops := [.load .w64 1, .pure (.bin .xor .w64) [0, 1], .store .w64 3 0], term := .ret [0] }] }
public theorem checkV4FnCt_pos_loadStore : checkV4FnCt v5PosLoadStoreFn [true, false] true = true := by decide
public theorem checkV4FnCt_neg_secret_condBr :
    checkV4FnCt { cc := 0, entry := 0, blocks :=
      [{ params := [.bool, .int .w64], ops := [], term := .condBr 1 1 [0] 1 [0] }, { params := [.int .w64], ops := [], term := .ret [0] }] } [false, true] true = false := by decide
public theorem checkV4FnCt_neg_secret_load_addr :
    checkV4FnCt { cc := 0, entry := 0, blocks := [{ params := [.int .w64], ops := [.load .w64 0], term := .ret [0] }] } [false] true = false := by decide
public theorem checkV4FnCt_neg_secret_store_addr :
    checkV4FnCt { cc := 0, entry := 0, blocks := [{ params := [.int .w64, .int .w64], ops := [.store .w64 1 0], term := .ret [0] }] } [false, true] true = false := by decide
public theorem checkV4FnCt_neg_secret_udiv :
    checkV4FnCt { cc := 0, entry := 0, blocks := [{ params := [.int .w64, .int .w64], ops := [.pure (.bin .udiv .w64) [1, 0]], term := .ret [0] }] } [true, false] true = false := by decide
public theorem checkV4FnCt_neg_vartime_isaRaw :
    checkV4FnCt { cc := 0, entry := 0, blocks := [{ params := [.int .w64, .int .w64], ops := [.isaRaw Arm64RawId.fdivF64.toRawId [1, 0]], term := .ret [0] }] }
      [true, true] true = false := by
  simp [checkV4FnCt, inferV4CtInv, inferV4Loop, checkV4CtInv, checkV4BlocksAux, checkV4Block,
    checkV4Ops, checkV4Op, arm64V4Arch_rawTable, arm64RawTable, Arm64RawId.toRawId, Arm64RawId.ofRawId?]

end ProofLib.Arm64.Testing.CT.CtLiftTests
