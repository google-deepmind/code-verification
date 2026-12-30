/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Sep.Tactics

/-!
# RMW Memory ALU, Atomic Lock ALU/Inc/Dec, & `cmpxchg` Lowering Helpers (`ProofLib.X86.Lowering.CertMemAlu`)

- **Layer / Role**: Untrusted x86-64 lowering helper module (`prooflib-x86`, `Role::Proof`).
- **Purpose**: Modular L0 → L1 lowering combinators and bit-exact memory/RMW/CAS equivalence
  lemmas consumed by `ProofLib.X86.Lowering.Cert`:
  1. `aluOpToRmw?` mapping `add`/`sub`/`and`/`or`/`xor` to Core V4 `RmwOp`;
  2. `evalRmwVal_opSize_eq` and `writeOpSize_eq_writeBytes_encodeLE` across all four widths
     (`B8`, `W16`, `D32`, `Q64`);
  3. Generic `Op.rmwAtm` and `Op.casAtm` lifting combinators (`cert_l1_mem_rmw`, `cert_l1_mem_cas`)
     supporting arbitrary address/operand prefix ops, both regular and `lock`-prefixed RMW ALU,
     memory `inc`/`dec`, and 8/16/32/64-bit `cmpxchg`/`lock cmpxchg`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.Lowering

open ProofLib.V4 ProofLib.X86.V4 AtomSep
open _root_.X86 (Reg64 OpSize AluOp X86Regs CpuState)
open scoped X86.SepNotation

/-- Map a Core-V4-expressible read-modify-write `X86.AluOp` to its `RmwOp`. -/
@[expose] def aluOpToRmw? : AluOp → Option RmwOp
  | .add => some .add
  | .sub => some .sub
  | .and => some .and
  | .or  => some .or
  | .xor => some .xor
  | _    => none

/-- Width mapping from `OpSize` to Core V4 `W` (matching `Cert.opSizeW`). -/
@[expose] def memAluW : OpSize → W
  | .B8  => .w8
  | .W16 => .w16
  | .D32 => .w32
  | .Q64 => .w64

/-- Width mapping from `OpSize` to Core V4 `MemW` (matching `Cert.opSizeMemW`). -/
@[expose] def memAluMemW : OpSize → MemW
  | .B8  => .w8
  | .W16 => .w16
  | .D32 => .w32
  | .Q64 => .w64

theorem memAluMemW_bytes_eq (sz : OpSize) : (memAluMemW sz).bytes = sz.bytes := by
  cases sz <;> rfl

theorem evalRmwBv_eq_evalBinOp (op : AluOp) (rop : RmwOp) (hR : aluOpToRmw? op = some rop)
    (w : W) (a b : BitVec w.bits) :
    evalRmwBv rop a b =
      evalBinOp (match op with
        | .add => .add | .sub => .sub | .and => .and | .or => .or | _ => .xor) w a b := by
  cases op <;> simp [aluOpToRmw?] at hR
  all_goals subst hR; rfl

theorem evalRmwVal_opSize_eq (op : AluOp) (rop : RmwOp) (_hR : aluOpToRmw? op = some rop)
    (sz : OpSize) (a b : BitVec (memAluW sz).bits) :
    evalRmwVal rop (memAluMemW sz) (.int (memAluW sz) a) (.int (memAluW sz) b) =
      .int (memAluW sz) (evalRmwBv rop a b) := by
  cases sz <;> simp [memAluMemW, memAluW, evalRmwVal, Val.asInt, Val.as64]

theorem writeOpSize_eq_writeBytes_encodeLE (m : X86.Memory) (sz : OpSize)
    (addr : BitVec 64) (v : BitVec (memAluW sz).bits)
    (hcanW : m.canWrite addr sz.bytes = true) :
    X86.writeOpSize m sz addr (v.zeroExtend 64) =
      some (m.writeBytes addr (Val.encodeLE (memAluMemW sz) (.int (memAluW sz) v))) := by
  have h8 : ∀ x : BitVec 8, (x.zeroExtend 64).truncate 8 = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have h16 : ∀ x : BitVec 16, (x.zeroExtend 64).truncate 16 = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have h32 : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  cases sz with
  | B8 =>
      simp only [X86.writeOpSize, OpSize.bytes] at hcanW ⊢
      rw [ite_eq_right (by simp [hcanW])]
      simp [h8 v, memAluMemW, memAluW, Val.encodeLE, Val.asInt, AsmCore.Mem.writeBytes]
  | W16 =>
      simp only [X86.writeOpSize, OpSize.bytes] at hcanW ⊢
      rw [ite_eq_right (by simp [hcanW])]
      simp [h16 v, memAluMemW, memAluW, Val.encodeLE, Val.asInt, AsmCore.Mem.write16,
        AsmCore.Mem.writeBytes, AsmCore.leBytes16]
  | D32 =>
      dsimp only [memAluW, memAluMemW, W.bits] at v ⊢
      simp only [X86.writeOpSize, OpSize.bytes] at hcanW ⊢
      rw [ite_eq_right (by simp [hcanW])]
      have hwb : m.write32 addr v = m.writeBytes addr (AsmCore.leBytes32 v) := by
        simp only [AsmCore.Mem.write32, AsmCore.Mem.writeBytes, AsmCore.leBytes32,
          BitVec.add_assoc, BitVec.add_zero,
          show (1#64 + 1#64 : BitVec 64) = 2#64 by decide,
          show (2#64 + 1#64 : BitVec 64) = 3#64 by decide]
      simp [h32 v, Val.encodeLE, Val.asInt, hwb]
  | Q64 =>
      dsimp only [memAluW, memAluMemW, W.bits] at v ⊢
      simp only [X86.writeOpSize, OpSize.bytes] at hcanW ⊢
      rw [ite_eq_right (by simp [hcanW])]
      simp [Val.encodeLE, Val.as64, BitVec.zeroExtend, X86.mem_write64_eq_writeBytes]

theorem encodeLE_int_length (sz : OpSize) (v : BitVec (memAluW sz).bits) :
    (Val.encodeLE (memAluMemW sz) (.int (memAluW sz) v)).length = sz.bytes := by
  cases sz <;> simp [memAluMemW, memAluW, Val.encodeLE, OpSize.bytes,
    AsmCore.leBytes16, AsmCore.leBytes32, AsmCore.leBytes64]

private theorem allMetaReadable_elem {m : X86.Memory} {addr : BitVec 64} :
    ∀ {n i : Nat}, m.allMetaReadable addr n = true → i < n →
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, 0, hall, _ => by
      simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true] at hall
      have hlf : m.isLazyFree addr = false := by
        have h1 := hall.1
        simp only [AsmCore.Mem.metaReadable, AsmCore.Mem.isLazyFree] at h1 ⊢
        cases hc : m.cells addr with
        | none => rfl
        | some p =>
            cases p with
            | mk ob perm =>
                cases ob with
                | none => rfl
                | some bv =>
                    cases bv with
                    | mk b vm =>
                        rw [hc] at h1
                        cases vm <;> simp [AsmCore.VmMeta.readable] at h1 ⊢
                        exact h1
      simpa [BitVec.add_zero] using hlf
  | n + 1, i + 1, hall, hi => by
      simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true] at hall
      have hsub := allMetaReadable_elem (addr := addr + 1#64) hall.2 (Nat.lt_of_succ_lt_succ hi)
      have ha : addr + 1#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rwa [ha] at hsub

theorem canRead_isLazyFree {m : X86.Memory} {addr : BitVec 64} {n i : Nat}
    (hcan : m.canRead addr n = true) (hi : i < n) :
    m.isLazyFree (addr + BitVec.ofNat 64 i) = false := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at hcan
  exact allMetaReadable_elem hcan.2 hi

private theorem reaches_strip_agreeExcept {cfg : X86.RunCfg} {pc nextPc : BitVec 64}
    {P Q : X86.SepProp} {rb' : X86Regs}
    (h : X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗
      (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.RFlagsMask.none rb' rbF⌝ ∗ X86.regsOwn rbF) ∗ Q)) :
    X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ Q) := by
  refine X86.Reaches.mono_post (fun pc' => ?_) h
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _
    (X86.sepExists_elim fun rbF => X86.pure_sepConj_elim_left fun hag => ?_))
  rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl

/-- Single-step `X86.Reaches` for a deterministic memory RMW instruction updating `[addr]` via
    `s.mem.writeBytes addr bsNew` (reusable for RMW ALU, `lock` ALU, `inc`/`dec`, and CAS match). -/
theorem step_mem_write_ptsTo_writeBytes {cfg : X86.RunCfg} {pc nextPc addr : BitVec 64}
    {bs bsOld bsNew : List (BitVec 8)} {inst : X86.Instr} {rb rb' : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hlen : bsNew.length = bsOld.length)
    (hsmall : bsNew.length ≤ 2 ^ 64)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true → s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem.writeBytes addr bsNew ∧ res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧
      res.undefFlags = X86.RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full bsOld)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full bsNew) := by
  refine reaches_strip_agreeExcept (X86.Reaches.step_mem_write_ptsTo (rb' := rb')
    hext hpos hle15 hdec hlen (fun s h1 h2 h3 h4 h5 h6 => ?_) hdet hnoHi32 hnoLdmxcsr)
  obtain ⟨hs1, hs2, hs3, hmem, hs5, hs6, hs7, hs8, hs9⟩ := heval s h1 h2 h3 h4 h5 h6
  refine ⟨hs1, hs2, hs3, fun a => by rw [hmem, X86.mem_writeBytes_perm],
    fun a => by rw [hmem, X86.mem_writeBytes_anon],
    fun i hi => by rw [hmem]; exact X86.mem_writeBytes_in s.mem addr bsNew hsmall i hi,
    fun a ha => by rw [hmem]; exact X86.mem_writeBytes_cells_out s.mem addr bsNew hsmall ha,
    hs5, hs6, hs7, hs8, hs9⟩

/-- Generic `Op.rmwAtm` L0 → L1 lifting combinator for `pfxOps ++ [.rmwAtm rop mw ord vAddr vVal] ++ tailOps`:
    evaluates `pfxOps` first to expose `(addr, val)` in `pfxVals ++ env`, opens `wpOp (.rmwAtm ...)`,
    runs one `X86.Reaches` memory-write step, and re-establishes `x86EnvMatch` over `tailOps`. -/
theorem cert_l1_mem_rmw {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {rop : RmwOp} {mw : MemW} {ord : AtomOrd}
    {vAddr vVal : VarId} {locMap locMap' : X86LocMap} {pfxOps tailOps : List Op}
    {guard : X86Regs → List Val → Prop}
    (hstep : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ (addr : BitVec 64) (valV : Val) (pfxVals : List Val),
        (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          (pfxOps ++ (.rmwAtm rop mw ord vAddr vVal :: tailOps)) env k =
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            (.rmwAtm rop mw ord vAddr vVal :: tailOps) (pfxVals ++ env) k) ∧
        (envGet (pfxVals ++ env) vAddr).as64 = addr ∧
        envGet (pfxVals ++ env) vVal = valV ∧
        (∀ memBs : List (BitVec 8), memBs.length = mw.bytes →
          let oldV := Val.decodeLE mw memBs
          let nextBs := Val.encodeLE mw (evalRmwVal rop mw oldV valV)
          ∃ (rb' : X86Regs) (env' : List Val),
            X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full memBs)
              (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full nextBs) ∧
            (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps (oldV :: (pfxVals ++ env)) k ⊢ k env') ∧
            x86EnvAgrees locMap' env' rb')) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap'
      (pfxOps ++ (.rmwAtm rop mw ord vAddr vVal :: tailOps)) := by
  intro rb env k hG
  refine l1_start fun hag => ?_
  obtain ⟨addr, valV, pfxVals, hWpPfx, hAddrEq, hValEq, hBody⟩ := hstep rb env k hG hag
  rw [hWpPfx]
  have hWpRmw : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.rmwAtm rop mw ord vAddr vVal :: tailOps) (pfxVals ++ env) k =
      (A.emitLeak ctx.lm (.memRead addr mw) ∗ A.emitLeak ctx.lm (.memWrite addr mw) ∗
        ∃ₛ memBs : List (BitVec 8),
          ⌜memBs.length = mw.bytes⌝ ∗ X86.ptsTo addr .full memBs ∗
          (X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)) -∗
            wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
              (Val.decodeLE mw memBs :: (pfxVals ++ env)) k)) := by
    cases hlm : ctx.lm with
    | erased => simp only [wpOps, wpOp, hAddrEq, hValEq]; rw [ctx.hLogic]; rfl
    | traced => simp only [wpOps, wpOp, hAddrEq, hValEq, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; rfl
  rw [hWpRmw]
  refine X86.Reaches.mono_pre
    (by
      refine X86.Entails.trans (by sep_perm)
        (X86.sepConj_elim_right (A.emitLeak ctx.lm (.memRead addr mw)) _) :
      _ ⊢ (A.emitLeak ctx.lm (.memWrite addr mw) ∗
        (∃ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ ∗ X86.ptsTo addr .full memBs ∗
          (X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)) -∗
            wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
              (Val.decodeLE mw memBs :: (pfxVals ++ env)) k)) ∗
        X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_elim_right (A.emitLeak ctx.lm (.memWrite addr mw)) _) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun memBs => ?_
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hlen => ?_
  obtain ⟨rb', env', hReach, hTailEnt, hag'⟩ := hBody memBs hlen
  let nextBs := Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)
  have hDup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) :=
    X86.Entails.of_eq (X86.pers_dup (X86.codeAt pc bs))
  have hFrame := X86.reaches_frame
    (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗
      (X86.ptsTo addr .full nextBs -∗
        wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
          (Val.decodeLE mw memBs :: (pfxVals ++ env)) k)) hReach
  refine X86.reaches_conseq ?_ (fun pc' => ?_) hFrame
  · refine X86.Entails.trans (by sep_perm)
      (X86.Entails.trans (X86.sepConj_mono_left _ hDup) (by sep_perm))
  · have hMP := X86.sepImp_mp (X86.ptsTo addr .full nextBs)
      (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
        (Val.decodeLE mw memBs :: (pfxVals ++ env)) k)
    have hK := X86.Entails.trans hMP hTailEnt
    dsimp only [nextBs] at hK ⊢
    refine X86.Entails.trans
      (by sep_perm : _ ⊢
        (X86.codeAt pc bs ∗ ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
          X86.regsOwn rb' ∗ A.ditInv ctx.lm ∗
          ((X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)) -∗
            wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
              (Val.decodeLE mw memBs :: (pfxVals ++ env)) k) ∗
            X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV))))) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ env')
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hK)) ?_
    unfold x86EnvMatch
    refine X86.Entails.trans (X86.pure_sepConj_intro_left hag' (X86.Entails.refl _)) (by sep_perm)

/-- Generic `Op.casAtm` L0 → L1 lifting combinator for
    `pfxOps ++ [.casAtm mw .seqCst .seqCst vAddr vExp vDes] ++ tailOps`. -/
theorem cert_l1_mem_cas {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {mw : MemW}
    {vAddr vExp vDes : VarId} {locMap locMap' : X86LocMap} {pfxOps tailOps : List Op}
    {guard : X86Regs → List Val → Prop}
    (hstep : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ (addr : BitVec 64) (expV desV : Val) (pfxVals : List Val),
        (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          (pfxOps ++ (.casAtm mw .seqCst .seqCst vAddr vExp vDes :: tailOps)) env k =
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            (.casAtm mw .seqCst .seqCst vAddr vExp vDes :: tailOps) (pfxVals ++ env) k) ∧
        (envGet (pfxVals ++ env) vAddr).as64 = addr ∧
        envGet (pfxVals ++ env) vExp = expV ∧
        envGet (pfxVals ++ env) vDes = desV ∧
        (∀ memBs : List (BitVec 8), memBs.length = mw.bytes →
          let oldV := Val.decodeLE mw memBs
          let nextBs := if decide (oldV = expV) then Val.encodeLE mw desV else memBs
          ∃ (rb' : X86Regs) (env' : List Val),
            X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full memBs)
              (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full nextBs) ∧
            (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps (oldV :: (pfxVals ++ env)) k ⊢ k env') ∧
            x86EnvAgrees locMap' env' rb')) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap'
      (pfxOps ++ (.casAtm mw .seqCst .seqCst vAddr vExp vDes :: tailOps)) := by
  intro rb env k hG
  refine l1_start fun hag => ?_
  obtain ⟨addr, expV, desV, pfxVals, hWpPfx, hAddrEq, hExpEq, hDesEq, hBody⟩ := hstep rb env k hG hag
  rw [hWpPfx]
  have hWpCas : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.casAtm mw .seqCst .seqCst vAddr vExp vDes :: tailOps) (pfxVals ++ env) k =
      (A.emitLeak ctx.lm (.memRead addr mw) ∗
        ∃ₛ memBs : List (BitVec 8),
          let oldV := Val.decodeLE mw memBs
          let matched := decide (oldV = expV)
          let nextBs := if matched then Val.encodeLE mw desV else memBs
          let writeLeak := if matched then A.emitLeak ctx.lm (.memWrite addr mw) else X86.emp
          ⌜memBs.length = mw.bytes⌝ ∗ writeLeak ∗ X86.ptsTo addr .full memBs ∗
          (X86.ptsTo addr .full nextBs -∗
            wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
              (oldV :: (pfxVals ++ env)) k)) := by
    cases hlm : ctx.lm with
    | erased =>
        simp only [wpOps, wpOp, hAddrEq, hExpEq, hDesEq]; rw [ctx.hLogic]
        congr 1; congr 1; funext memBs
        cases decide (Val.decodeLE mw memBs = expV) <;> rfl
    | traced =>
        simp only [wpOps, wpOp, hAddrEq, hExpEq, hDesEq, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]
        congr 1; congr 1; funext memBs
        cases decide (Val.decodeLE mw memBs = expV) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rfl
  rw [hWpCas]
  refine X86.Reaches.mono_pre
    (by
      refine X86.Entails.trans (by sep_perm)
        (X86.sepConj_elim_right (A.emitLeak ctx.lm (.memRead addr mw)) _) :
      _ ⊢ ((∃ₛ memBs : List (BitVec 8),
        let oldV := Val.decodeLE mw memBs
        let matched := decide (oldV = expV)
        let nextBs := if matched then Val.encodeLE mw desV else memBs
        let writeLeak := if matched then A.emitLeak ctx.lm (.memWrite addr mw) else X86.emp
        ⌜memBs.length = mw.bytes⌝ ∗ writeLeak ∗ X86.ptsTo addr .full memBs ∗
        (X86.ptsTo addr .full nextBs -∗
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
            (oldV :: (pfxVals ++ env)) k)) ∗
        X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun memBs => ?_
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hlen => ?_
  let oldV := Val.decodeLE mw memBs
  let matched := decide (oldV = expV)
  let nextBs := if matched then Val.encodeLE mw desV else memBs
  let writeLeak := if matched then A.emitLeak ctx.lm (.memWrite addr mw) else X86.emp
  refine X86.Reaches.mono_pre
    (by
      refine X86.Entails.trans (by sep_perm) (X86.sepConj_elim_right writeLeak _) :
      _ ⊢ (X86.ptsTo addr .full memBs ∗
        (X86.ptsTo addr .full nextBs -∗
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
            (oldV :: (pfxVals ++ env)) k) ∗
        X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm)) ?_
  obtain ⟨rb', env', hReach, hTailEnt, hag'⟩ := hBody memBs hlen
  have hDup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) :=
    X86.Entails.of_eq (X86.pers_dup (X86.codeAt pc bs))
  have hFrame := X86.reaches_frame
    (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗
      (X86.ptsTo addr .full nextBs -∗
        wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
          (oldV :: (pfxVals ++ env)) k)) hReach
  refine X86.reaches_conseq ?_ (fun pc' => ?_) hFrame
  · refine X86.Entails.trans (by sep_perm)
      (X86.Entails.trans (X86.sepConj_mono_left _ hDup) (by sep_perm))
  · have hMP := X86.sepImp_mp (X86.ptsTo addr .full nextBs)
      (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
        (oldV :: (pfxVals ++ env)) k)
    have hK := X86.Entails.trans hMP hTailEnt
    dsimp only [nextBs, matched, oldV] at hK ⊢
    refine X86.Entails.trans
      (by sep_perm : _ ⊢
        (X86.codeAt pc bs ∗ ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
          X86.regsOwn rb' ∗ A.ditInv ctx.lm ∗
          ((X86.ptsTo addr .full (if decide (Val.decodeLE mw memBs = expV) then Val.encodeLE mw desV else memBs) -∗
            wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
              (Val.decodeLE mw memBs :: (pfxVals ++ env)) k) ∗
            X86.ptsTo addr .full (if decide (Val.decodeLE mw memBs = expV) then Val.encodeLE mw desV else memBs)))) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ env')
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hK)) ?_
    unfold x86EnvMatch
    refine X86.Entails.trans (X86.pure_sepConj_intro_left hag' (X86.Entails.refl _)) (by sep_perm)

/-- `Op.rmwAtm` L0 → L1 lifting combinator supporting undefined flags/GPRs (`agreeExcept ug uf`)
    via `X86.Reaches.step_mem_write_ptsTo`, for RMW memory-destination ALU & `inc`/`dec`. -/
theorem cert_l1_mem_rmw_undef {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr} {rop : RmwOp} {mw : MemW} {ord : AtomOrd}
    {vAddr vVal : VarId} {locMap locMap' : X86LocMap} {pfxOps tailOps : List Op}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hstep : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ (addr : BitVec 64) (valV : Val) (pfxVals : List Val),
        (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          (pfxOps ++ (.rmwAtm rop mw ord vAddr vVal :: tailOps)) env k =
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            (.rmwAtm rop mw ord vAddr vVal :: tailOps) (pfxVals ++ env) k) ∧
        (envGet (pfxVals ++ env) vAddr).as64 = addr ∧
        envGet (pfxVals ++ env) vVal = valV ∧
        (∀ memBs : List (BitVec 8), memBs.length = mw.bytes →
          let oldV := Val.decodeLE mw memBs
          let nextBs := Val.encodeLE mw (evalRmwVal rop mw oldV valV)
          ∃ (rb' : X86Regs) (ug : BitVec 16) (uf : X86.RFlagsMask),
            (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
              s.mem.canWrite addr nextBs.length = true → s.mem.canRead addr memBs.length = true →
              (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
              let res := X86.execInstPure inst bs.length s
              res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
              X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem.writeBytes addr nextBs ∧
              res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
              res.undefGpr = ug ∧ res.undefFlags = uf) ∧
            (∀ rbFinal : X86Regs, X86Regs.agreeExcept ug uf rb' rbFinal →
              ∃ env' : List Val,
                (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps (oldV :: (pfxVals ++ env)) k ⊢ k env') ∧
                x86EnvAgrees locMap' env' rbFinal)))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap'
      (pfxOps ++ (.rmwAtm rop mw ord vAddr vVal :: tailOps)) := by
  intro rb env k hG
  refine l1_start fun hag => ?_
  obtain ⟨addr, valV, pfxVals, hWpPfx, hAddrEq, hValEq, hBody⟩ := hstep rb env k hG hag
  rw [hWpPfx]
  have hWpRmw : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (.rmwAtm rop mw ord vAddr vVal :: tailOps) (pfxVals ++ env) k =
      (A.emitLeak ctx.lm (.memRead addr mw) ∗ A.emitLeak ctx.lm (.memWrite addr mw) ∗
        ∃ₛ memBs : List (BitVec 8),
          ⌜memBs.length = mw.bytes⌝ ∗ X86.ptsTo addr .full memBs ∗
          (X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)) -∗
            wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
              (Val.decodeLE mw memBs :: (pfxVals ++ env)) k)) := by
    cases hlm : ctx.lm with
    | erased => simp only [wpOps, wpOp, hAddrEq, hValEq]; rw [ctx.hLogic]; rfl
    | traced => simp only [wpOps, wpOp, hAddrEq, hValEq, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; rfl
  rw [hWpRmw]
  refine X86.Reaches.mono_pre
    (by
      refine X86.Entails.trans (by sep_perm)
        (X86.sepConj_elim_right (A.emitLeak ctx.lm (.memRead addr mw)) _) :
      _ ⊢ (A.emitLeak ctx.lm (.memWrite addr mw) ∗
        (∃ₛ memBs : List (BitVec 8), ⌜memBs.length = mw.bytes⌝ ∗ X86.ptsTo addr .full memBs ∗
          (X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)) -∗
            wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
              (Val.decodeLE mw memBs :: (pfxVals ++ env)) k)) ∗
        X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_elim_right (A.emitLeak ctx.lm (.memWrite addr mw)) _) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun memBs => ?_
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hlen => ?_
  obtain ⟨rb', ug, uf, hEval, hPost⟩ := hBody memBs hlen
  let nextBs := Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)
  have hLenEq : nextBs.length = memBs.length := by
    rw [hlen]; exact Val.encodeLE_length mw _
  have hSmall : nextBs.length ≤ 2 ^ 64 := by
    rw [Val.encodeLE_length]; cases mw <;> decide
  have hReach : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full memBs)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo addr .full nextBs) := by
    refine X86.Reaches.step_mem_write_ptsTo (rb' := rb') hext hpos hle15 hdec hLenEq (fun s h1 h2 h3 h4 h5 h6 => ?_) hdet hnoHi32 hnoLdmxcsr
    obtain ⟨hs1, hs2, hs3, hmem, hs5, hs6, hs7, hs8, hs9⟩ := hEval s h1 h2 h3 h4 h5 h6
    exact ⟨hs1, hs2, hs3, fun a => by rw [hmem, X86.mem_writeBytes_perm],
      fun a => by rw [hmem, X86.mem_writeBytes_anon],
      fun i hi => by rw [hmem]; exact X86.mem_writeBytes_in s.mem addr nextBs hSmall i hi,
      fun a ha => by rw [hmem]; exact X86.mem_writeBytes_cells_out s.mem addr nextBs hSmall ha,
      hs5, hs6, hs7, hs8, hs9⟩
  have hDup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) :=
    X86.Entails.of_eq (X86.pers_dup (X86.codeAt pc bs))
  have hFrame := X86.reaches_frame
    (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗
      (X86.ptsTo addr .full nextBs -∗
        wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
          (Val.decodeLE mw memBs :: (pfxVals ++ env)) k)) hReach
  refine X86.reaches_conseq ?_ (fun pc' => ?_) hFrame
  · refine X86.Entails.trans (by sep_perm)
      (X86.Entails.trans (X86.sepConj_mono_left _ hDup) (by sep_perm))
  · have hMP := X86.sepImp_mp (X86.ptsTo addr .full nextBs)
      (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
        (Val.decodeLE mw memBs :: (pfxVals ++ env)) k)
    dsimp only [nextBs] at hMP ⊢
    refine X86.Entails.trans
      (by sep_perm : _ ⊢
        ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
          (X86.codeAt pc bs ∗ ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ A.ditInv ctx.lm ∗
            ((X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)) -∗
              wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
                (Val.decodeLE mw memBs :: (pfxVals ++ env)) k) ∗
              X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)))))) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
    refine X86.sepExists_elim fun rbFinal => ?_
    refine X86.Entails.trans (by sep_perm) ?_
    refine X86.pure_sepConj_elim_left fun hAg => ?_
    obtain ⟨env', hTailEnt, hag'⟩ := hPost rbFinal hAg
    have hK := X86.Entails.trans hMP hTailEnt
    refine X86.Entails.trans
      (by sep_perm : _ ⊢
        (X86.codeAt pc bs ∗ ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
          X86.regsOwn rbFinal ∗ A.ditInv ctx.lm ∗
          ((X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV)) -∗
            wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps
              (Val.decodeLE mw memBs :: (pfxVals ++ env)) k) ∗
            X86.ptsTo addr .full (Val.encodeLE mw (evalRmwVal rop mw (Val.decodeLE mw memBs) valV))))) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFinal)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ env')
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hK)) ?_
    unfold x86EnvMatch
    exact X86.Entails.trans (X86.pure_sepConj_intro_left hag' (X86.Entails.refl _)) (by sep_perm)

/-- `Op.casAtm` L0 → L1 lifting combinator wrapping `step_mem_write_ptsTo_writeBytes`. -/
theorem cert_l1_mem_cas_det {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr} {mw : MemW}
    {vAddr vExp vDes : VarId} {locMap locMap' : X86LocMap} {pfxOps tailOps : List Op}
    {guard : X86Regs → List Val → Prop}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hstep : ∀ rb env k, guard rb env → x86EnvAgrees locMap env rb →
      ∃ (addr : BitVec 64) (expV desV : Val) (pfxVals : List Val),
        (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
          (pfxOps ++ (.casAtm mw .seqCst .seqCst vAddr vExp vDes :: tailOps)) env k =
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            (.casAtm mw .seqCst .seqCst vAddr vExp vDes :: tailOps) (pfxVals ++ env) k) ∧
        (envGet (pfxVals ++ env) vAddr).as64 = addr ∧
        envGet (pfxVals ++ env) vExp = expV ∧
        envGet (pfxVals ++ env) vDes = desV ∧
        (∀ memBs : List (BitVec 8), memBs.length = mw.bytes →
          let oldV := Val.decodeLE mw memBs
          let nextBs := if decide (oldV = expV) then Val.encodeLE mw desV else memBs
          ∃ (rb' : X86Regs) (env' : List Val),
            (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
              s.mem.canWrite addr nextBs.length = true → s.mem.canRead addr memBs.length = true →
              (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
              let res := X86.execInstPure inst bs.length s
              res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
              X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem.writeBytes addr nextBs ∧
              res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
              res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none) ∧
            (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tailOps (oldV :: (pfxVals ++ env)) k ⊢ k env') ∧
            x86EnvAgrees locMap' env' rb'))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc guard
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap'
      (pfxOps ++ (.casAtm mw .seqCst .seqCst vAddr vExp vDes :: tailOps)) := by
  refine cert_l1_mem_cas ctx fun rb env k hG hag => ?_
  obtain ⟨addr, expV, desV, pfxVals, hWpPfx, hAddrEq, hExpEq, hDesEq, hBody⟩ := hstep rb env k hG hag
  refine ⟨addr, expV, desV, pfxVals, hWpPfx, hAddrEq, hExpEq, hDesEq, fun memBs hlen => ?_⟩
  obtain ⟨rb', env', hEval, hTail, hag'⟩ := hBody memBs hlen
  let nextBs := if decide (Val.decodeLE mw memBs = expV) then Val.encodeLE mw desV else memBs
  have hLenEq : nextBs.length = memBs.length := by
    dsimp only [nextBs]; split
    · rw [hlen]; exact Val.encodeLE_length mw _
    · rfl
  have hSmall : nextBs.length ≤ 2 ^ 64 := by
    rw [hLenEq, hlen]; cases mw <;> decide
  exact ⟨rb', env', step_mem_write_ptsTo_writeBytes hext hpos hle15 hdec hLenEq hSmall hEval hdet hnoHi32 hnoLdmxcsr, hTail, hag'⟩

end ProofLib.X86.Lowering

end
