/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.Syscall
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.TlsHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Verified `sysconf(_SC_PAGESIZE)` and `__stdio_exit` (`VerifiedLibraries.MuslRustX86.Proofs.SysconfStdio`)

Proves:
1. Generic variadic `syscall(nr, a1, a2, a3, a4, a5, a6)` (`syscallAtom`) and concrete
   instantiations for `getrandom`, `clock_gettime`, `madvise`, `fcntl`, `ioctl`, `brk`, `ppoll`,
   and `sched_getaffinity`.
2. `sysconf(_SC_PAGESIZE = 30)` (`sysconfAtom`) returning `4096#64`.
3. `__stdio_exit()` (`stdio_exitAtom`) when `ofl_head = 0` and stdio pointers are null.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Local Step & Data-Atom Helpers -/

private theorem readReg64_setRFlags_ss (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem readReg64_writeReg64_self_ss (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by cases r <;> rfl

private theorem readReg64_writeReg64_ne_ss (rb : X86Regs) {r1 r2 : Reg64} (h : r1 ≠ r2) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = rb.readReg64 r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl

private theorem rflags_df_setRFlags_ss (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags.df = rf.df := rfl

private theorem rflags_df_writeReg64_ss (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem reaches_pure_mid {cfg : RunCfg} {pc : BitVec 64} {φ : Prop}
    {A B : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc (A ∗ B) post) :
    X86.Reaches cfg pc (A ∗ ⌜φ⌝ ∗ B) post := by
  refine X86.Reaches.mono_pre ?_ (X86.reaches_pure_elim h)
  rw [← X86.sepConj_assoc, X86.sepConj_comm A ⌜φ⌝, X86.sepConj_assoc]
  exact X86.Entails.rfl

private theorem reaches_of_roDataAtomLoaded {cfg : RunCfg} {pc : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement} {P : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ slice : List (BitVec 8),
      dataAtomRealizesSlice atom pl slice = true →
      X86.Reaches cfg pc (X86.ptsTo (pl.atomAddr atom.id) .discarded slice ∗ P) post) :
    X86.Reaches cfg pc (RODataAtomLoaded atom pl ∗ P) post := by
  change X86.Reaches cfg pc ((∃ₛ slice : List (BitVec 8),
    ⌜dataAtomRealizesSlice atom pl slice = true⌝ ∗ X86.ptsTo (pl.atomAddr atom.id) .discarded slice) ∗ P) post
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun slice => ?_
  rw [X86.sepConj_assoc]
  exact X86.reaches_pure_elim fun hreal => h slice hreal

private theorem readReg8_low_eq {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg64) :
    s.readReg8 (Reg8.lowOfReg64 r) = (s.readReg64 r).truncate 8 := by
  cases r <;> rfl

private theorem reaches_strip_agreeExcept_read {cfg : RunCfg} {pc nextPc : BitVec 64}
    {rb' : X86Regs} {P R : X86.SepProp}
    (h : X86.Reaches cfg pc P
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.RFlagsMask.none rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗ R)) :
    X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ R) := by
  refine X86.Reaches.conseq X86.Entails.rfl (fun pc' => ?_) h
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  refine X86.sepExists_elim fun rbFinal => X86.pure_sepConj_elim_left fun hag => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl

private theorem step_movzx_reg32_mem16_sib2 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs} {q : Dfrac} {b0 b1 : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.movzx .D32 .W16 dst (.mem { base := some base, index := some (idx, .s2), disp := 0#64 }), bs.length)) :
    let addr := rb.readReg64 base + (rb.readReg64 idx <<< 1)
    let val : BitVec 64 := ((b1 ++ b0 : BitVec 16)).zeroExtend 64
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [b0, b1])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst val) ∗ X86.ptsTo addr q [b0, b1]) := by
  intro addr val
  refine reaches_strip_agreeExcept_read
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (inst := .movzx .D32 .W16 dst (.mem { base := some base, index := some (idx, .s2), disp := 0#64 }))
      (addr := addr) (rb' := rb.writeReg64 dst val) (q := q) (memBs := [b0, b1])
      (ug := 0#16) (uf := X86.RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcan hread => ?_)
  subst hrb; subst hrip
  have h0 := hread 0 (by simp)
  have h1 := hread 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  have hr16 : s.mem.read16 addr = b1 ++ b0 := by
    unfold AsmCore.Mem.read16; rw [h0, h1]
  have hcr2 : s.mem.canRead addr 2 = true := hcan
  have hres : X86.execInstPure (.movzx .D32 .W16 dst (.mem { base := some base, index := some (idx, .s2), disp := 0#64 })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst val).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset, Scale.shift,
      readOpSize, OpSize.bytes, CpuState.writeRegSize, CpuState.writeReg32]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    change (match (match (if !(s.mem.canRead addr 2) then none else some (BitVec.zeroExtend 64 (s.mem.read16 addr))) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst (BitVec.zeroExtend 64 (BitVec.truncate 32 v))).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    simp only [hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr16]
    dsimp only [val]
    congr 2; congr 1
    apply BitVec.eq_of_toNat_eq
    have hlt : (b1 ++ b0 : BitVec 16).toNat < 2 ^ 16 := (b1 ++ b0).isLt
    simp only [BitVec.toNat_setWidth]; omega
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movzx_reg32_reg8low {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.reg8 (Reg8.lowOfReg64 src)), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 8).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.writeRegSize, CpuState.writeReg32]
  rw [readReg8_low_eq]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [EvalResult.pure, X86Regs.ofState, X86Regs.writeReg64, X86Regs.readReg64,
    CpuState.writeReg64, CpuState.readReg64, CpuState.setRip]
  congr 1; congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt : ((s.regs.get src).truncate 8).toNat < 2 ^ 8 := ((s.regs.get src).truncate 8).isLt
  simp only [BitVec.toNat_setWidth]; omega

private theorem step_movsxd_reg64_mem32_sib4 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs} {q : Dfrac} {b0 b1 b2 b3 : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.movsxd .Q64 dst (.mem { base := some base, index := some (idx, .s4), disp := 0#64 }), bs.length)) :
    let addr := rb.readReg64 base + (rb.readReg64 idx <<< 2)
    let w32 : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [b0, b1, b2, b3])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (w32.signExtend 64)) ∗ X86.ptsTo addr q [b0, b1, b2, b3]) := by
  intro addr w32
  refine reaches_strip_agreeExcept_read
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (inst := .movsxd .Q64 dst (.mem { base := some base, index := some (idx, .s4), disp := 0#64 }))
      (addr := addr) (rb' := rb.writeReg64 dst (w32.signExtend 64)) (q := q) (memBs := [b0, b1, b2, b3])
      (ug := 0#16) (uf := X86.RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcan hread => ?_)
  subst hrb; subst hrip
  have h0 := hread 0 (by simp)
  have h1 := hread 1 (by simp)
  have h2 := hread 2 (by simp)
  have h3 := hread 3 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  have hr32 : s.mem.read32 addr = w32 := by
    unfold AsmCore.Mem.read32; rw [h0, h1, h2, h3]
  have hcr4 : s.mem.canRead addr 4 = true := hcan
  have hres : X86.execInstPure (.movsxd .Q64 dst (.mem { base := some base, index := some (idx, .s4), disp := 0#64 })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst (w32.signExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset, Scale.shift,
      readOpSize, OpSize.bytes, CpuState.writeRegSize]
    have hcond : (OpSize.Q64 == OpSize.W16) = false := rfl
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, sext64]
    change (match (match (if !(s.mem.canRead addr 4) then none else some (BitVec.zeroExtend 64 (s.mem.read32 addr))) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst ((v.truncate 32).signExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    simp only [hcr4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr32]
    have htr : (BitVec.zeroExtend 64 w32).truncate 32 = w32 := by
      apply BitVec.eq_of_toNat_eq; have hlt : w32.toNat < 2 ^ 32 := w32.isLt
      simp only [BitVec.toNat_setWidth]; omega
    rw [htr]
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cmp_reg8low_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.reg8 (Reg8.lowOfReg64 r)) (.imm imm), bs.length)) :
    let lhs := ((rb.readReg64 r).truncate 8).zeroExtend 64
    let rhs := imm &&& opSizeMask .B8
    let rf := (computeSub .B8 lhs rhs false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf)) := by
  intro lhs rhs rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand]
  rw [readReg8_low_eq]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem leBytes32_eq_word32 (w : BitVec 32) {b0 b1 b2 b3 : BitVec 8}
    (h : [b0, b1, b2, b3] = AsmCore.leBytes32 w) :
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32) = w := by
  dsimp only [AsmCore.leBytes32] at h
  injection h with h0 h; injection h with h1 h; injection h with h2 h; injection h with h3 _
  subst h0; subst h1; subst h2; subst h3
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have : i - 8 < 8 := by omega
      simp [h8, this, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · have h1 : ¬ (i - 8 < 8) := by omega
        have h2 : i - 8 - 8 < 8 := by omega
        simp [h8, h1, h2, show 16 + (i - 8 - 8) = i by omega]
      · have h1 : ¬ (i - 8 < 8) := by omega
        have h2 : ¬ (i - 8 - 8 < 8) := by omega
        have h3 : i - 8 - 8 - 8 < 8 := by omega
        simp [h8, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem reclaim_ptsTo_pre {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)}
    {P F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hpre : P ⊢ X86.ptsTo addr .full bs ∗ F)
    (hk : X86.Reaches cfg pc (X86.ptsToUninit addr bs.length ∗ F) post) :
    X86.Reaches cfg pc P post :=
  X86.Reaches.bupd_left (X86.Entails.trans hpre
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit addr bs)) (X86.bupd_frame_r _ _))) hk

private theorem signExtend32_of_prel32InRange {pc t : BitVec 64}
    (h : AtomSep.ObjLink.prel32InRangeBV pc t = true) :
    ((t - pc).setWidth 32).signExtend 64 = t - pc := by
  have hcore := (AtomSep.ObjLink.prel32InRangeBV_iff_core pc t).mp h
  unfold AtomSep.ObjLink.Prel32InRangeCore at hcore
  generalize t - pc = d at hcore ⊢
  simp only [BitVec.toInt_eq_toNat_cond] at hcore
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, show (32 : Nat) - 1 = 31 from rfl, show (31 : Nat) < 32 by decide]
  by_cases hlt : i < 32
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.false_and]
    have hhi : ∀ j, 31 ≤ j → j < 64 → d.getLsbD j = d.getLsbD 31 := by
      intro j hj1 hj2
      split at hcore
      · have hlt31 : d.toNat < 2 ^ 31 := by omega
        have h0 : ∀ k, 31 ≤ k → d.getLsbD k = false := fun k hk => by
          change d.toNat.testBit k = false
          have hpow : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          have hdiv : d.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt31 hpow)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rw [h0 j hj1, h0 31 (Nat.le_refl _)]
      · have hge : 2 ^ 64 - 2 ^ 31 ≤ d.toNat := by omega
        have h1 : ∀ k, 31 ≤ k → k < 64 → d.getLsbD k = true := fun k hk1 hk2 => by
          have hcomp : (~~~d).toNat < 2 ^ 31 := by
            have hdlt : d.toNat < 2 ^ 64 := d.isLt
            rw [BitVec.toNat_not]; omega
          have h0 : (~~~d).getLsbD k = false := by
            have hlt : (~~~d).toNat < 2 ^ k := Nat.lt_of_lt_of_le hcomp (Nat.pow_le_pow_right (by omega) hk1)
            change (~~~d).toNat.testBit k = false
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
            rfl
          rw [BitVec.getLsbD_not] at h0
          simp only [hk2, decide_true, Bool.true_and, Bool.not_eq_false'] at h0
          exact h0
        rw [h1 j hj1 hj2, h1 31 (Nat.le_refl _) (by omega)]
    exact (hhi i (by omega) hi).symm

private theorem sysconf_tbl_entry4 {pl : LinkPlacement} {tblSlice : List (BitVec 8)}
    (htblReal : dataAtomRealizesSlice sysconf_sysconfAtom pl tblSlice = true) :
    ∃ (b0 b1 b2 b3 : BitVec 8),
      (tblSlice.drop 0x10).take 4 = [b0, b1, b2, b3] ∧
      ((b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64) =
        (pl.atomAddr sysconfAtomId + 0xb9#64) - pl.atomAddr sysconf_sysconfAtomId := by
  have hlen : tblSlice.length = 56 := (dataAtomRealizesSlice_bounds htblReal).1
  unfold dataAtomRealizesSlice AtomSep.ObjLink.dataAtomRealizesSliceFor at htblReal
  simp only [Bool.and_eq_true, and_assoc] at htblReal
  have hbytes := htblReal.2.2.2
  have hstep : ∀ (fuel off : Nat) (aRest sRest : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytesFor x86RelocArch sysconf_sysconfAtom pl
        (pl.atomAddr sysconf_sysconfAtomId) (fuel + 1) off aRest sRest = true →
      off < 56 →
      ∀ r, AtomSep.ObjLink.relocSiteAtFor x86RelocArch sysconf_sysconfAtom.relocs off = some r →
      r.kind = .pc32 →
      AtomSep.ObjLink.prel32InRangeBV (pl.atomAddr sysconf_sysconfAtomId + BitVec.ofNat 64 off)
          (pl.resolveTarget r.target r.addend) = true ∧
        sRest.take 4 = AsmCore.leBytes32
          (((pl.resolveTarget r.target r.addend) -
            (pl.atomAddr sysconf_sysconfAtomId + BitVec.ofNat 64 off)).setWidth 32) ∧
        AtomSep.ObjLink.dataAtomRealizesBytesFor x86RelocArch sysconf_sysconfAtom pl
          (pl.atomAddr sysconf_sysconfAtomId) fuel (off + 4) (aRest.drop 4) (sRest.drop 4) = true := by
    intro fuel off aRest sRest h hlt r hr hk
    unfold AtomSep.ObjLink.dataAtomRealizesBytesFor at h
    have hnotge : ¬ (off ≥ x86RelocArch.dataSize sysconf_sysconfAtom) := by
      change ¬ (off ≥ 56); omega
    simp only [hnotge, ↓reduceIte, hr] at h
    dsimp only [x86RelocArch] at h
    rw [hk] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.2, h.1.2, h.2⟩
  have h0 := (hstep 55 0 _ tblSlice hbytes (by decide)
    { offset := 0, kind := .pc32, target := .atom sysconfAtomId 0, addend := 0x1b9 } (by decide +kernel) rfl).2.2
  have h1 := (hstep 54 4 _ _ h0 (by decide)
    { offset := 4, kind := .pc32, target := .atom sysconfAtomId 0, addend := 0x1b6 } (by decide +kernel) rfl).2.2
  have h2 := (hstep 53 8 _ _ h1 (by decide)
    { offset := 8, kind := .pc32, target := .atom sysconfAtomId 0, addend := 0xad } (by decide +kernel) rfl).2.2
  have h3 := (hstep 52 12 _ _ h2 (by decide)
    { offset := 12, kind := .pc32, target := .atom sysconfAtomId 0, addend := 0xbb } (by decide +kernel) rfl).2.2
  have h4 := hstep 51 16 _ _ h3 (by decide)
    { offset := 16, kind := .pc32, target := .atom sysconfAtomId 0, addend := 0xc9 } (by decide +kernel) rfl
  rcases h4 with ⟨hin, htake, _⟩
  simp only [List.drop_drop] at htake
  obtain ⟨b0, b1, b2, b3, htk, _⟩ := slice_word32_take4 (slice := tblSlice) (off := 16) (by omega)
  refine ⟨b0, b1, b2, b3, htk, ?_⟩
  rw [htk] at htake
  rw [leBytes32_eq_word32 _ htake]
  have hse := signExtend32_of_prel32InRange hin
  rw [hse]
  change (pl.atomAddr sysconfAtomId + 0#64 + 0xc9#64) - (pl.atomAddr sysconf_sysconfAtomId + 16#64) = _
  bv_omega

private theorem bv64_add_be_5_fa (b : BitVec 64) :
    b + 0xbe#64 + BitVec.ofNat 64 5 + 0xfa#64 = b + 0x1bd#64 := by bv_omega

private theorem bv64_sub188_add178 (r : BitVec 64) :
    (r - 0x188#64) + 0x178#64 = r - 16#64 := by bv_omega

private theorem bv64_sub16_add8 (r : BitVec 64) :
    (r - 16#64) + 8#64 = r - 8#64 := by bv_omega

private theorem bv64_sub8_add8 (r : BitVec 64) :
    (r - 8#64) + 8#64 = r := by bv_omega

public section

/-! ## 5. Verified `sysconf(_SC_PAGESIZE = 30)` (`sysconfAtom`) -/

/-- Verified `sysconf(30)` (`_SC_PAGESIZE`): returns `4096#64` (`0x1000`). -/
theorem sysconf_pagesize_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = X86.Program.pureMem) :
    FnSpecAt cfg (pl.atomAddr sysconfAtomId) (sysconfCodeBundle pl) sysconfPagesizeFnSpec := by
  intro rb retAddr cap _ hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr sysconfAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [sysconfPagesizeFnSpec] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 30#32⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hname30 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  dsimp only [sysconfCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded sysconfAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr sysconfAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (RODataAtomLoaded values_2934Atom pl ∗ _)) ?_
  refine reaches_of_roDataAtomLoaded fun valSlice hvalReal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (RODataAtomLoaded sysconf_sysconfAtom pl ∗ _)) ?_
  refine reaches_of_roDataAtomLoaded fun tblSlice htblReal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 455 := hb.1.trans (by decide +kernel)
  have hTgtVals : (base + BitVec.ofNat 64 0x1b) + (X86.Obj.word32OfBytesLE slice 0x17).signExtend 64 =
      pl.atomAddr values_2934AtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x17, kind := .pc32, target := .atom values_2934AtomId 0, addend := -4 })
      (by decide +kernel) (Or.inl rfl)
      (fun r1 hr1 => by
        have hrel : sysconfAtom.relocs =
          [{ offset := 0x17, kind := .pc32, target := .atom values_2934AtomId 0, addend := -4 },
           { offset := 0x43, kind := .pc32, target := .atom sysconf_sysconfAtomId 0, addend := -4 },
           { offset := 0x54, kind := .plt32, target := .sym "___errno_location" false, addend := -4 },
           { offset := 0x76, kind := .plt32, target := .sym "getrlimit" false, addend := -4 },
           { offset := 0x14f, kind := .plt32, target := .sym "__lsysinfo" false, addend := -4 },
           { offset := 0x189, kind := .plt32, target := .sym "__getauxval" false, addend := -4 }] := by decide +kernel
        rw [hrel] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
        rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      rfl 0x1b
    dsimp only at h; refine h.trans ?_
    change pl.atomAddr values_2934AtomId + 0#64 + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  have hTgtTbl : (base + BitVec.ofNat 64 0x47) + (X86.Obj.word32OfBytesLE slice 0x43).signExtend 64 =
      pl.atomAddr sysconf_sysconfAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x43, kind := .pc32, target := .atom sysconf_sysconfAtomId 0, addend := -4 })
      (by decide +kernel) (Or.inl rfl)
      (fun r1 hr1 => by
        have hrel : sysconfAtom.relocs =
          [{ offset := 0x17, kind := .pc32, target := .atom values_2934AtomId 0, addend := -4 },
           { offset := 0x43, kind := .pc32, target := .atom sysconf_sysconfAtomId 0, addend := -4 },
           { offset := 0x54, kind := .plt32, target := .sym "___errno_location" false, addend := -4 },
           { offset := 0x76, kind := .plt32, target := .sym "getrlimit" false, addend := -4 },
           { offset := 0x14f, kind := .plt32, target := .sym "__lsysinfo" false, addend := -4 },
           { offset := 0x189, kind := .plt32, target := .sym "__getauxval" false, addend := -4 }] := by decide +kernel
        rw [hrel] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
        rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      rfl 0x47
    dsimp only at h; refine h.trans ?_
    change pl.atomAddr sysconf_sysconfAtomId + 0#64 + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  obtain ⟨v0, v1, v2, v3, hVBs, hVW⟩ := slice_word32_take4 (slice := slice) (off := 0x17) (by omega)
  obtain ⟨t0, t1, t2, t3, hTBs, hTW⟩ := slice_word32_take4 (slice := slice) (off := 0x43) (by omega)
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 455 → sliceHasNoReloc sysconfAtom.relocs off len = true →
      (sysconfAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj (by rw [hb.1.symm.trans hlen]; exact hle) hsub
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := hno 0 1 [0x55#8] (by decide) (by decide +kernel) (by decide +kernel); rw [BitVec.add_zero] at h; exact h
  have hc01 := hno 0x01 1 [0x53#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc02 := hno 0x02 7 [0x48#8, 0x81#8, 0xec#8, 0x78#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc09 := hno 0x09 6 [0x81#8, 0xff#8, 0xfa#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc0f := hno 0x0f 2 [0x77#8, 0x42#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc11 := hno 0x11 3 [0x48#8, 0x63#8, 0xc7#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc14 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x14#64) [0x48#8, 0x8d#8, 0x15#8, v0, v1, v2, v3] := by
    have h := codeAt_atom_subslice hreal (off := 0x14) (len := 7) (by rw [hb.1.symm.trans hlen]; decide)
    have hsplit := list_take_split slice 0x14 3 4
    have hop : (slice.drop 0x14).take 3 = [0x48#8, 0x8d#8, 0x15#8] :=
      (codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x14) (len := 3) (by decide +kernel)).trans (by decide +kernel)
    rw [hsplit, hop, hVBs] at h; exact h
  have hc1b := hno 0x1b 2 [0x89#8, 0xfd#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc1d := hno 0x1d 4 [0x0f#8, 0xb7#8, 0x1c#8, 0x42#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc21 := hno 0x21 3 [0x66#8, 0x85#8, 0xdb#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc24 := hno 0x24 2 [0x74#8, 0x2d#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc26 := hno 0x26 4 [0x66#8, 0x83#8, 0xfb#8, 0xff#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc2a := hno 0x2a 6 [0x0f#8, 0x8d#8, 0x89#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc30 := hno 0x30 5 [0x66#8, 0x81#8, 0xfb#8, 0x00#8, 0xff#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc35 := hno 0x35 2 [0x7c#8, 0x33#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc37 := hno 0x37 3 [0x80#8, 0xfb#8, 0x0d#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc3a := hno 0x3a 6 [0x0f#8, 0x87#8, 0x79#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc40 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x40#64) [0x48#8, 0x8d#8, 0x15#8, t0, t1, t2, t3] := by
    have h := codeAt_atom_subslice hreal (off := 0x40) (len := 7) (by rw [hb.1.symm.trans hlen]; decide)
    have hsplit := list_take_split slice 0x40 3 4
    have hop : (slice.drop 0x40).take 3 = [0x48#8, 0x8d#8, 0x15#8] :=
      (codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x40) (len := 3) (by decide +kernel)).trans (by decide +kernel)
    rw [hsplit, hop, hTBs] at h; exact h
  have hc47 := hno 0x47 3 [0x0f#8, 0xb6#8, 0xc3#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc4a := hno 0x4a 4 [0x48#8, 0x63#8, 0x04#8, 0x82#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc4e := hno 0x4e 3 [0x48#8, 0x01#8, 0xd0#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc51 := hno 0x51 2 [0xff#8, 0xe0#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hcb9 := hno 0xb9 5 [0xb8#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hcbe := hno 0xbe 5 [0xe9#8, 0xfa#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc1bd := hno 0x1bd 7 [0x48#8, 0x81#8, 0xc4#8, 0x78#8, 0x01#8, 0x00#8, 0x00#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc1c4 := hno 0x1c4 1 [0x5b#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc1c5 := hno 0x1c5 1 [0x5d#8] (by decide) (by decide +kernel) (by decide +kernel)
  have hc1c6 := hno 0x1c6 1 [0xc3#8] (by decide) (by decide +kernel) (by decide +kernel)
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  rw [hr2]
  -- 00: push %rbp; 01: push %rbx; 02: sub $0x178, %rsp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc00 (by
      have h := step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, rsp1, rsp, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rsp rsp2
  refine step_bind hc01 (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 1#64) (bs := [0x53#8]) (src := .rbx) (rb := rb1)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb1.readReg64 .rsp - 8#64 = rsp2 := hr2
      simpa [rb2, ha, bv64_add_ofNat] using h) (by sep_perm) ?_
  let rf3 := (computeSub .Q64 rsp2 0x178#64 false false).2
  let rb3 := (rb2.writeReg64 .rsp (rsp - 0x188#64)).setRFlags rf3
  have hdf3 : rb3.rflags.df = false := rfl
  refine step_bind hc02 (by
      have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 2#64) (imm := 0x178#64)
        (bs := [0x48#8, 0x81#8, 0xec#8, 0x78#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only [List.length_cons, List.length_nil] at h
      have hsp2 : rb2.readReg64 .rsp = rsp2 := rfl
      have ha : rsp2 - 0x178#64 = rsp - 0x188#64 := by dsimp only [rsp2]; bv_omega
      have hdf2 : rb2.rflags.df = false := hdf
      rw [hsp2, ha, hdf2, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  -- 09: cmp $0xfa, %edi; 0f: ja 53 (not taken)
  let rf4 := (computeSub .D32 ((30#32 : BitVec 32).zeroExtend 64)
    (0xfa#64 &&& opSizeMask .D32) false false).2
  let rb4 := rb3.setRFlags rf4
  refine step_bind hc09 (by
      have h := step_cmp_reg32_imm (cfg := cfg) (pc := base + 9#64) (imm := 0xfa#64)
        (bs := [0x81#8, 0xff#8, 0xfa#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rdi) (rb := rb3)
        (hext _) (by decide) (by decide) (by decide)
      dsimp only [List.length_cons, List.length_nil] at h
      have h30 : (rb3.readReg64 .rdi).truncate 32 = 30#32 := hname30
      rw [h30, hdf3, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  have hja0f : evalCond .a rb4.rflags = false := by
    change evalCond .a rf4 = false; decide
  refine step_bind hc0f (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x0f#64) (disp := 0x42#64)
        (bs := [0x77#8, 0x42#8]) (cc := .a) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
      simpa [hja0f, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 11: movslq %edi, %rax -> 30#64
  let rb5 := rb4.writeReg64 .rax 30#64
  refine step_bind hc11 (by
      have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 0x11#64)
        (bs := [0x48#8, 0x63#8, 0xc7#8]) (dst := .rax) (src := .rdi) (rb := rb4)
        (hext _) (by decide) (by decide) (by decide)
      have h30 : ((rb4.readReg64 .rdi).truncate 32).signExtend 64 = 30#64 := by
        change ((rb.readReg64 .rdi).truncate 32).signExtend 64 = 30#64; rw [hname30]; rfl
      simpa [rb5, h30, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 14: lea values_2934(%rip), %rdx
  let rb6 := rb5.writeReg64 .rdx (pl.atomAddr values_2934AtomId)
  refine step_bind hc14 (by
      have h := step_lea_rip (cfg := cfg) (pc := base + 0x14#64)
        (disp := (X86.Obj.word32OfBytesLE [v0, v1, v2, v3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x15#8, v0, v1, v2, v3]) (dst := .rdx) (rb := rb5)
        (hext _) (by simp) (by simp) (decode_lea_rdx_rip v0 v1 v2 v3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hVW, bv64_add_ofNat, hTgtVals] at h; exact h) (by sep_perm) ?_
  -- 1b: mov %edi, %ebp
  let rb7 := rb6.writeReg64 .rbp 30#64
  refine step_bind hc1b (by
      have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 0x1b#64)
        (bs := [0x89#8, 0xfd#8]) (dst := .rbp) (src := .rdi) (rb := rb6)
        (hext _) (by decide) (by decide) (by decide)
      have h30 : ((rb6.readReg64 .rdi).truncate 32).zeroExtend 64 = 30#64 := by
        change ((rb.readReg64 .rdi).truncate 32).zeroExtend 64 = 30#64; rw [hname30]; rfl
      simpa [rb7, h30, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 1d: movzwl (%rdx, %rax, 2), %ebx -> loads [0x04, 0xff] from values_2934 + 60 -> rbx = 0xff04#64
  have hvalEq : valSlice = values_2934Atom.bytes :=
    dataAtomRealizesSlice_noRelocs_eq hvalReal rfl (by decide +kernel)
  have hvalBytes : X86.ptsTo (pl.atomAddr values_2934AtomId) .discarded valSlice ⊢
      X86.ptsTo (pl.atomAddr values_2934AtomId + 60#64) .discarded [0x04#8, 0xff#8] := by
    rw [hvalEq]
    have hsp := X86.ptsTo_subslice_discarded (addr := pl.atomAddr values_2934AtomId)
      (bs := values_2934Atom.bytes) (off := 60) (len := 2) (by decide +kernel)
    have h2 : (values_2934Atom.bytes.drop 60).take 2 = [0x04#8, 0xff#8] := by decide +kernel
    rw [h2] at hsp; exact hsp
  let rb8 := rb7.writeReg64 .rbx 0xff04#64
  refine step_bind hc1d (by
      have h := step_movzx_reg32_mem16_sib2 (cfg := cfg) (pc := base + 0x1d#64)
        (bs := [0x0f#8, 0xb7#8, 0x1c#8, 0x42#8]) (dst := .rbx) (base := .rdx) (idx := .rax)
        (rb := rb7) (q := .discarded) (b0 := 0x04#8) (b1 := 0xff#8)
        (hext _) (by decide) (by decide) (by decide)
      have ha : rb7.readReg64 .rdx + (rb7.readReg64 .rax <<< 1) = pl.atomAddr values_2934AtomId + 60#64 := by
        change pl.atomAddr values_2934AtomId + (30#64 <<< 1) = _; bv_omega
      have hv : ((0xff#8 ++ 0x04#8 : BitVec 16)).zeroExtend 64 = 0xff04#64 := by decide
      simpa [rb8, ha, hv, bv64_add_ofNat] using h) (by
      have hdup : X86.ptsTo (pl.atomAddr values_2934AtomId) .discarded valSlice ⊢
          X86.ptsTo (pl.atomAddr values_2934AtomId) .discarded valSlice ∗
          X86.ptsTo (pl.atomAddr values_2934AtomId + 60#64) .discarded [0x04#8, 0xff#8] :=
        X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hvalBytes)
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr values_2934AtomId) .discarded valSlice ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm) ?_
  -- 21: test %bx, %bx; 24: je 53 (not taken)
  have hs21 := step_test_reg16_self (cfg := cfg) (pc := base + 0x21#64)
    (bs := [0x66#8, 0x85#8, 0xdb#8]) (r := .rbx) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc21 (by simpa [bv64_add_ofNat] using hs21) (by sep_perm)
    fun rb9 hag9 => ?_
  have hreg9 : ∀ r, rb9.readReg64 r = rb8.readReg64 r := fun r => agreeExcept_af_regs hag9 r
  have hdf9 : rb9.rflags.df = false := by
    have h := agreeExcept_af_df hag9
    change rb9.rflags.df = (computeLogicFlags .W16 _ rb8.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf3
  have hje24 : evalCond .e rb9.rflags = false := by
    have hzf : rb9.rflags.zf = false := by
      rw [agreeExcept_af_zf hag9]; dsimp only [X86Regs.setRFlags]
      change (computeLogicFlags .W16 _ rb8.rflags.df).1.zf = false
      have hbx : rb8.readReg64 .rbx = 0xff04#64 := rfl
      have hdf8 : rb8.rflags.df = false := rfl
      rw [hbx, hdf8]; decide
    simp [evalCond, hzf]
  refine step_bind hc24 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x24#64) (disp := 0x2d#64)
        (bs := [0x74#8, 0x2d#8]) (cc := .e) (rb := rb9) (hext _) (by decide) (by decide) (by decide)
      simpa [hje24, bv64_add_ofNat] using h) (by sep_perm) ?_
  have hbx9 : rb9.readReg64 .rbx = 0xff04#64 := (hreg9 .rbx).trans (readReg64_writeReg64_self_ss ..)
  -- 26: cmp $0xffff, %bx; 2a: jge 1b9 (not taken)
  let rf10 := (computeSub .W16 ((0xff04#64 : BitVec 64).truncate 16 |>.zeroExtend 64)
    (0xffffffffffffffff#64 &&& opSizeMask .W16) false false).2
  let rb10 := rb9.setRFlags rf10
  refine step_bind hc26 (by
      have h := step_cmp_reg16_imm (cfg := cfg) (pc := base + 0x26#64) (imm := 0xffffffffffffffff#64)
        (bs := [0x66#8, 0x83#8, 0xfb#8, 0xff#8]) (r := .rbx) (rb := rb9)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [hbx9, hdf9, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  have hjge2a : evalCond .ge rb10.rflags = false := by
    change evalCond .ge rf10 = false; decide
  refine step_bind hc2a (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x2a#64) (disp := 0x189#64)
        (bs := [0x0f#8, 0x8d#8, 0x89#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .ge) (rb := rb10)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [hjge2a, ite_eq_right (fun hc => absurd hc Bool.false_ne_true), bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  -- 30: cmp $0xff00, %bx; 35: jl 6a (not taken)
  let rf11 := (computeSub .W16 ((0xff04#64 : BitVec 64).truncate 16 |>.zeroExtend 64)
    (0xff00#64 &&& opSizeMask .W16) false false).2
  let rb11 := rb10.setRFlags rf11
  have hdf10 : rb10.rflags.df = false := by
    rw [rflags_df_setRFlags_ss]; decide
  have hbx10 : rb10.readReg64 .rbx = 0xff04#64 := (readReg64_setRFlags_ss ..).trans hbx9
  refine step_bind hc30 (by
      have h := step_cmp_reg16_imm (cfg := cfg) (pc := base + 0x30#64) (imm := 0xff00#64)
        (bs := [0x66#8, 0x81#8, 0xfb#8, 0x00#8, 0xff#8]) (r := .rbx) (rb := rb10)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [hbx10, hdf10, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  have hjl35 : evalCond .l rb11.rflags = false := by
    change evalCond .l rf11 = false; decide
  refine step_bind hc35 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x35#64) (disp := 0x33#64)
        (bs := [0x7c#8, 0x33#8]) (cc := .l) (rb := rb11) (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [hjl35, ite_eq_right (fun hc => absurd hc Bool.false_ne_true), bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  -- 37: cmp $0xd, %bl; 3a: ja 1b9 (not taken)
  let rf12 := (computeSub .B8 ((0xff04#64 : BitVec 64).truncate 8 |>.zeroExtend 64)
    (0x0d#64 &&& opSizeMask .B8) false false).2
  let rb12 := rb11.setRFlags rf12
  have hdf11 : rb11.rflags.df = false := by
    rw [rflags_df_setRFlags_ss]; decide
  have hbx11 : rb11.readReg64 .rbx = 0xff04#64 := (readReg64_setRFlags_ss ..).trans hbx10
  refine step_bind hc37 (by
      have h := step_cmp_reg8low_imm (cfg := cfg) (pc := base + 0x37#64) (imm := 0x0d#64)
        (bs := [0x80#8, 0xfb#8, 0x0d#8]) (r := .rbx) (rb := rb11)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [hbx11, hdf11, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  have hja3a : evalCond .a rb12.rflags = false := by
    change evalCond .a rf12 = false; decide
  refine step_bind hc3a (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x3a#64) (disp := 0x179#64)
        (bs := [0x0f#8, 0x87#8, 0x79#8, 0x01#8, 0x00#8, 0x00#8]) (cc := .a) (rb := rb12)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [hja3a, ite_eq_right (fun hc => absurd hc Bool.false_ne_true), bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  -- 40: lea sysconf_sysconf(%rip), %rdx
  let rb13 := rb12.writeReg64 .rdx (pl.atomAddr sysconf_sysconfAtomId)
  refine step_bind hc40 (by
      have h := step_lea_rip (cfg := cfg) (pc := base + 0x40#64)
        (disp := (X86.Obj.word32OfBytesLE [t0, t1, t2, t3] 0).signExtend 64)
        (bs := [0x48#8, 0x8d#8, 0x15#8, t0, t1, t2, t3]) (dst := .rdx) (rb := rb12)
        (hext _) (by simp) (by simp) (decode_lea_rdx_rip t0 t1 t2 t3)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [hTW, bv64_add_ofNat, hTgtTbl] at h; exact h) (by sep_perm) ?_
  -- 47: movzbl %bl, %eax -> 4#64
  have hbx13 : rb13.readReg64 .rbx = 0xff04#64 :=
    (readReg64_writeReg64_ne_ss _ (by decide) _).trans ((readReg64_setRFlags_ss ..).trans hbx11)
  let rb14 := rb13.writeReg64 .rax 4#64
  refine step_bind hc47 (by
      have h := step_movzx_reg32_reg8low (cfg := cfg) (pc := base + 0x47#64)
        (bs := [0x0f#8, 0xb6#8, 0xc3#8]) (dst := .rax) (src := .rbx) (rb := rb13)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      have hbx : ((rb13.readReg64 .rbx).truncate 8).zeroExtend 64 = 4#64 := by
        rw [hbx13]; decide
      rw [hbx, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  -- 4a: movslq (%rdx, %rax, 4), %rax -> (base + 0xb9) - tbl
  obtain ⟨tb0, tb1, tb2, tb3, htblTk, htblVal⟩ := sysconf_tbl_entry4 htblReal
  have htblPts : X86.ptsTo (pl.atomAddr sysconf_sysconfAtomId) .discarded tblSlice ⊢
      X86.ptsTo (pl.atomAddr sysconf_sysconfAtomId + 0x10#64) .discarded [tb0, tb1, tb2, tb3] := by
    have htblLen : tblSlice.length = 56 := (dataAtomRealizesSlice_bounds htblReal).1
    have hsp := X86.ptsTo_subslice_discarded (addr := pl.atomAddr sysconf_sysconfAtomId)
      (bs := tblSlice) (off := 0x10) (len := 4) (by omega)
    rw [htblTk] at hsp; exact hsp
  let rb15 := rb14.writeReg64 .rax ((base + 0xb9#64) - pl.atomAddr sysconf_sysconfAtomId)
  have hdx14 : rb14.readReg64 .rdx = pl.atomAddr sysconf_sysconfAtomId :=
    (readReg64_writeReg64_ne_ss _ (by decide) _).trans (readReg64_writeReg64_self_ss ..)
  have hax14 : rb14.readReg64 .rax = 4#64 := readReg64_writeReg64_self_ss ..
  refine step_bind hc4a (by
      have h := step_movsxd_reg64_mem32_sib4 (cfg := cfg) (pc := base + 0x4a#64)
        (bs := [0x48#8, 0x63#8, 0x04#8, 0x82#8]) (dst := .rax) (base := .rdx) (idx := .rax)
        (rb := rb14) (q := .discarded) (b0 := tb0) (b1 := tb1) (b2 := tb2) (b3 := tb3)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      have ha : rb14.readReg64 .rdx + (rb14.readReg64 .rax <<< 2) = pl.atomAddr sysconf_sysconfAtomId + 0x10#64 := by
        rw [hdx14, hax14]; bv_omega
      rw [ha, htblVal, bv64_add_ofNat] at h; exact h) (by
      have hdup : X86.ptsTo (pl.atomAddr sysconf_sysconfAtomId) .discarded tblSlice ⊢
          X86.ptsTo (pl.atomAddr sysconf_sysconfAtomId) .discarded tblSlice ∗
          X86.ptsTo (pl.atomAddr sysconf_sysconfAtomId + 0x10#64) .discarded [tb0, tb1, tb2, tb3] :=
        X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ htblPts)
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr sysconf_sysconfAtomId) .discarded tblSlice ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      sep_perm) ?_
  -- 4e: add %rdx, %rax -> base + 0xb9; 51: jmp *%rax
  have hdf12 : rb12.rflags.df = false := by rw [rflags_df_setRFlags_ss]; decide
  have hax15 : rb15.readReg64 .rax = (base + 0xb9#64) - pl.atomAddr sysconf_sysconfAtomId :=
    readReg64_writeReg64_self_ss ..
  have hdx15 : rb15.readReg64 .rdx = pl.atomAddr sysconf_sysconfAtomId :=
    (readReg64_writeReg64_ne_ss _ (by decide) _).trans
      ((readReg64_writeReg64_ne_ss _ (by decide) _).trans (readReg64_writeReg64_self_ss ..))
  have hdf15 : rb15.rflags.df = false :=
    (rflags_df_writeReg64_ss ..).trans ((rflags_df_writeReg64_ss ..).trans ((rflags_df_writeReg64_ss ..).trans hdf12))
  let rf16 := (computeAdd .Q64 ((base + 0xb9#64) - pl.atomAddr sysconf_sysconfAtomId)
    (pl.atomAddr sysconf_sysconfAtomId) false false).2
  let rb16 := (rb15.writeReg64 .rax (base + 0xb9#64)).setRFlags rf16
  have hs4e : X86.Reaches cfg (base + 0x4e#64)
      (X86.codeAt (base + 0x4e#64) [0x48#8, 0x01#8, 0xd0#8] ∗ X86.regsOwn rb15)
      (fun pc' => ⌜pc' = base + 0x51#64⌝ ∗ X86.regsOwn rb16) := by
    have h := step_add_reg64_reg64 (cfg := cfg) (pc := base + 0x4e#64)
      (bs := [0x48#8, 0x01#8, 0xd0#8]) (dst := .rax) (src := .rdx) (rb := rb15)
      (hext _) (by decide) (by decide) (by decide)
    dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
    have ha : ((base + 0xb9#64) - pl.atomAddr sysconf_sysconfAtomId) + pl.atomAddr sysconf_sysconfAtomId = base + 0xb9#64 :=
      BitVec.sub_add_cancel _ _
    rw [hax15, hdx15, hdf15, ha, bv64_add_ofNat] at h; exact h
  refine step_bind hc4e hs4e (by sep_perm) ?_
  have hax16 : rb16.readReg64 .rax = base + 0xb9#64 :=
    (readReg64_setRFlags_ss ..).trans (readReg64_writeReg64_self_ss ..)
  refine step_bind hc51 (by
      have h := step_jmp_reg64 (cfg := cfg) (pc := base + 0x51#64)
        (bs := [0xff#8, 0xe0#8]) (r := .rax) (rb := rb16) (hext _) (by decide) (by decide) (by decide)
      rw [hax16] at h; exact h)
    (by sep_perm) ?_
  -- b9: mov $0x1000, %eax; be: jmp 1bd
  let rb17 := rb16.writeReg64 .rax 0x1000#64
  refine step_bind hcb9 (by
      have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0xb9#64) (imm := 0x1000#64)
        (bs := [0xb8#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb16)
        (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  refine step_bind hcbe (by
      have h := step_jmp_rel (cfg := cfg) (pc := base + 0xbe#64) (disp := 0xfa#64)
        (bs := [0xe9#8, 0xfa#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb17)
        (hext _) (by decide) (by decide) (by decide)
      have ha : base + 0xbe#64 + BitVec.ofNat 64 5 + 0xfa#64 = base + 0x1bd#64 := bv64_add_be_5_fa base
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      rw [ha] at h; exact h) (by sep_perm) ?_
  -- 1bd: add $0x178, %rsp; 1c4: pop %rbx; 1c5: pop %rbp; 1c6: ret
  have hdf16 : rb16.rflags.df = false := rflags_df_setRFlags_ss ..
  have hreg17_of_9 : ∀ r, r ≠ .rax → r ≠ .rdx → rb17.readReg64 r = rb9.readReg64 r := by
    intro r hrax hrdx
    rw [readReg64_writeReg64_ne_ss _ hrax.symm, readReg64_setRFlags_ss,
        readReg64_writeReg64_ne_ss _ hrax.symm, readReg64_writeReg64_ne_ss _ hrax.symm,
        readReg64_writeReg64_ne_ss _ hrax.symm, readReg64_writeReg64_ne_ss _ hrdx.symm,
        readReg64_setRFlags_ss, readReg64_setRFlags_ss, readReg64_setRFlags_ss]
  have hsp17 : rb17.readReg64 .rsp = rsp - 0x188#64 := by
    rw [hreg17_of_9 .rsp (by decide) (by decide), hreg9 .rsp]
    rw [readReg64_writeReg64_ne_ss _ (by decide), readReg64_writeReg64_ne_ss _ (by decide),
        readReg64_writeReg64_ne_ss _ (by decide), readReg64_writeReg64_ne_ss _ (by decide),
        readReg64_setRFlags_ss, readReg64_setRFlags_ss, readReg64_writeReg64_self_ss]
  let rf18 := (computeAdd .Q64 (rsp - 0x188#64) 0x178#64 false false).2
  let rb18 := (rb17.writeReg64 .rsp rsp2).setRFlags rf18
  have hs1bd : X86.Reaches cfg (base + 0x1bd#64)
      (X86.codeAt (base + 0x1bd#64) [0x48#8, 0x81#8, 0xc4#8, 0x78#8, 0x01#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb17)
      (fun pc' => ⌜pc' = base + 0x1c4#64⌝ ∗ X86.regsOwn rb18) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x1bd#64) (imm := 0x178#64)
      (bs := [0x48#8, 0x81#8, 0xc4#8, 0x78#8, 0x01#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb17)
      (hext _) (by decide) (by decide) (by decide)
    dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
    have ha : (rsp - 0x188#64) + 0x178#64 = rsp2 := bv64_sub188_add178 rsp
    have hdf17 : rb17.rflags.df = false := (rflags_df_writeReg64_ss ..).trans hdf16
    rw [hsp17, ha, hdf17, bv64_add_ofNat] at h; exact h
  refine step_bind hc1bd hs1bd (by sep_perm) ?_
  let rb19 := (rb18.writeReg64 .rsp rsp1).writeReg64 .rbx (rb.readReg64 .rbx)
  have hs1c4 : X86.Reaches cfg (base + 0x1c4#64)
      (X86.codeAt (base + 0x1c4#64) [0x5b#8] ∗ X86.regsOwn rb18 ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx))
      (fun pc' => ⌜pc' = base + 0x1c5#64⌝ ∗ X86.regsOwn rb19 ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .rbx)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x1c4#64) (bs := [0x5b#8]) (dst := .rbx)
      (rb := rb18) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
    dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
    have hsp18 : rb18.readReg64 .rsp = rsp2 := (readReg64_setRFlags_ss ..).trans (readReg64_writeReg64_self_ss ..)
    have hsp19 : rsp2 + 8#64 = rsp1 := bv64_sub16_add8 rsp
    rw [hsp18, hsp19, bv64_add_ofNat] at h; exact h
  refine step_bind hc1c4 hs1c4 (by sep_perm) ?_
  let rb20 := (rb19.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
  have hs1c5 : X86.Reaches cfg (base + 0x1c5#64)
      (X86.codeAt (base + 0x1c5#64) [0x5d#8] ∗ X86.regsOwn rb19 ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 0x1c6#64⌝ ∗ X86.regsOwn rb20 ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x1c5#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb19) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
    have hsp19 : rb19.readReg64 .rsp = rsp1 :=
      (readReg64_writeReg64_ne_ss _ (by decide) _).trans (readReg64_writeReg64_self_ss ..)
    have hsp20 : rsp1 + 8#64 = rsp := bv64_sub8_add8 rsp
    rw [hsp19, hsp20, bv64_add_ofNat] at h; exact h
  refine step_bind hc1c5 hs1c5 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .rbx) (cap := cap - 8) (by omega) (by omega)
    (by rw [hr2]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap) (by omega) h264 (by sep_perm) ?_
  let rbOut := rb20.writeReg64 .rsp (rsp + 8#64)
  have hsp20_eq : rb20.readReg64 .rsp = rsp :=
    (readReg64_writeReg64_ne_ss _ (by decide) _).trans (readReg64_writeReg64_self_ss ..)
  have hs1c6 : X86.Reaches cfg (base + 0x1c6#64)
      (X86.codeAt (base + 0x1c6#64) [0xc3#8] ∗ X86.regsOwn rb20 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x1c6#64) (retAddr := retAddr) (rb := rb20)
      (q := .full) (hext _)
    dsimp only [X86.retSlot]; rw [hsp20_eq] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc1c6 hs1c6))
  have hcal_hi : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rbx → r ≠ .rbp → r ≠ .rsp → rbOut.readReg64 r = rb.readReg64 r := by
    intro r hax hdx hbx hbp hsp
    rw [readReg64_writeReg64_ne_ss _ hsp.symm, readReg64_writeReg64_ne_ss _ hbp.symm,
        readReg64_writeReg64_ne_ss _ hsp.symm, readReg64_writeReg64_ne_ss _ hbx.symm,
        readReg64_writeReg64_ne_ss _ hsp.symm, readReg64_setRFlags_ss,
        readReg64_writeReg64_ne_ss _ hsp.symm, hreg17_of_9 r hax hdx, hreg9 r,
        readReg64_writeReg64_ne_ss _ hbx.symm, readReg64_writeReg64_ne_ss _ hbp.symm,
        readReg64_writeReg64_ne_ss _ hdx.symm, readReg64_writeReg64_ne_ss _ hax.symm,
        readReg64_setRFlags_ss, readReg64_setRFlags_ss,
        readReg64_writeReg64_ne_ss _ hsp.symm, readReg64_writeReg64_ne_ss _ hsp.symm,
        readReg64_writeReg64_ne_ss _ hsp.symm]
  have hpres : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved
      (readReg64_writeReg64_self_ss ..)
      (by
        rw [rflags_df_writeReg64_ss, rflags_df_writeReg64_ss, rflags_df_writeReg64_ss,
            rflags_df_writeReg64_ss, rflags_df_writeReg64_ss, rflags_df_setRFlags_ss, hdf]
        rfl)
      (by rw [readReg64_writeReg64_ne_ss _ (by decide), readReg64_writeReg64_ne_ss _ (by decide),
              readReg64_writeReg64_ne_ss _ (by decide), readReg64_writeReg64_self_ss])
      (by rw [readReg64_writeReg64_ne_ss _ (by decide), readReg64_writeReg64_self_ss])
      (hcal_hi .r12 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hcal_hi .r13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hcal_hi .r14 (by decide) (by decide) (by decide) (by decide) (by decide))
      (hcal_hi .r15 (by decide) (by decide) (by decide) (by decide) (by decide))
  have hrets : readCallConvRets sysv6Cc rbOut = [.int .w64 0x1000#64] := by
    rw [readCallConvRets_sysv6]
    have haxOut : rbOut.readReg64 .rax = 0x1000#64 := by
      rw [readReg64_writeReg64_ne_ss _ (by decide), readReg64_writeReg64_ne_ss _ (by decide),
          readReg64_writeReg64_ne_ss _ (by decide), readReg64_writeReg64_ne_ss _ (by decide),
          readReg64_writeReg64_ne_ss _ (by decide), readReg64_setRFlags_ss,
          readReg64_writeReg64_ne_ss _ (by decide), readReg64_writeReg64_self_ss]
    rw [haxOut]
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hrets X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hpres X86.Entails.rfl) ?_
  refine X86.Entails.trans (by
      dsimp only [X86.retSlot]
      sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗
        (⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0x1000#64]⌝)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  exact X86.sepConj_mono_right _ (X86.sepExists_intro
    (fun rb' => ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 0x1000#64]⌝) rbOut)

/-! ## 6. Verified `close_file` (unbuffered `FILE`) and `__stdio_exit` -/

/-- Fields of an unbuffered musl `FILE` struct read by `close_file`
    (`rpos = rend`, `wpos = wbase`, and negative `lock`, e.g., `lock = 0xffffffff#32` on static
    `__stderr_FILE`). -/
@[expose] def UnbufferedFileFields (fileAddr : BitVec 64) (qFile : Dfrac)
    (lock : BitVec 32) (rpos wpos : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 (fileAddr + 0x08#64) qFile rpos ∗
  X86.ptsToU64 (fileAddr + 0x10#64) qFile rpos ∗
  X86.ptsToU64 (fileAddr + 0x28#64) qFile wpos ∗
  X86.ptsToU64 (fileAddr + 0x38#64) qFile wpos ∗
  X86.ptsToU32 (fileAddr + 0x8c#64) qFile lock

/-- Byte-slice predicate for an unbuffered musl `FILE` struct (such as initial static
    `__stderr_FILE`): length at least `0x90`, `rpos = rend`, `wpos = wbase`, and `lock < 0`. -/
@[expose] def UnbufferedFileBytes (fileBs : List (BitVec 8)) : Prop :=
  0x90 ≤ fileBs.length ∧
  (fileBs.drop 0x08).take 8 = (fileBs.drop 0x10).take 8 ∧
  (fileBs.drop 0x28).take 8 = (fileBs.drop 0x38).take 8 ∧
  (AsmCore.word32OfBytesLE fileBs 0x8c).msb = true

/-- Contract for `close_file(fileAddr)` on a non-null unbuffered `FILE` whose `lock` is negative
    (`lock.msb = true`), `wpos = wbase`, and `rpos = rend`: returns immediately as a no-op. -/
@[expose] def closeFileUnbufferedFnSpec (fileAddr : BitVec 64) (qFile : Dfrac)
    (lock : BitVec 32) (rpos wpos : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 8
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = fileAddr⌝ ∗ UnbufferedFileFields fileAddr qFile lock rpos wpos
        | _ => ⌜False⌝
      post := fun _ _ => UnbufferedFileFields fileAddr qFile lock rpos wpos }

/-- `__stdio_exit()` when `ofl_head = 0`, `*__stdin_used = *__stdout_used = 0`, and
    `*__stderr_used = stderrFileAddr` points to an unbuffered `FILE` (`lock < 0`,
    `wpos = wbase`, `rpos = rend`). -/
@[expose] def stdioExitStderrUnbufferedFnSpec
    (libcAddr oflHeadAddr stdinUsedAddr stdoutUsedAddr stderrUsedAddr stderrFileAddr : BitVec 64)
    (qOfl qIn qOut qErr qFile : Dfrac) (lock : BitVec 32) (rpos wpos : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        X86.ptsTo (libcAddr + 3#64) .discarded [0#8] ∗
        X86.ptsToU64 oflHeadAddr qOfl 0#64 ∗
        X86.ptsToU64 stdinUsedAddr qIn 0#64 ∗
        X86.ptsToU64 stdoutUsedAddr qOut 0#64 ∗
        X86.ptsToU64 stderrUsedAddr qErr stderrFileAddr ∗
        UnbufferedFileFields stderrFileAddr qFile lock rpos wpos
      post := fun _ _ =>
        X86.ptsTo (libcAddr + 3#64) .discarded [0#8] ∗
        X86.ptsToU64 oflHeadAddr qOfl 0#64 ∗
        X86.ptsToU64 stdinUsedAddr qIn 0#64 ∗
        X86.ptsToU64 stdoutUsedAddr qOut 0#64 ∗
        X86.ptsToU64 stderrUsedAddr qErr stderrFileAddr ∗
        UnbufferedFileFields stderrFileAddr qFile lock rpos wpos }

/-- `__stdio_exit()` when `ofl_head = 0`, `*__stdin_used = *__stdout_used = 0`, and
    `*__stderr_used = stderrFileAddr` points to a raw byte buffer `fileBs` satisfying
    `UnbufferedFileBytes fileBs` (e.g., `RWDataAtomInit stderr_FILEAtom pl`). -/
@[expose] def stdioExitStderrUnbufferedBytesFnSpec
    (libcAddr oflHeadAddr stdinUsedAddr stdoutUsedAddr stderrUsedAddr stderrFileAddr : BitVec 64)
    (qOfl qIn qOut qErr qFile : Dfrac) (fileBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        X86.ptsTo (libcAddr + 3#64) .discarded [0#8] ∗
        X86.ptsToU64 oflHeadAddr qOfl 0#64 ∗
        X86.ptsToU64 stdinUsedAddr qIn 0#64 ∗
        X86.ptsToU64 stdoutUsedAddr qOut 0#64 ∗
        X86.ptsToU64 stderrUsedAddr qErr stderrFileAddr ∗
        X86.ptsTo stderrFileAddr qFile fileBs
      post := fun _ _ =>
        X86.ptsTo (libcAddr + 3#64) .discarded [0#8] ∗
        X86.ptsToU64 oflHeadAddr qOfl 0#64 ∗
        X86.ptsToU64 stdinUsedAddr qIn 0#64 ∗
        X86.ptsToU64 stdoutUsedAddr qOut 0#64 ∗
        X86.ptsToU64 stderrUsedAddr qErr stderrFileAddr ∗
        X86.ptsTo stderrFileAddr qFile fileBs }

private theorem computeLogicFlags_Q64_zf_false {v : BitVec 64} (hne : v ≠ 0#64) (df : Bool) :
    (computeLogicFlags .Q64 v df).1.zf = false := by
  dsimp only [computeLogicFlags, opSizeMask]
  have hmask : (v &&& 0xFFFFFFFFFFFFFFFF#64) = v := by
    have h1 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := rfl
    rw [h1, BitVec.and_allOnes]
  rw [hmask]
  exact beq_false_of_ne hne

private theorem computeLogicFlags_D32_sf_true {v : BitVec 32} (hmsb : v.msb = true) (df : Bool) :
    (computeLogicFlags .D32 (v.zeroExtend 64) df).1.sf = true := by
  dsimp only [computeLogicFlags, opSizeMask, OpSize.bits]
  change (v.setWidth 64 &&& 0xFFFFFFFF#64).getLsbD 31 = true
  rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  have h31 : (0xFFFFFFFF#64 : BitVec 64).getLsbD 31 = true := by decide
  rw [h31, Bool.and_true]
  simp only [show (31 : Nat) < 64 by decide, decide_true, Bool.true_and]
  simpa [BitVec.msb_eq_getLsbD_last] using hmsb

private theorem computeSub_Q64_self_zf (v : BitVec 64) (df : Bool) :
    (computeSub .Q64 v v false df).2.zf = true := by
  dsimp only [computeSub, opSizeMask]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.and_allOnes, BitVec.and_allOnes]
  have hsub : v - v - 0#64 = 0#64 := by bv_omega
  rw [hsub]
  rfl

private theorem computeSub_Q64_df (a b : BitVec 64) (df : Bool) :
    (computeSub .Q64 a b false df).2.df = df := rfl

/-- `close_file(fileAddr)` on a non-null unbuffered `FILE` (`lock < 0`, `wpos = wbase`,
    `rpos = rend`) returns immediately without modifying memory. -/
theorem close_file_unbuffered_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (fileAddr : BitVec 64) (qFile : Dfrac) (lock : BitVec 32) (rpos wpos : BitVec 64)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hNe : fileAddr ≠ 0#64) (hLock : lock.msb = true) :
    FnSpecAt cfg (pl.atomAddr close_fileAtomId) (CodeAtomLoaded close_fileAtom pl)
      (closeFileUnbufferedFnSpec fileAddr qFile lock rpos wpos) := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr close_fileAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [closeFileUnbufferedFnSpec, UnbufferedFileFields] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb.readReg64 .rdi = fileAddr⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hrdi => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded close_fileAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr close_fileAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 80 := hb.1
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 80 → sliceHasNoReloc close_fileAtom.relocs off len = true →
      (close_fileAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x85#8, 0xff#8] := by
    have h := hno 0 3 [0x48#8, 0x85#8, 0xff#8] (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc03 := hno 0x03 2 [0x74#8, 0x4a#8] (by decide) (by decide) (by decide)
  have hc05 := hno 0x05 1 [0x55#8] (by decide) (by decide) (by decide)
  have hc06 := hno 0x06 6 [0x8b#8, 0x87#8, 0x8c#8, 0x00#8, 0x00#8, 0x00#8] (by decide) (by decide) (by decide)
  have hc0c := hno 0x0c 3 [0x48#8, 0x89#8, 0xfd#8] (by decide) (by decide) (by decide)
  have hc0f := hno 0x0f 2 [0x85#8, 0xc0#8] (by decide) (by decide) (by decide)
  have hc11 := hno 0x11 2 [0x79#8, 0x33#8] (by decide) (by decide) (by decide)
  have hc13 := hno 0x13 4 [0x48#8, 0x8b#8, 0x45#8, 0x38#8] (by decide) (by decide) (by decide)
  have hc17 := hno 0x17 4 [0x48#8, 0x39#8, 0x45#8, 0x28#8] (by decide) (by decide) (by decide)
  have hc1b := hno 0x1b 2 [0x74#8, 0x0a#8] (by decide) (by decide) (by decide)
  have hc27 := hno 0x27 4 [0x48#8, 0x8b#8, 0x75#8, 0x08#8] (by decide) (by decide) (by decide)
  have hc2b := hno 0x2b 4 [0x48#8, 0x8b#8, 0x45#8, 0x10#8] (by decide) (by decide) (by decide)
  have hc2f := hno 0x2f 3 [0x48#8, 0x39#8, 0xc6#8] (by decide) (by decide) (by decide)
  have hc32 := hno 0x32 2 [0x74#8, 0x19#8] (by decide) (by decide) (by decide)
  have hc4d := hno 0x4d 1 [0x5d#8] (by decide) (by decide) (by decide)
  have hc4e := hno 0x4e 1 [0xc3#8] (by decide) (by decide) (by decide)
  let rsp1 := rsp - 8#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  -- 00: test %rdi, %rdi
  have hs00 := step_test_reg64_self (cfg := cfg) (pc := base)
    (bs := [0x48#8, 0x85#8, 0xff#8]) (r := .rdi) (rb := rb) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc00 (by simpa [bv64_add_ofNat] using hs00) (by sep_perm)
    fun rb1 hag1 => ?_
  have hreg1 : ∀ r, rb1.readReg64 r = rb.readReg64 r := fun r => agreeExcept_af_regs hag1 r
  have hdf1 : rb1.rflags.df = false := by
    have h := agreeExcept_af_df hag1
    change rb1.rflags.df = (computeLogicFlags .Q64 _ rb.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf
  have hje03 : evalCond .e rb1.rflags = false := by
    have hzf : rb1.rflags.zf = false := by
      rw [agreeExcept_af_zf hag1]; dsimp only [X86Regs.setRFlags]
      rw [hrdi]; exact computeLogicFlags_Q64_zf_false hNe _
    simp [evalCond, hzf]
  -- 03: je 4f (not taken)
  refine step_bind hc03 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 3#64) (disp := 0x4a#64)
        (bs := [0x74#8, 0x4a#8]) (cc := .e) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
      simpa [hje03, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 05: push %rbp
  let rb2 := rb1.writeReg64 .rsp rsp1
  refine step_bind hc05 (by
      have h := step_push_reg64 (cfg := cfg) (pc := base + 5#64) (bs := [0x55#8]) (src := .rbp)
        (rb := rb1) (hext _) (by decide) (by decide) (by decide)
      have hsp : rb1.readReg64 .rsp - 8#64 = rsp1 := by rw [hreg1 .rsp]
      have hbp : rb1.readReg64 .rbp = rb.readReg64 .rbp := hreg1 .rbp
      simpa [rb2, hsp, hbp, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 06: mov 0x8c(%rdi), %eax
  let rb3 := rb2.writeReg64 .rax (lock.zeroExtend 64)
  refine step_bind hc06 (by
      have h := step_mov_reg32_mem32 (cfg := cfg) (pc := base + 6#64) (disp := 0x8c#64)
        (bs := [0x8b#8, 0x87#8, 0x8c#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (base := .rdi)
        (rb := rb2) (q := qFile) (v := lock) (hext _) (by decide) (by decide) (by decide)
      have hrdi2 : rb2.readReg64 .rdi = fileAddr := by
        change rb1.readReg64 .rdi = fileAddr; rw [hreg1 .rdi, hrdi]
      simpa [rb3, hrdi2, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 0c: mov %rdi, %rbp
  let rb4 := rb3.writeReg64 .rbp fileAddr
  refine step_bind hc0c (by
      have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x0c#64)
        (bs := [0x48#8, 0x89#8, 0xfd#8]) (dst := .rbp) (src := .rdi)
        (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      have hrdi3 : rb3.readReg64 .rdi = fileAddr := by
        change rb1.readReg64 .rdi = fileAddr; rw [hreg1 .rdi, hrdi]
      simpa [rb4, hrdi3, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 0f: test %eax, %eax
  have hs0f := step_test_reg32_self (cfg := cfg) (pc := base + 0x0f#64)
    (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc0f (by simpa [bv64_add_ofNat] using hs0f) (by sep_perm)
    fun rb5 hag5 => ?_
  have hreg5 : ∀ r, rb5.readReg64 r = rb4.readReg64 r := fun r => agreeExcept_af_regs hag5 r
  have hdf5 : rb5.rflags.df = false := by
    have h := agreeExcept_af_df hag5
    change rb5.rflags.df = (computeLogicFlags .D32 _ rb4.rflags.df).1.df at h
    unfold computeLogicFlags at h
    exact h.trans hdf1
  have hjns11 : evalCond .ns rb5.rflags = false := by
    have hsf : rb5.rflags.sf = true := by
      rw [agreeExcept_af_sf hag5]; dsimp only [X86Regs.setRFlags]
      have hrax4 : rb4.readReg64 .rax = lock.zeroExtend 64 := rfl
      have htrunc : BitVec.setWidth 32 (lock.zeroExtend 64) = lock :=
        BitVec.setWidth_setWidth_of_le lock (by decide : 32 ≤ 64)
      rw [hrax4, htrunc]
      exact computeLogicFlags_D32_sf_true hLock _
    simp [evalCond, hsf]
  -- 11: jns 46 (not taken)
  refine step_bind hc11 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x11#64) (disp := 0x33#64)
        (bs := [0x79#8, 0x33#8]) (cc := .ns) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      simpa [hjns11, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 13: mov 0x38(%rbp), %rax -> wbase (= wpos)
  let rb6 := rb5.writeReg64 .rax wpos
  refine step_bind hc13 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x13#64) (disp := 0x38#64)
        (bs := [0x48#8, 0x8b#8, 0x45#8, 0x38#8]) (dst := .rax) (base := .rbp)
        (rb := rb5) (q := qFile) (v := wpos) (hext _) (by decide) (by decide) (by decide)
      have hbp5 : rb5.readReg64 .rbp = fileAddr := by rw [hreg5 .rbp]; rfl
      simpa [rb6, hbp5, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 17: cmp %rax, 0x28(%rbp) (wpos == wbase)
  let rf7 := (computeSub .Q64 wpos wpos false rb6.rflags.df).2
  let rb7 := rb6.setRFlags rf7
  refine step_bind hc17 (by
      have h := TlsHelpers.step_cmp_mem64_reg64 (cfg := cfg) (pc := base + 0x17#64) (disp := 0x28#64)
        (bs := [0x48#8, 0x39#8, 0x45#8, 0x28#8]) (base := .rbp) (src := .rax)
        (rb := rb6) (q := qFile) (v := wpos) (hext _) (by decide) (by decide) (by decide)
      have hbp6 : rb6.readReg64 .rbp = fileAddr := by
        change rb5.readReg64 .rbp = fileAddr; rw [hreg5 .rbp]; rfl
      have hrax6 : rb6.readReg64 .rax = wpos := rfl
      simpa [rb7, rf7, hbp6, hrax6, bv64_add_ofNat] using h) (by sep_perm) ?_
  have hje1b : evalCond .e rb7.rflags = true := by
    have hzf : rb7.rflags.zf = true := computeSub_Q64_self_zf wpos _
    simp [evalCond, hzf]
  have hdf7 : rb7.rflags.df = false := (computeSub_Q64_df wpos wpos _).trans hdf5
  -- 1b: je 27 (taken)
  refine step_bind hc1b (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x1b#64) (disp := 0x0a#64)
        (bs := [0x74#8, 0x0a#8]) (cc := .e) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
      simpa [hje1b, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 27: mov 0x08(%rbp), %rsi -> rpos
  let rb8 := rb7.writeReg64 .rsi rpos
  refine step_bind hc27 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x27#64) (disp := 0x08#64)
        (bs := [0x48#8, 0x8b#8, 0x75#8, 0x08#8]) (dst := .rsi) (base := .rbp)
        (rb := rb7) (q := qFile) (v := rpos) (hext _) (by decide) (by decide) (by decide)
      have hbp7 : rb7.readReg64 .rbp = fileAddr := by
        change rb5.readReg64 .rbp = fileAddr; rw [hreg5 .rbp]; rfl
      simpa [rb8, hbp7, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 2b: mov 0x10(%rbp), %rax -> rend (= rpos)
  let rb9 := rb8.writeReg64 .rax rpos
  refine step_bind hc2b (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 0x2b#64) (disp := 0x10#64)
        (bs := [0x48#8, 0x8b#8, 0x45#8, 0x10#8]) (dst := .rax) (base := .rbp)
        (rb := rb8) (q := qFile) (v := rpos) (hext _) (by decide) (by decide) (by decide)
      have hbp8 : rb8.readReg64 .rbp = fileAddr := by
        change rb5.readReg64 .rbp = fileAddr; rw [hreg5 .rbp]; rfl
      simpa [rb9, hbp8, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 2f: cmp %rax, %rsi (rpos == rend)
  let rf10 := (computeSub .Q64 rpos rpos false rb9.rflags.df).2
  let rb10 := rb9.setRFlags rf10
  refine step_bind hc2f (by
      have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := base + 0x2f#64)
        (bs := [0x48#8, 0x39#8, 0xc6#8]) (lhs := .rsi) (rhs := .rax)
        (rb := rb9) (hext _) (by decide) (by decide) (by decide)
      have hrsi9 : rb9.readReg64 .rsi = rpos := rfl
      have hrax9 : rb9.readReg64 .rax = rpos := rfl
      simpa [rb10, rf10, hrsi9, hrax9, bv64_add_ofNat] using h) (by sep_perm) ?_
  have hje32 : evalCond .e rb10.rflags = true := by
    have hzf : rb10.rflags.zf = true := computeSub_Q64_self_zf rpos _
    simp [evalCond, hzf]
  have hdf10 : rb10.rflags.df = false := (computeSub_Q64_df rpos rpos _).trans hdf7
  -- 32: je 4d (taken)
  refine step_bind hc32 (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x32#64) (disp := 0x19#64)
        (bs := [0x74#8, 0x19#8]) (cc := .e) (rb := rb10) (hext _) (by decide) (by decide) (by decide)
      simpa [hje32, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 4d: pop %rbp
  let rb11 := (rb10.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
  refine step_bind hc4d (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x4d#64) (bs := [0x5d#8]) (dst := .rbp)
        (rb := rb10) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      have hsp10 : rb10.readReg64 .rsp = rsp1 := by
        change rb5.readReg64 .rsp = rsp1; rw [hreg5 .rsp]; rfl
      have hsp11 : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; bv_omega
      rw [hsp10, hsp11, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap)
    (by omega) h264 (by sep_perm) ?_
  -- 4e: ret
  let rbOut := rb11.writeReg64 .rsp (rsp + 8#64)
  have hpresOut : SysvPreserved sysv6Cc rb rbOut := by
    refine sysvPreserved_of_same_calleeSaved (by rfl) (hdf10.trans hdf.symm) ?_ ?_ ?_ ?_ ?_ ?_
    · change rb5.readReg64 .rbx = rb.readReg64 .rbx; rw [hreg5 .rbx]; exact hreg1 .rbx
    · rfl
    · change rb5.readReg64 .r12 = rb.readReg64 .r12; rw [hreg5 .r12]; exact hreg1 .r12
    · change rb5.readReg64 .r13 = rb.readReg64 .r13; rw [hreg5 .r13]; exact hreg1 .r13
    · change rb5.readReg64 .r14 = rb.readReg64 .r14; rw [hreg5 .r14]; exact hreg1 .r14
    · change rb5.readReg64 .r15 = rb.readReg64 .r15; rw [hreg5 .r15]; exact hreg1 .r15
  have hret := X86.step_ret (cfg := cfg) (pc := base + 0x4e#64) (rb := rb11) (q := .full) (retAddr := retAddr) (hext _)
  have hsp11 : rb11.readReg64 .rsp = rsp := rfl
  rw [hsp11] at hret
  refine X86.Reaches.conseq
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _))
      (X86.Entails.trans (X86.sepConj_mono_left _ hc4e) (by dsimp only [X86.retSlot]; sep_perm)))
    (fun pc' => ?_) (X86.Reaches.frame _ hret)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.pure_sepConj_intro_left hpresOut ?_
  refine X86.Entails.trans (by
      dsimp only [X86.retSlot]
      sep_perm :
      _ ⊢ ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsToU64 (fileAddr + 0x08#64) qFile rpos ∗
        X86.ptsToU64 (fileAddr + 0x10#64) qFile rpos ∗
        X86.ptsToU64 (fileAddr + 0x28#64) qFile wpos ∗
        X86.ptsToU64 (fileAddr + 0x38#64) qFile wpos ∗
        X86.ptsToU32 (fileAddr + 0x8c#64) qFile lock) ∗ _)) (X86.sepConj_elim_left _ _)

private theorem stdio_exit_with_stderr_close {cfg : RunCfg} {pl : LinkPlacement}
    (qOfl qIn qOut qErr : Dfrac)
    (stderrVal : BitVec 64) (ErrPre ErrPost : X86.SepProp)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86MiscPlacement pl)
    (hCloseErr : FnSpecAt cfg (pl.atomAddr close_fileAtomId) (CodeAtomLoaded close_fileAtom pl)
      { cc := sysv6Cc
        stackNeed := 8
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ => ⌜a0 = stderrVal⌝ ∗ ErrPre
              | _ => ⌜False⌝
            post := fun _ _ => ErrPost } }) :
    FnSpecAt cfg (pl.atomAddr stdio_exitAtomId) (stdioExitCodeBundle pl)
      { cc := sysv6Cc
        stackNeed := 64
        spec :=
          { cc := ccSysv6
            pre := fun _ =>
              X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
              X86.ptsToU64 (pl.atomAddr ofl_headAtomId) qOfl 0#64 ∗
              X86.ptsToU64 (pl.symAddr "__stdin_used") qIn 0#64 ∗
              X86.ptsToU64 (pl.symAddr "__stdout_used") qOut 0#64 ∗
              X86.ptsToU64 (pl.symAddr "__stderr_used") qErr stderrVal ∗
              ErrPre
            post := fun _ _ =>
              X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
              X86.ptsToU64 (pl.atomAddr ofl_headAtomId) qOfl 0#64 ∗
              X86.ptsToU64 (pl.symAddr "__stdin_used") qIn 0#64 ∗
              X86.ptsToU64 (pl.symAddr "__stdout_used") qOut 0#64 ∗
              X86.ptsToU64 (pl.symAddr "__stderr_used") qErr stderrVal ∗
              ErrPost } } := by
  intro rb retAddr cap halign hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr stdio_exitAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [] at hcap ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  dsimp only [stdioExitCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded stdio_exitAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hidEq : X86.codeAt (pl.atomAddr stdio_exitAtom.id) slice = X86.codeAt base slice := rfl
  refine X86.Reaches.mono_pre (by rw [hidEq]; exact X86.Entails.rfl) ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 65 := hb.1
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 65 → sliceHasNoReloc stdio_exitAtom.relocs off len = true →
      (stdio_exitAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hle hdisj hsub => codeAt_atom_noReloc_eq hreal hdisj hle hsub
  have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0x53#8] := by
    have h := hno 0 1 [0x53#8] (by decide) (by decide) (by decide); rw [BitVec.add_zero] at h; exact h
  have hc06 := hno 0x06 3 [0x48#8, 0x8b#8, 0x18#8] (by decide) (by decide) (by decide)
  have hc09 := hno 0x09 3 [0x48#8, 0x85#8, 0xdb#8] (by decide) (by decide) (by decide)
  have hc0c := hno 0x0c 2 [0x74#8, 0x0e#8] (by decide) (by decide) (by decide)
  have hc3b := hno 0x3b 1 [0x5b#8] (by decide) (by decide) (by decide)
  -- Resolve all 8 relocation sites in `stdio_exitAtom`
  have hrelEq : stdio_exitAtom.relocs = [
      { offset := 2, kind := .plt32, target := .sym "__ofl_lock" false, addend := -4 },
      { offset := 0x12, kind := .pc32, target := .atom close_fileAtomId 0, addend := -4 },
      { offset := 0x1f, kind := .pc32, target := .sym "__stdin_used" true, addend := -4 },
      { offset := 0x24, kind := .pc32, target := .atom close_fileAtomId 0, addend := -4 },
      { offset := 0x2b, kind := .pc32, target := .sym "__stdout_used" true, addend := -4 },
      { offset := 0x30, kind := .pc32, target := .atom close_fileAtomId 0, addend := -4 },
      { offset := 0x37, kind := .pc32, target := .sym "__stderr_used" true, addend := -4 },
      { offset := 0x3d, kind := .pc32, target := .atom close_fileAtomId 0, addend := -4 }] := by decide +kernel
  have hTgtOfl : (base + 6#64) + (X86.Obj.word32OfBytesLE slice 2).signExtend 64 = pl.atomAddr ofl_lockAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 2, kind := .plt32, target := .sym "__ofl_lock" false, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inr rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.oflLockDef 6
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__ofl_lock" + 0#64 = _
    rw [BitVec.add_zero, hpl.oflLockAddr]
  have hTgtIn : (base + 0x23#64) + (X86.Obj.word32OfBytesLE slice 0x1f).signExtend 64 = pl.symAddr "__stdin_used" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1f, kind := .pc32, target := .sym "__stdin_used" true, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.stdinUsedDef 0x23
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__stdin_used" + 0#64 = _; rw [BitVec.add_zero]
  have hTgtCl1 : (base + 0x28#64) + (X86.Obj.word32OfBytesLE slice 0x24).signExtend 64 = pl.atomAddr close_fileAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x24, kind := .pc32, target := .atom close_fileAtomId 0, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      rfl 0x28
    dsimp only at h; refine h.trans ?_; change pl.atomAddr close_fileAtomId + 0#64 + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  have hTgtOut : (base + 0x2f#64) + (X86.Obj.word32OfBytesLE slice 0x2b).signExtend 64 = pl.symAddr "__stdout_used" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x2b, kind := .pc32, target := .sym "__stdout_used" true, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.stdoutUsedDef 0x2f
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__stdout_used" + 0#64 = _; rw [BitVec.add_zero]
  have hTgtCl2 : (base + 0x34#64) + (X86.Obj.word32OfBytesLE slice 0x30).signExtend 64 = pl.atomAddr close_fileAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x30, kind := .pc32, target := .atom close_fileAtomId 0, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      rfl 0x34
    dsimp only at h; refine h.trans ?_; change pl.atomAddr close_fileAtomId + 0#64 + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  have hTgtErr : (base + 0x3b#64) + (X86.Obj.word32OfBytesLE slice 0x37).signExtend 64 = pl.symAddr "__stderr_used" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x37, kind := .pc32, target := .sym "__stderr_used" true, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hpl.stderrUsedDef 0x3b
    dsimp only at h; refine h.trans ?_; change pl.symAddr "__stderr_used" + 0#64 = _; rw [BitVec.add_zero]
  have hTgtCl3 : (base + 0x41#64) + (X86.Obj.word32OfBytesLE slice 0x3d).signExtend 64 = pl.atomAddr close_fileAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x3d, kind := .pc32, target := .atom close_fileAtomId 0, addend := -4 })
      (by rw [hrelEq]; decide) (Or.inl rfl)
      (fun r1 hr1 => by rw [hrelEq] at hr1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1; rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      rfl 0x41
    dsimp only at h; refine h.trans ?_; change pl.atomAddr close_fileAtomId + 0#64 + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  obtain ⟨o0, o1, o2, o3, hOBs, hOW⟩ := slice_word32_take4 (slice := slice) (off := 2) (by omega)
  obtain ⟨i0, i1, i2, i3, hIBs, hIW⟩ := slice_word32_take4 (slice := slice) (off := 0x1f) (by omega)
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 0x24) (by omega)
  obtain ⟨u0, u1, u2, u3, hUBs, hUW⟩ := slice_word32_take4 (slice := slice) (off := 0x2b) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 0x30) (by omega)
  obtain ⟨e0, e1, e2, e3, hEBs, hEW⟩ := slice_word32_take4 (slice := slice) (off := 0x37) (by omega)
  obtain ⟨j0, j1, j2, j3, hJBs, hJW⟩ := slice_word32_take4 (slice := slice) (off := 0x3d) (by omega)
  have mkCode : ∀ off len opLen opBs d0 d1 d2 d3,
      off + len ≤ 65 → opLen + 4 = len →
      sliceHasNoReloc stdio_exitAtom.relocs off opLen = true →
      (stdio_exitAtom.bytes.drop off).take opLen = opBs →
      (slice.drop (off + opLen)).take 4 = [d0, d1, d2, d3] →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) (opBs ++ [d0, d1, d2, d3]) := by
    intro off len opLen opBs d0 d1 d2 d3 hle hsum hnr hop hd
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have hsplit : (slice.drop off).take len = (slice.drop off).take opLen ++ (slice.drop (off + opLen)).take 4 := by
      rw [← hsum]; exact list_take_split slice off opLen 4
    have hop' : (slice.drop off).take opLen = opBs := by
      have := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := opLen) hnr
      rw [this, hop]
    rw [hsplit, hop', hd] at h; exact h
  have hc01 := mkCode 0x01 5 1 [0xe8#8] o0 o1 o2 o3 (by decide) rfl (by decide) (by decide) hOBs
  have hc1c := mkCode 0x1c 7 3 [0x48#8, 0x8b#8, 0x3d#8] i0 i1 i2 i3 (by decide) rfl (by decide) (by decide) hIBs
  have hc23 := mkCode 0x23 5 1 [0xe8#8] a0 a1 a2 a3 (by decide) rfl (by decide) (by decide) hABs
  have hc28 := mkCode 0x28 7 3 [0x48#8, 0x8b#8, 0x3d#8] u0 u1 u2 u3 (by decide) rfl (by decide) (by decide) hUBs
  have hc2f := mkCode 0x2f 5 1 [0xe8#8] b0 b1 b2 b3 (by decide) rfl (by decide) (by decide) hBBs
  have hc34 := mkCode 0x34 7 3 [0x48#8, 0x8b#8, 0x3d#8] e0 e1 e2 e3 (by decide) rfl (by decide) (by decide) hEBs
  have hc3c := mkCode 0x3c 5 1 [0xe9#8] j0 j1 j2 j3 (by decide) rfl (by decide) (by decide) hJBs
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  rw [hr2]
  have hAlign2 : X86.rspAlignedEntry rsp2 := by
    unfold X86.rspAlignedEntry at halign ⊢; change rsp.toNat % 16 = 8 at halign
    have hsub : rsp2.toNat = rsp.toNat - 16 := bv64_toNat_sub_of_le (by omega)
    omega
  -- 00: push %rbx
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc00 (by
      have h := step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x53#8]) (src := .rbx) (rb := rb)
        (hext _) (by decide) (by decide) (by decide)
      simpa [rb1, rsp1, rsp, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 01: call __ofl_lock
  let rb2 := rb1.writeReg64 .rsp rsp2
  refine step_bind hc01 (by
      have h := step_call_rel (cfg := cfg) (pc := base + 1#64)
        (disp := (X86.Obj.word32OfBytesLE [o0, o1, o2, o3] 0).signExtend 64)
        (bs := [0xe8#8, o0, o1, o2, o3]) (rb := rb1) (hext _) (by simp) (by simp) (decode_callRel_5 o0 o1 o2 o3)
      dsimp only [List.length_cons, List.length_nil] at h
      have hsp : rb1.readReg64 .rsp - 8#64 = rsp2 := hr2
      rw [hsp, hOW, bv64_add_ofNat, hTgtOfl] at h
      exact (show X86.Reaches cfg (base + 1#64) _ (fun pc' => ⌜pc' = pl.atomAddr ofl_lockAtomId⌝ ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp2 (base + 6#64)) from h)) (by sep_perm) ?_
  have hOfl := ofl_lock_fnSpecAt (cfg := cfg) (pl := pl) hprog hpl.libcDef hpl.lockAddr hpl.lockDef
    rb2 (base + 6#64) (cap - 8 - 8) hAlign2 hdf (by dsimp only [oflLockFnSpec]; omega)
  have hrsp2Eq : rb2.readReg64 .rsp = rsp2 := rfl
  rw [hrsp2Eq] at hOfl; dsimp only [oflLockFnSpec] at hOfl
  have htdOfl : X86.emp ⊢ tlsRes none ∗ x86V4Arch.ditInv .erased := by
    dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
  refine X86.Reaches.bind_at (X86.Reaches.conseq
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (by sep_perm : _ ⊢ (X86.emp ∗ _))
          (X86.Entails.trans (X86.sepConj_mono_left _ htdOfl) (by sep_perm))))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ hOfl)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rb3 : X86Regs, ⌜SysvPreserved sysv6Cc rb2 rb3⌝ ∗ X86.regsOwn rb3 ∗
        X86.retSlot rsp2 (base + 6#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        ⌜readCallConvRets sysv6Cc rb3 = [.int .w64 (pl.atomAddr ofl_headAtomId)]⌝ ∗
        X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb2 rb3⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜readCallConvRets sysv6Cc rb3 = [.int .w64 (pl.atomAddr ofl_headAtomId)]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hrets3 => ?_
  rw [readCallConvRets_sysv6] at hrets3
  have hrax3 : rb3.readReg64 .rax = pl.atomAddr ofl_headAtomId := by injection hrets3 with h1; injection h1
  have hrsp3 : rb3.readReg64 .rsp = rsp1 := by
    have h := hpres3.1; change rb3.readReg64 .rsp = rsp2 + 8#64 at h; rw [h]; dsimp only [rsp2, rsp1]; bv_omega
  have hdf3 : rb3.rflags.df = false := hpres3.2.1.trans hdf
  -- 06: mov (%rax), %rbx -> 0#64
  let rb4 := rb3.writeReg64 .rbx 0#64
  refine step_bind hc06 (by
      have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 6#64) (disp := 0#64)
        (bs := [0x48#8, 0x8b#8, 0x18#8]) (dst := .rbx) (base := .rax) (rb := rb3)
        (q := qOfl) (v := 0#64) (hext _) (by decide) (by decide) (by decide)
      rw [hrax3, BitVec.add_zero, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  -- 09: test %rbx, %rbx; 0c: je 1c (taken)
  have hs09 := step_test_reg64_self (cfg := cfg) (pc := base + 9#64)
    (bs := [0x48#8, 0x85#8, 0xdb#8]) (r := .rbx) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure hc09 (by simpa [bv64_add_ofNat] using hs09) (by sep_perm)
    fun rb5 hag5 => ?_
  have hreg5 : ∀ r, rb5.readReg64 r = rb4.readReg64 r := fun r => agreeExcept_af_regs hag5 r
  have hdf5 : rb5.rflags.df = false := by
    have h := agreeExcept_af_df hag5
    change rb5.rflags.df = (computeLogicFlags .Q64 _ rb4.rflags.df).1.df at h
    unfold computeLogicFlags at h; exact h.trans hdf3
  have hje0c : evalCond .e rb5.rflags = true := by
    have hzf : rb5.rflags.zf = true := by
      rw [agreeExcept_af_zf hag5]; dsimp only [X86Regs.setRFlags]
      have hbx4 : rb4.readReg64 .rbx = 0#64 := readReg64_writeReg64_self_ss ..
      have hdf4 : rb4.rflags.df = false := (rflags_df_writeReg64_ss ..).trans hdf3
      rw [hbx4, hdf4]; decide
    simp [evalCond, hzf]
  refine step_bind hc0c (by
      have h := step_jcc_rel (cfg := cfg) (pc := base + 0x0c#64) (disp := 0x0e#64)
        (bs := [0x74#8, 0x0e#8]) (cc := .e) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
      simpa [hje0c, bv64_add_ofNat] using h) (by sep_perm) ?_
  -- 1c: mov __stdin_used(%rip), %rdi; 23: call close_file
  let rb6 := rb5.writeReg64 .rdi 0#64
  refine step_bind hc1c (by
      have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x1c#64)
        (disp := (X86.Obj.word32OfBytesLE [i0, i1, i2, i3] 0).signExtend 64)
        (bs := [0x48#8, 0x8b#8, 0x3d#8, i0, i1, i2, i3]) (dst := .rdi) (rb := rb5)
        (q := qIn) (v := 0#64) (hext _) (by simp) (by simp) (decode_mov_rdi_rip i0 i1 i2 i3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hIW, bv64_add_ofNat, hTgtIn] at h; exact h) (by sep_perm) ?_
  let rb6c := rb6.writeReg64 .rsp rsp2
  refine reclaim_ptsTo_pre (addr := rsp2) (bs := AsmCore.leBytes64 (base + 6#64)) (by dsimp only [X86.retSlot, X86.ptsToU64]; sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  refine step_bind hc23 (by
      have h := step_call_rel (cfg := cfg) (pc := base + 0x23#64)
        (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
        (bs := [0xe8#8, a0, a1, a2, a3]) (rb := rb6) (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
      dsimp only [List.length_cons, List.length_nil] at h
      have hsp : rb6.readReg64 .rsp - 8#64 = rsp2 := by
        change rb5.readReg64 .rsp - 8#64 = rsp2
        rw [hreg5 .rsp]
        change rb3.readReg64 .rsp - 8#64 = rsp2
        rw [hrsp3]; exact hr2
      rw [hsp, hAW, bv64_add_ofNat, hTgtCl1] at h
      exact (show X86.Reaches cfg (base + 0x23#64) _ (fun pc' => ⌜pc' = pl.atomAddr close_fileAtomId⌝ ∗ X86.regsOwn rb6c ∗ X86.retSlot rsp2 (base + 0x28#64)) from h)) (by sep_perm) ?_
  have hCl1 := close_file_null_fnSpecAt (cfg := cfg) (pl := pl) hprog rb6c (base + 0x28#64) (cap - 8 - 8)
    hAlign2 hdf5 (by dsimp only [closeFileNullFnSpec]; omega)
  dsimp only [closeFileNullFnSpec] at hCl1; rw [readCallConvArgs_sysv6] at hCl1; dsimp only [] at hCl1
  have hrsp6c : rb6c.readReg64 .rsp = rsp2 := rfl; rw [hrsp6c] at hCl1
  have htdCl : X86.emp ⊢ tlsRes none ∗ x86V4Arch.ditInv .erased := by
    dsimp only [tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
  have hdupCl := X86.Entails.of_eq (X86.pers_dup (CodeAtomLoaded close_fileAtom pl))
  have hrdi6c : rb6c.readReg64 .rdi = 0#64 := rfl
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ (CodeAtomLoaded close_fileAtom pl ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCl) ?_
      refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ htdCl) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left hrdi6c X86.Entails.rfl) ?_
      sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ hCl1)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rb7 : X86Regs, ⌜SysvPreserved sysv6Cc rb6c rb7⌝ ∗ X86.regsOwn rb7 ∗
        X86.retSlot rsp2 (base + 0x28#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗ X86.emp) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb7 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb6c rb7⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres7 => ?_
  have hrsp7 : rb7.readReg64 .rsp = rsp1 := by
    have h := hpres7.1; change rb7.readReg64 .rsp = rsp2 + 8#64 at h; rw [h]; exact bv64_sub16_add8 rsp
  have hdf7 : rb7.rflags.df = false := hpres7.2.1.trans hdf5
  -- Prune duplicated persistent `codeAt` / `CodeAtomLoaded` conjuncts to keep `sep_perm` fast
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by
          dsimp only [X86.retSlot, X86.ptsToU64]
          sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ CodeAtomLoaded close_fileAtom pl ∗
            X86.regsOwn rb7 ∗ X86.retSlot rsp2 (base + 0x28#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
            X86.ptsToU64 rsp1 .full (rb.readReg64 .rbx) ∗ X86.retSlot rsp retAddr ∗
            X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            X86.ptsToU64 (pl.atomAddr ofl_headAtomId) qOfl 0#64 ∗
            X86.ptsToU64 (pl.symAddr "__stdin_used") qIn 0#64 ∗
            X86.ptsToU64 (pl.symAddr "__stdout_used") qOut 0#64 ∗
            X86.ptsToU64 (pl.symAddr "__stderr_used") qErr stderrVal ∗ ErrPre) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  -- 28: mov __stdout_used(%rip), %rdi; 2f: call close_file
  let rb8 := rb7.writeReg64 .rdi 0#64
  refine step_bind hc28 (by
      have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x28#64)
        (disp := (X86.Obj.word32OfBytesLE [u0, u1, u2, u3] 0).signExtend 64)
        (bs := [0x48#8, 0x8b#8, 0x3d#8, u0, u1, u2, u3]) (dst := .rdi) (rb := rb7)
        (q := qOut) (v := 0#64) (hext _) (by simp) (by simp) (decode_mov_rdi_rip u0 u1 u2 u3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hUW, bv64_add_ofNat, hTgtOut] at h; exact h) (by sep_perm) ?_
  let rb8c := rb8.writeReg64 .rsp rsp2
  refine reclaim_ptsTo_pre (addr := rsp2) (bs := AsmCore.leBytes64 (base + 0x28#64)) (by dsimp only [X86.retSlot, X86.ptsToU64]; sep_perm) ?_
  rw [AtomSep.Pure.leBytes64_length]
  refine step_bind hc2f (by
      have h := step_call_rel (cfg := cfg) (pc := base + 0x2f#64)
        (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
        (bs := [0xe8#8, b0, b1, b2, b3]) (rb := rb8) (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
      dsimp only [List.length_cons, List.length_nil] at h
      have hsp : rb8.readReg64 .rsp - 8#64 = rsp2 := by change rb7.readReg64 .rsp - 8#64 = rsp2; rw [hrsp7]; exact hr2
      rw [hsp, hBW, bv64_add_ofNat, hTgtCl2] at h
      exact (show X86.Reaches cfg (base + 0x2f#64) _ (fun pc' => ⌜pc' = pl.atomAddr close_fileAtomId⌝ ∗ X86.regsOwn rb8c ∗ X86.retSlot rsp2 (base + 0x34#64)) from h)) (by sep_perm) ?_
  have hCl2 := close_file_null_fnSpecAt (cfg := cfg) (pl := pl) hprog rb8c (base + 0x34#64) (cap - 8 - 8)
    hAlign2 hdf7 (by dsimp only [closeFileNullFnSpec]; omega)
  dsimp only [closeFileNullFnSpec] at hCl2; rw [readCallConvArgs_sysv6] at hCl2; dsimp only [] at hCl2
  have hrsp8c : rb8c.readReg64 .rsp = rsp2 := rfl; rw [hrsp8c] at hCl2
  have hrdi8c : rb8c.readReg64 .rdi = 0#64 := rfl
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ (CodeAtomLoaded close_fileAtom pl ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCl) ?_
      refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ htdCl) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left hrdi8c X86.Entails.rfl) ?_
      sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame _ hCl2)) ?_
  refine X86.Reaches.mono_pre (by
      sep_perm :
      _ ⊢ ((∃ₛ rb9 : X86Regs, ⌜SysvPreserved sysv6Cc rb8c rb9⌝ ∗ X86.regsOwn rb9 ∗
        X86.retSlot rsp2 (base + 0x34#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗ X86.emp) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb9 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb8c rb9⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres9 => ?_
  have hrsp9 : rb9.readReg64 .rsp = rsp1 := by
    have h := hpres9.1; change rb9.readReg64 .rsp = rsp2 + 8#64 at h; rw [h]; dsimp only [rsp2, rsp1]; bv_omega
  have hdf9 : rb9.rflags.df = false := hpres9.2.1.trans hdf7
  -- 34: mov __stderr_used(%rip), %rdi; 3b: pop %rbx; 3c: jmp close_file
  let rb10 := rb9.writeReg64 .rdi stderrVal
  refine step_bind hc34 (by
      have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x34#64)
        (disp := (X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).signExtend 64)
        (bs := [0x48#8, 0x8b#8, 0x3d#8, e0, e1, e2, e3]) (dst := .rdi) (rb := rb9)
        (q := qErr) (v := stderrVal) (hext _) (by simp) (by simp) (decode_mov_rdi_rip e0 e1 e2 e3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hEW, bv64_add_ofNat, hTgtErr] at h; exact h) (by sep_perm) ?_
  let rb11 := (rb10.writeReg64 .rsp rsp).writeReg64 .rbx (rb.readReg64 .rbx)
  refine step_bind hc3b (by
      have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x3b#64) (bs := [0x5b#8]) (dst := .rbx)
        (rb := rb10) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) (by decide)
      dsimp (config := { zetaDelta := false }) only [List.length_cons, List.length_nil] at h
      have hsp10 : rb10.readReg64 .rsp = rsp1 := hrsp9
      have hsp11 : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; bv_omega
      rw [hsp10, hsp11, bv64_add_ofNat] at h; exact h) (by sep_perm) ?_
  refine step_bind hc3c (by
      have h := step_jmp_rel (cfg := cfg) (pc := base + 0x3c#64)
        (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
        (bs := [0xe9#8, j0, j1, j2, j3]) (rb := rb11) (hext _) (by simp) (by simp) (decode_jmpRel_5 j0 j1 j2 j3)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [hJW, bv64_add_ofNat, hTgtCl3] at h; exact h) (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := base + 0x34#64) (cap := cap - 8) (by omega) (by omega)
    (by dsimp only [X86.retSlot]; rw [hr2]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbx) (cap := cap) (by omega) h264 (by sep_perm) ?_
  have hCl3 := hCloseErr rb11 retAddr cap halign hdf9 (by dsimp only []; omega)
  rw [readCallConvArgs_sysv6] at hCl3; dsimp only [] at hCl3
  have hrsp11 : rb11.readReg64 .rsp = rsp := rfl; rw [hrsp11] at hCl3
  have hrdi11 : rb11.readReg64 .rdi = stderrVal := rfl
  refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by
          dsimp only [X86.retSlot, X86.ptsToU64]
          sep_perm :
          _ ⊢ ((CodeAtomLoaded close_fileAtom pl ∗ X86.regsOwn rb11 ∗
            X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
            X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            X86.ptsToU64 (pl.atomAddr ofl_headAtomId) qOfl 0#64 ∗
            X86.ptsToU64 (pl.symAddr "__stdin_used") qIn 0#64 ∗
            X86.ptsToU64 (pl.symAddr "__stdout_used") qOut 0#64 ∗
            X86.ptsToU64 (pl.symAddr "__stderr_used") qErr stderrVal ∗ ErrPre) ∗ _))
        (X86.sepConj_elim_left _ _)) ?_
  refine X86.Reaches.conseq (by
      refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ htdCl) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left hrdi11 X86.Entails.rfl) ?_
      sep_perm) (fun pc' => ?_) (X86.Reaches.frame _ hCl3)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun rbOut => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb11 rbOut⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hpresOut => ?_
  have hcal : ∀ r ∈ ([.rbp, .r12, .r13, .r14, .r15] : List Reg64), rbOut.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hmem : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs]
    have h1 := eq_of_heq (Val.int.inj (hpresOut.2.2 (.gpr r) hmem)).2
    have h2 := eq_of_heq (Val.int.inj (hpres9.2.2 (.gpr r) hmem)).2
    have h3 := eq_of_heq (Val.int.inj (hpres7.2.2 (.gpr r) hmem)).2
    have h4 := eq_of_heq (Val.int.inj (hpres3.2.2 (.gpr r) hmem)).2
    have h5 := hreg5 r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact h1.trans (h2.trans (h3.trans (h5.trans h4)))
  have hrbxOut : rbOut.readReg64 .rbx = rb.readReg64 .rbx :=
    eq_of_heq (Val.int.inj (hpresOut.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]))).2
  have hpresFinal : SysvPreserved sysv6Cc rb rbOut :=
    sysvPreserved_of_same_calleeSaved hpresOut.1 (hpresOut.2.1.trans (hdf9.trans hdf.symm))
      hrbxOut (hcal .rbp (by simp)) (hcal .r12 (by simp)) (hcal .r13 (by simp))
      (hcal .r14 (by simp)) (hcal .r15 (by simp))
  refine X86.pure_sepConj_intro_left hpresFinal ?_
  refine X86.Entails.trans (by
      sep_perm :
      _ ⊢ ((X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
        X86.ptsToU64 (pl.atomAddr ofl_headAtomId) qOfl 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__stdin_used") qIn 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__stdout_used") qOut 0#64 ∗
        X86.ptsToU64 (pl.symAddr "__stderr_used") qErr stderrVal ∗ ErrPost) ∗ _)) (X86.sepConj_elim_left _ _)

/-- Verified `__stdio_exit()` (`stdio_exitAtom`) when `ofl_head = 0` and stdio pointers are null. -/
theorem stdio_exit_empty_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (qOfl qIn qOut qErr : Dfrac)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86MiscPlacement pl) :
    FnSpecAt cfg (pl.atomAddr stdio_exitAtomId) (stdioExitCodeBundle pl)
      (stdioExitEmptyFnSpec (pl.symAddr "__libc") (pl.atomAddr ofl_headAtomId)
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        qOfl qIn qOut qErr) := by
  have hClose0 : FnSpecAt cfg (pl.atomAddr close_fileAtomId) (CodeAtomLoaded close_fileAtom pl)
      { cc := sysv6Cc
        stackNeed := 8
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: _ => ⌜a0 = 0#64⌝ ∗ X86.emp
              | _ => ⌜False⌝
            post := fun _ _ => X86.emp } } := by
    intro rb retAddr cap halign hdf hcap
    have h0 := close_file_null_fnSpecAt (cfg := cfg) (pl := pl) hprog rb retAddr cap halign hdf (by dsimp only [closeFileNullFnSpec]; omega)
    dsimp only [closeFileNullFnSpec] at h0 ⊢
    refine X86.Reaches.mono_pre (by
        cases readCallConvArgs sysv6Cc rb with
        | nil => exact X86.Entails.rfl
        | cons v _ =>
          cases v with
          | int w a =>
            cases w with
            | w64 => dsimp only []; rw [X86.sepConj_emp]; exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl) h0
  have hCore := stdio_exit_with_stderr_close qOfl qIn qOut qErr 0#64 X86.emp X86.emp hprog hpl hClose0
  intro rb retAddr cap halign hdf hcap
  have h := hCore rb retAddr cap halign hdf (by dsimp only [stdioExitEmptyFnSpec] at hcap; exact hcap)
  dsimp only [stdioExitEmptyFnSpec] at h ⊢
  refine X86.Reaches.conseq (by rw [X86.sepConj_emp]; exact X86.Entails.rfl) (fun pc' => ?_) h
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  rw [X86.sepConj_emp]; exact X86.Entails.rfl

/-- Verified `__stdio_exit()` (`stdio_exitAtom`) when `ofl_head = 0`, `*__stdin_used = 0`,
    `*__stdout_used = 0`, and `*__stderr_used = stderrFileAddr` points to an unbuffered `FILE`
    (`lock < 0`, `wpos = wbase`, `rpos = rend`). -/
theorem stdio_exit_stderr_unbuffered_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (stderrFileAddr : BitVec 64) (qOfl qIn qOut qErr qFile : Dfrac)
    (lock : BitVec 32) (rpos wpos : BitVec 64)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86MiscPlacement pl)
    (hNe : stderrFileAddr ≠ 0#64) (hLock : lock.msb = true) :
    FnSpecAt cfg (pl.atomAddr stdio_exitAtomId) (stdioExitCodeBundle pl)
      (stdioExitStderrUnbufferedFnSpec (pl.symAddr "__libc") (pl.atomAddr ofl_headAtomId)
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        stderrFileAddr qOfl qIn qOut qErr qFile lock rpos wpos) :=
  stdio_exit_with_stderr_close qOfl qIn qOut qErr stderrFileAddr
    (UnbufferedFileFields stderrFileAddr qFile lock rpos wpos)
    (UnbufferedFileFields stderrFileAddr qFile lock rpos wpos)
    hprog hpl (close_file_unbuffered_fnSpecAt stderrFileAddr qFile lock rpos wpos hprog hNe hLock)

private theorem ptsTo_split_prefix {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) :
    X86.ptsTo addr q bs =
      (X86.ptsTo addr q (bs.take n) ∗ X86.ptsTo (addr + BitVec.ofNat 64 n) q (bs.drop n)) := by
  have happ : bs.take n ++ bs.drop n = bs := List.take_append_drop n bs
  have hlen1 : (bs.take n).length = n := List.length_take_of_le hn
  have hlenSum : (bs.take n).length + (bs.drop n).length ≤ 2 ^ 64 := by
    rw [← List.length_append, happ]; exact h264
  have h := X86.ptsTo_append (addr := addr) (q := q) (bs1 := bs.take n) (bs2 := bs.drop n) hlenSum
  rw [happ, hlen1] at h
  exact h

private theorem ptsTo_unbufferedFile_split {fileAddr : BitVec 64} {qFile : Dfrac} {fileBs : List (BitVec 8)}
    (hUnbuf : UnbufferedFileBytes fileBs) (h264 : fileBs.length ≤ 2 ^ 64) :
    let rpos := AsmCore.word64OfBytesLE fileBs 0x08
    let wpos := AsmCore.word64OfBytesLE fileBs 0x28
    let lock := AsmCore.word32OfBytesLE fileBs 0x8c
    ∃ R : X86.SepProp,
      X86.ptsTo fileAddr qFile fileBs = (UnbufferedFileFields fileAddr qFile lock rpos wpos ∗ R) := by
  intro rpos wpos lock
  rcases hUnbuf with ⟨hLen, hRpos, hWpos, _⟩
  have hS1 := ptsTo_split_prefix (addr := fileAddr) (q := qFile) (bs := fileBs) (n := 0x08) (by omega) h264
  have hS2 := ptsTo_split_prefix (addr := fileAddr + 0x08#64) (q := qFile) (bs := fileBs.drop 0x08) (n := 0x08) (by simp; omega) (by simp; omega)
  have hS3 := ptsTo_split_prefix (addr := fileAddr + 0x10#64) (q := qFile) (bs := fileBs.drop 0x10) (n := 0x08) (by simp; omega) (by simp; omega)
  have hS4 := ptsTo_split_prefix (addr := fileAddr + 0x18#64) (q := qFile) (bs := fileBs.drop 0x18) (n := 0x10) (by simp; omega) (by simp; omega)
  have hS5 := ptsTo_split_prefix (addr := fileAddr + 0x28#64) (q := qFile) (bs := fileBs.drop 0x28) (n := 0x08) (by simp; omega) (by simp; omega)
  have hS6 := ptsTo_split_prefix (addr := fileAddr + 0x30#64) (q := qFile) (bs := fileBs.drop 0x30) (n := 0x08) (by simp; omega) (by simp; omega)
  have hS7 := ptsTo_split_prefix (addr := fileAddr + 0x38#64) (q := qFile) (bs := fileBs.drop 0x38) (n := 0x08) (by simp; omega) (by simp; omega)
  have hS8 := ptsTo_split_prefix (addr := fileAddr + 0x40#64) (q := qFile) (bs := fileBs.drop 0x40) (n := 0x4c) (by simp; omega) (by simp; omega)
  have hS9 := ptsTo_split_prefix (addr := fileAddr + 0x8c#64) (q := qFile) (bs := fileBs.drop 0x8c) (n := 0x04) (by simp; omega) (by simp; omega)
  simp only [List.drop_drop, show (0x08 : Nat) + 0x08 = 0x10 from rfl,
    show (0x10 : Nat) + 0x08 = 0x18 from rfl, show (0x18 : Nat) + 0x10 = 0x28 from rfl,
    show (0x28 : Nat) + 0x08 = 0x30 from rfl, show (0x30 : Nat) + 0x08 = 0x38 from rfl,
    show (0x38 : Nat) + 0x08 = 0x40 from rfl, show (0x40 : Nat) + 0x4c = 0x8c from rfl,
    show (0x8c : Nat) + 0x04 = 0x90 from rfl, BitVec.add_assoc,
    show (0x08#64 : BitVec 64) + 0x08#64 = 0x10#64 from rfl,
    show (0x10#64 : BitVec 64) + 0x08#64 = 0x18#64 from rfl,
    show (0x18#64 : BitVec 64) + 0x10#64 = 0x28#64 from rfl,
    show (0x28#64 : BitVec 64) + 0x08#64 = 0x30#64 from rfl,
    show (0x30#64 : BitVec 64) + 0x08#64 = 0x38#64 from rfl,
    show (0x38#64 : BitVec 64) + 0x08#64 = 0x40#64 from rfl,
    show (0x40#64 : BitVec 64) + 0x4c#64 = 0x8c#64 from rfl,
    show (0x8c#64 : BitVec 64) + 0x04#64 = 0x90#64 from rfl] at hS1 hS2 hS3 hS4 hS5 hS6 hS7 hS8 hS9
  have hEq08 : (fileBs.drop 0x08).take 8 = AsmCore.leBytes64 rpos :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := fileBs) (off := 0x08) (by omega)).symm
  have hEq10 : (fileBs.drop 0x10).take 8 = AsmCore.leBytes64 rpos := hRpos.symm.trans hEq08
  have hEq28 : (fileBs.drop 0x28).take 8 = AsmCore.leBytes64 wpos :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := fileBs) (off := 0x28) (by omega)).symm
  have hEq38 : (fileBs.drop 0x38).take 8 = AsmCore.leBytes64 wpos := hWpos.symm.trans hEq28
  have hEq8c : (fileBs.drop 0x8c).take 4 = AsmCore.leBytes32 lock :=
    (AtomSep.Pure.leBytes32_word32OfBytesLE (xs := fileBs) (off := 0x8c) (by omega)).symm
  refine ⟨X86.ptsTo fileAddr qFile (fileBs.take 0x08) ∗
    X86.ptsTo (fileAddr + 0x18#64) qFile ((fileBs.drop 0x18).take 0x10) ∗
    X86.ptsTo (fileAddr + 0x30#64) qFile ((fileBs.drop 0x30).take 0x08) ∗
    X86.ptsTo (fileAddr + 0x40#64) qFile ((fileBs.drop 0x40).take 0x4c) ∗
    X86.ptsTo (fileAddr + 0x90#64) qFile (fileBs.drop 0x90), ?_⟩
  rw [hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hEq08, hEq10, hEq28, hEq38, hEq8c]
  dsimp only [UnbufferedFileFields, X86.ptsToU64, X86.ptsToU32]
  exact X86.Entails.antisymm (by sep_perm) (by sep_perm)

/-- Verified `__stdio_exit()` (`stdio_exitAtom`) when `ofl_head = 0`, `*__stdin_used = 0`,
    `*__stdout_used = 0`, and `*__stderr_used = stderrFileAddr` points to a raw byte buffer
    `fileBs` satisfying `UnbufferedFileBytes fileBs` (such as `RWDataAtomInit stderr_FILEAtom pl`). -/
theorem stdio_exit_stderr_unbuffered_bytes_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement}
    (stderrFileAddr : BitVec 64) (qOfl qIn qOut qErr qFile : Dfrac) (fileBs : List (BitVec 8))
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86MiscPlacement pl)
    (hNe : stderrFileAddr ≠ 0#64) (hUnbuf : UnbufferedFileBytes fileBs) :
    FnSpecAt cfg (pl.atomAddr stdio_exitAtomId) (stdioExitCodeBundle pl)
      (stdioExitStderrUnbufferedBytesFnSpec (pl.symAddr "__libc") (pl.atomAddr ofl_headAtomId)
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        stderrFileAddr qOfl qIn qOut qErr qFile fileBs) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [stdioExitStderrUnbufferedBytesFnSpec] at hcap ⊢
  refine X86.Reaches.mono_pre
    (P' := ⌜fileBs.length ≤ 2 ^ 64⌝ ∗ _)
    (by
      have hlen := X86.extract_pers (X86.ptsTo_length_le stderrFileAddr qFile fileBs)
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo stderrFileAddr qFile fileBs ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hlen) ?_
      sep_perm) ?_
  refine X86.reaches_pure_elim fun h264 => ?_
  obtain ⟨R, hSplit⟩ := ptsTo_unbufferedFile_split (fileAddr := stderrFileAddr) (qFile := qFile) hUnbuf h264
  have hBase := stdio_exit_stderr_unbuffered_fnSpecAt (cfg := cfg) (pl := pl) stderrFileAddr
    qOfl qIn qOut qErr qFile (AsmCore.word32OfBytesLE fileBs 0x8c)
    (AsmCore.word64OfBytesLE fileBs 0x08) (AsmCore.word64OfBytesLE fileBs 0x28)
    hprog hpl hNe hUnbuf.2.2.2 rb retAddr cap halign hdf (by dsimp only [stdioExitStderrUnbufferedFnSpec]; exact hcap)
  dsimp only [stdioExitStderrUnbufferedFnSpec] at hBase
  refine X86.Reaches.conseq (by rw [hSplit]; sep_perm) (fun pc' => ?_) (X86.Reaches.frame R hBase)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun rbOut => ?_
  rw [hSplit]; sep_perm

end

end VerifiedLibraries.MuslRustX86
