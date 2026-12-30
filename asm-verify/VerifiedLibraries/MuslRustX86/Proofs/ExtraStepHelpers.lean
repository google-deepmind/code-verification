/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Additional x86-64 Stepping Helpers (`VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers`)

Single-instruction `X86.Reaches` stepping rules supplementing `StepHelpers` for
`VmOps`, `IoOracles`, `MemOps`, `Signals`, and `Sigaction`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.Lowering ProofLib.X86.ABI
open scoped X86.SepNotation

private theorem elim_agreeExcept_zero_extra {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbF⌝ ∗ regsOwn rbF) ∗ Q) ⊢
      (P ∗ regsOwn rb ∗ Q) :=
  sepConj_mono_right _ (sepConj_mono_left _ (sepExists_elim fun _ =>
    pure_sepConj_elim_left fun hag => by rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact Entails.rfl))

private theorem bv64_and_mask64_extra (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

private theorem le_pow64_of_le16_extra {n : Nat} (h : n ≤ 16) : n ≤ 2 ^ 64 :=
  Nat.le_trans h (by decide)

private theorem readReg8_lowOfReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg64) :
    s.readReg8 (Reg8.lowOfReg64 r) = (s.readReg64 r).truncate 8 := by
  have hto : (Reg8.lowOfReg64 r).toReg64 = r := by cases r <;> rfl
  have hhi : (Reg8.lowOfReg64 r).isHigh = false := by cases r <;> rfl
  unfold CpuState.readReg8 CpuState.readReg64
  rw [hto, hhi]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-! ## 1. ALU, Shift, LEA, & Flag Stepping Rules -/

theorem step_lea_sib1 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.lea .Q64 dst { base := some base, index := some (idx, .s1), disp := disp }, bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (rb.readReg64 base + (rb.readReg64 idx <<< 0) + disp))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, Scale.shift, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_sub_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length)) :
    let res := rb.readReg64 dst - rb.readReg64 src
    let rf := (computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 dst res).setRFlags rf)) := by
  intro res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1 = res := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64_extra, res]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 dst (computeSub .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1).setRFlags
    (computeSub .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).2).setRip
      (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 dst res).setRFlags rf)
  rw [hres]; rfl

theorem step_add_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length)) :
    let res := rb.readReg64 dst + rb.readReg64 src
    let rf := (computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 dst res).setRFlags rf)) := by
  intro res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1 = res := by
    unfold computeAdd opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, bv64_and_mask64_extra, res]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 dst (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).1).setRFlags
    (computeAdd .Q64 (s.readReg64 dst) (s.readReg64 src) false s.rflags.df).2).setRip
      (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 dst res).setRFlags rf)
  rw [hres]; rfl

theorem step_test_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .D32 (.reg r) (.imm imm), bs.length)) :
    let v := (((rb.readReg64 r).truncate 32).zeroExtend 64 &&& (imm &&& opSizeMask .D32)) &&& opSizeMask .D32
    let rf := (computeLogicFlags .D32 v rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro v rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg r) (.imm imm), bs.length)) :
    let v := (((rb.readReg64 r).truncate 8).zeroExtend 64 &&& (imm &&& opSizeMask .B8)) &&& opSizeMask .B8
    let rf := (computeLogicFlags .B8 v rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro v rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize]
  rw [readReg8_lowOfReg64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.reg r) (.imm imm), bs.length)) :
    let lhs := ((rb.readReg64 r).truncate 32).zeroExtend 64
    let rhs := imm &&& opSizeMask .D32
    let rf := (computeSub .D32 lhs rhs false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf)) := by
  intro lhs rhs rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_reg16_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .W16 (.reg r) (.imm imm), bs.length)) :
    let lhs := ((rb.readReg64 r).truncate 16).zeroExtend 64
    let rhs := imm &&& opSizeMask .W16
    let rf := (computeSub .W16 lhs rhs false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf)) := by
  intro lhs rhs rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.reg r) (.imm imm), bs.length)) :
    let lhs := ((rb.readReg64 r).truncate 8).zeroExtend 64
    let rhs := imm &&& opSizeMask .B8
    let rf := (computeSub .B8 lhs rhs false rb.rflags.df).2
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.setRFlags rf)) := by
  intro lhs rhs rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize]
  rw [readReg8_lowOfReg64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_reg16_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .W16 (.reg r) (.reg r), bs.length)) :
    let v := (((rb.readReg64 r).truncate 16).zeroExtend 64 &&&
      ((rb.readReg64 r).truncate 16).zeroExtend 64) &&& opSizeMask .W16
    let rf := (computeLogicFlags .W16 v rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro v rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand, CpuState.readRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_or_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .or .D32 (.reg r) (.imm imm), bs.length)) :
    let res := (((rb.readReg64 r).truncate 32).zeroExtend 64 ||| (imm &&& opSizeMask .D32)) &&& opSizeMask .D32
    let rf := (computeLogicFlags .D32 res rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r ((res.truncate 32).zeroExtend 64)).setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro res rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_and_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .D32 (.reg r) (.imm imm), bs.length)) :
    let res := (((rb.readReg64 r).truncate 32).zeroExtend 64 &&& (imm &&& opSizeMask .D32)) &&& opSizeMask .D32
    let rf := (computeLogicFlags .D32 res rb.rflags.df).1
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            ((rb.writeReg64 r ((res.truncate 32).zeroExtend 64)).setRFlags rf) rb'⌝ ∗
          regsOwn rb') := by
  intro res rf
  refine Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_shr_reg64_imm {cfg : RunCfg} {pc : BitVec 64} {cnt : BitVec 8} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hcnt_pos : 1 ≤ cnt.toNat) (hcnt_lt : cnt.toNat < 64)
    (hdec : X86.decode bs = some (.shift .shr .Q64 (.reg r) (.imm cnt), bs.length)) :
    let res := (rb.readReg64 r) >>> cnt.toNat
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜(∀ r', rb'.readReg64 r' = (rb.writeReg64 r res).readReg64 r') ∧
            rb'.rflags.df = rb.rflags.df⌝ ∗
          regsOwn rb') := by
  intro res
  let c := cnt.toNat
  let cf := (rb.readReg64 r).getLsbD (c - 1)
  let of := if c == 1 then (rb.readReg64 r).getLsbD 63 else false
  let rf : RFlags :=
    { cf, pf := parity8 (res.truncate 8), af := false,
      zf := res == 0#64, sf := res.getLsbD 63, of, df := rb.rflags.df }
  let uf : RFlagsMask := { cf := false, af := true, of := c != 1 }
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.step_pure (nextPc := pc + BitVec.ofNat 64 bs.length)
      (rb' := (rb.writeReg64 r res).setRFlags rf)
      (ug := 0#16) (uf := uf)
      hext hpos hle15 hdec fun s hrun hrip hrb => ?_)
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => pure_sepConj_elim_left fun hag => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_left _ (pure_intro ?_))
    refine ⟨fun r' => (hag.1 r' (by cases r' <;> decide)).symm, hag.2.2.1.2.2.2.2.2.2.symm⟩
  · subst hrb; subst hrip
    have hc : cnt.toNat &&& 63 = c := by
      have : (63 : Nat) = 2 ^ 6 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hcnt_lt]
    have hc0 : (c == 0) = false := by
      simp [c]; omega
    have hcge : ¬ (c ≥ 64) := by omega
    have hcle : c ≤ 64 := by omega
    have hq64 : (OpSize.Q64 == OpSize.Q64) = true := rfl
    have hres : X86.execInstPure (.shift .shr .Q64 (.reg r) (.imm cnt)) bs.length s =
        { state := ((s.writeReg64 r res).setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)
          undefFlags := uf } := by
      dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, readShiftCount,
        writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits]
      simp only [hq64, ↓reduceIte, hc, hc0, Bool.false_eq_true, hcge, hcle]
      rfl
    dsimp only; rw [hres]
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_dec_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .dec .Q64 (.reg r), bs.length)) :
    let res := rb.readReg64 r - 1#64
    let rf := { (computeSub .Q64 (rb.readReg64 r) 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres : (computeSub .Q64 (s.readReg64 r) 1#64 false s.rflags.df).1 = res := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, bv64_and_mask64_extra, res]; rfl
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg64 r (computeSub .Q64 (s.readReg64 r) 1#64 false s.rflags.df).1).setRFlags
    { (computeSub .Q64 (s.readReg64 r) 1#64 false s.rflags.df).2 with cf := s.rflags.cf }).setRip
      (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres]; rfl

theorem step_dec_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .dec .D32 (.reg r), bs.length)) :
    let v32 := (rb.readReg64 r).truncate 32
    let res := (v32 - 1#32).zeroExtend 64
    let rf := { (computeSub .D32 (v32.zeroExtend 64) 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn ((rb.writeReg64 r res).setRFlags rf)) := by
  intro v32 res rf
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hres32 : ((computeSub .D32 (v32.zeroExtend 64) 1#64 false s.rflags.df).1).truncate 32 = v32 - 1#32 := by
    unfold computeSub opSizeMask
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    have hm1 : (1#64 &&& 0xffffffff#64 : BitVec 64) = 1#64 := rfl
    have hmv : v32.zeroExtend 64 &&& 0xffffffff#64 = v32.zeroExtend 64 := by
      have hmask : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
      rw [hmask]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      change (BitVec.setWidth 64 v32 &&& BitVec.setWidth 64 (BitVec.allOnes 32)).getLsbD i =
        (BitVec.setWidth 64 v32).getLsbD i
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi,
        decide_true, Bool.true_and]
      by_cases h32 : i < 32
      · simp [h32]
      · have hlt : v32.getLsbD i = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v32.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h32, hlt]
    rw [hm1, hmv]
    have htr : ∀ x : BitVec 64, (x &&& 0xffffffff#64).truncate 32 = x.truncate 32 := by
      intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hmask : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
      change (BitVec.setWidth 32 (x &&& 0xffffffff#64)).getLsbD i = (BitVec.setWidth 32 x).getLsbD i
      rw [hmask, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hi, show i < 64 by omega]
    rw [htr]; bv_omega
  dsimp only [execInstPure, execInstWithSvc, evalUnary, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change X86Regs.ofState (((s.writeReg32 r (((computeSub .D32 (v32.zeroExtend 64) 1#64 false s.rflags.df).1).truncate 32)).setRFlags
    { (computeSub .D32 (v32.zeroExtend 64) 1#64 false s.rflags.df).2 with cf := s.rflags.cf }).setRip
      (s.rip + BitVec.ofNat 64 bs.length)) =
    (((X86Regs.ofState s).writeReg64 r res).setRFlags rf)
  rw [hres32]; rfl

theorem step_cld {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    Reaches cfg pc (codeAt pc [0xfc#8] ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 1#64⌝ ∗ regsOwn (rb.setRFlags { rb.rflags with df := false })) := by
  refine Reaches.step_pure_det (inst := .cld) hext (by decide) (by decide) (by decide) fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_std {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) :
    Reaches cfg pc (codeAt pc [0xfd#8] ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 1#64⌝ ∗ regsOwn (rb.setRFlags { rb.rflags with df := true })) := by
  refine Reaches.step_pure_det (inst := .std) hext (by decide) (by decide) (by decide) fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmovcc_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.reg src), bs.length)) :
    let rb' := if evalCond cc rb.rflags then rb.writeReg64 dst (rb.readReg64 src) else rb
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb') := by
  intro rb'
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, CpuState.writeRegSize]
  by_cases hc : evalCond cc s.rflags
  · simp only [hc, ↓reduceIte, rb', X86Regs.ofState]; exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hq : (OpSize.Q64 == OpSize.D32) = false := rfl
    simp only [hc, hq, Bool.false_eq_true, ↓reduceIte, rb', X86Regs.ofState]
    exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movzx_reg64_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .Q64 .B8 dst (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 8).zeroExtend 64))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, CpuState.writeRegSize]
  rw [readReg8_lowOfReg64]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_movzx_reg32_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.reg src), bs.length)) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (((rb.readReg64 src).truncate 8).zeroExtend 64))) := by
  refine Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize, CpuState.writeRegSize]
  rw [readReg8_lowOfReg64]
  refine ⟨hrun, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have htr : ((((s.readReg64 src).truncate 8).zeroExtend 64).truncate 32).zeroExtend 64 =
      ((s.readReg64 src).truncate 8).zeroExtend 64 := by bv_omega
  change (X86Regs.ofState s).writeReg64 dst
      (((((s.readReg64 src).truncate 8).zeroExtend 64).truncate 32).zeroExtend 64) = _
  rw [htr]; rfl

/-! ## 2. Memory Load & Store Stepping Rules -/

theorem step_mov_mem32_reg32_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let vNew := (rb.readReg64 src).truncate 32
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 4)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU32 addr .full vNew) := by
  intro addr vNew
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_extra)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes32 vNew)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrb; subst hrip
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vNew))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
      writeRmOperand, evalAddr, evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcw4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hcw4
    rw [hcw4', mem_write32_eq_writeBytes]
    have htr : ((s.readReg32 src).zeroExtend 64).truncate 32 = vNew := truncate32_zeroExtend64 _
    rw [htr]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vNew).length ≤ 2 ^ 64 :=
    le_pow64_of_le16_extra (by rw [AtomSep.Pure.leBytes32_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem32_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    let vNew := imm.truncate 32
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 4)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU32 addr .full vNew) := by
  intro addr vNew
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_extra)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes32 vNew)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrb; subst hrip
  have hcw4 : s.mem.canWrite addr 4 = true := hcw
  have hres : X86.execInstPure (.mov .D32 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes32 vNew))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hcw4' : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hcw4
    rw [hcw4', mem_write32_eq_writeBytes]
    have htr : (imm &&& 0xffffffff#64).truncate 32 = vNew := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hmask : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
      change (BitVec.setWidth 32 (imm &&& 0xffffffff#64)).getLsbD i = (BitVec.setWidth 32 imm).getLsbD i
      rw [hmask, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hi, show i < 64 by omega]
    rw [htr]; rfl
  dsimp only; rw [hres]
  have hlen4 : (AsmCore.leBytes32 vNew).length ≤ 2 ^ 64 :=
    le_pow64_of_le16_extra (by rw [AtomSep.Pure.leBytes32_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen4,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen4 hout,
    rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU64 addr .full imm) := by
  intro addr
  refine Reaches.mono_post (fun _ => elim_agreeExcept_zero_extra)
    (Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrb; subst hrip
  have hcw8 : s.mem.canWrite addr 8 = true := hcw
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, baseDispAddr, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_and_mask64_extra]
    have hcw8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcw8
    rw [hcw8', mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 :=
    le_pow64_of_le16_extra (by rw [AtomSep.Pure.leBytes64_length]; decide)
  exact ⟨hrun, rfl, rfl, fun a => mem_writeBytes_perm _ _ _ a,
    fun a => mem_writeBytes_anon _ _ _ a,
    mem_writeBytes_in _ _ _ hlen8,
    fun a hout => mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Flag & BitVec Lemmas -/

theorem evalCond_jne_logicFlags {sz : OpSize} {v : BitVec 64} {df : Bool} :
    evalCond .ne (computeLogicFlags sz v df).1 = decide ((v &&& opSizeMask sz) ≠ 0#64) := by
  unfold evalCond computeLogicFlags
  cases h : decide ((v &&& opSizeMask sz) = 0#64) <;> simp_all

theorem evalCond_jne_subFlags {sz : OpSize} {a b : BitVec 64} {df : Bool} :
    evalCond .ne (computeSub sz a b false df).2 =
      decide (((a &&& opSizeMask sz) - (b &&& opSizeMask sz)) &&& opSizeMask sz ≠ 0#64) := by
  unfold evalCond computeSub
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  cases h : decide ((((a &&& opSizeMask sz) - (b &&& opSizeMask sz)) &&& opSizeMask sz) = 0#64) <;>
    simp_all

end VerifiedLibraries.MuslRustX86.Helpers

end
