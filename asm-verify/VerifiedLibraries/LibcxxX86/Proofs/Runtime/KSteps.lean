/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.AtomSteps

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers

/-!
# Compact Continuation-Passing x86-64 Step Combinators (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps`)

Single-step rules for `reg8`/SIB/ALU instructions plus zero-`letFun` continuation combinators
(`k_*`) over `codeAtomRealizesSlice`, collapsing multi-line `codeAt`/`step_seq`/`bv64_add_ofNat`
boilerplate into one-line steps for both zero-relocation `<__tree>` and relocated `std::string` proofs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open AsmCore.Process X86 X86.Obj X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86.Helpers VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

public section

/-! ## 1. Additional Single-Step Instruction Rules -/

private theorem bv64_and_opSizeMask64 (x : BitVec 64) : x &&& opSizeMask .Q64 = x := by
  change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes

private theorem bv8_and_opSizeMask8 (x : BitVec 64) :
    (x &&& opSizeMask .B8) &&& opSizeMask .B8 = x &&& opSizeMask .B8 := by
  rw [BitVec.and_assoc, BitVec.and_self]

private theorem bv8_setWidth_and_opSizeMask8 (a : BitVec 8) :
    BitVec.setWidth 64 a &&& opSizeMask .B8 = BitVec.setWidth 64 a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  simp [opSizeMask, BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega)]
  have h255 : (255 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

private theorem bv8_and_setWidth_mask8 (a b : BitVec 8) :
    (BitVec.setWidth 64 a &&& BitVec.setWidth 64 b) &&& opSizeMask .B8 =
      BitVec.setWidth 64 a &&& BitVec.setWidth 64 b := by
  rw [BitVec.and_assoc, bv8_setWidth_and_opSizeMask8]

theorem step_mov_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.reg8 dst) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg8 dst ((imm &&& opSizeMask .B8).truncate 8))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, EvalResult.pure, readOperand, writeRmOperand,
      X86Regs.ofState, X86Regs.writeReg8, CpuState.writeReg8, CpuState.setRip]

theorem step_setcc_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {dst : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.setcc cc (.reg8 dst), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg8 dst (if evalCond cc rb.rflags then 1#8 else 0#8))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have htr : (if evalCond cc s.rflags then 1#64 else 0#64).truncate 8 =
        (if evalCond cc s.rflags then 1#8 else 0#8) := by cases evalCond cc s.rflags <;> decide
    simp only [execInstPure, execInstWithSvc, EvalResult.pure, writeRmOperand, htr,
      X86Regs.ofState, X86Regs.writeReg8, CpuState.writeReg8, CpuState.setRip]
    rfl

theorem step_test_reg8_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {a b : Reg8} {rb : X86Regs} {va vb : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 a) (.reg8 b), bs.length))
    (ha : rb.readReg8 a = va) (hb : rb.readReg8 b = vb) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            { rb with rflags := (computeLogicFlags .B8 (va.zeroExtend 64 &&& vb.zeroExtend 64) rb.rflags.df).1 }
            rbFinal⌝ ∗
          X86.regsOwn rbFinal) :=
  X86.Reaches.step_pure hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsa : s.readReg8 a = va := by simpa [X86Regs.readReg8, X86Regs.ofState, CpuState.readReg8] using ha
    have hsb : s.readReg8 b = vb := by simpa [X86Regs.readReg8, X86Regs.ofState, CpuState.readReg8] using hb
    simp [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
      hsa, hsb, X86Regs.ofState, CpuState.setRFlags, CpuState.setRip, bv8_and_setWidth_mask8]

theorem step_test_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {a : Reg8} {rb : X86Regs} {va : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 a) (.imm imm), bs.length))
    (ha : rb.readReg8 a = va) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            { rb with rflags := (computeLogicFlags .B8 (va.zeroExtend 64 &&& (imm &&& opSizeMask .B8)) rb.rflags.df).1 }
            rbFinal⌝ ∗
          X86.regsOwn rbFinal) :=
  X86.Reaches.step_pure hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsa : s.readReg8 a = va := by simpa [X86Regs.readReg8, X86Regs.ofState, CpuState.readReg8] using ha
    have hm : BitVec.setWidth 64 va &&& (imm &&& opSizeMask .B8) &&& opSizeMask .B8 =
        BitVec.setWidth 64 va &&& (imm &&& opSizeMask .B8) := by
      rw [BitVec.and_assoc, bv8_and_opSizeMask8]
    simp [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
      hsa, X86Regs.ofState, CpuState.setRFlags, CpuState.setRip, hm]

theorem step_mov_mem8_reg8_r8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : Reg8} {bOld : BitVec 8} {rb : X86Regs} {vb : BitVec 64} {vs : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some base, disp := disp }) (.reg8 src), bs.length))
    (hb : rb.readReg64 base = vb) (hs : rb.readReg8 src = vs) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) .full bOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) .full vs) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := vb + disp) (bs := bs)
      (inst := .mov .B8 (.mem { base := some base, disp := disp }) (.reg8 src))
      (rb := rb) (rb' := rb) (bsOld := [bOld]) (bsNew := [vs])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcan _ _ => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have hsb : s.readReg64 base = vb := by simpa [X86Regs.readReg64, X86Regs.ofState, CpuState.readReg64] using hb
    have hss : s.readReg8 src = vs := by simpa [X86Regs.readReg8, X86Regs.ofState, CpuState.readReg8] using hs
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = vb + disp := by
      simp [evalAddr, evalEffectiveOffset, hsb]
    have hcan1 : s.mem.canWrite (vb + disp) 1 = true := hcan
    have htr : (vs.zeroExtend 64).truncate 8 = vs := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, BitVec.zeroExtend, hi]
    have hwr : writeOpSize s.mem .B8 (vb + disp) (vs.zeroExtend 64) =
        some (s.mem.write8 (vb + disp) vs) := by
      simp [writeOpSize, OpSize.bytes, hcan1, htr]
    have hev : X86.execInstPure (.mov .B8 (.mem { base := some base, disp := disp }) (.reg8 src)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write8 (vb + disp) vs)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hss, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (vb + disp) vs
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_reg64_mem64_sib8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst baseR idxR : Reg64} {rb : X86Regs} {q : Dfrac} {v vb vi : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem { base := some baseR, index := some (idxR, .s8), disp := disp }), bs.length))
    (hb : rb.readReg64 baseR = vb) (hi : rb.readReg64 idxR = vi) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + (vi <<< 3) + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 (vb + (vi <<< 3) + disp) q v) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := vb + (vi <<< 3) + disp) (q := q) (bs := bs)
      (inst := .mov .Q64 (.reg dst) (.mem { base := some baseR, index := some (idxR, .s8), disp := disp }))
      (rb := rb) (rb' := rb.writeReg64 dst v) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have hsb : s.readReg64 baseR = vb := by simpa [X86Regs.readReg64, X86Regs.ofState, CpuState.readReg64] using hb
    have hsi : s.readReg64 idxR = vi := by simpa [X86Regs.readReg64, X86Regs.ofState, CpuState.readReg64] using hi
    have haddr : evalAddr s { base := some baseR, index := some (idxR, .s8), disp := disp } bs.length =
        vb + (vi <<< 3) + disp := by
      simp [evalAddr, evalEffectiveOffset, hsb, hsi, Scale.shift]
    have hcan8 : s.mem.canRead (vb + (vi <<< 3) + disp) 8 = true := hcan
    have hrd : readOpSize s.mem .Q64 (vb + (vi <<< 3) + disp) = some v := by
      simp [readOpSize, OpSize.bytes, hcan8, read64_of_leBytes (addr := vb + (vi <<< 3) + disp) hmem]
    have hev : X86.execInstPure (.mov .Q64 (.reg dst) (.mem { base := some baseR, index := some (idxR, .s8), disp := disp }))
        bs.length s = EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hrd, CpuState.writeRegSize]
    rw [hev]; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [EvalResult.pure, X86Regs.ofState, X86Regs.writeReg64, CpuState.writeReg64, CpuState.setRip]

theorem step_add_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs} {vd vs : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length))
    (hd : rb.readReg64 dst = vd) (hs : rb.readReg64 src = vs) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { (rb.writeReg64 dst (vd + vs)) with rflags := (computeAdd .Q64 vd vs false rb.rflags.df).2 }) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd : s.readReg64 dst = vd := by simpa [X86Regs.readReg64, X86Regs.ofState, CpuState.readReg64] using hd
    have hss : s.readReg64 src = vs := by simpa [X86Regs.readReg64, X86Regs.ofState, CpuState.readReg64] using hs
    have hval : (computeAdd .Q64 vd vs false s.rflags.df).1 = vd + vs := add64_compute_val vd vs s.rflags.df
    simp [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, hsd, hss, hval,
      X86Regs.ofState, X86Regs.writeReg64, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip]

theorem step_and_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {vd : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .Q64 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            { (rb.writeReg64 dst (vd &&& imm)) with rflags := (computeLogicFlags .Q64 (vd &&& imm) rb.rflags.df).1 }
            rbFinal⌝ ∗
          X86.regsOwn rbFinal) :=
  X86.Reaches.step_pure hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd : s.readReg64 dst = vd := by simpa [X86Regs.readReg64, X86Regs.ofState, CpuState.readReg64] using hd
    simp [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, hsd, bv64_and_opSizeMask64,
      X86Regs.ofState, X86Regs.writeReg64, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip]

theorem step_or_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {vd : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .or .Q64 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true }
            { (rb.writeReg64 dst (vd ||| imm)) with rflags := (computeLogicFlags .Q64 (vd ||| imm) rb.rflags.df).1 }
            rbFinal⌝ ∗
          X86.regsOwn rbFinal) :=
  X86.Reaches.step_pure hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd : s.readReg64 dst = vd := by simpa [X86Regs.readReg64, X86Regs.ofState, CpuState.readReg64] using hd
    simp [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, hsd, bv64_and_opSizeMask64,
      X86Regs.ofState, X86Regs.writeReg64, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip]

theorem step_movsx_reg32_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : Reg8} {rb : X86Regs} {vs : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsx .D32 .B8 dst (.reg8 src), bs.length))
    (hs : rb.readReg8 src = vs) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst ((vs.signExtend 32).zeroExtend 64))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hss : s.readReg8 src = vs := by simpa [X86Regs.readReg8, X86Regs.ofState, CpuState.readReg8] using hs
    have hsext : ((sext64 .B8 (vs.zeroExtend 64)).truncate 32).zeroExtend 64 =
        (vs.signExtend 32).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [sext64, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
      by_cases h32 : i < 32
      · by_cases h8 : i < 8 <;> simp [h32, h8]
      · simp [h32]
    simp [execInstPure, execInstWithSvc, EvalResult.pure, readRmOperand, hss,
      CpuState.writeRegSize, CpuState.writeReg32, hsext, X86Regs.ofState, X86Regs.writeReg64,
      CpuState.setRip]

/-! ## 2. Register & Flag Utility Lemmas -/

private theorem regFile_get_set_eq (rf : RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by
  have := readReg64_writeReg64_eq { regs := rf, xmms := default, rflags := default, mxcsr := 0#32 } r v
  exact this

private theorem regFile_get_set_ne (rf : RegFile) {r1 r2 : Reg64} (v : BitVec 64) (h : r1 ≠ r2) :
    (rf.set r1 v).get r2 = rf.get r2 :=
  readReg64_writeReg64_ne { regs := rf, xmms := default, rflags := default, mxcsr := 0#32 }
    (v := v) h

theorem readReg64_writeReg8_ne (rb : X86Regs) {r8 : Reg8} {r : Reg64} (b : BitVec 8)
    (h : r8.toReg64 ≠ r) : (rb.writeReg8 r8 b).readReg64 r = rb.readReg64 r := by
  simp only [X86Regs.readReg64, X86Regs.writeReg8]
  exact regFile_get_set_ne rb.regs _ h

theorem readReg64_writeReg8_lo_of_zero (rb : X86Regs) {r8 : Reg8} (hlo : r8.isHigh = false)
    (b : BitVec 8) (hz : rb.readReg64 r8.toReg64 = 0#64) :
    (rb.writeReg8 r8 b).readReg64 r8.toReg64 = b.zeroExtend 64 := by
  simp only [X86Regs.readReg64, X86Regs.writeReg8, hlo, Bool.false_eq_true, ↓reduceIte,
    regFile_get_set_eq]
  change (rb.readReg64 r8.toReg64 &&& 0xffffffffffffff00#64) ||| b.zeroExtend 64 = b.zeroExtend 64
  rw [hz]; simp

theorem readReg8_writeReg64_eq (rb : X86Regs) {r8 : Reg8} (hlo : r8.isHigh = false) (v : BitVec 64) :
    (rb.writeReg64 r8.toReg64 v).readReg8 r8 = v.truncate 8 := by
  simp only [X86Regs.readReg8, X86Regs.writeReg64, hlo, Bool.false_eq_true, ↓reduceIte,
    regFile_get_set_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, hi]

theorem readReg8_writeReg8_eq (rb : X86Regs) (r8 : Reg8) (b : BitVec 8) :
    (rb.writeReg8 r8 b).readReg8 r8 = b := by
  simp only [X86Regs.readReg8, X86Regs.writeReg8, regFile_get_set_eq]
  cases r8.isHigh
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmask : (0xffffffffffffff00#64 : BitVec 64).getLsbD i = false := by
      have : i < 8 := hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    rw [BitVec.getLsbD_eq_getElem (by omega)] at hmask
    simp [BitVec.zeroExtend, hi, show i < 64 by omega, hmask]
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmask : (0xffffffffffff00ff#64 : BitVec 64).getLsbD (8 + i) = false := by
      have : i < 8 := hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    rw [BitVec.getLsbD_eq_getElem (by omega)] at hmask
    simp [BitVec.zeroExtend, hi, show 8 + i < 64 by omega, show ¬ (8 + i < 8) by omega, hmask]

theorem readReg8_writeReg64_ne (rb : X86Regs) {r8 : Reg8} {r : Reg64} (v : BitVec 64)
    (h : r8.toReg64 ≠ r) : (rb.writeReg64 r v).readReg8 r8 = rb.readReg8 r8 := by
  simp only [X86Regs.readReg8, X86Regs.writeReg64, regFile_get_set_ne rb.regs v h.symm]

theorem readReg8_writeReg8_ne (rb : X86Regs) {r8 a : Reg8} (b : BitVec 8)
    (h : r8.toReg64 ≠ a.toReg64) : (rb.writeReg8 a b).readReg8 r8 = rb.readReg8 r8 := by
  simp only [X86Regs.readReg8, X86Regs.writeReg8, regFile_get_set_ne rb.regs _ h.symm]

theorem readReg8_mk_flags (rb : X86Regs) (fl : RFlags) (r8 : Reg8) :
    ({ rb with rflags := fl } : X86Regs).readReg8 r8 = rb.readReg8 r8 := rfl

theorem rflags_writeReg8 (rb : X86Regs) (r8 : Reg8) (b : BitVec 8) :
    (rb.writeReg8 r8 b).rflags = rb.rflags := rfl

theorem evalCond_e_logic8_self (b : BitVec 8) (df : Bool) :
    evalCond .e (computeLogicFlags .B8 (b.zeroExtend 64 &&& b.zeroExtend 64) df).1 = decide (b = 0#8) := by
  have hand : b.zeroExtend 64 &&& b.zeroExtend 64 = b.zeroExtend 64 := BitVec.and_self
  rw [hand, BitVec.zeroExtend]
  simp only [evalCond, computeLogicFlags, bv8_setWidth_and_opSizeMask8]
  by_cases h : b = 0#8
  · subst h; decide
  · have hne : BitVec.setWidth 64 b ≠ 0#64 := by
      intro hz; apply h; apply BitVec.eq_of_toNat_eq
      have hzn := congrArg BitVec.toNat hz
      have hb := b.isLt
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod] at hzn
      rw [Nat.mod_eq_of_lt (by omega)] at hzn; exact hzn
    simp [h, hne]

theorem evalCond_ne_logic8_self (b : BitVec 8) (df : Bool) :
    evalCond .ne (computeLogicFlags .B8 (b.zeroExtend 64 &&& b.zeroExtend 64) df).1 = decide (b ≠ 0#8) := by
  simp only [evalCond, decide_not]
  have h := evalCond_e_logic8_self b df
  simp only [evalCond] at h; rw [h]

theorem evalCond_e_sub8_1 (b : BitVec 8) (df : Bool) :
    evalCond .e (computeSub .B8 (b.zeroExtend 64) (1#64 &&& opSizeMask .B8) false df).2 = decide (b = 1#8) := by
  have hm : (1#64 &&& opSizeMask .B8) = (1#64 : BitVec 64) := by decide
  rw [hm]
  simp only [evalCond, computeSub, BitVec.zeroExtend, bv8_setWidth_and_opSizeMask8]
  cases h : decide (b = 1#8)
  · simp only [decide_eq_false_iff_not] at h
    have hne : ((BitVec.setWidth 64 b - 1#64) &&& opSizeMask .B8) ≠ 0#64 := by
      intro hz; apply h; apply BitVec.eq_of_toNat_eq
      have hzn := congrArg BitVec.toNat hz
      have hb := b.isLt
      simp only [opSizeMask, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hzn
      have h255 : (255 : Nat) % 2 ^ 64 = 2 ^ 8 - 1 := by decide
      rw [h255, Nat.and_two_pow_sub_one_eq_mod] at hzn
      change b.toNat = 1
      omega
    simp [hm, hne]
  · simp only [decide_eq_true_eq] at h; subst h; decide

theorem evalCond_ne_sub8_1 (b : BitVec 8) (df : Bool) :
    evalCond .ne (computeSub .B8 (b.zeroExtend 64) (1#64 &&& opSizeMask .B8) false df).2 = decide (b ≠ 1#8) := by
  simp only [evalCond, decide_not]
  have h := evalCond_e_sub8_1 b df
  simp only [evalCond] at h; rw [h]

/-! ## 3. Continuation-Passing Atom Step Combinators (`k_*`) -/

private theorem codeAt_slice_eq {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length)
    (hbs : (atom.bytes.drop off).take bs.length = bs) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) bs := by
  rw [← hbs]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

private theorem pc_add_eq (base : BitVec 64) (off len : Nat) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) :=
  bv64_add_ofNat base off len

theorem k_nop {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.nop, bs.length))
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs)
    (step_nop (cfg := cfg) (rb := rb) (hext _) hpos hle15 hdec) (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_mov_rr {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst src : Reg64} {vs : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length))
    (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst vs) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_mov_reg64_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (dst := dst) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  rw [hs] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_xor_r32_self {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {r : Reg64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg r) (.reg r), bs.length))
    (hk : ∀ rb' : X86Regs,
      X86Regs.agreeExcept 0#16 { af := true }
        { (rb.writeReg64 r 0#64) with rflags := (computeLogicFlags .D32 0#64 rb.rflags.df).1 } rb' →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb' ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine step_seq_af (codeAt_slice_eq hreal hno hoff hbs)
    (step_xor_reg32_self (cfg := cfg) (rb := rb) (hext _) hpos hle15 hdec) (by sep_perm) fun rb' hag => ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) (hk rb' hag)

theorem k_mov_r8_imm {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst : Reg8} {imm : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.reg8 dst) (.imm imm), bs.length))
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn (rb.writeReg8 dst ((imm &&& opSizeMask .B8).truncate 8)) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs)
    (step_mov_reg8_imm (cfg := cfg) (rb := rb) (hext _) hpos hle15 hdec) (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_mov_rm64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst baseR : Reg64} {disp v vb : BitVec 64} {q : Dfrac}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem { base := some baseR, disp := disp }), bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst v) ∗
        X86.ptsToU64 (vb + disp) q v ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + disp) q v ∗ F) Q := by
  have hst := step_mov_reg64_mem64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (dst := dst) (base := baseR) (rb := rb) (q := q) (v := v)
    (hext _) hpos hle15 hdec
  rw [hb] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_mov_rm64_0 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst baseR : Reg64} {v vb : BitVec 64} {q : Dfrac}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem { base := some baseR, disp := 0#64 }), bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst v) ∗
        X86.ptsToU64 vb q v ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 vb q v ∗ F) Q := by
  have hst := step_mov_reg64_mem64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := 0#64) (bs := bs) (dst := dst) (base := baseR) (rb := rb) (q := q) (v := v)
    (hext _) hpos hle15 hdec
  rw [hb, BitVec.add_zero] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_mov_rm64_sib8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst baseR idxR : Reg64} {v vb vi : BitVec 64} {q : Dfrac}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem { base := some baseR, index := some (idxR, .s8), disp := 0#64 }), bs.length))
    (hb : rb.readReg64 baseR = vb) (hi : rb.readReg64 idxR = vi)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst v) ∗
        X86.ptsToU64 (vb + (vi <<< 3)) q v ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + (vi <<< 3)) q v ∗ F) Q := by
  have hst := step_mov_reg64_mem64_sib8 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := 0#64) (bs := bs) (dst := dst) (baseR := baseR) (idxR := idxR) (rb := rb) (q := q)
    (v := v) (vb := vb) (vi := vi) (hext _) hpos hle15 hdec hb hi
  rw [BitVec.add_zero] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_mov_mr64 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR src : Reg64} {disp vb vs vOld : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some baseR, disp := disp }) (.reg src), bs.length))
    (hb : rb.readReg64 baseR = vb) (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + disp) .full vs ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + disp) .full vOld ∗ F) Q := by
  have hst := step_mov_mem64_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseR) (src := src) (rb := rb) (vOld := vOld)
    (hext _) hpos hle15 hdec
  rw [hb, hs] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_mov_mr64_0 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR src : Reg64} {vb vs vOld : BitVec 64}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some baseR, disp := 0#64 }) (.reg src), bs.length))
    (hb : rb.readReg64 baseR = vb) (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 vb .full vs ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 vb .full vOld ∗ F) Q := by
  have hst := step_mov_mem64_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := 0#64) (bs := bs) (base := baseR) (src := src) (rb := rb) (vOld := vOld)
    (hext _) hpos hle15 hdec
  rw [hb, hs, BitVec.add_zero] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_mov_m8_imm {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR : Reg64} {disp imm vb : BitVec 64} {bOld : BitVec 8}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some baseR, disp := disp }) (.imm imm), bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) .full (imm.truncate 8) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) .full bOld ∗ F) Q := by
  have hst := step_mov_mem8_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (imm := imm) (bs := bs) (base := baseR) (rb := rb) (bOld := bOld)
    (hext _) hpos hle15 hdec
  rw [hb] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_mov_m8_r8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR : Reg64} {src : Reg8} {disp vb : BitVec 64}
    {bOld bNew : BitVec 8} {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some baseR, disp := disp }) (.reg8 src), bs.length))
    (hb : rb.readReg64 baseR = vb) (hs : rb.readReg8 src = bNew)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) .full bNew ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) .full bOld ∗ F) Q := by
  have hst := step_mov_mem8_reg8_r8 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (base := baseR) (src := src) (rb := rb) (bOld := bOld)
    (vb := vb) (vs := bNew) (hext _) hpos hle15 hdec hb hs
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_movzx_r32_m8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {dst baseR : Reg64} {disp vb : BitVec 64} {q : Dfrac} {b : BitVec 8}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem { base := some baseR, disp := disp }), bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗
        X86.ptsToU8 (vb + disp) q b ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) q b ∗ F) Q := by
  have hst := step_movzx_reg32_mem8 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (dst := dst) (base := baseR) (rb := rb) (q := q) (b := b)
    (hext _) hpos hle15 hdec
  rw [hb] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_test_rr {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {r : Reg64} {v : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .Q64 (.reg r) (.reg r), bs.length))
    (hr : rb.readReg64 r = v)
    (hk : ∀ rb' : X86Regs,
      X86Regs.agreeExcept 0#16 { af := true }
        { rb with rflags := (computeLogicFlags .Q64 v rb.rflags.df).1 } rb' →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb' ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_test_reg64_self (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (r := r) (rb := rb) (hext _) hpos hle15 hdec
  rw [hr] at hst
  refine step_seq_af (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) fun rb' hag => ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) (hk rb' hag)

theorem k_test_r8_r8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {a : Reg8} {va : BitVec 8} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 a) (.reg8 a), bs.length))
    (ha : rb.readReg8 a = va)
    (hk : ∀ rb' : X86Regs,
      X86Regs.agreeExcept 0#16 { af := true }
        { rb with rflags := (computeLogicFlags .B8 (va.zeroExtend 64 &&& va.zeroExtend 64) rb.rflags.df).1 } rb' →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb' ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine step_seq_af (codeAt_slice_eq hreal hno hoff hbs)
    (step_test_reg8_reg8 (cfg := cfg) (rb := rb) (hext _) hpos hle15 hdec ha ha) (by sep_perm) fun rb' hag => ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) (hk rb' hag)

theorem k_cmp_rr {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {a b : Reg64} {va vb : BitVec 64} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg a) (.reg b), bs.length))
    (ha : rb.readReg64 a = va) (hb : rb.readReg64 b = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn { rb with rflags := (computeSub .Q64 va vb false rb.rflags.df).2 } ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs)
    (step_cmp_rr_clean (cfg := cfg) (rb := rb) (hext _) hpos hle15 hdec ha hb) (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_cmp_rm64_0 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {reg baseR : Reg64} {vr vb v : BitVec 64} {q : Dfrac} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg reg) (.mem { base := some baseR, disp := 0#64 }), bs.length))
    (hr : rb.readReg64 reg = vr) (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn { rb with rflags := (computeSub .Q64 vr v false rb.rflags.df).2 } ∗
        X86.ptsToU64 vb q v ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 vb q v ∗ F) Q := by
  have hst := step_cmp_rm64_clean (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := 0#64) (v := v) (bs := bs) (reg := reg) (base := baseR) (rb := rb) (q := q)
    (vr := vr) (vb := vb) (hext _) hpos hle15 hdec hr hb
  rw [BitVec.add_zero] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_cmp_m8_imm {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {baseR : Reg64} {disp imm vb : BitVec 64} {q : Dfrac} {b : BitVec 8}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.mem { base := some baseR, disp := disp }) (.imm imm), bs.length))
    (hb : rb.readReg64 baseR = vb)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn { rb with rflags := (computeSub .B8 (b.zeroExtend 64) (imm &&& opSizeMask .B8) false rb.rflags.df).2 } ∗
        X86.ptsToU8 (vb + disp) q b ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ X86.ptsToU8 (vb + disp) q b ∗ F) Q := by
  have hst := step_cmp_mem8_imm (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (imm := imm) (bs := bs) (base := baseR) (rb := rb) (q := q) (b := b)
    (hext _) hpos hle15 hdec
  rw [hb] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_cmov_rr {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {cc : CondCode} {dst src : Reg64} {vs : BitVec 64} {c : Bool}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.reg src), bs.length))
    (hc : evalCond cc rb.rflags = c) (hs : rb.readReg64 src = vs)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn (if c then rb.writeReg64 dst vs else rb) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_cmovcc_reg64_reg64 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (cc := cc) (dst := dst) (src := src) (rb := rb) (hext _) hpos hle15 hdec
  rw [hc, hs] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_setcc_r8 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {bs : List (BitVec 8)} {cc : CondCode} {dst : Reg8} {c : Bool}
    {rb : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.setcc cc (.reg8 dst), bs.length))
    (hc : evalCond cc rb.rflags = c)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗
        X86.regsOwn (rb.writeReg8 dst (if c then 1#8 else 0#8)) ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_setcc_reg8 (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (bs := bs) (cc := cc) (dst := dst) (rb := rb) (hext _) hpos hle15 hdec
  rw [hc] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_jmp {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off target : Nat} {disp : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpRel disp, bs.length))
    (htgt : BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length + disp = BitVec.ofNat 64 target)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 target)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs)
    (step_jmp_rel (cfg := cfg) (rb := rb) (hext _) hpos hle15 hdec) (by sep_perm) ?_
  have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length + disp =
      pl.atomAddr atom.id + BitVec.ofNat 64 target := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 off), htgt]
  rw [hpc]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_jcc_t {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off target : Nat} {disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length))
    (hc : evalCond cc rb.rflags = true)
    (htgt : BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length + disp = BitVec.ofNat 64 target)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 target)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_jcc_rel (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (cc := cc) (rb := rb) (hext _) hpos hle15 hdec
  rw [hc] at hst; simp only [↓reduceIte] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  have hpc : pl.atomAddr atom.id + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length + disp =
      pl.atomAddr atom.id + BitVec.ofNat 64 target := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 off), htgt]
  rw [hpc]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_jcc_f {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {rb : X86Regs}
    {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off bs.length = true)
    (hoff : off + bs.length ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take bs.length = bs)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jccRel cc disp, bs.length))
    (hc : evalCond cc rb.rflags = false)
    (hk : X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + bs.length))
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rb ∗ F) Q := by
  have hst := step_jcc_rel (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := disp) (bs := bs) (cc := cc) (rb := rb) (hext _) hpos hle15 hdec
  rw [hc] at hst; simp only [Bool.false_eq_true, ↓reduceIte] at hst
  refine step_seq (codeAt_slice_eq hreal hno hoff hbs) hst (by sep_perm) ?_
  rw [pc_add_eq]; exact X86.Reaches.mono_pre (by sep_perm) hk

theorem k_ret {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {rb rbPre : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {PostRes F : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off 1 = true)
    (hoff : off + 1 ≤ atom.bytes.length) (hbs : (atom.bytes.drop off).take 1 = [0xc3#8])
    (hrsp : rbPre.readReg64 .rsp = rb.readReg64 .rsp)
    (hpres : SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    (hpost : F ⊢ PostRes) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rbPre ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ F)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) := by
  have hc : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [0xc3#8] :=
    codeAt_slice_eq (bs := [0xc3#8]) hreal hno hoff hbs
  refine finish_ret_drop_r (rbPre := rbPre) (PostRes := PostRes) (Drop := X86.emp)
    (hext _) hc hrsp hpres ?_ X86.Entails.rfl
  exact X86.Entails.trans (by sep_perm : _ ⊢ ((X86.codeAt (pl.atomAddr atom.id) slice ∗
    X86.regsOwn rbPre ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
    X86.stackBytes (rb.readReg64 .rsp) cap ∗ F) ∗ X86.emp))
    (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hpost)))))

end

end VerifiedLibraries.LibcxxX86
