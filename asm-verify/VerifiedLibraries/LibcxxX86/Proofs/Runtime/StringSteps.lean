/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers

/-!
# Shared x86-64 Stepping & Call Helpers for `std::string` (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringSteps`)

Compact single-step, CPS (`ks_*`), relocation (`extract_plt32_5_any`, `extract_mov_edi_reloc32`),
SSE unaligned 16-byte move (`step_movups_load`, `step_movups_store_uninit`), and generic
non-returning throw-helper proof combinators shared across `StringCore`–`StringAssignExt`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace VerifiedLibraries.LibcxxX86.Helpers

open AtomSep (Dfrac)
open AsmCore.Process X86 X86.Obj X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86.Helpers
open scoped X86.SepNotation

public section

/-! ## 1. Low-Level Single-Step Extensions (`shrl`, `leal`, `movups`, uninit byte store, `mov $imm32, %edi`) -/

private theorem mem_write_ok {s : X86.State} {nextPc addr : BitVec 64}
    {rb' : X86Regs} {bs : List (BitVec 8)}
    (hrun : s.status = .Running) (hreg : X86Regs.ofState s = rb') (hlen : bs.length ≤ 2 ^ 64) :
    let res := EvalResult.pure ((s.setMem (s.mem.writeBytes addr bs)).setRip nextPc)
    res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
    (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
    (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
    (∀ (i : Nat) (hi : i < bs.length),
      res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) ∧
    (∀ a, ¬ (a - addr).toNat < bs.length → res.state.mem.cells a = s.mem.cells a) ∧
    res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
    res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none :=
  ⟨hrun, rfl, hreg, fun a => mem_writeBytes_perm s.mem addr bs a,
   fun a => mem_writeBytes_anon s.mem addr bs a,
   mem_writeBytes_in s.mem addr bs hlen,
   fun _ hout => mem_writeBytes_cells_out s.mem addr bs hlen hout,
   rfl, rfl, rfl, rfl, rfl⟩

private theorem elim_agree_zero {rb : X86Regs} {R : X86.SepProp} :
    (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗ X86.regsOwn rb') ∗ R ⊢
    X86.regsOwn rb ∗ R := by
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rb' => ?_
  rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl

private theorem trunc8_mask_ff (imm : BitVec 64) : (imm &&& opSizeMask .B8).truncate 8 = imm.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true,
    Bool.true_and, opSizeMask]
  have hm : (0xff#64 : BitVec 64).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat]; simp only [show i < 64 by omega, decide_true, Bool.true_and]
    have h2 : (0xff : Nat) = 2 ^ 8 - 1 := by decide
    rw [h2, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  rw [hm, Bool.and_true]

private theorem leBytes128_len (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := rfl

private theorem read128_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 128}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes128 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes128 v)[i]'hi) :
    m.read128 addr = v := by
  have hlo : m.read64 addr = v.extractLsb' 0 64 := by
    refine read64_of_leBytes fun i hi => ?_
    have hi16 : i < (AsmCore.leBytes128 v).length := by
      have : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := rfl; rw [leBytes128_len]; omega
    rw [h i hi16]; unfold AsmCore.leBytes128; exact List.getElem_append_left hi
  have hhi : m.read64 (addr + 8#64) = v.extractLsb' 64 64 := by
    refine read64_of_leBytes fun i hi => ?_
    have h8 : (AsmCore.leBytes64 (v.extractLsb' 64 64)).length = 8 := rfl
    have hi8 : i < 8 := by omega
    have hi16 : 8 + i < (AsmCore.leBytes128 v).length := by rw [leBytes128_len]; omega
    rw [bv64_add_ofNat, h (8 + i) hi16]
    have hge : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length ≤ 8 + i := by
      have : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := rfl; omega
    have hget : (AsmCore.leBytes128 v)[8 + i]'hi16 =
        (AsmCore.leBytes64 (v.extractLsb' 64 64))[(8 + i) - (AsmCore.leBytes64 (v.extractLsb' 0 64)).length]'(by
          have : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := rfl; omega) :=
      List.getElem_append_right hge
    rw [hget]; congr 1; change 8 + i - 8 = i; omega
  unfold AsmCore.Mem.read128; rw [hlo, hhi]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 64
  · simp [c0]
  · simp [c0, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

/-- `shrl $1, %r32` (zero-extends 32-bit right-shift by 1 to 64-bit register, AF undefined). -/
theorem step_shr_reg32_1 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {vd : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .D32 (.reg dst) .one, bs.length))
    (hd : rb.readReg64 dst = vd) :
    let a := (vd.truncate 32).zeroExtend 64
    let r := a >>> 1
    let fl : RFlags :=
      { cf := a.getLsbD 0, pf := parity8 (r.truncate 8), af := false,
        zf := r == 0#64, sf := r.getLsbD 31, of := a.getLsbD 31, df := rb.rflags.df }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb.writeReg64 dst ((r.truncate 32).zeroExtend 64) with rflags := fl } rb'⌝ ∗
          X86.regsOwn rb') := by
  intro a r fl
  refine X86.Reaches.step_pure (ug := 0#16) (uf := { af := true }) hext hpos hle15 hdec fun s hst hrip hrb => ?_
  subst hrip; subst hrb
  have hsd : s.regs.get dst = vd := hd
  have hsz : (OpSize.D32 == OpSize.Q64) = false := rfl
  simp [execInstPure, execInstWithSvc, evalShift, readShiftCount, readRmOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.readReg32,
    CpuState.writeRegSize, CpuState.writeReg32, hsd, hsz, a, r, fl, X86Regs.ofState, X86Regs.writeReg64,
    CpuState.setRFlags, CpuState.setRip, OpSize.bits, hst]

/-- `leal (%base, %idx, 1), %dst32` (32-bit LEA zero-extended to 64-bit `dst`). -/
theorem step_lea_reg32_sib1 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst baseR idxR : Reg64} {rb : X86Regs} {vb vi : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .D32 dst { base := some baseR, index := some (idxR, .s1), disp := disp }, bs.length))
    (hb : rb.readReg64 baseR = vb) (hi : rb.readReg64 idxR = vi) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (((vb + vi + disp).truncate 32).zeroExtend 64))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsb : s.regs.get baseR = vb := hb
    have hsi : s.regs.get idxR = vi := hi
    simp [execInstPure, execInstWithSvc, evalEffectiveOffset, Scale.shift, hsb, hsi,
      CpuState.readReg64, CpuState.writeRegSize, CpuState.writeReg32, X86Regs.ofState,
      X86Regs.writeReg64, CpuState.setRip, EvalResult.pure]

/-- `addl $imm, %dst32` (32-bit add with immediate, zero-extending to 64-bit). -/
theorem step_add_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {vd : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .D32 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd) :
    let a := (vd.truncate 32).zeroExtend 64
    let b := imm &&& opSizeMask .D32
    let addRes := computeAdd .D32 a b false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb.writeReg64 dst ((addRes.1.truncate 32).zeroExtend 64) with rflags := addRes.2 }) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd : s.regs.get dst = vd := hd
    simp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.readReg32, CpuState.writeRegSize,
      CpuState.writeReg32, hsd, X86Regs.ofState, X86Regs.writeReg64, CpuState.setRFlags,
      CpuState.setRip, ↓reduceIte]

/-- `andl $imm, %dst32` (32-bit and with immediate, zero-extending to 64-bit, AF undefined). -/
theorem step_and_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {vd : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .D32 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd) :
    let a := (vd.truncate 32).zeroExtend 64
    let b := imm &&& opSizeMask .D32
    let res := a &&& b
    let fl := (computeLogicFlags .D32 res rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true }
          { rb.writeReg64 dst ((res.truncate 32).zeroExtend 64) with rflags := fl } rb'⌝ ∗
          X86.regsOwn rb') :=
  X86.Reaches.step_pure (ug := 0#16) (uf := { af := true }) hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd : s.regs.get dst = vd := hd
    have hmask : (BitVec.zeroExtend 64 (BitVec.truncate 32 vd) &&& (imm &&& opSizeMask .D32)) &&& opSizeMask .D32 =
        BitVec.zeroExtend 64 (BitVec.truncate 32 vd) &&& (imm &&& opSizeMask .D32) := by
      rw [BitVec.and_assoc, BitVec.and_assoc, BitVec.and_self]
    simp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, writeRmOperand,
      CpuState.readRegSize, CpuState.readReg32, CpuState.writeRegSize,
      CpuState.writeReg32, hsd, hmask, X86Regs.ofState, X86Regs.writeReg64, CpuState.setRFlags,
      CpuState.setRip, ↓reduceIte]

/-- `cmpl $imm, %dst32` (32-bit compare with immediate). -/
theorem step_cmp_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {vd : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .D32 (.reg dst) (.imm imm), bs.length))
    (hd : rb.readReg64 dst = vd) :
    let a := (vd.truncate 32).zeroExtend 64
    let b := imm &&& opSizeMask .D32
    let fl := (computeSub .D32 a b false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn { rb with rflags := fl }) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsd : s.regs.get dst = vd := hd
    simp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
      CpuState.readRegSize, CpuState.readReg32, hsd, X86Regs.ofState,
      CpuState.setRFlags, CpuState.setRip, Bool.false_eq_true, ↓reduceIte]

/-- `movb $imm, disp(%base)` initializing a 1-byte `ptsToUninit` cell. -/
theorem step_mov_mem8_uninit_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 addr .full (imm.truncate 8)) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := [imm.truncate 8])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
    simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
  have hcan1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hcw
  have hwr : writeOpSize s.mem .B8 (s.readReg64 base + disp) (imm &&& opSizeMask .B8) =
      some (s.mem.write8 (s.readReg64 base + disp) (imm.truncate 8)) := by
    unfold writeOpSize; rw [trunc8_mask_ff]; simp [OpSize.bytes, hcan1]
  have hev : X86.execInstPure (.mov .B8 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + disp) (imm.truncate 8))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
  dsimp only; rw [hev]
  obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + disp) (imm.truncate 8)
  exact ⟨hrun, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- `movb %src8, disp(%base)` initializing a 1-byte `ptsToUninit` cell. -/
theorem step_mov_mem8_uninit_r8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : Reg8} {rb : X86Regs} {vs : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some base, disp := disp }) (.reg8 src), bs.length))
    (hs : rb.readReg8 src = vs) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 addr .full vs) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := [vs])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
    simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
  have hss : s.readReg8 src = vs := by simpa [X86Regs.readReg8, X86Regs.ofState, CpuState.readReg8] using hs
  have hcan1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hcw
  have htr : (vs.zeroExtend 64).truncate 8 = vs := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  have hwr : writeOpSize s.mem .B8 (s.readReg64 base + disp) (vs.zeroExtend 64) =
      some (s.mem.write8 (s.readReg64 base + disp) vs) := by
    unfold writeOpSize; rw [htr]; simp [OpSize.bytes, hcan1]
  have hev : X86.execInstPure (.mov .B8 (.mem { base := some base, disp := disp }) (.reg8 src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + disp) vs)).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hss, hwr]
  dsimp only; rw [hev]
  obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + disp) vs
  exact ⟨hrun, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- `movb $imm, (%base, %idx)` writing a byte at `base + idx` (overwriting `ptsToU8`). -/
theorem step_mov_mem8_sib1_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {baseR idxR : Reg64} {rb : X86Regs} {vOld : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some baseR, index := some (idxR, .s1), disp := disp }) (.imm imm), bs.length)) :
    let addr := rb.readReg64 baseR + rb.readReg64 idxR + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 addr .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 addr .full (imm.truncate 8)) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero)
    (X86.Reaches.step_mem_write_ptsTo (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsOld := [vOld]) (bsNew := [imm.truncate 8])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hrun hrip hrb hcw _ _ => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some baseR, index := some (idxR, .s1), disp := disp } bs.length =
      s.readReg64 baseR + s.readReg64 idxR + disp := by
    simp [evalAddr, evalEffectiveOffset, Scale.shift, CpuState.readReg64]
  have hcan1 : s.mem.canWrite (s.readReg64 baseR + s.readReg64 idxR + disp) 1 = true := hcw
  have hwr : writeOpSize s.mem .B8 (s.readReg64 baseR + s.readReg64 idxR + disp) (imm &&& opSizeMask .B8) =
      some (s.mem.write8 (s.readReg64 baseR + s.readReg64 idxR + disp) (imm.truncate 8)) := by
    unfold writeOpSize; rw [trunc8_mask_ff]; simp [OpSize.bytes, hcan1]
  have hev : X86.execInstPure (.mov .B8 (.mem { base := some baseR, index := some (idxR, .s1), disp := disp }) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 baseR + s.readReg64 idxR + disp) (imm.truncate 8))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
  dsimp only; rw [hev]
  obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 baseR + s.readReg64 idxR + disp) (imm.truncate 8)
  exact ⟨hrun, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- `movb $imm, (%base, %idx)` initializing a 1-byte `ptsToUninit` at `base + idx`. -/
theorem step_mov_mem8_sib1_uninit_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {baseR idxR : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some baseR, index := some (idxR, .s1), disp := disp }) (.imm imm), bs.length)) :
    let addr := rb.readReg64 baseR + rb.readReg64 idxR + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 addr .full (imm.truncate 8)) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := [imm.truncate 8])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some baseR, index := some (idxR, .s1), disp := disp } bs.length =
      s.readReg64 baseR + s.readReg64 idxR + disp := by
    simp [evalAddr, evalEffectiveOffset, Scale.shift, CpuState.readReg64]
  have hcan1 : s.mem.canWrite (s.readReg64 baseR + s.readReg64 idxR + disp) 1 = true := hcw
  have hwr : writeOpSize s.mem .B8 (s.readReg64 baseR + s.readReg64 idxR + disp) (imm &&& opSizeMask .B8) =
      some (s.mem.write8 (s.readReg64 baseR + s.readReg64 idxR + disp) (imm.truncate 8)) := by
    unfold writeOpSize; rw [trunc8_mask_ff]; simp [OpSize.bytes, hcan1]
  have hev : X86.execInstPure (.mov .B8 (.mem { base := some baseR, index := some (idxR, .s1), disp := disp }) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 baseR + s.readReg64 idxR + disp) (imm.truncate 8))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
  dsimp only; rw [hev]
  obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 baseR + s.readReg64 idxR + disp) (imm.truncate 8)
  exact ⟨hrun, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- Unaligned 128-bit SSE load (`movups (%base), %dst`) over arbitrary 16-byte `ptsToU128`. -/
theorem step_movups_load {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : XmmReg} {base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 128}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.xmm dst) (.mem { base := some base, disp := disp }), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU128 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeXmm dst v) ∗ X86.ptsToU128 addr q v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeXmm dst v) (q := q) (memBs := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hrun hrip hrb hcr hbytes => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
    simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
  have hr128 : s.mem.read128 (s.readReg64 base + disp) = v := read128_of_leBytes hbytes
  have hcr16 : s.mem.canRead (s.readReg64 base + disp) 16 = true := hcr
  have hres : X86.execInstPure (.sseMove128 .movups (.xmm dst) (.mem { base := some base, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeXmm dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    have hne : (SseMoveKind.movups == .movaps || SseMoveKind.movups == .movdqa) = false := rfl
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, readMem128]
    rw [haddr, hne, hcr16, hr128]; simp
  dsimp only; rw [hres]; refine ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unaligned 128-bit SSE store (`movups %src, (%base)`) initializing `ptsToUninit addr 16`. -/
theorem step_movups_store_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {src : XmmReg} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.sseMove128 .movups (.mem { base := some base, disp := disp }) (.xmm src), bs.length)) :
    let addr := rb.readReg64 base + disp
    let v := rb.readXmm src
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 16)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU128 addr .full v) := by
  intro addr v
  rw [← leBytes128_len v]
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right _ elim_agree_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hrun hrip hrb hcw => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
    simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
  have hcw16 : s.mem.canWrite (s.readReg64 base + disp) 16 = true := hcw
  have hres : X86.execInstPure (.sseMove128 .movups (.mem { base := some base, disp := disp }) (.xmm src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes (s.readReg64 base + disp) (AsmCore.leBytes128 (s.readXmm src)))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    have hne : (SseMoveKind.movups == .movaps || SseMoveKind.movups == .movdqa) = false := rfl
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128]
    rw [haddr, hne, hcw16, X86.mem_write128_eq_writeBytes]; simp
  dsimp only; rw [hres]; exact mem_write_ok hrun rfl (by rw [leBytes128_len]; decide)

/-! ## 2. Relocation Extraction (`R_X86_64_PLT32` strong/weak & `movl $imm32, %edi` with `R_X86_64_32`) -/

/-- Like `extract_plt32_5`, supporting both strong (`weak = false`) and defined weak (`weak = true`) targets. -/
theorem extract_plt32_5_any {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true) {off : Nat} {op : BitVec 8}
    {sym : String} {weak : Bool}
    (hnoOp : sliceHasNoReloc atom.relocs off 1 = true) (hbyteOp : (atom.bytes.drop off).take 1 = [op])
    (hoff : off + 5 ≤ atom.bytes.length)
    (hr : { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 } ∈ atom.relocs)
    (hnotTls : notTlsPaired atom.relocs { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 })
    (hdef : pl.isUndefWeakTarget (.sym sym weak) = false) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr atom.id) slice ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [op, b0, b1, b2, b3]) ∧
      (pl.atomAddr atom.id + BitVec.ofNat 64 off + 5#64) +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.symAddr sym := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = atom.bytes.length := hb.1
  have h264 : slice.length ≤ 2 ^ 64 := by have := hb.2.2; omega
  have hOpSlice : (slice.drop off).take 1 = [op] := by
    rw [codeAtomRealizesSlice_slice_eq hreal (sliceHasNoReloc_sound hnoOp), hbyteOp]
  have hrel := codeAtomRealizesSlice_pc32_plt32 hreal hr (Or.inr rfl) hnotTls
  have hlen4 : ((slice.drop (off + 1)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  rcases ht : (slice.drop (off + 1)).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · cases rest with
    | cons _ _ => simp [ht] at hlen4
    | nil =>
      have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = X86.Obj.word32OfBytesLE slice (off + 1) := by
        unfold X86.Obj.word32OfBytesLE
        have hget : ∀ k < 4, slice.getD (off + 1 + k) 0#8 = [b0, b1, b2, b3].getD k 0#8 := fun k hk => by
          have := congrArg (fun l => l.getD k 0#8) ht
          simpa [List.getD, List.getElem?_take, hk, List.getElem?_drop] using this
        have g0 := hget 0 (by omega); simp only [Nat.add_zero] at g0
        rw [g0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
      have htake5 : (slice.drop off).take 5 = [op, b0, b1, b2, b3] := by
        rw [show (5 : Nat) = 1 + 4 from rfl, List.take_add, List.drop_drop, hOpSlice, ht]; rfl
      refine ⟨b0, b1, b2, b3, codeAt_subslice_eq (by omega) h264 htake5, ?_⟩
      have haddr := hrel.2.2.2 (off + 5)
      simp only [LinkPlacement.codeTargetBase, hdef, Bool.false_eq_true, ↓reduceIte,
        LinkPlacement.targetBase] at haddr
      rw [show (-4 : Int) + (((off + 5 : Nat) : Int) - ((off + 1 : Nat) : Int)) = 0 by omega,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at haddr
      rw [hw, bv64_add_ofNat]; exact haddr

/-- Extracts `movl $imm32, %edi` (`[0xbf, b0, b1, b2, b3]`) at `off` regardless of the 32-bit reloc payload. -/
theorem extract_mov_edi_5 {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true) {off : Nat}
    (hnoOp : sliceHasNoReloc atom.relocs off 1 = true) (hbyteOp : (atom.bytes.drop off).take 1 = [0xbf#8])
    (hoff : off + 5 ≤ atom.bytes.length) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      X86.codeAt (pl.atomAddr atom.id) slice ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [0xbf#8, b0, b1, b2, b3] := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = atom.bytes.length := hb.1
  have h264 : slice.length ≤ 2 ^ 64 := by have := hb.2.2; omega
  have hOpSlice : (slice.drop off).take 1 = [0xbf#8] := by
    rw [codeAtomRealizesSlice_slice_eq hreal (sliceHasNoReloc_sound hnoOp), hbyteOp]
  have hlen4 : ((slice.drop (off + 1)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  rcases ht : (slice.drop (off + 1)).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · cases rest with
    | cons _ _ => simp [ht] at hlen4
    | nil =>
      have htake5 : (slice.drop off).take 5 = [0xbf#8, b0, b1, b2, b3] := by
        rw [show (5 : Nat) = 1 + 4 from rfl, List.take_add, List.drop_drop, hOpSlice, ht]; rfl
      exact ⟨b0, b1, b2, b3, codeAt_subslice_eq (by omega) h264 htake5⟩

/-! ## 3. Tail-Jump & Non-Returning Throw-Helper Combinators -/

/-- General tail-jump `jmp rel32` (`e9 ...`) at `off` into any `FnSpecAt` (strong or defined weak). -/
theorem tail_jmp_rel32_any {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {slice : List (BitVec 8)}
    {off : Nat} {sym : String} {weak : Bool} {calleeSpec : FnSpec}
    {rb rbOrig : X86Regs} {retAddr : BitVec 64} {cap : Nat} {F : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hnoOp : sliceHasNoReloc atom.relocs off 1 = true)
    (hbyteOp : (atom.bytes.drop off).take 1 = [0xe9#8])
    (hoff : off + 5 ≤ atom.bytes.length)
    (hr : { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 } ∈ atom.relocs)
    (hnotTls : notTlsPaired atom.relocs { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 })
    (hdef : pl.isUndefWeakTarget (.sym sym weak) = false)
    (hcc : calleeSpec.cc = sysv6Cc) (hlm : calleeSpec.lm = .erased) (htls : calleeSpec.tls = none)
    (hsp : X86.rspAlignedEntry (rb.readReg64 .rsp)) (hdf : rb.rflags.df = false)
    (hcap : calleeSpec.stackNeed ≤ cap)
    (hcallee : FnSpecAt cfg (pl.symAddr sym) ctx calleeSpec)
    (hrspEq : rb.readReg64 .rsp = rbOrig.readReg64 .rsp)
    (hpres : ∀ rb', SysvPreserved sysv6Cc rb rb' → SysvPreserved sysv6Cc rbOrig rb')
    (hpost : ∀ pc' rb',
      ⌜pc' = retAddr⌝ ∗ ⌜SysvPreserved sysv6Cc rbOrig rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rbOrig.readReg64 .rsp) cap ∗
        calleeSpec.spec.post (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rb') ∗ F ⊢
      post pc') :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
        X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗ X86.stackBytes (rbOrig.readReg64 .rsp) cap ∗
        calleeSpec.spec.pre (readCallConvArgs sysv6Cc rb) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, hc, htgt⟩ := extract_plt32_5_any hreal hnoOp hbyteOp hoff hr hnotTls hdef
  have hstep := step_jmp_rel (cfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe9#8, b0, b1, b2, b3]) (rb := rb) (hext _) (by simp) (by simp)
    (decode_jmpRel_5 b0 b1 b2 b3)
  have hlen5 : BitVec.ofNat 64 ([0xe9#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 := rfl
  rw [hlen5, htgt] at hstep
  refine step_bind hc hstep (by sep_perm) ?_
  have hrun := hcallee rb retAddr cap hsp hdf hcap
  rw [hcc, hlm, htls, hrspEq] at hrun
  dsimp only [tlsRes, x86V4Arch, x86V4ArchWith] at hrun
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) (X86.Reaches.frame F hrun)
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ (_ ∗ (X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id) slice)))
      (X86.sepConj_elim_left _ _)
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜pc' = retAddr⌝ ∗ ((∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rbOrig.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rbOrig.readReg64 .rsp) cap ∗
          calleeSpec.spec.post (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rb')) ∗ F))
      (X86.pure_sepConj_elim_left fun hpc => ?_)
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rb' => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ _)
      (X86.pure_sepConj_elim_left fun hp => ?_)
    exact X86.Entails.trans
      (X86.pure_sepConj_intro_left hpc (X86.pure_sepConj_intro_left (hpres rb' hp) (by sep_perm)))
      (hpost pc' rb')

/-- Non-returning `call rel32` (`e8 ...`) at `off` into any abort/throw callee (`post ⊢ ⌜False⌝`)
    when `rsp` is already 16-byte aligned (`rspAligned16`). -/
theorem call_noreturn_rel32 {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {slice : List (BitVec 8)}
    {off : Nat} {sym : String} {weak : Bool} {abortSpec : FnSpec} {abortPre : X86.SepProp}
    {rb : X86Regs} {cap : Nat} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hnoOp : sliceHasNoReloc atom.relocs off 1 = true)
    (hbyteOp : (atom.bytes.drop off).take 1 = [0xe8#8])
    (hoff : off + 5 ≤ atom.bytes.length)
    (hr : { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 } ∈ atom.relocs)
    (hnotTls : notTlsPaired atom.relocs { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 })
    (hdef : pl.isUndefWeakTarget (.sym sym weak) = false)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (halign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hrsp8 : 8 ≤ (rb.readReg64 .rsp).toNat) (hdf : rb.rflags.df = false)
    (hcap : abortSpec.stackNeed + 8 ≤ cap)
    (habort : FnSpecAt cfg (pl.symAddr sym) ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ abortPre ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, hc, htgt⟩ := extract_plt32_5_any hreal hnoOp hbyteOp hoff hr hnotTls hdef
  have hcall := FnSpecAt.call_rel (runCfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (ctx := ctx) (fnSpec := abortSpec) (rb := rb) (cap := cap)
    (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    (by rw [hcc]; exact rsp_not_in_sysv6Cc_argLocs) halign hrsp8 hdf hcap
    (by rw [show BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, htgt]; exact habort)
  rw [hlm, htls] at hcall
  dsimp only [tlsRes, x86V4Arch, x86V4ArchWith] at hcall
  refine X86.Reaches.conseq ?_ (fun _ => ?_) (X86.Reaches.frame F hcall)
  · refine X86.Entails.trans (X86.sepConj_mono_left _ hc) ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ abortPre ∗ (X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [0xe8#8, b0, b1, b2, b3] ∗
          ctx ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ F))
      (X86.Entails.trans (X86.sepConj_mono_left _ (hpre (readCallConvArgs abortSpec.cc rb))) (by sep_perm))
  · rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun _ => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rb' => ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ abortSpec.spec.post (readCallConvArgs abortSpec.cc rb) (readCallConvRets abortSpec.cc rb') ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (hpost _ _)) (X86.pure_sepConj_elim_left False.elim))

/-- Returning `call rel32` (`e8 ...`) at `off` into any SysV `FnSpecAt` (strong or defined weak),
    yielding `rb'` with `SysvPreserved sysv6Cc rbCall rb'` and `calleeSpec.spec.post`. -/
theorem call_rel32_any {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {slice : List (BitVec 8)}
    {off : Nat} {sym : String} {weak : Bool} {calleeSpec : FnSpec}
    {rb : X86Regs} {cap : Nat} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hnoOp : sliceHasNoReloc atom.relocs off 1 = true)
    (hbyteOp : (atom.bytes.drop off).take 1 = [0xe8#8])
    (hoff : off + 5 ≤ atom.bytes.length)
    (hr : { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 } ∈ atom.relocs)
    (hnotTls : notTlsPaired atom.relocs { offset := off + 1, kind := .plt32, target := .sym sym weak, addend := -4 })
    (hdef : pl.isUndefWeakTarget (.sym sym weak) = false)
    (hcc : calleeSpec.cc = sysv6Cc) (hlm : calleeSpec.lm = .erased) (htls : calleeSpec.tls = none)
    (halign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hrsp8 : 8 ≤ (rb.readReg64 .rsp).toNat) (hdf : rb.rflags.df = false)
    (hcap : calleeSpec.stackNeed + 8 ≤ cap)
    (hcallee : FnSpecAt cfg (pl.symAddr sym) ctx calleeSpec)
    (hk : ∀ rb' : X86Regs,
      rb'.readReg64 .rsp = rb.readReg64 .rsp →
      rb'.rflags.df = false →
      rb'.readReg64 .rbx = rb.readReg64 .rbx →
      rb'.readReg64 .rbp = rb.readReg64 .rbp →
      rb'.readReg64 .r12 = rb.readReg64 .r12 →
      rb'.readReg64 .r13 = rb.readReg64 .r13 →
      rb'.readReg64 .r14 = rb.readReg64 .r14 →
      rb'.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 5))
        (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb' ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          calleeSpec.spec.post (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rb') ∗ F) post) :
    X86.Reaches cfg (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        calleeSpec.spec.pre (readCallConvArgs sysv6Cc rb) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, hc, htgt⟩ := extract_plt32_5_any hreal hnoOp hbyteOp hoff hr hnotTls hdef
  have hcall := FnSpecAt.call_rel (runCfg := cfg) (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3]) (ctx := ctx) (fnSpec := calleeSpec) (rb := rb) (cap := cap)
    (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    (by rw [hcc]; exact rsp_not_in_sysv6Cc_argLocs) halign hrsp8 hdf hcap
    (by rw [show BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, htgt]; exact hcallee)
  rw [hcc, hlm, htls] at hcall
  dsimp only [tlsRes, x86V4Arch, x86V4ArchWith] at hcall
  have hdupC : X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [0xe8#8, b0, b1, b2, b3] :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hc)
  have hdupCtx : ctx ⊢ ctx ∗ ctx := X86.Entails.of_eq (X86.pers_dup ctx)
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono hdupC (X86.sepConj_mono hdupCtx X86.Entails.rfl)) (by sep_perm))
      (X86.Reaches.frame (X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ F) hcall))
    fun pc1 => ?_
  rw [X86.sepConj_assoc]; refine X86.reaches_pure_elim fun hpc1 => ?_
  rw [hpc1, show BitVec.ofNat 64 ([0xe8#8, b0, b1, b2, b3] : List (BitVec 8)).length = 5#64 from rfl, bv64_add_ofNat]
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
        SysvPreserved sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rb'⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨hrsp', hpres'⟩ => ?_)
  have hreg : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb'.readReg64 r = rb.readReg64 r := fun r hr => by
    have hloc : X86Loc.gpr r ∈ sysv6Cc.preservedLocs := by
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hval := hpres'.2.2 (.gpr r) hloc
    simp only [x86LocEnv, Val.int.injEq, heq_eq_eq, true_and] at hval
    have hne : Reg64.rsp ≠ r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [readReg64_writeReg64_ne _ hne] at hval; exact hval
  refine X86.Reaches.mono_pre (by sep_perm)
    (hk rb' hrsp' (hpres'.2.1.trans hdf)
      (hreg .rbx (by simp)) (hreg .rbp (by simp)) (hreg .r12 (by simp))
      (hreg .r13 (by simp)) (hreg .r14 (by simp)) (hreg .r15 (by simp)))

/-! ## 4. BitVec & Flag Helpers for `std::string` Branches -/

theorem evalCond_a_sub64 (a b : BitVec 64) (df : Bool) :
    evalCond .a (computeSub .Q64 a b false df).2 = decide (b.toNat < a.toNat) := by
  have h := evalCond_be_sub64 a b df
  simp only [evalCond] at h ⊢
  rw [show (!((computeSub .Q64 a b false df).2.cf) && !((computeSub .Q64 a b false df).2.zf)) =
        !((computeSub .Q64 a b false df).2.cf || (computeSub .Q64 a b false df).2.zf) by
        cases (computeSub .Q64 a b false df).2.cf <;> cases (computeSub .Q64 a b false df).2.zf <;> rfl]
  rw [h]; by_cases hlt : b.toNat < a.toNat <;> simp [hlt, show (a.toNat ≤ b.toNat) ↔ ¬ (b.toNat < a.toNat) by omega]

theorem evalCond_e_logic8_imm1 (b : BitVec 8) (df : Bool) :
    evalCond .e (computeLogicFlags .B8 (b.zeroExtend 64 &&& 1#64) df).1 = decide ((b &&& 1#8) = 0#8) := by
  have hmask : (b.zeroExtend 64 &&& 1#64) &&& opSizeMask .B8 = b.zeroExtend 64 &&& 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h0 : i = 0
    · subst h0; decide +revert
    · simp [h0]
  simp only [evalCond, computeLogicFlags, hmask]
  by_cases h : (b &&& 1#8) = 0#8
  · have h64 : (b.zeroExtend 64 &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h0 : i = 0
      · subst h0; have := congrArg (fun x => x.getLsbD 0) h; simpa using this
      · simp [h0]
    simp [h, h64]
  · have h64 : (b.zeroExtend 64 &&& 1#64) ≠ 0#64 := by
      intro h0; apply h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; have := congrArg (fun x => x.getLsbD 0) h0; simpa using this
      · simp [hi0]
    simp [h, h64]

theorem evalCond_ne_logic8_imm1 (b : BitVec 8) (df : Bool) :
    evalCond .ne (computeLogicFlags .B8 (b.zeroExtend 64 &&& 1#64) df).1 = decide ((b &&& 1#8) ≠ 0#8) := by
  have h := evalCond_e_logic8_imm1 b df
  simp only [evalCond] at h ⊢; rw [h]; by_cases h0 : (b &&& 1#8) = 0#8 <;> simp [h0]

/-- `Decidable` instance for `notTlsPaired`, allowing `(by decide)` on concrete atoms. -/
instance instDecidableNotTlsPaired (relocs : List RelocSite) (r : RelocSite) :
    Decidable (notTlsPaired relocs r) := by
  unfold notTlsPaired; infer_instance

/-- Monotonicity of `sliceHasNoReloc` to any sub-range `[b, b+m) ⊆ [a, a+n)`. -/
theorem sliceHasNoReloc_sub {relocs : List RelocSite} {a n b m : Nat}
    (h : sliceHasNoReloc relocs a n = true) (hlo : a ≤ b) (hhi : b + m ≤ a + n) :
    sliceHasNoReloc relocs b m = true := by
  simp only [sliceHasNoReloc, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro r hr; have := h r hr; omega

theorem readReg64_of_regs_eq {rb1 rb2 : X86Regs} (h : rb2.regs = rb1.regs) (r : Reg64) :
    rb2.readReg64 r = rb1.readReg64 r := by
  simp only [X86Regs.readReg64, h]

theorem readReg64_of_agree {rb1 rb2 : X86Regs} {fl : RFlags}
    (h : rb2.regs = ({ rb1 with rflags := fl } : X86Regs).regs) (r : Reg64) :
    rb2.readReg64 r = rb1.readReg64 r := by
  simp only [X86Regs.readReg64, h]

theorem readReg8_of_regs_eq {rb1 rb2 : X86Regs} (h : rb2.regs = rb1.regs) (r : Reg8) :
    rb2.readReg8 r = rb1.readReg8 r := by
  simp only [X86Regs.readReg8, h]

theorem readReg8_of_agree {rb1 rb2 : X86Regs} {fl : RFlags}
    (h : rb2.regs = ({ rb1 with rflags := fl } : X86Regs).regs) (r : Reg8) :
    rb2.readReg8 r = rb1.readReg8 r := by
  simp only [X86Regs.readReg8, h]

theorem readReg8_of_val_eq {rb : X86Regs} {r8 : Reg8} {r64 : Reg64} {v : BitVec 64} {ch : BitVec 8}
    (hval : some (Val.int .w64 (rb.readReg64 r64)) = some (Val.int .w64 v))
    (hch : v.truncate 8 = ch) (hreg : rb.readReg8 r8 = (rb.readReg64 r64).truncate 8) :
    rb.readReg8 r8 = ch := by
  simp only [Option.some.injEq, Val.int.injEq, heq_eq_eq, true_and] at hval
  rw [hreg, hval, hch]

/-- Extract a relocation-free code slice whose bytes are `(atom.bytes.drop off).take len` (no byte list arg needed). -/
theorem codeAt_atom_rfl {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off len : Nat}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hno : sliceHasNoReloc atom.relocs off len = true)
    (hlen : off + len ≤ atom.bytes.length) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ((atom.bytes.drop off).take len) :=
  codeAt_atom_noReloc_eq hreal hno hlen rfl

/-- Eliminate `(∃ₛ rb1, ⌜agreeExcept 0#16 uf rb0 rb1⌝ ∗ regsOwn rb1)` directly from `step_bind`'s post-state. -/
theorem reaches_step_agree_elim {cfg : RunCfg} {pc : BitVec 64} {C R : X86.SepProp}
    {rb0 : X86Regs} {uf : RFlagsMask} {post : BitVec 64 → X86.SepProp}
    (hk : ∀ rb1, X86Regs.agreeExcept 0#16 uf rb0 rb1 →
      X86.Reaches cfg pc (C ∗ X86.regsOwn rb1 ∗ R) post) :
    X86.Reaches cfg pc
      (C ∗ (∃ₛ rb1, ⌜X86Regs.agreeExcept 0#16 uf rb0 rb1⌝ ∗ X86.regsOwn rb1) ∗ R) post := by
  refine X86.Reaches.exists_in_ctx fun rb1 => ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜X86Regs.agreeExcept 0#16 uf rb0 rb1⌝ ∗ (C ∗ X86.regsOwn rb1 ∗ R)) ?_
  exact X86.reaches_pure_elim (hk rb1)

/-- Variant of `reaches_step_agree_elim` when the step also returns a memory resource `M`. -/
theorem reaches_step_agree_mem_elim {cfg : RunCfg} {pc : BitVec 64} {C M R : X86.SepProp}
    {rb0 : X86Regs} {uf : RFlagsMask} {post : BitVec 64 → X86.SepProp}
    (hk : ∀ rb1, X86Regs.agreeExcept 0#16 uf rb0 rb1 →
      X86.Reaches cfg pc (C ∗ X86.regsOwn rb1 ∗ M ∗ R) post) :
    X86.Reaches cfg pc
      (C ∗ ((∃ₛ rb1, ⌜X86Regs.agreeExcept 0#16 uf rb0 rb1⌝ ∗ X86.regsOwn rb1) ∗ M) ∗ R) post := by
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_in_ctx fun rb1 => ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜X86Regs.agreeExcept 0#16 uf rb0 rb1⌝ ∗ (C ∗ X86.regsOwn rb1 ∗ M ∗ R)) ?_
  exact X86.reaches_pure_elim (hk rb1)

/-- `SysvPreserved` across a `ret` instruction when `df` and all 6 callee-saved GPRs match `rb`. -/
theorem sysvPreserved_ret {rb rbPre : X86Regs}
    (hdf : rbPre.rflags.df = rb.rflags.df)
    (hrbx : rbPre.readReg64 .rbx = rb.readReg64 .rbx) (hrbp : rbPre.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbPre.readReg64 .r12 = rb.readReg64 .r12) (hr13 : rbPre.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbPre.readReg64 .r14 = rb.readReg64 .r14) (hr15 : rbPre.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) :=
  sysvPreserved_of_same_calleeSaved rfl (by rw [rflags_writeReg64, hdf])
    (by rw [readReg64_writeReg64_ne _ (by decide), hrbx])
    (by rw [readReg64_writeReg64_ne _ (by decide), hrbp])
    (by rw [readReg64_writeReg64_ne _ (by decide), hr12])
    (by rw [readReg64_writeReg64_ne _ (by decide), hr13])
    (by rw [readReg64_writeReg64_ne _ (by decide), hr14])
    (by rw [readReg64_writeReg64_ne _ (by decide), hr15])

end

end VerifiedLibraries.LibcxxX86.Helpers
