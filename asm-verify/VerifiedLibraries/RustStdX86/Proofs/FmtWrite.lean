/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec

import ProofLib.Core.BV.Solve
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Verified `core::fmt::write` (`VerifiedLibraries.RustStdX86.Proofs.FmtWrite`)

Placement-generic `ProofLib.X86.ABI.FnSpec` proofs for Rust 1.98 `core::fmt::write`
(`rNvNtCs9L9tuJX2du2_4core3fmt5writeAtom`, `448` bytes, zero relocations):
- `coreFmtWrite_lit_fnSpecAt`: fast literal-string path (`argsPtr &&& 1#64 = 1#64`), tail-calling
  `outputVtable[+0x18](outputData, strPtr, argsPtr >>> 1)`.
- `coreFmtWrite_template_fnSpecAt`: general template-interpreter path (`argsPtr &&& 1#64 = 0#64`)
  for any sequence of short literal pieces (`1 ≤ len < 128`), 16-bit literal pieces (`0x80`), and
  default `{}` placeholders (`0xc0`), terminated by `0x00`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

-- ═════════════════════════════════════════════════════════════════════════════
-- Local Single-Instruction Step Helpers
-- ═════════════════════════════════════════════════════════════════════════════

private theorem bv64_and_mask64' (x : BitVec 64) :
    x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes

private theorem bv64_sub_add_eq (x a b c : BitVec 64) (h : a - b = c) :
    x - a + b = x - c := by rw [← h]; bv_omega

private theorem bv64_sub_add_zero (x a : BitVec 64) : x - a + a = x := BitVec.sub_add_cancel x a

private theorem bv64_sub_sub_eq (x a b c : BitVec 64) (h : a + b = c) :
    x - a - b = x - c := by rw [BitVec.sub_sub, h]

private theorem bv64_add_add_eq (x a b c : BitVec 64) (h : a + b = c) :
    x + a + b = x + c := by rw [BitVec.add_assoc, h]

private theorem bv64_test_bit0_odd (x : BitVec 64) :
    ((((x <<< 1 ||| 1#64).truncate 8).zeroExtend 64 &&& (1#64 &&& 0xff#64)) &&& 0xff#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero => simp [BitVec.truncate, BitVec.zeroExtend]
  | succ j => simp

private theorem bv64_test_bit0_even {x : BitVec 64} (h : x &&& 1#64 = 0#64) :
    (((x.truncate 8).zeroExtend 64 &&& (1#64 &&& 0xff#64)) &&& 0xff#64) = 0#64 := by
  have h0 : x.getLsbD 0 = false := by
    have := congrArg (fun v : BitVec 64 => v.getLsbD 0) h
    simpa using this
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero =>
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      show (0 : Nat) < 8 by omega, show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, h0,
      Bool.false_and, BitVec.getLsbD_zero]
  | succ j => simp

private theorem bv64_shr1_shl1_or1 {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    (x <<< 1 ||| 1#64) >>> 1 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hlt : i < 63
  · simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have h0 : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
      have : 1 + i ≠ 0 := by omega
      simp [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (show 1 < 2 ^ (1 + i) by
          have : 2 ≤ 2 ^ (1 + i) := Nat.le_self_pow (by omega) 2; omega)]
    have hsub : 1 + i - 1 = i := by omega
    simp [h0, hsub]; omega
  · have hi63 : i = 63 := by omega
    subst hi63
    have hlt' : ((x <<< 1 ||| 1#64) >>> 1).toNat < 2 ^ 63 := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := (x <<< 1 ||| 1#64).isLt; omega
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt hlt', Nat.div_eq_of_lt h]

private theorem bv16_hi_lo_concat (x : BitVec 16) :
    ((x >>> 8).truncate 8 ++ x.truncate 8 : BitVec 16) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8]
  · have hlt8 : i - 8 < 8 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [h8, hlt8, BitVec.getLsbD_ushiftRight, hadd]

private theorem logicFlags_b8_zf_false (b : BitVec 8) (hb : b ≠ 0#8) (df : Bool) :
    (computeLogicFlags .B8 (b.zeroExtend 64) df).1.zf = false := by
  simp only [computeLogicFlags, opSizeMask]
  have hnz : (b.zeroExtend 64 &&& 0xff#64) ≠ 0#64 := by
    intro h; apply hb
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by have := b.isLt; omega),
      show (255 % 2 ^ 64 : Nat) = 255 from rfl, show (0 % 2 ^ 64 : Nat) = 0 from rfl] at ht
    have hlt : b.toNat < 256 := b.isLt
    have hm : b.toNat &&& 255 = b.toNat := by
      have := Nat.and_two_pow_sub_one_eq_mod b.toNat 8
      simpa [Nat.mod_eq_of_lt hlt] using this
    simpa [hm] using ht
  simpa [beq_eq_false_iff_ne] using hnz


private theorem agree_gpr {m : BitVec 16} {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept m fm rb1 rb2) (r : Reg64) (hm : m.getLsbD r.toNat = false := by decide) :
    rb1.readReg64 r = rb2.readReg64 r := h.1 r hm

private theorem agree_zf {m : BitVec 16} {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept m fm rb1 rb2) (hm : fm.zf = false := by decide) :
    rb1.rflags.zf = rb2.rflags.zf := h.2.2.1.2.2.2.1 hm

private theorem agree_sf {m : BitVec 16} {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept m fm rb1 rb2) (hm : fm.sf = false := by decide) :
    rb1.rflags.sf = rb2.rflags.sf := h.2.2.1.2.2.2.2.1 hm

private theorem agree_df {m : BitVec 16} {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept m fm rb1 rb2) :
    rb1.rflags.df = rb2.rflags.df := h.2.2.1.2.2.2.2.2.2

private theorem writeReg64_writeReg64_self (rb : X86Regs) (r : Reg64) (v1 v2 : BitVec 64) :
    (rb.writeReg64 r v1).writeReg64 r v2 = rb.writeReg64 r v2 := by
  cases rb with | mk regs xmms rf mx =>
  cases regs; cases r <;> rfl

private theorem writeReg64_comm (rb : X86Regs) {r1 r2 : Reg64} (hne : r1 ≠ r2) (v1 v2 : BitVec 64) :
    (rb.writeReg64 r1 v1).writeReg64 r2 v2 = (rb.writeReg64 r2 v2).writeReg64 r1 v1 := by
  cases rb with | mk regs xmms rf mx =>
  cases regs; cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

private theorem writeReg64_setRFlags_comm (rb : X86Regs) (r : Reg64) (v : BitVec 64) (rf : RFlags) :
    (rb.setRFlags rf).writeReg64 r v = (rb.writeReg64 r v).setRFlags rf := rfl

private theorem reaches_abstract_rb {cfg : RunCfg} {pc : BitVec 64} {code : X86.SepProp}
    {rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ∀ rb' : X86Regs, rb' = rb → X86.Reaches cfg pc (code ∗ X86.regsOwn rb' ∗ F) post) :
    X86.Reaches cfg pc (code ∗ X86.regsOwn rb ∗ F) post :=
  h rb rfl

private theorem elim_agreeExcept_zero' {pc' nextPc : BitVec 64} {rb : X86Regs} {M : X86.SepProp} :
    (⌜pc' = nextPc⌝ ∗ (∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rb'⌝ ∗
      X86.regsOwn rb') ∗ M) ⊢
    (⌜pc' = nextPc⌝ ∗ X86.regsOwn rb ∗ M) := by
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  refine X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hEq => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hEq]
  exact X86.Entails.refl _

private theorem rflags_writeReg64' (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags' (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem sysvPreserved_gpr' {rb1 rb2 : X86Regs} (h : SysvPreserved sysv6Cc rb1 rb2)
    (r : Reg64) (hm : X86Loc.gpr r ∈ sysv6Cc.preservedLocs) :
    rb2.readReg64 r = rb1.readReg64 r := by
  simpa [x86LocEnv] using h.2.2 (X86Loc.gpr r) hm

private theorem bupd_bind' {P Q R : X86.SepProp} (h1 : P ⊢ |==> Q) (h2 : Q ⊢ |==> R) :
    P ⊢ |==> R := by
  have h := X86.Entails.trans h1 (X86.bupd_mono h2)
  rwa [X86.bupd_trans] at h

private theorem bupd_ptsToU64_head {a v : BitVec 64} {F R : X86.SepProp}
    (h : X86.ptsToUninit a 8 ∗ F ⊢ |==> R) :
    X86.ptsToU64 a .full v ∗ F ⊢ |==> R :=
  bupd_bind' (X86.Entails.trans (X86.sepConj_mono_left F (ptsToU64_to_uninit a v))
    (X86.bupd_frame_r _ F)) h

private theorem mem_read64_of_leBytes64' {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · by_cases c3 : i < 32
        · simp [c0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases c4 : i < 40
          · simp [c0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show ¬(i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases c5 : i < 48
            · simp [c0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c6 : i < 56
              · simp [c0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem mem_read16_of_bytes {m : X86.Memory} {addr : BitVec 64} {b0 b1 : BitVec 8}
    (h : ∀ (i : Nat) (hi : i < ([b0, b1] : List (BitVec 8)).length),
      m.read8 (addr + BitVec.ofNat 64 i) = ([b0, b1] : List (BitVec 8))[i]'hi) :
    m.read16 addr = b1 ++ b0 := by
  have hlen : ([b0, b1] : List (BitVec 8)).length = 2 := rfl
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  unfold AsmCore.Mem.read16
  rw [h0, h1]

private theorem step_test_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.reg8 r) (.imm imm), bs.length)) :
    let res := ((rb.readReg8 r).zeroExtend 64 &&& (imm &&& 0xff#64)) &&& 0xff#64
    let rf := (computeLogicFlags .B8 res rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } (rb.setRFlags rf) rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro res rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalTest, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cmp_reg8_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.reg8 r) (.imm imm), bs.length)) :
    let rf := (computeSub .B8 ((rb.readReg8 r).zeroExtend 64) (imm &&& 0xff#64) false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.setRFlags rf)) := by
  intro rf
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    CpuState.readRegSize, opSizeMask]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movzx_reg32_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {src : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.reg8 src), bs.length)) :
    let v : BitVec 64 := (rb.readReg8 src).zeroExtend 64
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.writeReg64 dst v)) := by
  intro v
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hv : (((s.readReg8 src).zeroExtend 64).truncate 32).zeroExtend 64 =
      (s.readReg8 src).zeroExtend 64 := by bv_omega
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.reg8 src)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst ((s.readReg8 src).zeroExtend 64)).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, CpuState.readRegSize,
      CpuState.writeRegSize, CpuState.writeReg32, CpuState.writeReg64]
    simp only [hv]
  rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movzx_reg32_mem8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {b : BitVec 8} {q : Dfrac} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem { base := some base, disp := disp }), bs.length)) :
    let addr := rb.readReg64 base + disp
    let v : BitVec 64 := b.zeroExtend 64
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [b])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsTo addr q [b]) := by
  intro addr v
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero')
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (q := q) (memBs := [b]) (rb' := rb.writeReg64 dst v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hBytes => ?_)
  subst hrb; subst hrip
  have hRd1 : s.mem.canRead addr 1 = true := hRd
  have hb0 : s.mem.read8 addr = b := by
    have hlen : ([b] : List (BitVec 8)).length = 1 := rfl
    have h0 := hBytes 0 (by omega)
    simpa [BitVec.add_zero] using h0
  have hv : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by bv_omega
  have hres : X86.execInstPure (.movzx .D32 .B8 dst (.mem { base := some base, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      readOpSize, OpSize.bytes, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd1' : s.mem.canRead (s.readReg64 base + disp) 1 = true := hRd1
    have hb0' : s.mem.read8 (s.readReg64 base + disp) = b := hb0
    rw [hRd1', hb0']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.writeReg32, hv]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movzx_reg32_mem16 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {b0 b1 : BitVec 8} {q : Dfrac} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .W16 dst (.mem { base := some base, disp := disp }), bs.length)) :
    let addr := rb.readReg64 base + disp
    let v : BitVec 64 := (b1 ++ b0 : BitVec 16).zeroExtend 64
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr q [b0, b1])
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsTo addr q [b0, b1]) := by
  intro addr v
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero')
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (q := q) (memBs := [b0, b1]) (rb' := rb.writeReg64 dst v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hBytes => ?_)
  subst hrb; subst hrip
  have hRd2 : s.mem.canRead addr 2 = true := hRd
  have h16 : s.mem.read16 addr = b1 ++ b0 := mem_read16_of_bytes hBytes
  have hv : (((b1 ++ b0 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64 =
      (b1 ++ b0 : BitVec 16).zeroExtend 64 := by bv_omega
  have hres : X86.execInstPure (.movzx .D32 .W16 dst (.mem { base := some base, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readRmOperand, evalAddr, evalEffectiveOffset,
      readOpSize, OpSize.bytes, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd2' : s.mem.canRead (s.readReg64 base + disp) 2 = true := hRd2
    have h16' : s.mem.read16 (s.readReg64 base + disp) = b1 ++ b0 := h16
    rw [hRd2', h16']
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.writeReg32, hv]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_mov_mem64_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full imm) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero')
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, evalAddr,
      evalEffectiveOffset, writeOpSize, OpSize.bytes, opSizeMask]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, bv64_and_mask64']
    have hWr8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr8
    rw [hWr8', X86.mem_write64_eq_writeBytes]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 := by rw [AtomSep.Pure.leBytes64_length]; decide
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem step_shl_reg64_imm4 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) (.imm 4#8), bs.length)) :
    let a := rb.readReg64 dst
    let r := a <<< 4
    let rf : RFlags := {
      cf := a.getLsbD 60, pf := parity8 (r.truncate 8), af := false,
      zf := r == 0#64, sf := r.getLsbD 63, of := false, df := rb.rflags.df }
    let rb' := (rb.writeReg64 dst r).setRFlags rf
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 { of := true, af := true } rb' rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro a r rf rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hc4 : (((4#8 : BitVec 8).toNat &&& if (OpSize.Q64 == OpSize.Q64) = true then 63 else 31) : Nat) = 4 := rfl
  simp only [hc4, show (4 == 0) = false from rfl, show ¬(4 ≥ 64) by decide,
    show (4 == 1) = false from rfl, show (4 != 1) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, bv64_and_mask64']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl⟩


private theorem step_shr_reg64_one {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .Q64 (.reg dst) .one, bs.length)) :
    let a := rb.readReg64 dst
    let r := a >>> 1
    let rf : RFlags :=
      { cf := a.getLsbD 0, pf := parity8 (r.truncate 8), af := false,
        zf := r == 0#64, sf := r.getLsbD 63, of := a.getLsbD 63, df := rb.rflags.df }
    let rb' := (rb.writeReg64 dst r).setRFlags rf
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbOut⌝ ∗
          X86.regsOwn rbOut) := by
  intro a r rf rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hc1 : (1 &&& if (OpSize.Q64 == OpSize.Q64) = true then 63 else 31) = 1 := rfl
  simp only [hc1, show (1 == 0) = false from rfl, show ¬(1 ≥ 64) by decide,
    show (1 ≤ 64) by decide, show (1 == 1) = true from rfl, show (1 != 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, by simp⟩

private theorem step_lea_sib1 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some base, index := some (idx, .s1), disp := 0#64 }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + rb.readReg64 idx))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalEffectiveOffset, Scale.shift, CpuState.writeRegSize]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.shiftLeft_zero]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_mov_reg64_mem64_sib1 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {val : BitVec 64} {q : Dfrac} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst)
      (.mem { base := some base, index := some (idx, .s1), disp := disp }), bs.length)) :
    let addr := rb.readReg64 base + rb.readReg64 idx + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q val)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst val) ∗ X86.ptsToU64 addr q val) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero')
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (q := q) (memBs := AsmCore.leBytes64 val) (rb' := rb.writeReg64 dst val)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hBytes => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hval : s.mem.read64 addr = val := mem_read64_of_leBytes64' hBytes
  have hres : X86.execInstPure (.mov .Q64 (.reg dst)
      (.mem { base := some base, index := some (idx, .s1), disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst val).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      Scale.shift, readOpSize, OpSize.bytes, writeRmOperand, CpuState.writeRegSize]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.shiftLeft_zero]
    have hRd8' : s.mem.canRead (s.readReg64 base + s.readReg64 idx + disp) 8 = true := hRd8
    have hval' : s.mem.read64 (s.readReg64 base + s.readReg64 idx + disp) = val := hval
    rw [hRd8', hval']
    rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Execute an indirect `call QWORD PTR [mem]` targeting a verified `FnSpecAt` callee, preserving
    the pointer slot and reclaiming the return slot via `|==>`. -/
private theorem step_call_mem64 {runCfg : RunCfg} {pc : BitVec 64} {m : MemAddr}
    {bs : List (BitVec 8)} {ctx : X86.SepProp} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    {slotAddr targetAddr : BitVec 64} {qSlot : Dfrac}
    (hext : runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem m), bs.length))
    (heval : ∀ s : X86.State, X86Regs.ofState s = rb → s.rip = pc →
      X86.evalAddr s m bs.length = slotAddr)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg targetAddr ctx fnSpec) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.ptsToU64 slotAddr qSlot targetAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.ptsToU64 slotAddr qSlot targetAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro nextRip rbEntry
  have h8 : 8 ≤ cap := by omega
  refine X86.Reaches.mono_pre
    (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗
      x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.ptsToU64 slotAddr qSlot targetAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hlen))))))) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun h264 => ?_
  have hSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8
  have hLen8 : (AsmCore.leBytes64 nextRip).length = 8 := rfl
  have hStep : X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗
        X86.ptsTo slotAddr qSlot (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length)
      (fun pc1 => ⌜pc1 = targetAddr⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rbEntry rbFinal⌝ ∗
          X86.regsOwn rbFinal) ∗
        X86.ptsTo slotAddr qSlot (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip)) := by
    refine X86.Reaches.step_mem_read_write_uninit
      (nextPc := targetAddr) (readAddr := slotAddr) (q := qSlot)
      (readBs := AsmCore.leBytes64 targetAddr)
      (writeAddr := rb.readReg64 .rsp - 8#64)
      (bsNew := AsmCore.leBytes64 nextRip)
      (rb' := rbEntry) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hBytes hWr => ?_
    have hev := heval s hrb hrip
    subst hrb; subst hrip
    have hRd8 : s.mem.canRead slotAddr 8 = true := hRd
    have hWr8 : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hWr
    have hTarget : s.mem.read64 slotAddr = targetAddr := mem_read64_of_leBytes64' hBytes
    have hres : X86.execInstPure (.callInd (.mem m)) bs.length s =
        EvalResult.pure (((s.writeReg64 .rsp (s.readReg64 .rsp - 8#64)).setMem
          (s.mem.writeBytes (s.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip))).setRip targetAddr) := by
      dsimp only [execInstPure, execInstWithSvc, readRmOperand, readOpSize, writeOpSize, OpSize.bytes]
      rw [hev, hRd8, hTarget]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hWr8' : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hWr8
      rw [hWr8', X86.mem_write64_eq_writeBytes]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    dsimp only; rw [hres]
    have hlen8' : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 := by
      rw [AtomSep.Pure.leBytes64_length]; decide
    exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
      fun a => X86.mem_writeBytes_anon _ _ _ a,
      X86.mem_writeBytes_in _ _ _ hlen8',
      fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8' hout,
      rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗
        X86.ptsTo slotAddr qSlot (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by
      rw [hLen8]
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSplit))))))) ?_
      unfold X86.ptsToU64; sep_perm) ?_
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc1 => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜pc1 = targetAddr⌝ ∗
      ((ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rbEntry ∗ X86.retSlot (rbEntry.readReg64 .rsp) nextRip ∗
        X86.stackBytes (rbEntry.readReg64 .rsp) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rbEntry)) ∗
        X86.ptsToU64 slotAddr qSlot targetAddr))
    (by
      have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
      have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
        readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
      rw [hRspEntry, hArgsEq]
      refine X86.Entails.trans (X86.sepConj_mono_left _ elim_agreeExcept_zero') ?_
      unfold X86.retSlot X86.ptsToU64; sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  rw [hpc1]
  have hAlignEntry : X86.rspAlignedEntry (rbEntry.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign hRspGe
  have hCall := X86.Reaches.frame (X86.ptsToU64 slotAddr qSlot targetAddr)
    (hCallee rbEntry nextRip (cap - 8) hAlignEntry hDf (by omega))
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hCall)
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
    readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
  rw [hRspEntry, hArgsEq]
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ ?_) (X86.bupd_frame_l _ _)
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.Entails.trans (by sep_perm) ?_
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hRspBack : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
    have hr := hPres.rsp_eq
    rw [hRspEntry, BitVec.sub_add_cancel] at hr
    exact hr
  have hRejoin :
      (X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ⊢
      |==> X86.stackBytes (rb.readReg64 .rsp) cap :=
    X86.retSlot_pop_join h8 h264
  refine X86.Entails.trans
    (by sep_perm :
      _ ⊢ ((X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗
        (X86.regsOwn rb' ∗ X86.ptsToU64 slotAddr qSlot targetAddr ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hRejoin) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  exact X86.pure_sepConj_intro_left ⟨hRspBack, hPres⟩ (by sep_perm)

private theorem ptsTo_append_single {addr : BitVec 64} {q : Dfrac} {b : BitVec 8}
    {rest : List (BitVec 8)} (h264 : (b :: rest).length ≤ 2 ^ 64) :
    X86.ptsTo addr q (b :: rest) = (X86.ptsTo addr q [b] ∗ X86.ptsTo (addr + 1#64) q rest) := by
  have h := X86.ptsTo_append (addr := addr) (q := q) (bs1 := [b]) (bs2 := rest)
    (by simp only [List.length_cons, List.length_nil] at h264 ⊢; omega)
  simpa using h

-- ═════════════════════════════════════════════════════════════════════════════
-- Public Specifications for `core::fmt::write`
-- ═════════════════════════════════════════════════════════════════════════════

public section

/-- Alias for the `core::fmt::write` code atom (`448` bytes, zero relocations). -/
abbrev coreFmtWriteAtom : X86.ObjLink.CodeAtom :=
  rNvNtCs9L9tuJX2du2_4core3fmt5writeAtom

/-- Default 24-byte `core::fmt::Formatter` representation on the stack at `fmtPtr`:
    - `+0x00`: `outputData`
    - `+0x08`: `outputVtable`
    - `+0x10`: `flags = 0x60000020`, `width = 0`, `precision = 0` (`0x60000020#64`). -/
@[expose] def defaultFormatterAt (fmtPtr outputData outputVtable : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 fmtPtr .full outputData ∗
  X86.ptsToU64 (fmtPtr + 8#64) .full outputVtable ∗
  X86.ptsToU64 (fmtPtr + 16#64) .full 0x60000020#64

/-- A single decoded piece of a Rust 1.98 `core::fmt::Arguments` template stream:
    - `lit bs`: short literal piece (`1 ≤ bs.length < 128`), encoded as `[len] ++ bs`.
    - `lit16 bs`: 16-bit literal piece (`bs.length < 65536`), encoded as `[0x80, lo, hi] ++ bs`.
    - `placeholder valPtr fmtFn`: default `{}` placeholder (`[0xc0]`) invoking `fmtFn(valPtr, &mut fmt)`. -/
inductive FmtPiece where
  | lit (bs : List (BitVec 8)) (hpos : 1 ≤ bs.length) (hlt : bs.length < 128)
  | lit16 (bs : List (BitVec 8)) (hlt : bs.length < 65536)
  | placeholder (valPtr fmtFn : BitVec 64)

/-- Encode a single `FmtPiece` to its exact Rust 1.98 template bytecode. -/
@[expose] def FmtPiece.encode : FmtPiece → List (BitVec 8)
  | .lit bs _ _ => BitVec.ofNat 8 bs.length :: bs
  | .lit16 bs _ =>
    let n16 : BitVec 16 := BitVec.ofNat 16 bs.length
    0x80#8 :: n16.truncate 8 :: (n16 >>> 8).truncate 8 :: bs
  | .placeholder _ _ => [0xc0#8]

/-- Encode a sequence of `FmtPiece`s to its NUL-terminated template byte stream. -/
@[expose] def encodeFmtTemplate (pieces : List FmtPiece) : List (BitVec 8) :=
  pieces.flatMap FmtPiece.encode ++ [0#8]

/-- Extract the ordered list of `(valPtr, fmtFn)` arguments referenced by `placeholder` pieces. -/
@[expose] def FmtPiece.argsOf : List FmtPiece → List (BitVec 64 × BitVec 64)
  | [] => []
  | .placeholder v f :: rest => (v, f) :: argsOf rest
  | _ :: rest => argsOf rest

/-- Ownership of a contiguous `fmt::rt::Argument` array starting at index `idx` (`16` bytes each). -/
@[expose] def fmtArgsAt (argsPtr : BitVec 64) (idx : Nat) (q : Dfrac) :
    List (BitVec 64 × BitVec 64) → X86.SepProp
  | [] => X86.emp
  | (valPtr, fmtFn) :: rest =>
    let entry := argsPtr + BitVec.ofNat 64 (16 * idx)
    X86.ptsToU64 entry q valPtr ∗
    X86.ptsToU64 (entry + 8#64) q fmtFn ∗
    fmtArgsAt argsPtr (idx + 1) q rest

/-- `FnSpec` for a `dyn core::fmt::Write::write_str(&mut self, s: &str)` vtable method (`vtable[+0x18]`). -/
@[expose] def dynWriteStrOkFnSpec (outputData strPtr strLen : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
          ⌜a0 = outputData ∧ a1 = strPtr ∧ a2 = strLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r] => ⌜r.truncate 8 = 0#8⌝ ∗ Q
        | _ => ⌜False⌝ }

/-- `FnSpec` for a `core::fmt::Arguments` argument formatter function `fn(&T, &mut Formatter) -> Result`
    receiving a `defaultFormatterAt fmtPtr outputData outputVtable` and returning `al = 0` (`Ok(())`). -/
@[expose] def fmtArgOkFnSpec (valPtr fmtPtr outputData outputVtable : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = valPtr ∧ a1 = fmtPtr⌝ ∗ defaultFormatterAt fmtPtr outputData outputVtable ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r] =>
          ⌜r.truncate 8 = 0#8⌝ ∗ defaultFormatterAt fmtPtr outputData outputVtable ∗ Q
        | _ => ⌜False⌝ }

/-- `FnSpec` for `core::fmt::write(outputData, outputVtable, strPtr, (strLen <<< 1) ||| 1)`
    on the fast single-literal-string path (`argsPtr` odd). -/
@[expose] def coreFmtWriteLitFnSpec (outputData outputVtable writeStrFn strPtr strLen : BitVec 64)
    (qVt : Dfrac) (P : X86.SepProp) (Q : List Val → X86.SepProp)
    (writeStrStackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := Nat.max 104 writeStrStackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: _ =>
          ⌜a0 = outputData ∧ a1 = outputVtable ∧ a2 = strPtr ∧
           a3 = (strLen <<< 1) ||| 1#64 ∧ strLen.toNat < 2 ^ 63⌝ ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ Q rets }

/-- `FnSpec` for `core::fmt::write(outputData, outputVtable, templatePtr, argsPtr)`
    on the general template-interpreter path (`argsPtr` even), transforming `Inv pieces` into
    `Inv []` and returning `rax = 0#64` (`Ok(())`). -/
@[expose] def coreFmtWriteTemplateFnSpec (outputData outputVtable writeStrFn templatePtr argsPtr : BitVec 64)
    (qVt qTmpl qArgs : Dfrac) (pieces : List FmtPiece)
    (Inv : List FmtPiece → X86.SepProp) (calleeStackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 112 + calleeStackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: _ =>
          ⌜a0 = outputData ∧ a1 = outputVtable ∧ a2 = templatePtr ∧ a3 = argsPtr ∧
           argsPtr &&& 1#64 = 0#64 ∧ (encodeFmtTemplate pieces).length ≤ 2 ^ 64 ∧
           16 * (FmtPiece.argsOf pieces).length < 2 ^ 64⌝ ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
          X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
          fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
          Inv pieces
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
        X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
        fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗
        Inv [] }

end -- public section

-- ═════════════════════════════════════════════════════════════════════════════
-- Shared Prologue / Epilogue / Single-Piece Dispatch Lemmas
-- ═════════════════════════════════════════════════════════════════════════════

private theorem fmtWrite_noReloc {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice coreFmtWriteAtom pl slice = true)
    (off len : Nat) (sub : List (BitVec 8))
    (hoff : off + len ≤ coreFmtWriteAtom.bytes.length)
    (heq : (coreFmtWriteAtom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr coreFmtWriteAtom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_noReloc_eq hreal rfl hoff heq

private theorem fmtWrite_reclaim_frame {sp0 rbp0 r15 r14 r13 r12 rbx : BitVec 64}
    {cap : Nat} (hCap : 104 ≤ cap) (hCap264 : cap ≤ 2 ^ 64) :
    (X86.ptsToU64 (sp0 - 8#64) .full rbp0 ∗
     X86.ptsToU64 (sp0 - 16#64) .full r15 ∗
     X86.ptsToU64 (sp0 - 24#64) .full r14 ∗
     X86.ptsToU64 (sp0 - 32#64) .full r13 ∗
     X86.ptsToU64 (sp0 - 40#64) .full r12 ∗
     X86.ptsToU64 (sp0 - 48#64) .full rbx ∗
     X86.ptsToUninit (sp0 - 104#64) 56 ∗
     X86.stackBytes (sp0 - 104#64) (cap - 104)) ⊢
    |==> X86.stackBytes sp0 cap := by
  refine bupd_ptsToU64_head ?_
  refine X86.Entails.trans (by sep_perm :
    (X86.ptsToUninit (sp0 - 8#64) 8 ∗ X86.ptsToU64 (sp0 - 16#64) .full r15 ∗
     X86.ptsToU64 (sp0 - 24#64) .full r14 ∗ X86.ptsToU64 (sp0 - 32#64) .full r13 ∗
     X86.ptsToU64 (sp0 - 40#64) .full r12 ∗ X86.ptsToU64 (sp0 - 48#64) .full rbx ∗
     X86.ptsToUninit (sp0 - 104#64) 56 ∗ X86.stackBytes (sp0 - 104#64) (cap - 104)) ⊢
    (X86.ptsToU64 (sp0 - 16#64) .full r15 ∗
     (X86.ptsToUninit (sp0 - 8#64) 8 ∗ X86.ptsToU64 (sp0 - 24#64) .full r14 ∗
      X86.ptsToU64 (sp0 - 32#64) .full r13 ∗ X86.ptsToU64 (sp0 - 40#64) .full r12 ∗
      X86.ptsToU64 (sp0 - 48#64) .full rbx ∗ X86.ptsToUninit (sp0 - 104#64) 56 ∗
      X86.stackBytes (sp0 - 104#64) (cap - 104)))) ?_
  refine bupd_ptsToU64_head ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (sp0 - 24#64) .full r14 ∗
     (X86.ptsToUninit (sp0 - 16#64) 8 ∗ X86.ptsToUninit (sp0 - 8#64) 8 ∗
      X86.ptsToU64 (sp0 - 32#64) .full r13 ∗ X86.ptsToU64 (sp0 - 40#64) .full r12 ∗
      X86.ptsToU64 (sp0 - 48#64) .full rbx ∗ X86.ptsToUninit (sp0 - 104#64) 56 ∗
      X86.stackBytes (sp0 - 104#64) (cap - 104)))) ?_
  refine bupd_ptsToU64_head ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (sp0 - 32#64) .full r13 ∗
     (X86.ptsToUninit (sp0 - 24#64) 8 ∗ X86.ptsToUninit (sp0 - 16#64) 8 ∗
      X86.ptsToUninit (sp0 - 8#64) 8 ∗ X86.ptsToU64 (sp0 - 40#64) .full r12 ∗
      X86.ptsToU64 (sp0 - 48#64) .full rbx ∗ X86.ptsToUninit (sp0 - 104#64) 56 ∗
      X86.stackBytes (sp0 - 104#64) (cap - 104)))) ?_
  refine bupd_ptsToU64_head ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (sp0 - 40#64) .full r12 ∗
     (X86.ptsToUninit (sp0 - 32#64) 8 ∗ X86.ptsToUninit (sp0 - 24#64) 8 ∗
      X86.ptsToUninit (sp0 - 16#64) 8 ∗ X86.ptsToUninit (sp0 - 8#64) 8 ∗
      X86.ptsToU64 (sp0 - 48#64) .full rbx ∗ X86.ptsToUninit (sp0 - 104#64) 56 ∗
      X86.stackBytes (sp0 - 104#64) (cap - 104)))) ?_
  refine bupd_ptsToU64_head ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (sp0 - 48#64) .full rbx ∗
     (X86.ptsToUninit (sp0 - 40#64) 8 ∗ X86.ptsToUninit (sp0 - 32#64) 8 ∗
      X86.ptsToUninit (sp0 - 24#64) 8 ∗ X86.ptsToUninit (sp0 - 16#64) 8 ∗
      X86.ptsToUninit (sp0 - 8#64) 8 ∗ X86.ptsToUninit (sp0 - 104#64) 56 ∗
      X86.stackBytes (sp0 - 104#64) (cap - 104)))) ?_
  refine bupd_ptsToU64_head ?_
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  have j1 := X86.stackFrame_join_uninit_pair (base := sp0 - 104#64) (addr2 := sp0 - 48#64)
    (m := 56) (n := 8) (outSz := 64) (by symm; apply bv64_sub_add_eq; decide) rfl (by decide)
  have j2 := X86.stackFrame_join_uninit_pair (base := sp0 - 104#64) (addr2 := sp0 - 40#64)
    (m := 64) (n := 8) (outSz := 72) (by symm; apply bv64_sub_add_eq; decide) rfl (by decide)
  have j3 := X86.stackFrame_join_uninit_pair (base := sp0 - 104#64) (addr2 := sp0 - 32#64)
    (m := 72) (n := 8) (outSz := 80) (by symm; apply bv64_sub_add_eq; decide) rfl (by decide)
  have j4 := X86.stackFrame_join_uninit_pair (base := sp0 - 104#64) (addr2 := sp0 - 24#64)
    (m := 80) (n := 8) (outSz := 88) (by symm; apply bv64_sub_add_eq; decide) rfl (by decide)
  have j5 := X86.stackFrame_join_uninit_pair (base := sp0 - 104#64) (addr2 := sp0 - 16#64)
    (m := 88) (n := 8) (outSz := 96) (by symm; apply bv64_sub_add_eq; decide) rfl (by decide)
  have j6 := X86.stackFrame_join_uninit_pair (base := sp0 - 104#64) (addr2 := sp0 - 8#64)
    (m := 96) (n := 8) (outSz := 104) (by symm; apply bv64_sub_add_eq; decide) rfl (by decide)
  rw [X86.stackBytes_split_eq (frame := 104) hCap hCap264, ← j6, ← j5, ← j4, ← j3, ← j2, ← j1]
  sep_perm

/-- Execute the 29-byte prologue (`0x00..0x1d`) of `core::fmt::write` up to `0x1d` (`jne 0x18b`). -/
private theorem fmtWrite_prologue {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {cap : Nat} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice coreFmtWriteAtom pl slice = true)
    (hCap : 104 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hCont :
      let sp0 := rb.readReg64 .rsp
      let sp1 := sp0 - 104#64
      let res := (((rb.readReg64 .rcx).truncate 8).zeroExtend 64 &&& (1#64 &&& 0xff#64)) &&& 0xff#64
      ∀ rbOut : X86Regs,
        rbOut.readReg64 .rsp = sp0 - 104#64 →
        rbOut.readReg64 .rbp = sp0 - 8#64 →
        rbOut.readReg64 .rbx = rb.readReg64 .rcx →
        rbOut.readReg64 .r13 = rb.readReg64 .rdx →
        rbOut.readReg64 .r14 = rb.readReg64 .rdi →
        rbOut.readReg64 .rsi = rb.readReg64 .rsi →
        rbOut.rflags.zf = (computeLogicFlags .B8 res rb.rflags.df).1.zf →
        rbOut.rflags.df = rb.rflags.df →
      X86.Reaches cfg (pl.atomAddr coreFmtWriteAtom.id + 0x1d#64)
        (X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ∗
          X86.regsOwn rbOut ∗
          X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbp) ∗
          X86.ptsToU64 (sp0 - 16#64) .full (rb.readReg64 .r15) ∗
          X86.ptsToU64 (sp0 - 24#64) .full (rb.readReg64 .r14) ∗
          X86.ptsToU64 (sp0 - 32#64) .full (rb.readReg64 .r13) ∗
          X86.ptsToU64 (sp0 - 40#64) .full (rb.readReg64 .r12) ∗
          X86.ptsToU64 (sp0 - 48#64) .full (rb.readReg64 .rbx) ∗
          X86.ptsToUninit sp1 56 ∗
          X86.stackBytes sp1 (cap - 104) ∗ F)
        post) :
    X86.Reaches cfg (pl.atomAddr coreFmtWriteAtom.id)
      (X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ F)
      post := by
  let base := pl.atomAddr coreFmtWriteAtom.id
  let sp0 := rb.readReg64 .rsp
  have hCarve : X86.stackBytes sp0 cap ⊢
      (X86.ptsToUninit (sp0 - 8#64) 8 ∗ X86.ptsToUninit (sp0 - 16#64) 8 ∗
       X86.ptsToUninit (sp0 - 24#64) 8 ∗ X86.ptsToUninit (sp0 - 32#64) 8 ∗
       X86.ptsToUninit (sp0 - 40#64) 8 ∗ X86.ptsToUninit (sp0 - 48#64) 8 ∗
       X86.ptsToUninit (sp0 - 104#64) 56 ∗ X86.stackBytes (sp0 - 104#64) (cap - 104)) := by
    rw [X86.stackBytes_split_eq (frame := 104) hCap hCap264]
    have s1 := X86.stackFrame_split_step (base := sp0 - 104#64) (sz := 56) (cap := 104) (rem := 48)
      (nextAddr := sp0 - 48#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
    have s2 := X86.stackFrame_split_step (base := sp0 - 48#64) (sz := 8) (cap := 48) (rem := 40)
      (nextAddr := sp0 - 40#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
    have s3 := X86.stackFrame_split_step (base := sp0 - 40#64) (sz := 8) (cap := 40) (rem := 32)
      (nextAddr := sp0 - 32#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
    have s4 := X86.stackFrame_split_step (base := sp0 - 32#64) (sz := 8) (cap := 32) (rem := 24)
      (nextAddr := sp0 - 24#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
    have s5 := X86.stackFrame_split_step (base := sp0 - 24#64) (sz := 8) (cap := 24) (rem := 16)
      (nextAddr := sp0 - 16#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
    have s6 := X86.stackFrame_split_step (base := sp0 - 16#64) (sz := 8) (cap := 16) (rem := 8)
      (nextAddr := sp0 - 8#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
    refine X86.Entails.trans (X86.sepConj_mono_right _
      (X86.Entails.trans s1 (X86.sepConj_mono_right _
        (X86.Entails.trans s2 (X86.sepConj_mono_right _
          (X86.Entails.trans s3 (X86.sepConj_mono_right _
            (X86.Entails.trans s4 (X86.sepConj_mono_right _
              (X86.Entails.trans s5 (X86.sepConj_mono_right _ s6))))))))))) (by sep_perm)
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hCarve))) ?_
  have h00 := X86.step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (bs := [0x55#8]) (rb := rb)
    (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (by simpa [BitVec.add_zero] using fmtWrite_noReloc hreal 0 1 [0x55#8] (by decide +kernel) (by decide +kernel))
    h00 (by sep_perm) ?_
  have h01 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64) (dst := .rbp) (src := .rsp)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (rb := rb.writeReg64 .rsp (sp0 - 8#64))
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [readReg64_writeReg64_self] at h01
  refine step_bind (fmtWrite_noReloc hreal 1 3 [0x48#8, 0x89#8, 0xe5#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h01) (by sep_perm) ?_
  -- Collapse every push/sub into depth ≤ 2 by rewriting `.rsp` in-place via `writeReg64_comm` + `writeReg64_writeReg64_self`!
  let rb02 := (rb.writeReg64 .rbp (sp0 - 8#64)).writeReg64 .rsp (sp0 - 8#64)
  have hrb02 : (rb.writeReg64 .rsp (sp0 - 8#64)).writeReg64 .rbp (sp0 - 8#64) = rb02 :=
    writeReg64_comm rb (by decide) _ _
  rw [hrb02]
  have h04 := X86.step_push_reg64 (cfg := cfg) (pc := base + 4#64) (src := .r15)
    (bs := [0x41#8, 0x57#8]) (rb := rb02) (hNoExt _) (by decide) (by decide) (by decide)
  have hsp16 : rb02.readReg64 .rsp - 8#64 = sp0 - 16#64 := by
    rw [readReg64_writeReg64_self, BitVec.sub_sub]; rfl
  have hr15 : rb02.readReg64 .r15 = rb.readReg64 .r15 := by
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  rw [hsp16, hr15] at h04
  dsimp only [rb02] at h04
  rw [writeReg64_writeReg64_self] at h04
  refine step_bind (fmtWrite_noReloc hreal 4 2 [0x41#8, 0x57#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h04) (by sep_perm) ?_
  let rb06 := (rb.writeReg64 .rbp (sp0 - 8#64)).writeReg64 .rsp (sp0 - 16#64)
  have h06 := X86.step_push_reg64 (cfg := cfg) (pc := base + 6#64) (src := .r14)
    (bs := [0x41#8, 0x56#8]) (rb := rb06) (hNoExt _) (by decide) (by decide) (by decide)
  have hsp24 : rb06.readReg64 .rsp - 8#64 = sp0 - 24#64 := by
    rw [readReg64_writeReg64_self, BitVec.sub_sub]; rfl
  have hr14 : rb06.readReg64 .r14 = rb.readReg64 .r14 := by
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  rw [hsp24, hr14] at h06
  dsimp only [rb06] at h06
  rw [writeReg64_writeReg64_self] at h06
  refine step_bind (fmtWrite_noReloc hreal 6 2 [0x41#8, 0x56#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h06) (by sep_perm) ?_
  let rb08 := (rb.writeReg64 .rbp (sp0 - 8#64)).writeReg64 .rsp (sp0 - 24#64)
  have h08 := X86.step_push_reg64 (cfg := cfg) (pc := base + 8#64) (src := .r13)
    (bs := [0x41#8, 0x55#8]) (rb := rb08) (hNoExt _) (by decide) (by decide) (by decide)
  have hsp32 : rb08.readReg64 .rsp - 8#64 = sp0 - 32#64 := by
    rw [readReg64_writeReg64_self, BitVec.sub_sub]; rfl
  have hr13 : rb08.readReg64 .r13 = rb.readReg64 .r13 := by
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  rw [hsp32, hr13] at h08
  dsimp only [rb08] at h08
  rw [writeReg64_writeReg64_self] at h08
  refine step_bind (fmtWrite_noReloc hreal 8 2 [0x41#8, 0x55#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h08) (by sep_perm) ?_
  let rb0a := (rb.writeReg64 .rbp (sp0 - 8#64)).writeReg64 .rsp (sp0 - 32#64)
  have h0a := X86.step_push_reg64 (cfg := cfg) (pc := base + 0xa#64) (src := .r12)
    (bs := [0x41#8, 0x54#8]) (rb := rb0a) (hNoExt _) (by decide) (by decide) (by decide)
  have hsp40 : rb0a.readReg64 .rsp - 8#64 = sp0 - 40#64 := by
    rw [readReg64_writeReg64_self, BitVec.sub_sub]; rfl
  have hr12 : rb0a.readReg64 .r12 = rb.readReg64 .r12 := by
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  rw [hsp40, hr12] at h0a
  dsimp only [rb0a] at h0a
  rw [writeReg64_writeReg64_self] at h0a
  refine step_bind (fmtWrite_noReloc hreal 0xa 2 [0x41#8, 0x54#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h0a) (by sep_perm) ?_
  let rb0c := (rb.writeReg64 .rbp (sp0 - 8#64)).writeReg64 .rsp (sp0 - 40#64)
  have h0c := X86.step_push_reg64 (cfg := cfg) (pc := base + 0xc#64) (src := .rbx)
    (bs := [0x53#8]) (rb := rb0c) (hNoExt _) (by decide) (by decide) (by decide)
  have hsp48 : rb0c.readReg64 .rsp - 8#64 = sp0 - 48#64 := by
    rw [readReg64_writeReg64_self, BitVec.sub_sub]; rfl
  have hrbx : rb0c.readReg64 .rbx = rb.readReg64 .rbx := by
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  rw [hsp48, hrbx] at h0c
  dsimp only [rb0c] at h0c
  rw [writeReg64_writeReg64_self] at h0c
  refine step_bind (fmtWrite_noReloc hreal 0xc 1 [0x53#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h0c) (by sep_perm) ?_
  let rb0d := (rb.writeReg64 .rbp (sp0 - 8#64)).writeReg64 .rsp (sp0 - 48#64)
  have h0d := step_sub_reg64_imm (cfg := cfg) (pc := base + 0xd#64) (r := .rsp) (imm := 0x38#64)
    (bs := [0x48#8, 0x83#8, 0xec#8, 0x38#8]) (rb := rb0d) (hNoExt _) (by decide) (by decide) (by decide)
  have hsp104 : rb0d.readReg64 .rsp - 0x38#64 = sp0 - 104#64 := by
    rw [readReg64_writeReg64_self, BitVec.sub_sub]; rfl
  rw [hsp104] at h0d
  dsimp only [rb0d] at h0d
  rw [writeReg64_writeReg64_self] at h0d
  refine step_bind (fmtWrite_noReloc hreal 0xd 4 [0x48#8, 0x83#8, 0xec#8, 0x38#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h0d) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb11 hrb11 => ?_
  have hrsp11 : rb11.readReg64 .rsp = sp0 - 104#64 := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_self]
  have hrbp11 : rb11.readReg64 .rbp = sp0 - 8#64 := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hrcx11 : rb11.readReg64 .rcx = rb.readReg64 .rcx := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  have hrdx11 : rb11.readReg64 .rdx = rb.readReg64 .rdx := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  have hrdi11 : rb11.readReg64 .rdi = rb.readReg64 .rdi := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  have hrsi11 : rb11.readReg64 .rsi = rb.readReg64 .rsi := by
    rw [hrb11, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide)]
  have hdf11 : rb11.rflags.df = rb.rflags.df := by
    rw [hrb11, rflags_setRFlags']; simp [computeSub, rflags_writeReg64']
  have h11 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x11#64) (dst := .rbx) (src := .rcx)
    (bs := [0x48#8, 0x89#8, 0xcb#8]) (rb := rb11) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hrcx11] at h11
  refine step_bind (fmtWrite_noReloc hreal 0x11 3 [0x48#8, 0x89#8, 0xcb#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h11) (by sep_perm) ?_
  let rb14 := rb11.writeReg64 .rbx (rb.readReg64 .rcx)
  have h14 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x14#64) (dst := .r13) (src := .rdx)
    (bs := [0x49#8, 0x89#8, 0xd5#8]) (rb := rb14) (hNoExt _) (by decide) (by decide) (by decide)
  have hrdx14 : rb14.readReg64 .rdx = rb.readReg64 .rdx := by
    rw [readReg64_writeReg64_of_ne _ (by decide), hrdx11]
  rw [hrdx14] at h14
  refine step_bind (fmtWrite_noReloc hreal 0x14 3 [0x49#8, 0x89#8, 0xd5#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h14) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb17 hrb17 => ?_
  have h17 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 0x17#64) (dst := .r14) (src := .rdi)
    (bs := [0x49#8, 0x89#8, 0xfe#8]) (rb := rb17) (hNoExt _) (by decide) (by decide) (by decide)
  have hrdi17 : rb17.readReg64 .rdi = rb.readReg64 .rdi := by
    rw [hrb17, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrdi11]
  rw [hrdi17] at h17
  refine step_bind (fmtWrite_noReloc hreal 0x17 3 [0x49#8, 0x89#8, 0xfe#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h17) (by sep_perm) ?_
  let rb1a := rb17.writeReg64 .r14 (rb.readReg64 .rdi)
  have h1a := step_test_reg8_imm (cfg := cfg) (pc := base + 0x1a#64) (r := .bl) (imm := 1#64)
    (bs := [0xf6#8, 0xc3#8, 0x01#8]) (rb := rb1a) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x1a 3 [0xf6#8, 0xc3#8, 0x01#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h1a) (by sep_perm) fun rbOut hAgree => ?_
  have hdf1a : rb1a.rflags.df = rb.rflags.df := by
    rw [rflags_writeReg64', hrb17, rflags_writeReg64', rflags_writeReg64', hdf11]
  have hbl1a : rb1a.readReg8 .bl = (rb.readReg64 .rcx).truncate 8 := by
    change (rb1a.readReg64 .rbx).truncate 8 = _
    rw [readReg64_writeReg64_of_ne _ (by decide), hrb17, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_self]
  refine X86.Reaches.mono_pre (by sep_perm) (hCont rbOut
    (by rw [← agree_gpr hAgree .rsp, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hrb17, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrsp11])
    (by rw [← agree_gpr hAgree .rbp, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hrb17, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrbp11])
    (by rw [← agree_gpr hAgree .rbx, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hrb17, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self])
    (by rw [← agree_gpr hAgree .r13, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hrb17, readReg64_writeReg64_self])
    (by rw [← agree_gpr hAgree .r14, readReg64_setRFlags, readReg64_writeReg64_self])
    (by rw [← agree_gpr hAgree .rsi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
        hrb17, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrsi11])
    (by simp only [← agree_zf hAgree, rflags_setRFlags', hbl1a, hdf1a]; rfl)
    (by rw [← agree_df hAgree, rflags_setRFlags']; simp [computeLogicFlags, hdf1a]))
/-- Shared 14-byte callee-saved epilogue (`add rsp, 0x38; pop rbx..rbp`) at offset `off`
    (`0x1b1` or `0x19b`), keeping register-update depth `≤ 2` via `reaches_abstract_rb`. -/
private theorem fmtWrite_epilogue_pops {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb0 rb : X86Regs} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (off : Nat)
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice coreFmtWriteAtom pl slice = true)
    (hB0 : off + 4 ≤ coreFmtWriteAtom.bytes.length)
    (hE0 : (coreFmtWriteAtom.bytes.drop off).take 4 = [0x48#8, 0x83#8, 0xc4#8, 0x38#8])
    (hB1 : (off + 4) + 1 ≤ coreFmtWriteAtom.bytes.length)
    (hE1 : (coreFmtWriteAtom.bytes.drop (off + 4)).take 1 = [0x5b#8])
    (hB2 : (off + 5) + 2 ≤ coreFmtWriteAtom.bytes.length)
    (hE2 : (coreFmtWriteAtom.bytes.drop (off + 5)).take 2 = [0x41#8, 0x5c#8])
    (hB3 : (off + 7) + 2 ≤ coreFmtWriteAtom.bytes.length)
    (hE3 : (coreFmtWriteAtom.bytes.drop (off + 7)).take 2 = [0x41#8, 0x5d#8])
    (hB4 : (off + 9) + 2 ≤ coreFmtWriteAtom.bytes.length)
    (hE4 : (coreFmtWriteAtom.bytes.drop (off + 9)).take 2 = [0x41#8, 0x5e#8])
    (hB5 : (off + 11) + 2 ≤ coreFmtWriteAtom.bytes.length)
    (hE5 : (coreFmtWriteAtom.bytes.drop (off + 11)).take 2 = [0x41#8, 0x5f#8])
    (hB6 : (off + 13) + 1 ≤ coreFmtWriteAtom.bytes.length)
    (hE6 : (coreFmtWriteAtom.bytes.drop (off + 13)).take 1 = [0x5d#8])
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hCont : ∀ rbOut : X86Regs,
      rbOut.readReg64 .rsp = rb0.readReg64 .rsp →
      rbOut.rflags.df = rb.rflags.df →
      rbOut.readReg64 .rbx = rb0.readReg64 .rbx →
      rbOut.readReg64 .rbp = rb0.readReg64 .rbp →
      rbOut.readReg64 .r12 = rb0.readReg64 .r12 →
      rbOut.readReg64 .r13 = rb0.readReg64 .r13 →
      rbOut.readReg64 .r14 = rb0.readReg64 .r14 →
      rbOut.readReg64 .r15 = rb0.readReg64 .r15 →
      (∀ r : Reg64, r ≠ .rsp → r ≠ .rbx → r ≠ .rbp → r ≠ .r12 → r ≠ .r13 → r ≠ .r14 → r ≠ .r15 →
        rbOut.readReg64 r = rb.readReg64 r) →
      X86.Reaches cfg (pl.atomAddr coreFmtWriteAtom.id + BitVec.ofNat 64 (off + 14))
        (X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ∗
          X86.regsOwn rbOut ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 32#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 40#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rb0.readReg64 .rsp - 48#64) .full (rb0.readReg64 .rbx) ∗ F)
        post) :
    X86.Reaches cfg (pl.atomAddr coreFmtWriteAtom.id + BitVec.ofNat 64 off)
      (X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ∗
        X86.regsOwn rb ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 48#64) .full (rb0.readReg64 .rbx) ∗ F)
      post := by
  let base := pl.atomAddr coreFmtWriteAtom.id
  let sp0 := rb0.readReg64 .rsp
  have h0 := step_add_reg64_imm (cfg := cfg) (pc := base + BitVec.ofNat 64 off) (r := .rsp)
    (imm := 0x38#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x38#8]) (rb := rb)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hsp48 : rb.readReg64 .rsp + 0x38#64 = sp0 - 48#64 := by rw [hRsp]; apply bv64_sub_add_eq; decide
  rw [hsp48] at h0
  refine step_bind (fmtWrite_noReloc hreal off 4 [0x48#8, 0x83#8, 0xc4#8, 0x38#8] hB0 hE0)
    (by simpa [bv64_add_ofNat] using h0) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb1 hrb1 => ?_
  have hsp1 : rb1.readReg64 .rsp = sp0 - 48#64 := by rw [hrb1, readReg64_setRFlags, readReg64_writeReg64_self]
  have hdf1 : rb1.rflags.df = rb.rflags.df := by rw [hrb1, rflags_setRFlags']; simp [computeAdd]
  have hoth1 : ∀ r, r ≠ .rsp → rb1.readReg64 r = rb.readReg64 r := fun r hr => by
    rw [hrb1, readReg64_setRFlags, readReg64_writeReg64_of_ne _ hr.symm]
  have h1 := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 4))
    (dst := .rbx) (bs := [0x5b#8]) (rb := rb1) (v := rb0.readReg64 .rbx) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hsp1] at h1
  refine step_bind (fmtWrite_noReloc hreal (off + 4) 1 [0x5b#8] hB1 hE1)
    (by simpa [bv64_add_ofNat, Nat.add_assoc] using h1) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) (reaches_abstract_rb fun rb2 hrb2 => ?_)
  have hsp2 : rb2.readReg64 .rsp = sp0 - 40#64 := by
    rw [hrb2, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; apply bv64_sub_add_eq; decide
  have hdf2 : rb2.rflags.df = rb.rflags.df := by rw [hrb2, rflags_writeReg64', rflags_writeReg64', hdf1]
  have hrbx2 : rb2.readReg64 .rbx = rb0.readReg64 .rbx := by
    rw [hrb2, readReg64_writeReg64_self]
  have hoth2 : ∀ r, r ≠ .rsp → r ≠ .rbx → rb2.readReg64 r = rb.readReg64 r := fun r hr1 hr2 => by
    rw [hrb2, readReg64_writeReg64_of_ne _ hr2.symm, readReg64_writeReg64_of_ne _ hr1.symm, hoth1 r hr1]
  have h2 := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 5))
    (dst := .r12) (bs := [0x41#8, 0x5c#8]) (rb := rb2) (v := rb0.readReg64 .r12) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hsp2] at h2
  refine step_bind (fmtWrite_noReloc hreal (off + 5) 2 [0x41#8, 0x5c#8] hB2 hE2)
    (by simpa [bv64_add_ofNat, Nat.add_assoc] using h2) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) (reaches_abstract_rb fun rb3 hrb3 => ?_)
  have hsp3 : rb3.readReg64 .rsp = sp0 - 32#64 := by
    rw [hrb3, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; apply bv64_sub_add_eq; decide
  have hdf3 : rb3.rflags.df = rb.rflags.df := by rw [hrb3, rflags_writeReg64', rflags_writeReg64', hdf2]
  have hrbx3 : rb3.readReg64 .rbx = rb0.readReg64 .rbx := by
    rw [hrb3, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrbx2]
  have hr12_3 : rb3.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrb3, readReg64_writeReg64_self]
  have hoth3 : ∀ r, r ≠ .rsp → r ≠ .rbx → r ≠ .r12 → rb3.readReg64 r = rb.readReg64 r := fun r h1 h2 h3 => by
    rw [hrb3, readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h1.symm, hoth2 r h1 h2]
  have h3 := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 7))
    (dst := .r13) (bs := [0x41#8, 0x5d#8]) (rb := rb3) (v := rb0.readReg64 .r13) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hsp3] at h3
  refine step_bind (fmtWrite_noReloc hreal (off + 7) 2 [0x41#8, 0x5d#8] hB3 hE3)
    (by simpa [bv64_add_ofNat, Nat.add_assoc] using h3) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) (reaches_abstract_rb fun rb4 hrb4 => ?_)
  have hsp4 : rb4.readReg64 .rsp = sp0 - 24#64 := by
    rw [hrb4, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; apply bv64_sub_add_eq; decide
  have hdf4 : rb4.rflags.df = rb.rflags.df := by rw [hrb4, rflags_writeReg64', rflags_writeReg64', hdf3]
  have hrbx4 : rb4.readReg64 .rbx = rb0.readReg64 .rbx := by
    rw [hrb4, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrbx3]
  have hr12_4 : rb4.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrb4, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr12_3]
  have hr13_4 : rb4.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrb4, readReg64_writeReg64_self]
  have hoth4 : ∀ r, r ≠ .rsp → r ≠ .rbx → r ≠ .r12 → r ≠ .r13 → rb4.readReg64 r = rb.readReg64 r :=
    fun r h1 h2 h3 h4 => by
      rw [hrb4, readReg64_writeReg64_of_ne _ h4.symm, readReg64_writeReg64_of_ne _ h1.symm, hoth3 r h1 h2 h3]
  have h4 := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 9))
    (dst := .r14) (bs := [0x41#8, 0x5e#8]) (rb := rb4) (v := rb0.readReg64 .r14) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hsp4] at h4
  refine step_bind (fmtWrite_noReloc hreal (off + 9) 2 [0x41#8, 0x5e#8] hB4 hE4)
    (by simpa [bv64_add_ofNat, Nat.add_assoc] using h4) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) (reaches_abstract_rb fun rb5 hrb5 => ?_)
  have hsp5 : rb5.readReg64 .rsp = sp0 - 16#64 := by
    rw [hrb5, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; apply bv64_sub_add_eq; decide
  have hdf5 : rb5.rflags.df = rb.rflags.df := by rw [hrb5, rflags_writeReg64', rflags_writeReg64', hdf4]
  have hrbx5 : rb5.readReg64 .rbx = rb0.readReg64 .rbx := by
    rw [hrb5, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrbx4]
  have hr12_5 : rb5.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrb5, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr12_4]
  have hr13_5 : rb5.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrb5, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr13_4]
  have hr14_5 : rb5.readReg64 .r14 = rb0.readReg64 .r14 := by
    rw [hrb5, readReg64_writeReg64_self]
  have hoth5 : ∀ r, r ≠ .rsp → r ≠ .rbx → r ≠ .r12 → r ≠ .r13 → r ≠ .r14 →
      rb5.readReg64 r = rb.readReg64 r := fun r h1 h2 h3 h4 h5 => by
    rw [hrb5, readReg64_writeReg64_of_ne _ h5.symm, readReg64_writeReg64_of_ne _ h1.symm, hoth4 r h1 h2 h3 h4]
  have h5 := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 11))
    (dst := .r15) (bs := [0x41#8, 0x5f#8]) (rb := rb5) (v := rb0.readReg64 .r15) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hsp5] at h5
  refine step_bind (fmtWrite_noReloc hreal (off + 11) 2 [0x41#8, 0x5f#8] hB5 hE5)
    (by simpa [bv64_add_ofNat, Nat.add_assoc] using h5) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) (reaches_abstract_rb fun rb6 hrb6 => ?_)
  have hsp6 : rb6.readReg64 .rsp = sp0 - 8#64 := by
    rw [hrb6, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; apply bv64_sub_add_eq; decide
  have hdf6 : rb6.rflags.df = rb.rflags.df := by rw [hrb6, rflags_writeReg64', rflags_writeReg64', hdf5]
  have hrbx6 : rb6.readReg64 .rbx = rb0.readReg64 .rbx := by
    rw [hrb6, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrbx5]
  have hr12_6 : rb6.readReg64 .r12 = rb0.readReg64 .r12 := by
    rw [hrb6, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr12_5]
  have hr13_6 : rb6.readReg64 .r13 = rb0.readReg64 .r13 := by
    rw [hrb6, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr13_5]
  have hr14_6 : rb6.readReg64 .r14 = rb0.readReg64 .r14 := by
    rw [hrb6, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr14_5]
  have hr15_6 : rb6.readReg64 .r15 = rb0.readReg64 .r15 := by
    rw [hrb6, readReg64_writeReg64_self]
  have hoth6 : ∀ r, r ≠ .rsp → r ≠ .rbx → r ≠ .r12 → r ≠ .r13 → r ≠ .r14 → r ≠ .r15 →
      rb6.readReg64 r = rb.readReg64 r := fun r h1 h2 h3 h4 h5 h6 => by
    rw [hrb6, readReg64_writeReg64_of_ne _ h6.symm, readReg64_writeReg64_of_ne _ h1.symm, hoth5 r h1 h2 h3 h4 h5]
  have h6 := X86.step_pop_reg64 (cfg := cfg) (pc := base + BitVec.ofNat 64 (off + 13))
    (dst := .rbp) (bs := [0x5d#8]) (rb := rb6) (v := rb0.readReg64 .rbp) (q := .full)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hsp6] at h6
  refine step_bind (fmtWrite_noReloc hreal (off + 13) 1 [0x5d#8] hB6 hE6)
    (by simpa [bv64_add_ofNat, Nat.add_assoc] using h6) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))) (reaches_abstract_rb fun rbOut hrbOut => ?_)
  refine X86.Reaches.mono_pre (by sep_perm) (hCont rbOut
    (by rw [hrbOut, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; exact bv64_sub_add_zero _ _)
    (by rw [hrbOut, rflags_writeReg64', rflags_writeReg64', hdf6])
    (by rw [hrbOut, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrbx6])
    (by rw [hrbOut, readReg64_writeReg64_self])
    (by rw [hrbOut, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr12_6])
    (by rw [hrbOut, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr13_6])
    (by rw [hrbOut, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr14_6])
    (by rw [hrbOut, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr15_6])
    (fun r h1 h2 h3 h4 h5 h6 h7 => by
      rw [hrbOut, readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h1.symm,
        hoth6 r h1 h2 h4 h5 h6 h7]))
/-- Execute `0x1ab` (`xor eax, eax; jmp 0x1b1`) + the 15-byte epilogue (`0x1b1..0x1bf`) of
    `core::fmt::write` and finish `FnSpecAt` returning `rax = 0#64`. -/
private theorem fmtWrite_ret_ok {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb0 rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {PostFn : X86Regs → X86.SepProp}
    {Drop : X86.SepProp}
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice coreFmtWriteAtom pl slice = true)
    (hCap : 104 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hDf : rb.rflags.df = rb0.rflags.df)
    (hPost : ∀ rb', rb'.readReg64 .rax = 0#64 → PostFn rb' = PostFn (rb.writeReg64 .rax 0#64)) :
    X86.Reaches cfg (pl.atomAddr coreFmtWriteAtom.id + 0x1ab#64)
      (X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ∗
        X86.regsOwn rb ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 32#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 40#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rb0.readReg64 .rsp - 48#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToUninit (rb0.readReg64 .rsp - 104#64) 56 ∗
        X86.stackBytes (rb0.readReg64 .rsp - 104#64) (cap - 104) ∗
        PostFn (rb.writeReg64 .rax 0#64) ∗ Drop)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗ PostFn rbOut) := by
  let base := pl.atomAddr coreFmtWriteAtom.id
  let sp0 := rb0.readReg64 .rsp
  have h1ab := step_xor_reg32_self (cfg := cfg) (pc := base + 0x1ab#64) (r := .rax)
    (bs := [0x31#8, 0xc0#8]) (rb := rb) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x1ab 2 [0x31#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h1ab) (by sep_perm) fun rbA hAgreeA => ?_
  have h1ad := step_jmp_rel (cfg := cfg) (pc := base + 0x1ad#64) (disp := 2#64)
    (bs := [0xeb#8, 0x02#8]) (rb := rbA) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (fmtWrite_noReloc hreal 0x1ad 2 [0xeb#8, 0x02#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h1ad) (by sep_perm) ?_
  have hRspA : rbA.readReg64 .rsp = sp0 - 104#64 := by
    have := agree_gpr hAgreeA .rsp
    simpa [readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp, sp0] using this.symm
  have hRaxA : rbA.readReg64 .rax = 0#64 := by
    have := agree_gpr hAgreeA .rax
    simpa [readReg64_setRFlags, readReg64_writeReg64_self] using this.symm
  have hDfA : rbA.rflags.df = rb0.rflags.df := by
    have := agree_df hAgreeA
    simpa [rflags_setRFlags', computeLogicFlags, hDf] using this.symm
  refine X86.Reaches.mono_pre (by sep_perm)
    (fmtWrite_epilogue_pops 0x1b1 hNoExt hreal
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      hRspA fun rb7 hsp7 hdf7 hrbx7 hrbp7 hr12_7 hr13_7 hr14_7 hr15_7 hoth7 => ?_)
  have h1bf := X86.step_ret (cfg := cfg) (pc := base + 0x1bf#64)
    (rb := rb7) (retAddr := retAddr) (q := .full) (hNoExt _)
  rw [hsp7] at h1bf
  refine X86.Reaches.bupd_post (X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ (fmtWrite_noReloc hreal 0x1bf 1 [0xc3#8] (by decide +kernel) (by decide +kernel)))
      (by unfold X86.retSlot; sep_perm))
    (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.codeAt base slice ∗
       X86.ptsToU64 (sp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
       X86.ptsToU64 (sp0 - 16#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 (sp0 - 24#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (sp0 - 32#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (sp0 - 40#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (sp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToUninit (sp0 - 104#64) 56 ∗
       X86.stackBytes (sp0 - 104#64) (cap - 104) ∗
       PostFn (rb.writeReg64 .rax 0#64) ∗ Drop) h1bf))
  let rbOut := rb7.writeReg64 .rsp (sp0 + 8#64)
  have hPres : SysvPreserved sysv6Cc rb0 rbOut :=
    sysvPreserved_of_same_calleeSaved
      (by simp only [rbOut, readReg64_writeReg64_self, sp0])
      (by simp only [rbOut, rflags_writeReg64', hdf7, hDfA])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrbx7])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hrbp7])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hr12_7])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hr13_7])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hr14_7])
      (by rw [readReg64_writeReg64_of_ne _ (by decide), hr15_7])
  have hRaxOut : rbOut.readReg64 .rax = 0#64 := by
    rw [readReg64_writeReg64_of_ne _ (by decide),
      hoth7 .rax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hRaxA]
  have hJoin := fmtWrite_reclaim_frame (sp0 := sp0) (rbp0 := rb0.readReg64 .rbp)
    (r15 := rb0.readReg64 .r15) (r14 := rb0.readReg64 .r14) (r13 := rb0.readReg64 .r13)
    (r12 := rb0.readReg64 .r12) (rbx := rb0.readReg64 .rbx) hCap hCap264
  refine X86.Entails.trans (by unfold X86.retSlot; sep_perm :
    _ ⊢ ((X86.ptsToU64 (sp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (sp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (sp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (sp0 - 32#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (sp0 - 40#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (sp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToUninit (sp0 - 104#64) 56 ∗
          X86.stackBytes (sp0 - 104#64) (cap - 104)) ∗
         (⌜pc' = retAddr⌝ ∗ X86.codeAt base slice ∗ X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗
          PostFn (rb.writeReg64 .rax 0#64) ∗ Drop))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hJoin) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  rw [← hPost rbOut hRaxOut]
  exact finish_fnSpec_post (rb := rb0) (rb' := rbOut) (pc' := pc') (retAddr := retAddr)
    (cap := cap) (PostFn := PostFn) (Drop := X86.codeAt base slice ∗ Drop) hPres
    (by sep_perm)

-- ═════════════════════════════════════════════════════════════════════════════
-- Theorem 1: Fast Single-Literal-String Path (`coreFmtWrite_lit_fnSpecAt`)
-- ═════════════════════════════════════════════════════════════════════════════

public theorem coreFmtWrite_lit_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (outputData outputVtable writeStrFn strPtr strLen : BitVec 64) (qVt : Dfrac)
    (P : X86.SepProp) (Q : List Val → X86.SepProp) (writeStrStackNeed : Nat)
    (hAddr : pl.symAddr coreFmtWriteSym = pl.atomAddr coreFmtWriteAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded coreFmtWriteAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteStr : FnSpecAt runCfg writeStrFn ctx
      { cc := sysv6Cc
        stackNeed := writeStrStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
                ⌜a0 = outputData ∧ a1 = strPtr ∧ a2 = strLen⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ rets => Q rets } }) :
    FnSpecAt runCfg (pl.symAddr coreFmtWriteSym) ctx
      (coreFmtWriteLitFnSpec outputData outputVtable writeStrFn strPtr strLen qVt P Q
        writeStrStackNeed tls) := by
  intro rb retAddr cap hAlign hDf hCap
  rw [hAddr]
  dsimp only [coreFmtWriteLitFnSpec]
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = outputData ∧ rb.readReg64 .rsi = outputVtable ∧
          rb.readReg64 .rdx = strPtr ∧
          rb.readReg64 .rcx = (strLen <<< 1) ||| 1#64 ∧ strLen.toNat < 2 ^ 63⌝ ∗
         (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P))) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hrsi, hrdx, hrcx, hLenLt⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗
         (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P))) ?_
  refine reaches_stackBytes_bounds fun _ hCap264 => ?_
  have hCap104 : 104 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) hCap
  have hCapCallee : writeStrStackNeed ≤ cap := Nat.le_trans (Nat.le_max_right _ _) hCap
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P)))
      (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
        (X86.sepConj_mono_left _ hCode)))) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (CodeAtomLoaded coreFmtWriteAtom pl ∗
         (ctx ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P))) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  let base := pl.atomAddr coreFmtWriteAtom.id
  let sp0 := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm)
    (fmtWrite_prologue (rb := rb) (F := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P) hNoExt hreal hCap104 hCap264 ?_)
  dsimp only []; intro rb1d hrsp1d _ hrbx1d hr13_1d hr14_1d hrsi1d hzf1d hdf1d
  have hzf : rb1d.rflags.zf = false := by
    rw [hzf1d, hrcx]
    rw [bv64_test_bit0_odd strLen]; simp [computeLogicFlags, opSizeMask]
  have h1d := step_jcc_rel (cfg := runCfg) (pc := base + 0x1d#64) (cc := .ne) (disp := 0x168#64)
    (bs := [0x0f#8, 0x85#8, 0x68#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb1d)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [show X86.evalCond .ne rb1d.rflags = true by simp [X86.evalCond, hzf]] at h1d
  refine step_bind (fmtWrite_noReloc hreal 0x1d 6 [0x0f#8, 0x85#8, 0x68#8, 0x01#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h1d) (by sep_perm) ?_
  have h18b := step_shr_reg64_one (cfg := runCfg) (pc := base + 0x18b#64) (dst := .rbx)
    (bs := [0x48#8, 0xd1#8, 0xeb#8]) (rb := rb1d) (hNoExt _) (by decide) (by decide) (by decide)
  refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x18b 3 [0x48#8, 0xd1#8, 0xeb#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h18b) (by sep_perm) fun rb18e hAgree18e => ?_
  have hrsi18e : rb18e.readReg64 .rsi = outputVtable := by
    rw [← agree_gpr hAgree18e .rsi, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrsi1d, hrsi]
  have hr14_18e : rb18e.readReg64 .r14 = outputData := by
    rw [← agree_gpr hAgree18e .r14, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hr14_1d, hrdi]
  have hr13_18e : rb18e.readReg64 .r13 = strPtr := by
    rw [← agree_gpr hAgree18e .r13, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hr13_1d, hrdx]
  have hrbx18e : rb18e.readReg64 .rbx = strLen := by
    rw [← agree_gpr hAgree18e .rbx, readReg64_setRFlags, readReg64_writeReg64_self, hrbx1d, hrcx]
    exact bv64_shr1_shl1_or1 hLenLt
  have hrsp18e : rb18e.readReg64 .rsp = sp0 - 104#64 := by
    rw [← agree_gpr hAgree18e .rsp, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hrsp1d]
  have hdf18e : rb18e.rflags.df = false := by
    rw [← agree_df hAgree18e, rflags_setRFlags', hdf1d, hDf]
  have h18e := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x18e#64) (dst := .rax)
    (base := .rsi) (disp := 0x18#64) (bs := [0x48#8, 0x8b#8, 0x46#8, 0x18#8]) (rb := rb18e)
    (q := qVt) (v := writeStrFn) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hrsi18e] at h18e
  refine step_bind (fmtWrite_noReloc hreal 0x18e 4 [0x48#8, 0x8b#8, 0x46#8, 0x18#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h18e) (by sep_perm) ?_
  let rb192 := rb18e.writeReg64 .rax writeStrFn
  have h192 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x192#64) (dst := .rdi) (src := .r14)
    (bs := [0x4c#8, 0x89#8, 0xf7#8]) (rb := rb192) (hNoExt _) (by decide) (by decide) (by decide)
  rw [show rb192.readReg64 .r14 = outputData by rw [readReg64_writeReg64_of_ne _ (by decide), hr14_18e]] at h192
  refine step_bind (fmtWrite_noReloc hreal 0x192 3 [0x4c#8, 0x89#8, 0xf7#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h192) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb195 hrb195 => ?_
  have h195 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x195#64) (dst := .rsi) (src := .r13)
    (bs := [0x4c#8, 0x89#8, 0xee#8]) (rb := rb195) (hNoExt _) (by decide) (by decide) (by decide)
  rw [show rb195.readReg64 .r13 = strPtr by
    rw [hrb195, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hr13_18e]] at h195
  refine step_bind (fmtWrite_noReloc hreal 0x195 3 [0x4c#8, 0x89#8, 0xee#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h195) (by sep_perm) ?_
  let rb198 := rb195.writeReg64 .rsi strPtr
  have h198 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x198#64) (dst := .rdx) (src := .rbx)
    (bs := [0x48#8, 0x89#8, 0xda#8]) (rb := rb198) (hNoExt _) (by decide) (by decide) (by decide)
  rw [show rb198.readReg64 .rbx = strLen by
    rw [readReg64_writeReg64_of_ne _ (by decide), hrb195, readReg64_writeReg64_of_ne _ (by decide),
      readReg64_writeReg64_of_ne _ (by decide), hrbx18e]] at h198
  refine step_bind (fmtWrite_noReloc hreal 0x198 3 [0x48#8, 0x89#8, 0xda#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h198) (by sep_perm) ?_
  refine reaches_abstract_rb fun rb19b hrb19b => ?_
  have hsp19b : rb19b.readReg64 .rsp = sp0 - 104#64 := by
    rw [hrb19b, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb195, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide), hrsp18e]
  refine X86.Reaches.mono_pre (by sep_perm)
    (fmtWrite_epilogue_pops 0x19b hNoExt hreal
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      hsp19b fun rbTail hRspTail hdfTail' hrbxTail hrbpTail hr12Tail hr13Tail hr14Tail hr15Tail hothTail => ?_)
  have hraxTail : rbTail.readReg64 .rax = writeStrFn := by
    rw [hothTail .rax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrb19b, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb195, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have h1a9 := step_jmp_reg64 (cfg := runCfg) (pc := base + 0x1a9#64) (r := .rax)
    (bs := [0xff#8, 0xe0#8]) (rb := rbTail) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hraxTail] at h1a9
  refine step_bind (fmtWrite_noReloc hreal 0x1a9 2 [0xff#8, 0xe0#8] (by decide +kernel) (by decide +kernel))
    h1a9 (by sep_perm) ?_
  have hJoin := fmtWrite_reclaim_frame (sp0 := sp0) (rbp0 := rb.readReg64 .rbp)
    (r15 := rb.readReg64 .r15) (r14 := rb.readReg64 .r14) (r13 := rb.readReg64 .r13)
    (r12 := rb.readReg64 .r12) (rbx := rb.readReg64 .rbx) hCap104 hCap264
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbp) ∗
            X86.ptsToU64 (sp0 - 16#64) .full (rb.readReg64 .r15) ∗
            X86.ptsToU64 (sp0 - 24#64) .full (rb.readReg64 .r14) ∗
            X86.ptsToU64 (sp0 - 32#64) .full (rb.readReg64 .r13) ∗
            X86.ptsToU64 (sp0 - 40#64) .full (rb.readReg64 .r12) ∗
            X86.ptsToU64 (sp0 - 48#64) .full (rb.readReg64 .rbx) ∗
            X86.ptsToUninit (sp0 - 104#64) 56 ∗
            X86.stackBytes (sp0 - 104#64) (cap - 104)) ∗
           (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
            X86.regsOwn rbTail ∗ X86.retSlot sp0 retAddr ∗
            X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ P)))
      (X86.Entails.trans (X86.sepConj_mono_left _ hJoin) (X86.bupd_frame_r _ _))) ?_
  have hDfTail : rbTail.rflags.df = false := by
    rw [hdfTail', hrb19b, rflags_writeReg64', rflags_writeReg64', hrb195,
      rflags_writeReg64', rflags_writeReg64', hdf18e]
  have hRdiTail : rbTail.readReg64 .rdi = outputData := by
    rw [hothTail .rdi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrb19b, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
      hrb195, readReg64_writeReg64_self]
  have hRsiTail : rbTail.readReg64 .rsi = strPtr := by
    rw [hothTail .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrb19b, readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
  have hRdxTail : rbTail.readReg64 .rdx = strLen := by
    rw [hothTail .rdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hrb19b, readReg64_writeReg64_self]
  have hTail := hWriteStr rbTail retAddr cap (by rw [hRspTail]; exact hAlign) hDfTail hCapCallee
  have hTailF := X86.Reaches.frame
    (X86.codeAt base slice ∗ X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn) hTail
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hTailF
  · rw [hRspTail, Helpers.readCallConvArgs_sysv6, hRdiTail, hRsiTail, hRdxTail]; dsimp only []
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
            ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rbTail ∗
            X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap) ∗ P)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left (show outputData = outputData ∧ strPtr = strPtr ∧ strLen = strLen from ⟨rfl, rfl, rfl⟩)
        (X86.Entails.refl _))) (by sep_perm)
  · rw [hRspTail]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rb' => ?_
    refine X86.Entails.trans (by sep_perm) ?_
    refine X86.pure_sepConj_elim_left fun hPresTail => ?_
    have hPres0 : SysvPreserved sysv6Cc rb rb' :=
      sysvPreserved_of_same_calleeSaved
        (by have hr := hPresTail.rsp_eq; rw [hRspTail] at hr; exact hr)
        (by have hd := hPresTail.df_eq; rw [hDfTail] at hd; exact hd.trans hDf.symm)
        ((sysvPreserved_gpr' hPresTail .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])).trans hrbxTail)
        ((sysvPreserved_gpr' hPresTail .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])).trans hrbpTail)
        ((sysvPreserved_gpr' hPresTail .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])).trans hr12Tail)
        ((sysvPreserved_gpr' hPresTail .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])).trans hr13Tail)
        ((sysvPreserved_gpr' hPresTail .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])).trans hr14Tail)
        ((sysvPreserved_gpr' hPresTail .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])).trans hr15Tail)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    refine X86.pure_sepConj_intro_left hPres0 ?_
    dsimp only []
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.regsOwn rb' ∗ X86.retSlot sp0 retAddr ∗ X86.stackBytes sp0 cap ∗
            X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗ Q (readCallConvRets sysv6Cc rb')) ∗
           X86.codeAt base slice))
      (X86.sepConj_elim_left _ (X86.codeAt base slice))

-- ═════════════════════════════════════════════════════════════════════════════
-- Theorem 2: General Template-Interpreter Path (`coreFmtWrite_template_fnSpecAt`)
-- ═════════════════════════════════════════════════════════════════════════════
/-- First tag byte of a `FmtPiece`. -/
private def FmtPiece.tagByte : FmtPiece → BitVec 8
  | .lit bs _ _ => BitVec.ofNat 8 bs.length
  | .lit16 _ _ => 0x80#8
  | .placeholder _ _ => 0xc0#8

/-- Byte length of `p.encode`. -/
private def FmtPiece.encLen (p : FmtPiece) : Nat := p.encode.length

/-- Number of arguments consumed by `p` (`1` for `placeholder`, `0` otherwise). -/
private def FmtPiece.argDelta : FmtPiece → Nat
  | .placeholder _ _ => 1
  | _ => 0

/-- Step a single `FmtPiece` `p` from `0x60` (`lea r12, [r13 + 1]`) back to `0x50`
    (with `r12 = curPtr + p.encLen` and `argIdx' = argIdx + p.argDelta`), shared by both
    the initial entry (`0x44 -> 0x60`) and subsequent loop iterations (`0x50 -> 0x60`). -/
private theorem fmtWrite_step_at_60 {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {outputData outputVtable writeStrFn argsPtr curPtr : BitVec 64}
    {qTmpl qArgs : Dfrac} {calleeStackNeed cap argIdx : Nat}
    {sp0 : BitVec 64} {rb : X86Regs} {Inv : List FmtPiece → X86.SepProp}
    {p : FmtPiece} {rest : List FmtPiece} {F : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice coreFmtWriteAtom pl slice = true)
    (hAlignSp1 : X86.rspAligned16 (sp0 - 104#64))
    (hSp1Ge8 : 8 ≤ (sp0 - 104#64).toNat)
    (hCap : 112 + calleeStackNeed ≤ cap)
    (hLen : (encodeFmtTemplate (p :: rest)).length ≤ 2 ^ 64)
    (hArgsBound : 16 * (argIdx + (FmtPiece.argsOf (p :: rest)).length) < 2 ^ 64)
    (hRsp : rb.readReg64 .rsp = sp0 - 104#64)
    (hRbp : rb.readReg64 .rbp = sp0 - 8#64)
    (hRbx : rb.readReg64 .rbx = argsPtr)
    (hR13 : rb.readReg64 .r13 = curPtr)
    (hR14 : rb.readReg64 .r14 = outputData)
    (hAl : rb.readReg8 .al = p.tagByte)
    (hDf : rb.rflags.df = false)
    (hWriteStr : ∀ (piecePtr : BitVec 64) (bs : List (BitVec 8)) (rem : List FmtPiece),
      (∀ (hpos : 1 ≤ bs.length) (hlt : bs.length < 128),
        FnSpecAt runCfg writeStrFn ctx
          (dynWriteStrOkFnSpec outputData piecePtr (BitVec.ofNat 64 bs.length)
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv (.lit bs hpos hlt :: rem))
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv rem) calleeStackNeed tls)) ∧
      (∀ (hlt : bs.length < 65536),
        FnSpecAt runCfg writeStrFn ctx
          (dynWriteStrOkFnSpec outputData piecePtr (BitVec.ofNat 64 bs.length)
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv (.lit16 bs hlt :: rem))
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv rem) calleeStackNeed tls)))
    (hFmtArg : ∀ (valPtr fmtFn fmtPtr : BitVec 64) (rem : List FmtPiece),
      FnSpecAt runCfg fmtFn ctx
        (fmtArgOkFnSpec valPtr fmtPtr outputData outputVtable
          (Inv (.placeholder valPtr fmtFn :: rem)) (Inv rem) calleeStackNeed tls))
    (hCont : ∀ rbNext : X86Regs,
      rbNext.readReg64 .rsp = sp0 - 104#64 →
      rbNext.readReg64 .rbp = sp0 - 8#64 →
      rbNext.readReg64 .rbx = argsPtr →
      rbNext.readReg64 .r12 = curPtr + BitVec.ofNat 64 p.encLen →
      rbNext.readReg64 .r14 = outputData →
      rbNext.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr coreFmtWriteAtom.id + 0x50#64)
        (X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ∗ ctx ∗ tlsRes tls ∗
          X86.regsOwn rbNext ∗
          X86.ptsToU64 ((sp0 - 8#64) - 0x30#64) .full (BitVec.ofNat 64 (argIdx + p.argDelta)) ∗
          X86.ptsToUninit ((sp0 - 8#64) - 0x48#64) 24 ∗
          X86.ptsToU64 ((sp0 - 8#64) - 0x50#64) .full outputVtable ∗
          X86.ptsToU64 ((sp0 - 8#64) - 0x58#64) .full writeStrFn ∗
          X86.stackBytes (sp0 - 104#64) (cap - 104) ∗
          X86.ptsTo curPtr qTmpl p.encode ∗
          X86.ptsTo (curPtr + BitVec.ofNat 64 p.encLen) qTmpl (encodeFmtTemplate rest) ∗
          fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (p :: rest)) ∗
          Inv rest ∗ F)
        post) :
    X86.Reaches runCfg (pl.atomAddr coreFmtWriteAtom.id + 0x60#64)
      (X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ∗ ctx ∗ tlsRes tls ∗
        X86.regsOwn rb ∗
        X86.ptsToU64 ((sp0 - 8#64) - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
        X86.ptsToUninit ((sp0 - 8#64) - 0x48#64) 24 ∗
        X86.ptsToU64 ((sp0 - 8#64) - 0x50#64) .full outputVtable ∗
        X86.ptsToU64 ((sp0 - 8#64) - 0x58#64) .full writeStrFn ∗
        X86.stackBytes (sp0 - 104#64) (cap - 104) ∗
        X86.ptsTo curPtr qTmpl (encodeFmtTemplate (p :: rest)) ∗
        fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (p :: rest)) ∗
        Inv (p :: rest) ∗ F)
      post := by
  let base := pl.atomAddr coreFmtWriteAtom.id
  let rbp := sp0 - 8#64
  let sp1 := sp0 - 104#64
  -- 0x60: lea r12, [r13 + 1]
  have h60 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x60#64) (dst := .r12)
    (base := .r13) (disp := 1#64) (bs := [0x4d#8, 0x8d#8, 0x65#8, 0x01#8]) (rb := rb)
    (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (fmtWrite_noReloc hreal 0x60 4 [0x4d#8, 0x8d#8, 0x65#8, 0x01#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h60) (by sep_perm) ?_
  let rb64 := rb.writeReg64 .r12 (rb.readReg64 .r13 + 1#64)
  -- 0x64: movzx r15d, al
  have h64 := step_movzx_reg32_reg8 (cfg := runCfg) (pc := base + 0x64#64) (dst := .r15)
    (src := .al) (bs := [0x44#8, 0x0f#8, 0xb6#8, 0xf8#8]) (rb := rb64)
    (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind (fmtWrite_noReloc hreal 0x64 4 [0x44#8, 0x0f#8, 0xb6#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h64) (by sep_perm) ?_
  let rb68 := rb64.writeReg64 .r15 ((rb64.readReg8 .al).zeroExtend 64)
  -- 0x68: test al, al
  have h68 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x68#64) (r1 := .al) (r2 := .al)
    (bs := [0x84#8, 0xc0#8]) (rb := rb68) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
  refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x68 2 [0x84#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h68) (by sep_perm) fun rb6a hAgree6a => ?_
  have hal68 : rb68.readReg8 .al = p.tagByte := by
    change (rb68.readReg64 .rax).truncate 8 = p.tagByte
    simp [rb68, rb64, readReg64_writeReg64_of_ne]
    exact hAl
  cases p with
  | lit bs hpos hlt =>
    have hEncEq : encodeFmtTemplate (.lit bs hpos hlt :: rest) =
        (BitVec.ofNat 8 bs.length :: bs) ++ encodeFmtTemplate rest := by
      simp [encodeFmtTemplate, FmtPiece.encode]
    have hSplit1 : X86.ptsTo curPtr qTmpl (encodeFmtTemplate (.lit bs hpos hlt :: rest)) =
        (X86.ptsTo curPtr qTmpl [BitVec.ofNat 8 bs.length] ∗
         X86.ptsTo (curPtr + 1#64) qTmpl bs ∗
         X86.ptsTo (curPtr + 1#64 + BitVec.ofNat 64 bs.length) qTmpl (encodeFmtTemplate rest)) := by
      rw [hEncEq, List.cons_append, ptsTo_append_single (by rw [← List.cons_append, ← hEncEq]; exact hLen),
        X86.ptsTo_append (by rw [hEncEq, List.length_append, List.length_cons] at hLen; omega)]
    have hJoinPiece : X86.ptsTo curPtr qTmpl (FmtPiece.encode (.lit bs hpos hlt)) =
        (X86.ptsTo curPtr qTmpl [BitVec.ofNat 8 bs.length] ∗ X86.ptsTo (curPtr + 1#64) qTmpl bs) := by
      simp only [FmtPiece.encode]
      exact ptsTo_append_single (by rw [hEncEq, List.length_append, List.length_cons] at hLen; simp; omega)
    have hsf6a : rb6a.rflags.sf = false := by
      have hs := agree_sf hAgree6a
      rw [← hs]; simp only [rflags_setRFlags', computeLogicFlags, hal68, FmtPiece.tagByte,
        OpSize.bits]
      have hm : (BitVec.setWidth 64 (BitVec.ofNat 8 bs.length) &&& opSizeMask OpSize.B8).toNat < 128 := by
        simp only [opSizeMask, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show bs.length < 256 by omega),
          Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega)]
        have hle : bs.length &&& 255 % 2 ^ 64 ≤ bs.length := Nat.and_le_left
        omega
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (show (BitVec.setWidth 64 (BitVec.ofNat 8 bs.length) &&& opSizeMask OpSize.B8).toNat < 2 ^ (8 - 1) by omega)]
      rfl
    have h6a := step_jcc_rel (cfg := runCfg) (pc := base + 0x6a#64) (cc := .s) (disp := 0x24#64)
      (bs := [0x78#8, 0x24#8]) (rb := rb6a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .s rb6a.rflags = false by simp [X86.evalCond, hsf6a]] at h6a
    refine step_bind (fmtWrite_noReloc hreal 0x6a 2 [0x78#8, 0x24#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h6a) (by rw [hSplit1]; sep_perm) ?_
    have h6c := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x6c#64) (dst := .rdi) (src := .r14)
      (bs := [0x4c#8, 0x89#8, 0xf7#8]) (rb := rb6a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x6c 3 [0x4c#8, 0x89#8, 0xf7#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h6c) (by sep_perm) ?_
    let rb6f := rb6a.writeReg64 .rdi (rb6a.readReg64 .r14)
    have h6f := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x6f#64) (dst := .rsi) (src := .r12)
      (bs := [0x4c#8, 0x89#8, 0xe6#8]) (rb := rb6f) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x6f 3 [0x4c#8, 0x89#8, 0xe6#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h6f) (by sep_perm) ?_
    let rb72 := rb6f.writeReg64 .rsi (rb6f.readReg64 .r12)
    have h72 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x72#64) (dst := .rdx) (src := .r15)
      (bs := [0x4c#8, 0x89#8, 0xfa#8]) (rb := rb72) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x72 3 [0x4c#8, 0x89#8, 0xfa#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h72) (by sep_perm) ?_
    let rb75 := rb72.writeReg64 .rdx (rb72.readReg64 .r15)
    have hRsp75 : rb75.readReg64 .rsp = sp1 := by
      have h1 := agree_gpr hAgree6a .rsp
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp, sp1]
    have hRbp75 : rb75.readReg64 .rbp = rbp := by
      have h1 := agree_gpr hAgree6a .rbp
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp, rbp]
    have hRbx75 : rb75.readReg64 .rbx = argsPtr := by
      have h1 := agree_gpr hAgree6a .rbx
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx]
    have hR14_75 : rb75.readReg64 .r14 = outputData := by
      have h1 := agree_gpr hAgree6a .r14
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR14]
    have hR12_75 : rb75.readReg64 .r12 = curPtr + 1#64 := by
      have h1 := agree_gpr hAgree6a .r12
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, hR13]
    have hR15_75 : rb75.readReg64 .r15 = BitVec.ofNat 64 bs.length := by
      have h1 := agree_gpr hAgree6a .r15
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne]; rw [← h1]
      simp only [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_self]
      have hal64 : rb64.readReg8 .al = BitVec.ofNat 8 bs.length := by
        change (rb64.readReg64 .rax).truncate 8 = BitVec.ofNat 8 bs.length
        simp [rb64, readReg64_writeReg64_of_ne]; exact hAl
      rw [hal64]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (show bs.length < 256 by omega),
        Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega)]
    have hDf75 : rb75.rflags.df = false := by
      have h1 := agree_df hAgree6a
      simp only [rb75, rb72, rb6f, rflags_writeReg64']; rw [← h1]
      simp [rb68, rb64, rflags_setRFlags', computeLogicFlags, rflags_writeReg64', hDf]
    have hRdi75 : rb75.readReg64 .rdi = outputData := by
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      simpa [rb75, rb72, rb6f, readReg64_writeReg64_of_ne] using hR14_75
    have hRsi75 : rb75.readReg64 .rsi = curPtr + 1#64 := by
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      simpa [rb75, rb72, rb6f, readReg64_writeReg64_of_ne] using hR12_75
    have hRdx75 : rb75.readReg64 .rdx = BitVec.ofNat 64 bs.length := by
      simp [rb75, rb72, rb6f, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      simpa [rb75, rb72, rb6f, readReg64_writeReg64_of_ne] using hR15_75
    let wsSpec := dynWriteStrOkFnSpec outputData (curPtr + 1#64) (BitVec.ofNat 64 bs.length)
      (X86.ptsTo (curPtr + 1#64) qTmpl bs ∗ Inv (.lit bs hpos hlt :: rest))
      (X86.ptsTo (curPtr + 1#64) qTmpl bs ∗ Inv rest) calleeStackNeed tls
    have h75 := step_call_mem64 (runCfg := runCfg) (pc := base + 0x75#64)
      (m := { base := some .rbp, disp := 0xffffffffffffffa8#64 })
      (bs := [0xff#8, 0x55#8, 0xa8#8]) (ctx := ctx) (fnSpec := wsSpec) (rb := rb75)
      (cap := cap - 104) (slotAddr := rbp - 0x58#64) (targetAddr := writeStrFn) (qSlot := .full)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      (fun s hrb _ => by
        dsimp only [X86.evalAddr, X86.evalEffectiveOffset]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        have : s.readReg64 .rbp = rb75.readReg64 .rbp := by rw [← hrb]; rfl
        rw [this, hRbp75]; bv_omega)
      rsp_not_in_sysv6Cc_argLocs (by rw [hRsp75]; exact hAlignSp1)
      (by rw [hRsp75]; exact hSp1Ge8) hDf75 (by dsimp only [wsSpec, dynWriteStrOkFnSpec]; omega)
      ((hWriteStr (curPtr + 1#64) bs rest).1 hpos hlt)
    rw [hRsp75] at h75
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x75 3 [0xff#8, 0x55#8, 0xa8#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h75)
      (by
        dsimp only [wsSpec, dynWriteStrOkFnSpec]
        rw [Helpers.readCallConvArgs_sysv6, hRdi75, hRsi75, hRdx75]; dsimp only []
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (ctx ∗ tlsRes tls ∗
            (X86.codeAt base slice ∗ X86.regsOwn rb75 ∗
             X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
             X86.ptsToUninit (rbp - 0x48#64) 24 ∗
             X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
             X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
             X86.stackBytes sp1 (cap - 104) ∗
             X86.ptsTo curPtr qTmpl [BitVec.ofNat 8 bs.length] ∗
             X86.ptsTo (curPtr + 1#64) qTmpl bs ∗
             X86.ptsTo (curPtr + 1#64 + BitVec.ofNat 64 bs.length) qTmpl (encodeFmtTemplate rest) ∗
             fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (.lit bs hpos hlt :: rest)) ∗
             Inv (.lit bs hpos hlt :: rest) ∗ F))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
          (X86.Entails.of_eq (X86.pers_dup (tlsRes tls))))) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ ctx ∗ tlsRes tls ∗ tlsRes tls ∗ X86.regsOwn rb75 ∗
                X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
                X86.ptsToUninit (rbp - 0x48#64) 24 ∗
                X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
                X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
                X86.stackBytes sp1 (cap - 104) ∗
                X86.ptsTo curPtr qTmpl [BitVec.ofNat 8 bs.length] ∗
                X86.ptsTo (curPtr + 1#64 + BitVec.ofNat 64 bs.length) qTmpl (encodeFmtTemplate rest) ∗
                fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (.lit bs hpos hlt :: rest)) ∗ F) ∗
               (X86.ptsTo (curPtr + 1#64) qTmpl bs ∗ Inv (.lit bs hpos hlt :: rest)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left (show outputData = outputData ∧ curPtr + 1#64 = curPtr + 1#64 ∧ BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length from ⟨rfl, rfl, rfl⟩) (X86.Entails.refl _))) ?_
        have hdit : (X86.emp : X86.SepProp) = x86V4Arch.ditInv .erased := rfl
        rw [← hdit]; sep_perm) fun rb78 h78 => ?_
    obtain ⟨hRsp78, hPres78⟩ := h78
    dsimp only [wsSpec, dynWriteStrOkFnSpec] at hPres78
    dsimp only [wsSpec, dynWriteStrOkFnSpec, readCallConvRets_sysv6]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb78.readReg64 .rax).truncate 8 = 0#8⌝ ∗
        (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb78 ∗
         X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
         X86.ptsToUninit (rbp - 0x48#64) 24 ∗
         X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
         X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
         X86.stackBytes sp1 (cap - 104) ∗
         X86.ptsTo curPtr qTmpl [BitVec.ofNat 8 bs.length] ∗
         X86.ptsTo (curPtr + 1#64) qTmpl bs ∗
         X86.ptsTo (curPtr + 1#64 + BitVec.ofNat 64 bs.length) qTmpl (encodeFmtTemplate rest) ∗
         fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (.lit bs hpos hlt :: rest)) ∗
         Inv rest ∗ F))) ?_
    refine X86.reaches_pure_elim fun hAl78 => ?_
    have h78 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x78#64) (r1 := .al) (r2 := .al)
      (bs := [0x84#8, 0xc0#8]) (rb := rb78) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x78 2 [0x84#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h78) (by sep_perm) fun rb7a hAgree7a => ?_
    have hzf7a : rb7a.rflags.zf = true := by
      have hz := agree_zf hAgree7a
      rw [← hz]; have hal : rb78.readReg8 .al = 0#8 := hAl78
      simp [rflags_setRFlags', computeLogicFlags, hal]
    have h7a := step_jcc_rel (cfg := runCfg) (pc := base + 0x7a#64) (cc := .ne) (disp := 0x12f#64)
      (bs := [0x0f#8, 0x85#8, 0x2f#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb7a)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .ne rb7a.rflags = false by simp [X86.evalCond, hzf7a]] at h7a
    refine step_bind (fmtWrite_noReloc hreal 0x7a 6 [0x0f#8, 0x85#8, 0x2f#8, 0x01#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h7a) (by sep_perm) ?_
    have h80 := step_add_reg64_reg64 (cfg := runCfg) (pc := base + 0x80#64) (dst := .r12) (src := .r15)
      (bs := [0x4d#8, 0x01#8, 0xfc#8]) (rb := rb7a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x80 3 [0x4d#8, 0x01#8, 0xfc#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h80) (by sep_perm) ?_
    let rb83 := (rb7a.writeReg64 .r12 (rb7a.readReg64 .r12 + rb7a.readReg64 .r15)).setRFlags
      (computeAdd .Q64 (rb7a.readReg64 .r12) (rb7a.readReg64 .r15) false rb7a.rflags.df).2
    have h83 := step_jmp_rel (cfg := runCfg) (pc := base + 0x83#64) (disp := 0xffffffffffffffcb#64)
      (bs := [0xeb#8, 0xcb#8]) (rb := rb83) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have hpc83 : base + 0x83#64 + 2#64 + 0xffffffffffffffcb#64 = base + 0x50#64 := by bv_omega
    refine step_bind (fmtWrite_noReloc hreal 0x83 2 [0xeb#8, 0xcb#8] (by decide +kernel) (by decide +kernel))
      (by simpa [hpc83] using h83) (by sep_perm) ?_
    have hLenEq : curPtr + BitVec.ofNat 64 (FmtPiece.encLen (.lit bs hpos hlt)) =
        curPtr + 1#64 + BitVec.ofNat 64 bs.length := by
      simp only [FmtPiece.encLen, FmtPiece.encode, List.length_cons]
      have : BitVec.ofNat 64 (bs.length + 1) = 1#64 + BitVec.ofNat 64 bs.length := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_comm]
      rw [this, BitVec.add_assoc]
    have hC := hCont rb83
      (by have h1 := agree_gpr hAgree7a .rsp
          simp [rb83, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [← h1]; simpa [readReg64_setRFlags] using hRsp78)
      (by have h1 := agree_gpr hAgree7a .rbp; have h2 := sysvPreserved_gpr' hPres78 .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          simp [rb83, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne] using hRbp75)
      (by have h1 := agree_gpr hAgree7a .rbx; have h2 := sysvPreserved_gpr' hPres78 .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          simp [rb83, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne] using hRbx75)
      (by have h1 := agree_gpr hAgree7a .r12; have h2 := agree_gpr hAgree7a .r15
          have h3 := sysvPreserved_gpr' hPres78 .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          have h4 := sysvPreserved_gpr' hPres78 .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          simp only [rb83, readReg64_setRFlags, readReg64_writeReg64_self]
          rw [← h1, ← h2]; simp only [readReg64_setRFlags]; rw [h3, h4]
          simp [readReg64_writeReg64_of_ne, hR12_75, hR15_75, hLenEq])
      (by have h1 := agree_gpr hAgree7a .r14; have h2 := sysvPreserved_gpr' hPres78 .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          simp [rb83, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne] using hR14_75)
      (by have h1 := agree_df hAgree7a; have h2 := hPres78.df_eq
          simp only [rb83, rflags_setRFlags', computeAdd]
          rw [← h1]; simp only [rflags_setRFlags', computeLogicFlags]
          rw [h2]; simpa [rflags_writeReg64'] using hDf75)
    refine X86.Reaches.mono_pre (by
      rw [hJoinPiece, hLenEq]; simp only [FmtPiece.argDelta, Nat.add_zero]; sep_perm) hC
  | lit16 bs hlt =>
    let n16 : BitVec 16 := BitVec.ofNat 16 bs.length
    let bLo : BitVec 8 := n16.truncate 8
    let bHi : BitVec 8 := (n16 >>> 8).truncate 8
    have hEncEq : encodeFmtTemplate (.lit16 bs hlt :: rest) =
        (0x80#8 :: bLo :: bHi :: bs) ++ encodeFmtTemplate rest := by
      simp [encodeFmtTemplate, FmtPiece.encode, n16, bLo, bHi]
    have hSplit : X86.ptsTo curPtr qTmpl (encodeFmtTemplate (.lit16 bs hlt :: rest)) =
        (X86.ptsTo curPtr qTmpl [0x80#8] ∗
         X86.ptsTo (curPtr + 1#64) qTmpl [bLo, bHi] ∗
         X86.ptsTo (curPtr + 3#64) qTmpl bs ∗
         X86.ptsTo (curPtr + 3#64 + BitVec.ofNat 64 bs.length) qTmpl (encodeFmtTemplate rest)) := by
      rw [hEncEq, List.cons_append, ptsTo_append_single (by rw [← List.cons_append, ← hEncEq]; exact hLen),
        show (bLo :: bHi :: bs) ++ encodeFmtTemplate rest = [bLo, bHi] ++ (bs ++ encodeFmtTemplate rest) from rfl,
        X86.ptsTo_append (by rw [hEncEq, List.length_append] at hLen; simp at hLen ⊢; omega),
        X86.ptsTo_append (by rw [hEncEq, List.length_append] at hLen; simp at hLen ⊢; omega)]
      have ha3 : curPtr + 1#64 + BitVec.ofNat 64 ([bLo, bHi] : List (BitVec 8)).length = curPtr + 3#64 := by
        simp only [List.length_cons, List.length_nil]; bv_omega
      rw [ha3]
    have hJoinPiece : X86.ptsTo curPtr qTmpl (FmtPiece.encode (.lit16 bs hlt)) =
        (X86.ptsTo curPtr qTmpl [0x80#8] ∗ X86.ptsTo (curPtr + 1#64) qTmpl [bLo, bHi] ∗
         X86.ptsTo (curPtr + 3#64) qTmpl bs) := by
      simp only [FmtPiece.encode]
      rw [ptsTo_append_single (by rw [hEncEq, List.length_append] at hLen; simp at hLen ⊢; omega),
        show bLo :: bHi :: bs = [bLo, bHi] ++ bs from rfl,
        X86.ptsTo_append (by rw [hEncEq, List.length_append] at hLen; simp at hLen ⊢; omega)]
      have ha3 : curPtr + 1#64 + BitVec.ofNat 64 ([bLo, bHi] : List (BitVec 8)).length = curPtr + 3#64 := by
        simp only [List.length_cons, List.length_nil]; bv_omega
      rw [ha3]
    have hsf6a : rb6a.rflags.sf = true := by
      have hs := agree_sf hAgree6a
      rw [← hs]; simp [rflags_setRFlags', computeLogicFlags, hal68, FmtPiece.tagByte]; decide
    have h6a := step_jcc_rel (cfg := runCfg) (pc := base + 0x6a#64) (cc := .s) (disp := 0x24#64)
      (bs := [0x78#8, 0x24#8]) (rb := rb6a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .s rb6a.rflags = true by simp [X86.evalCond, hsf6a]] at h6a
    refine step_bind (fmtWrite_noReloc hreal 0x6a 2 [0x78#8, 0x24#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h6a) (by rw [hSplit]; sep_perm) ?_
    have h90 := step_cmp_reg8_imm (cfg := runCfg) (pc := base + 0x90#64) (r := .al)
      (imm := 0x80#64) (bs := [0x3c#8, 0x80#8]) (rb := rb6a)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x90 2 [0x3c#8, 0x80#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h90) (by sep_perm) ?_
    let rb92 := rb6a.setRFlags (computeSub .B8 ((rb6a.readReg8 .al).zeroExtend 64)
      (0x80#64 &&& 0xff#64) false rb6a.rflags.df).2
    have hal6a : rb6a.readReg8 .al = 0x80#8 := by
      have h1 := agree_gpr hAgree6a .rax
      change (rb6a.readReg64 .rax).truncate 8 = 0x80#8
      rw [← h1, readReg64_setRFlags]; change rb68.readReg8 .al = _; simpa [FmtPiece.tagByte] using hal68
    have hzf92 : rb92.rflags.zf = true := by
      simp [rb92, rflags_setRFlags', hal6a, computeSub, opSizeMask]
    have h92 := step_jcc_rel (cfg := runCfg) (pc := base + 0x92#64) (cc := .e) (disp := 0x21#64)
      (bs := [0x74#8, 0x21#8]) (rb := rb92) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .e rb92.rflags = true by simp [X86.evalCond, hzf92]] at h92
    refine step_bind (fmtWrite_noReloc hreal 0x92 2 [0x74#8, 0x21#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h92) (by sep_perm) ?_
    have hr13_92 : rb92.readReg64 .r13 = curPtr := by
      have h1 := agree_gpr hAgree6a .r13
      simp only [rb92, readReg64_setRFlags]; rw [← h1]
      simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR13]
    have hb5 := step_movzx_reg32_mem16 (cfg := runCfg) (pc := base + 0xb5#64) (dst := .r15)
      (base := .r13) (disp := 1#64) (bs := [0x45#8, 0x0f#8, 0xb7#8, 0x7d#8, 0x01#8])
      (rb := rb92) (q := qTmpl) (b0 := bLo) (b1 := bHi) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [hr13_92] at hb5
    refine step_bind (fmtWrite_noReloc hreal 0xb5 5 [0x45#8, 0x0f#8, 0xb7#8, 0x7d#8, 0x01#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hb5) (by sep_perm) ?_
    let rbba := rb92.writeReg64 .r15 ((bHi ++ bLo : BitVec 16).zeroExtend 64)
    have hba := step_lea_baseDisp (cfg := runCfg) (pc := base + 0xba#64) (dst := .rsi)
      (base := .r13) (disp := 3#64) (bs := [0x49#8, 0x8d#8, 0x75#8, 0x03#8]) (rb := rbba)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0xba 4 [0x49#8, 0x8d#8, 0x75#8, 0x03#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hba) (by sep_perm) ?_
    let rbbe := rbba.writeReg64 .rsi (rbba.readReg64 .r13 + 3#64)
    have hbe := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xbe#64) (dst := .rdi) (src := .r14)
      (bs := [0x4c#8, 0x89#8, 0xf7#8]) (rb := rbbe) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0xbe 3 [0x4c#8, 0x89#8, 0xf7#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hbe) (by sep_perm) ?_
    let rbc1 := rbbe.writeReg64 .rdi (rbbe.readReg64 .r14)
    have hc1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xc1#64) (dst := .rdx) (src := .r15)
      (bs := [0x4c#8, 0x89#8, 0xfa#8]) (rb := rbc1) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0xc1 3 [0x4c#8, 0x89#8, 0xfa#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hc1) (by sep_perm) ?_
    let rbc4 := rbc1.writeReg64 .rdx (rbc1.readReg64 .r15)
    have hLen16 : ((bHi ++ bLo : BitVec 16).zeroExtend 64) = BitVec.ofNat 64 bs.length := by
      have hb16 : (bHi ++ bLo : BitVec 16) = n16 := bv16_hi_lo_concat n16
      rw [hb16]; apply BitVec.eq_of_toNat_eq
      simp [n16, Nat.mod_eq_of_lt (show bs.length < 2 ^ 16 by omega),
        Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega)]
    have hRspC4 : rbc4.readReg64 .rsp = sp1 := by
      have h1 := agree_gpr hAgree6a .rsp
      simp [rbc4, rbc1, rbbe, rbba, rb92, readReg64_writeReg64_of_ne, readReg64_setRFlags]
      rw [← h1]; simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp, sp1]
    have hRbpC4 : rbc4.readReg64 .rbp = rbp := by
      have h1 := agree_gpr hAgree6a .rbp
      simp [rbc4, rbc1, rbbe, rbba, rb92, readReg64_writeReg64_of_ne, readReg64_setRFlags]
      rw [← h1]; simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp, rbp]
    have hRbxC4 : rbc4.readReg64 .rbx = argsPtr := by
      have h1 := agree_gpr hAgree6a .rbx
      simp [rbc4, rbc1, rbbe, rbba, rb92, readReg64_writeReg64_of_ne, readReg64_setRFlags]
      rw [← h1]; simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx]
    have hR14C4 : rbc4.readReg64 .r14 = outputData := by
      have h1 := agree_gpr hAgree6a .r14
      simp [rbc4, rbc1, rbbe, rbba, rb92, readReg64_writeReg64_of_ne, readReg64_setRFlags]
      rw [← h1]; simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR14]
    have hR13C4 : rbc4.readReg64 .r13 = curPtr := by
      simp [rbc4, rbc1, rbbe, rbba, readReg64_writeReg64_of_ne, hr13_92]
    have hR15C4 : rbc4.readReg64 .r15 = BitVec.ofNat 64 bs.length := by
      simp [rbc4, rbc1, rbbe, rbba, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, hLen16]
    have hDfC4 : rbc4.rflags.df = false := by
      have h1 := agree_df hAgree6a
      simp only [rbc4, rbc1, rbbe, rbba, rb92, rflags_writeReg64', rflags_setRFlags', computeSub]
      rw [← h1]; simp [rb68, rb64, rflags_setRFlags', computeLogicFlags, rflags_writeReg64', hDf]
    have hRdiC4 : rbc4.readReg64 .rdi = outputData := by
      simp [rbc4, rbc1, rbbe, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      simpa [rbc4, rbc1, rbbe, readReg64_writeReg64_of_ne] using hR14C4
    have hRsiC4 : rbc4.readReg64 .rsi = curPtr + 3#64 := by
      simp [rbc4, rbc1, rbbe, rbba, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, hr13_92]
    have hRdxC4 : rbc4.readReg64 .rdx = BitVec.ofNat 64 bs.length := by
      simp [rbc4, rbc1, rbbe, rbba, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, hLen16]
    let wsSpec := dynWriteStrOkFnSpec outputData (curPtr + 3#64) (BitVec.ofNat 64 bs.length)
      (X86.ptsTo (curPtr + 3#64) qTmpl bs ∗ Inv (.lit16 bs hlt :: rest))
      (X86.ptsTo (curPtr + 3#64) qTmpl bs ∗ Inv rest) calleeStackNeed tls
    have hc4 := step_call_mem64 (runCfg := runCfg) (pc := base + 0xc4#64)
      (m := { base := some .rbp, disp := 0xffffffffffffffa8#64 })
      (bs := [0xff#8, 0x55#8, 0xa8#8]) (ctx := ctx) (fnSpec := wsSpec) (rb := rbc4)
      (cap := cap - 104) (slotAddr := rbp - 0x58#64) (targetAddr := writeStrFn) (qSlot := .full)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      (fun s hrb _ => by
        dsimp only [X86.evalAddr, X86.evalEffectiveOffset]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        have : s.readReg64 .rbp = rbc4.readReg64 .rbp := by rw [← hrb]; rfl
        rw [this, hRbpC4]; bv_omega)
      rsp_not_in_sysv6Cc_argLocs (by rw [hRspC4]; exact hAlignSp1)
      (by rw [hRspC4]; exact hSp1Ge8) hDfC4 (by dsimp only [wsSpec, dynWriteStrOkFnSpec]; omega)
      ((hWriteStr (curPtr + 3#64) bs rest).2 hlt)
    rw [hRspC4] at hc4
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0xc4 3 [0xff#8, 0x55#8, 0xa8#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hc4)
      (by
        dsimp only [wsSpec, dynWriteStrOkFnSpec]
        rw [Helpers.readCallConvArgs_sysv6, hRdiC4, hRsiC4, hRdxC4]; dsimp only []
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (ctx ∗ tlsRes tls ∗
            (X86.codeAt base slice ∗ X86.regsOwn rbc4 ∗
             X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
             X86.ptsToUninit (rbp - 0x48#64) 24 ∗
             X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
             X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
             X86.stackBytes sp1 (cap - 104) ∗
             X86.ptsTo curPtr qTmpl [0x80#8] ∗
             X86.ptsTo (curPtr + 1#64) qTmpl [bLo, bHi] ∗
             X86.ptsTo (curPtr + 3#64) qTmpl bs ∗
             X86.ptsTo (curPtr + 3#64 + BitVec.ofNat 64 bs.length) qTmpl (encodeFmtTemplate rest) ∗
             fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (.lit16 bs hlt :: rest)) ∗
             Inv (.lit16 bs hlt :: rest) ∗ F))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
          (X86.Entails.of_eq (X86.pers_dup (tlsRes tls))))) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ ctx ∗ tlsRes tls ∗ tlsRes tls ∗ X86.regsOwn rbc4 ∗
                X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
                X86.ptsToUninit (rbp - 0x48#64) 24 ∗
                X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
                X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
                X86.stackBytes sp1 (cap - 104) ∗
                X86.ptsTo curPtr qTmpl [0x80#8] ∗
                X86.ptsTo (curPtr + 1#64) qTmpl [bLo, bHi] ∗
                X86.ptsTo (curPtr + 3#64 + BitVec.ofNat 64 bs.length) qTmpl (encodeFmtTemplate rest) ∗
                fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (.lit16 bs hlt :: rest)) ∗ F) ∗
               (X86.ptsTo (curPtr + 3#64) qTmpl bs ∗ Inv (.lit16 bs hlt :: rest)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left (show outputData = outputData ∧ curPtr + 3#64 = curPtr + 3#64 ∧ BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length from ⟨rfl, rfl, rfl⟩) (X86.Entails.refl _))) ?_
        have hdit : (X86.emp : X86.SepProp) = x86V4Arch.ditInv .erased := rfl
        rw [← hdit]; sep_perm) fun rbc7 hC7 => ?_
    obtain ⟨hRspC7, hPresC7⟩ := hC7
    dsimp only [wsSpec, dynWriteStrOkFnSpec] at hPresC7
    dsimp only [wsSpec, dynWriteStrOkFnSpec, readCallConvRets_sysv6]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rbc7.readReg64 .rax).truncate 8 = 0#8⌝ ∗
        (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rbc7 ∗
         X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
         X86.ptsToUninit (rbp - 0x48#64) 24 ∗
         X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
         X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
         X86.stackBytes sp1 (cap - 104) ∗
         X86.ptsTo curPtr qTmpl [0x80#8] ∗
         X86.ptsTo (curPtr + 1#64) qTmpl [bLo, bHi] ∗
         X86.ptsTo (curPtr + 3#64) qTmpl bs ∗
         X86.ptsTo (curPtr + 3#64 + BitVec.ofNat 64 bs.length) qTmpl (encodeFmtTemplate rest) ∗
         fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (.lit16 bs hlt :: rest)) ∗
         Inv rest ∗ F))) ?_
    refine X86.reaches_pure_elim fun hAlC7 => ?_
    have hc7 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0xc7#64) (r1 := .al) (r2 := .al)
      (bs := [0x84#8, 0xc0#8]) (rb := rbc7) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0xc7 2 [0x84#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hc7) (by sep_perm) fun rbc9 hAgreeC9 => ?_
    have hzfC9 : rbc9.rflags.zf = true := by
      have hz := agree_zf hAgreeC9
      rw [← hz]; have hal : rbc7.readReg8 .al = 0#8 := hAlC7
      simp [rflags_setRFlags', computeLogicFlags, hal]
    have hc9 := step_jcc_rel (cfg := runCfg) (pc := base + 0xc9#64) (cc := .ne) (disp := 0xe0#64)
      (bs := [0x0f#8, 0x85#8, 0xe0#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbc9)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .ne rbc9.rflags = false by simp [X86.evalCond, hzfC9]] at hc9
    refine step_bind (fmtWrite_noReloc hreal 0xc9 6 [0x0f#8, 0x85#8, 0xe0#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hc9) (by sep_perm) ?_
    have hcf := step_lea_sib1 (cfg := runCfg) (pc := base + 0xcf#64) (dst := .r12)
      (base := .r15) (idx := .r13) (bs := [0x4f#8, 0x8d#8, 0x24#8, 0x2f#8]) (rb := rbc9)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0xcf 4 [0x4f#8, 0x8d#8, 0x24#8, 0x2f#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hcf) (by sep_perm) ?_
    let rbd3 := rbc9.writeReg64 .r12 (rbc9.readReg64 .r15 + rbc9.readReg64 .r13)
    have hd3 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0xd3#64) (r := .r12) (imm := 3#64)
      (bs := [0x49#8, 0x83#8, 0xc4#8, 0x03#8]) (rb := rbd3) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0xd3 4 [0x49#8, 0x83#8, 0xc4#8, 0x03#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hd3) (by sep_perm) ?_
    let rbd7 := (rbd3.writeReg64 .r12 (rbd3.readReg64 .r12 + 3#64)).setRFlags
      (computeAdd .Q64 (rbd3.readReg64 .r12) 3#64 false rbd3.rflags.df).2
    have hd7 := step_jmp_rel (cfg := runCfg) (pc := base + 0xd7#64) (disp := 0xffffffffffffff74#64)
      (bs := [0xe9#8, 0x74#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rbd7)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have hpcD7 : base + 0xd7#64 + 5#64 + 0xffffffffffffff74#64 = base + 0x50#64 := by bv_omega
    refine step_bind (fmtWrite_noReloc hreal 0xd7 5 [0xe9#8, 0x74#8, 0xff#8, 0xff#8, 0xff#8] (by decide +kernel) (by decide +kernel))
      (by simpa [hpcD7] using hd7) (by sep_perm) ?_
    have hLenEq : curPtr + BitVec.ofNat 64 (FmtPiece.encLen (.lit16 bs hlt)) =
        curPtr + 3#64 + BitVec.ofNat 64 bs.length := by
      simp only [FmtPiece.encLen, FmtPiece.encode, List.length_cons]
      have : BitVec.ofNat 64 (bs.length + 1 + 1 + 1) = 3#64 + BitVec.ofNat 64 bs.length := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [this, BitVec.add_assoc]
    have hC := hCont rbd7
      (by have h1 := agree_gpr hAgreeC9 .rsp
          simp [rbd7, rbd3, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [← h1]; simpa [readReg64_setRFlags] using hRspC7)
      (by have h1 := agree_gpr hAgreeC9 .rbp; have h2 := sysvPreserved_gpr' hPresC7 .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          simp [rbd7, rbd3, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne] using hRbpC4)
      (by have h1 := agree_gpr hAgreeC9 .rbx; have h2 := sysvPreserved_gpr' hPresC7 .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          simp [rbd7, rbd3, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne] using hRbxC4)
      (by have h1 := agree_gpr hAgreeC9 .r15; have h2 := agree_gpr hAgreeC9 .r13
          have h3 := sysvPreserved_gpr' hPresC7 .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          have h4 := sysvPreserved_gpr' hPresC7 .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          simp only [rbd7, rbd3, readReg64_setRFlags, readReg64_writeReg64_self]
          rw [← h1, ← h2]; simp only [readReg64_setRFlags]; rw [h3, h4]
          simp [readReg64_writeReg64_of_ne, hR15C4, hR13C4, hLenEq]; bv_omega)
      (by have h1 := agree_gpr hAgreeC9 .r14; have h2 := sysvPreserved_gpr' hPresC7 .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          simp [rbd7, rbd3, readReg64_setRFlags, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne] using hR14C4)
      (by have h1 := agree_df hAgreeC9; have h2 := hPresC7.df_eq
          simp only [rbd7, rbd3, rflags_setRFlags', computeAdd, rflags_writeReg64']
          rw [← h1]; simp only [rflags_setRFlags', computeLogicFlags]
          rw [h2]; simpa [rflags_writeReg64'] using hDfC4)
    refine X86.Reaches.mono_pre (by
      rw [hJoinPiece, hLenEq]; simp only [FmtPiece.argDelta, Nat.add_zero]; sep_perm) hC
  | placeholder valPtr fmtFn =>
    have hEncEq : encodeFmtTemplate (.placeholder valPtr fmtFn :: rest) =
        0xc0#8 :: encodeFmtTemplate rest := by
      simp [encodeFmtTemplate, FmtPiece.encode]
    have hSplit : X86.ptsTo curPtr qTmpl (encodeFmtTemplate (.placeholder valPtr fmtFn :: rest)) =
        (X86.ptsTo curPtr qTmpl [0xc0#8] ∗
         X86.ptsTo (curPtr + 1#64) qTmpl (encodeFmtTemplate rest)) := by
      rw [hEncEq, ptsTo_append_single (by rw [← hEncEq]; exact hLen)]
    have hsf6a : rb6a.rflags.sf = true := by
      have hs := agree_sf hAgree6a
      rw [← hs]; simp [rflags_setRFlags', computeLogicFlags, hal68, FmtPiece.tagByte]; decide
    have h6a := step_jcc_rel (cfg := runCfg) (pc := base + 0x6a#64) (cc := .s) (disp := 0x24#64)
      (bs := [0x78#8, 0x24#8]) (rb := rb6a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .s rb6a.rflags = true by simp [X86.evalCond, hsf6a]] at h6a
    refine step_bind (fmtWrite_noReloc hreal 0x6a 2 [0x78#8, 0x24#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h6a) (by rw [hSplit]; sep_perm) ?_
    have h90 := step_cmp_reg8_imm (cfg := runCfg) (pc := base + 0x90#64) (r := .al)
      (imm := 0x80#64) (bs := [0x3c#8, 0x80#8]) (rb := rb6a)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x90 2 [0x3c#8, 0x80#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h90) (by sep_perm) ?_
    let rb92 := rb6a.setRFlags (computeSub .B8 ((rb6a.readReg8 .al).zeroExtend 64)
      (0x80#64 &&& 0xff#64) false rb6a.rflags.df).2
    have hal6a : rb6a.readReg8 .al = 0xc0#8 := by
      have h1 := agree_gpr hAgree6a .rax
      change (rb6a.readReg64 .rax).truncate 8 = 0xc0#8
      rw [← h1, readReg64_setRFlags]; change rb68.readReg8 .al = _; simpa [FmtPiece.tagByte] using hal68
    have hzf92 : rb92.rflags.zf = false := by
      simp [rb92, rflags_setRFlags', hal6a, computeSub, opSizeMask]
    have h92 := step_jcc_rel (cfg := runCfg) (pc := base + 0x92#64) (cc := .e) (disp := 0x21#64)
      (bs := [0x74#8, 0x21#8]) (rb := rb92) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .e rb92.rflags = false by simp [X86.evalCond, hzf92]] at h92
    refine step_bind (fmtWrite_noReloc hreal 0x92 2 [0x74#8, 0x21#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h92) (by sep_perm) ?_
    have h94 := step_cmp_reg32_imm (cfg := runCfg) (pc := base + 0x94#64) (r := .r15)
      (imm := 0xc0#64) (bs := [0x41#8, 0x81#8, 0xff#8, 0xc0#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb92)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x94 7 [0x41#8, 0x81#8, 0xff#8, 0xc0#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h94) (by sep_perm) ?_
    let rb9b := rb92.setRFlags (computeSub .D32 (((rb92.readReg64 .r15).truncate 32).zeroExtend 64)
      0xc0#64 false rb92.rflags.df).2
    have hr15_92 : rb92.readReg64 .r15 = 0xc0#64 := by
      have h1 := agree_gpr hAgree6a .r15
      simp only [rb92, readReg64_setRFlags]; rw [← h1]
      simp only [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_self]
      have hal64 : rb64.readReg8 .al = 0xc0#8 := by
        change (rb64.readReg64 .rax).truncate 8 = 0xc0#8
        simp [rb64, readReg64_writeReg64_of_ne]; exact hAl
      rw [hal64]; rfl
    have hzf9b : rb9b.rflags.zf = true := by
      simp [rb9b, rflags_setRFlags', hr15_92, computeSub, opSizeMask]
    have h9b := step_jcc_rel (cfg := runCfg) (pc := base + 0x9b#64) (cc := .ne) (disp := 0x3f#64)
      (bs := [0x75#8, 0x3f#8]) (rb := rb9b) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .ne rb9b.rflags = false by simp [X86.evalCond, hzf9b]] at h9b
    refine step_bind (fmtWrite_noReloc hreal 0x9b 2 [0x75#8, 0x3f#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h9b) (by sep_perm) ?_
    have hSplitFmt : X86.ptsToUninit (rbp - 0x48#64) 24 ⊢
        (X86.ptsToUninit (rbp - 0x48#64) 8 ∗
         X86.ptsToUninit (rbp - 0x40#64) 8 ∗
         X86.ptsToUninit (rbp - 0x38#64) 8) := by
      have s1 := X86.stackFrame_split_step (base := rbp - 0x48#64) (sz := 8) (cap := 24) (rem := 16)
        (nextAddr := rbp - 0x40#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
      have s2 := X86.stackFrame_split_step (base := rbp - 0x40#64) (sz := 8) (cap := 16) (rem := 8)
        (nextAddr := rbp - 0x38#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
      exact X86.Entails.trans s1 (X86.sepConj_mono_right _ s2)
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit (rbp - 0x48#64) 24 ∗
        (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb9b ∗
         X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
         X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
         X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
         X86.stackBytes sp1 (cap - 104) ∗
         X86.ptsTo curPtr qTmpl [0xc0#8] ∗
         X86.ptsTo (curPtr + 1#64) qTmpl (encodeFmtTemplate rest) ∗
         fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (.placeholder valPtr fmtFn :: rest)) ∗
         Inv (.placeholder valPtr fmtFn :: rest) ∗ F)))
      (X86.sepConj_mono_left _ hSplitFmt)) ?_
    have hRbp9b : rb9b.readReg64 .rbp = rbp := by
      have h1 := agree_gpr hAgree6a .rbp
      simp only [rb9b, rb92, readReg64_setRFlags]; rw [← h1]
      simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp, rbp]
    have h9d := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x9d#64) (dst := .r15)
      (base := .rbp) (disp := 0xffffffffffffffd0#64) (bs := [0x4c#8, 0x8b#8, 0x7d#8, 0xd0#8])
      (rb := rb9b) (q := .full) (v := BitVec.ofNat 64 argIdx) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had9d : rb9b.readReg64 .rbp + 0xffffffffffffffd0#64 = rbp - 0x30#64 := by rw [hRbp9b]; bv_omega
    rw [had9d] at h9d
    refine step_bind (fmtWrite_noReloc hreal 0x9d 4 [0x4c#8, 0x8b#8, 0x7d#8, 0xd0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h9d) (by sep_perm) ?_
    let rba1 := rb9b.writeReg64 .r15 (BitVec.ofNat 64 argIdx)
    have ha1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa1#64) (dst := .rax) (src := .r15)
      (bs := [0x4c#8, 0x89#8, 0xf8#8]) (rb := rba1) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0xa1 3 [0x4c#8, 0x89#8, 0xf8#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using ha1) (by sep_perm) ?_
    let rba4 := rba1.writeReg64 .rax (rba1.readReg64 .r15)
    have ha4 := step_shl_reg64_imm4 (cfg := runCfg) (pc := base + 0xa4#64) (dst := .rax)
      (bs := [0x48#8, 0xc1#8, 0xe0#8, 0x04#8]) (rb := rba4) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0xa4 4 [0x48#8, 0xc1#8, 0xe0#8, 0x04#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using ha4) (by sep_perm) fun rba8 hAgreeA8 => ?_
    have hRbpA8 : rba8.readReg64 .rbp = rbp := by
      have h1 := agree_gpr hAgreeA8 .rbp
      rw [← h1]; simp [rba4, rba1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp9b]
    have ha8 := step_mov_mem64_imm_uninit (cfg := runCfg) (pc := base + 0xa8#64)
      (base := .rbp) (disp := 0xffffffffffffffc8#64) (imm := 0x60000020#64)
      (bs := [0x48#8, 0xc7#8, 0x45#8, 0xc8#8, 0x20#8, 0x00#8, 0x00#8, 0x60#8]) (rb := rba8)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have hadA8 : rba8.readReg64 .rbp + 0xffffffffffffffc8#64 = rbp - 0x38#64 := by rw [hRbpA8]; bv_omega
    rw [hadA8] at ha8
    refine step_bind (fmtWrite_noReloc hreal 0xa8 8 [0x48#8, 0xc7#8, 0x45#8, 0xc8#8, 0x20#8, 0x00#8, 0x00#8, 0x60#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using ha8) (by sep_perm) ?_
    have hb0 := step_jmp_rel (cfg := runCfg) (pc := base + 0xb0#64) (disp := 0x9d#64)
      (bs := [0xe9#8, 0x9d#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rba8)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0xb0 5 [0xe9#8, 0x9d#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using hb0) (by sep_perm) ?_
    have hR14A8 : rba8.readReg64 .r14 = outputData := by
      have h1 := agree_gpr hAgreeA8 .r14; have h2 := agree_gpr hAgree6a .r14
      rw [← h1]; simp [rba4, rba1, rb9b, rb92, readReg64_setRFlags, readReg64_writeReg64_of_ne]
      rw [← h2]; simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR14]
    have h152 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x152#64)
      (base := .rbp) (disp := 0xffffffffffffffb8#64) (src := .r14)
      (bs := [0x4c#8, 0x89#8, 0x75#8, 0xb8#8]) (rb := rba8) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had152 : rba8.readReg64 .rbp + 0xffffffffffffffb8#64 = rbp - 0x48#64 := by rw [hRbpA8]; bv_omega
    rw [had152, hR14A8] at h152
    refine step_bind (fmtWrite_noReloc hreal 0x152 4 [0x4c#8, 0x89#8, 0x75#8, 0xb8#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h152) (by sep_perm) ?_
    have h156 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x156#64) (dst := .rcx)
      (base := .rbp) (disp := 0xffffffffffffffb0#64) (bs := [0x48#8, 0x8b#8, 0x4d#8, 0xb0#8])
      (rb := rba8) (q := .full) (v := outputVtable) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had156 : rba8.readReg64 .rbp + 0xffffffffffffffb0#64 = rbp - 0x50#64 := by rw [hRbpA8]; bv_omega
    rw [had156] at h156
    refine step_bind (fmtWrite_noReloc hreal 0x156 4 [0x48#8, 0x8b#8, 0x4d#8, 0xb0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h156) (by sep_perm) ?_
    let rb15a := rba8.writeReg64 .rcx outputVtable
    have h15a := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x15a#64)
      (base := .rbp) (disp := 0xffffffffffffffc0#64) (src := .rcx)
      (bs := [0x48#8, 0x89#8, 0x4d#8, 0xc0#8]) (rb := rb15a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had15a : rb15a.readReg64 .rbp + 0xffffffffffffffc0#64 = rbp - 0x40#64 := by
      simp [rb15a, readReg64_writeReg64_of_ne, hRbpA8]; bv_omega
    have hrcx15a : rb15a.readReg64 .rcx = outputVtable := by simp [rb15a, readReg64_writeReg64_self]
    rw [had15a, hrcx15a] at h15a
    refine step_bind (fmtWrite_noReloc hreal 0x15a 4 [0x48#8, 0x89#8, 0x4d#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h15a) (by sep_perm) ?_
    have hRbx15a : rb15a.readReg64 .rbx = argsPtr := by
      have h1 := agree_gpr hAgreeA8 .rbx; have h2 := agree_gpr hAgree6a .rbx
      simp [rb15a, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rba4, rba1, rb9b, rb92, readReg64_setRFlags, readReg64_writeReg64_of_ne]
      rw [← h2]; simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx]
    have hRax15a : rb15a.readReg64 .rax = BitVec.ofNat 64 (16 * argIdx) := by
      have h1 := agree_gpr hAgreeA8 .rax
      simp [rb15a, readReg64_writeReg64_of_ne]; rw [← h1]
      simp only [rba4, rba1, readReg64_setRFlags, readReg64_writeReg64_self]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have hlt1 : argIdx < 2 ^ 64 := by
        simp only [FmtPiece.argsOf, List.length_cons] at hArgsBound; omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.shiftLeft_eq]; simp [Nat.mul_comm]
    have h15e := step_mov_reg64_mem64_sib1 (cfg := runCfg) (pc := base + 0x15e#64) (dst := .rdi)
      (base := .rbx) (idx := .rax) (disp := 0#64) (bs := [0x48#8, 0x8b#8, 0x3c#8, 0x03#8])
      (rb := rb15a) (q := qArgs) (val := valPtr) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [hRbx15a, hRax15a, BitVec.add_zero] at h15e
    refine step_bind (fmtWrite_noReloc hreal 0x15e 4 [0x48#8, 0x8b#8, 0x3c#8, 0x03#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h15e)
      (by simp only [FmtPiece.argsOf, fmtArgsAt]; sep_perm) ?_
    let rb162 := rb15a.writeReg64 .rdi valPtr
    have h162 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x162#64) (dst := .rsi)
      (base := .rbp) (disp := 0xffffffffffffffb8#64) (bs := [0x48#8, 0x8d#8, 0x75#8, 0xb8#8])
      (rb := rb162) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had162 : rb162.readReg64 .rbp + 0xffffffffffffffb8#64 = rbp - 0x48#64 := by
      simp [rb162, rb15a, readReg64_writeReg64_of_ne, hRbpA8]; bv_omega
    rw [had162] at h162
    refine step_bind (fmtWrite_noReloc hreal 0x162 4 [0x48#8, 0x8d#8, 0x75#8, 0xb8#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h162) (by sep_perm) ?_
    let rb166 := rb162.writeReg64 .rsi (rbp - 0x48#64)
    have hRsp166 : rb166.readReg64 .rsp = sp1 := by
      have h1 := agree_gpr hAgreeA8 .rsp; have h2 := agree_gpr hAgree6a .rsp
      simp [rb166, rb162, rb15a, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rba4, rba1, rb9b, rb92, readReg64_setRFlags, readReg64_writeReg64_of_ne]
      rw [← h2]; simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp, sp1]
    have hRbp166 : rb166.readReg64 .rbp = rbp := by
      simp [rb166, rb162, rb15a, readReg64_writeReg64_of_ne, hRbpA8]
    have hRbx166 : rb166.readReg64 .rbx = argsPtr := by
      simp [rb166, rb162, readReg64_writeReg64_of_ne, hRbx15a]
    have hRax166 : rb166.readReg64 .rax = BitVec.ofNat 64 (16 * argIdx) := by
      simp [rb166, rb162, readReg64_writeReg64_of_ne, hRax15a]
    have hR12_166 : rb166.readReg64 .r12 = curPtr + 1#64 := by
      have h1 := agree_gpr hAgreeA8 .r12; have h2 := agree_gpr hAgree6a .r12
      simp [rb166, rb162, rb15a, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rba4, rba1, rb9b, rb92, readReg64_setRFlags, readReg64_writeReg64_of_ne]
      rw [← h2]; simp [rb68, rb64, readReg64_setRFlags, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self, hR13]
    have hR14_166 : rb166.readReg64 .r14 = outputData := by
      simp [rb166, rb162, rb15a, readReg64_writeReg64_of_ne, hR14A8]
    have hR15_166 : rb166.readReg64 .r15 = BitVec.ofNat 64 argIdx := by
      have h1 := agree_gpr hAgreeA8 .r15
      simp [rb166, rb162, rb15a, readReg64_writeReg64_of_ne]; rw [← h1]
      simp [rba4, rba1, readReg64_setRFlags, readReg64_writeReg64_of_ne,
        readReg64_writeReg64_self]
    have hDf166 : rb166.rflags.df = false := by
      have h1 := agree_df hAgreeA8; have h2 := agree_df hAgree6a
      simp only [rb166, rb162, rb15a, rflags_writeReg64']; rw [← h1]
      simp only [rba4, rba1, rb9b, rb92, rflags_setRFlags', computeSub, rflags_writeReg64']
      rw [← h2]; simp [rb68, rb64, rflags_setRFlags', computeLogicFlags, rflags_writeReg64', hDf]
    have hRdi166 : rb166.readReg64 .rdi = valPtr := by
      simp [rb166, rb162, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hRsi166 : rb166.readReg64 .rsi = rbp - 0x48#64 := by
      simp [rb166, readReg64_writeReg64_self]
    let argSpec := fmtArgOkFnSpec valPtr (rbp - 0x48#64) outputData outputVtable
      (Inv (.placeholder valPtr fmtFn :: rest)) (Inv rest) calleeStackNeed tls
    have h166 := step_call_mem64 (runCfg := runCfg) (pc := base + 0x166#64)
      (m := { base := some .rbx, index := some (.rax, .s1), disp := 8#64 })
      (bs := [0xff#8, 0x54#8, 0x03#8, 0x08#8]) (ctx := ctx) (fnSpec := argSpec) (rb := rb166)
      (cap := cap - 104) (slotAddr := argsPtr + BitVec.ofNat 64 (16 * argIdx) + 8#64)
      (targetAddr := fmtFn) (qSlot := qArgs)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
      (fun s hrb _ => by
        dsimp only [X86.evalAddr, X86.evalEffectiveOffset, Scale.shift]
        simp only [Bool.false_eq_true, ↓reduceIte, BitVec.shiftLeft_zero]
        have h1 : s.readReg64 .rbx = rb166.readReg64 .rbx := by rw [← hrb]; rfl
        have h2 : s.readReg64 .rax = rb166.readReg64 .rax := by rw [← hrb]; rfl
        rw [h1, h2, hRbx166, hRax166])
      rsp_not_in_sysv6Cc_argLocs (by rw [hRsp166]; exact hAlignSp1)
      (by rw [hRsp166]; exact hSp1Ge8) hDf166 (by dsimp only [argSpec, fmtArgOkFnSpec]; omega)
      (hFmtArg valPtr fmtFn (rbp - 0x48#64) rest)
    rw [hRsp166] at h166
    have hFmtEq : defaultFormatterAt (rbp - 0x48#64) outputData outputVtable =
        (X86.ptsToU64 (rbp - 0x48#64) .full outputData ∗
         X86.ptsToU64 (rbp - 0x40#64) .full outputVtable ∗
         X86.ptsToU64 (rbp - 0x38#64) .full 0x60000020#64) := by
      unfold defaultFormatterAt
      have e1 : rbp - 0x48#64 + 8#64 = rbp - 0x40#64 := by bv_omega
      have e2 : rbp - 0x48#64 + 16#64 = rbp - 0x38#64 := by bv_omega
      rw [e1, e2]
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x166 4 [0xff#8, 0x54#8, 0x03#8, 0x08#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h166)
      (by
        dsimp only [argSpec, fmtArgOkFnSpec]
        rw [Helpers.readCallConvArgs_sysv6, hRdi166, hRsi166]; dsimp only []; rw [hFmtEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ (ctx ∗ tlsRes tls ∗
            (X86.codeAt base slice ∗ X86.regsOwn rb166 ∗
             X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
             X86.ptsToU64 (rbp - 0x48#64) .full outputData ∗
             X86.ptsToU64 (rbp - 0x40#64) .full outputVtable ∗
             X86.ptsToU64 (rbp - 0x38#64) .full 0x60000020#64 ∗
             X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
             X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
             X86.stackBytes sp1 (cap - 104) ∗
             X86.ptsTo curPtr qTmpl [0xc0#8] ∗
             X86.ptsTo (curPtr + 1#64) qTmpl (encodeFmtTemplate rest) ∗
             X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx)) qArgs valPtr ∗
             X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx) + 8#64) qArgs fmtFn ∗
             fmtArgsAt argsPtr (argIdx + 1) qArgs (FmtPiece.argsOf rest) ∗
             Inv (.placeholder valPtr fmtFn :: rest) ∗ F))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
          (X86.Entails.of_eq (X86.pers_dup (tlsRes tls))))) ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.codeAt base slice ∗ ctx ∗ ctx ∗ tlsRes tls ∗ tlsRes tls ∗ X86.regsOwn rb166 ∗
                X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
                X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
                X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
                X86.stackBytes sp1 (cap - 104) ∗
                X86.ptsTo curPtr qTmpl [0xc0#8] ∗
                X86.ptsTo (curPtr + 1#64) qTmpl (encodeFmtTemplate rest) ∗
                X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx)) qArgs valPtr ∗
                X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx) + 8#64) qArgs fmtFn ∗
                fmtArgsAt argsPtr (argIdx + 1) qArgs (FmtPiece.argsOf rest) ∗ F) ∗
               ((X86.ptsToU64 (rbp - 0x48#64) .full outputData ∗
                 X86.ptsToU64 (rbp - 0x40#64) .full outputVtable ∗
                 X86.ptsToU64 (rbp - 0x38#64) .full 0x60000020#64) ∗
                Inv (.placeholder valPtr fmtFn :: rest)))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left (show valPtr = valPtr ∧ rbp - 0x48#64 = rbp - 0x48#64 from ⟨rfl, rfl⟩) (X86.Entails.refl _))) ?_
        have hdit : (X86.emp : X86.SepProp) = x86V4Arch.ditInv .erased := rfl
        rw [← hdit, ← bv64_add_ofNat argsPtr (16 * argIdx) 8]; sep_perm) fun rb16a h16a => ?_
    obtain ⟨hRsp16a, hPres16a⟩ := h16a
    dsimp only [argSpec, fmtArgOkFnSpec] at hPres16a ⊢
    rw [readCallConvRets_sysv6]; dsimp only []
    refine X86.Reaches.mono_pre (by
      rw [← bv64_add_ofNat argsPtr (16 * argIdx) 8]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((⌜(rb16a.readReg64 .rax).truncate 8 = 0#8⌝ ∗
          (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb16a ∗
           defaultFormatterAt (rbp - 0x48#64) outputData outputVtable ∗
           X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
           X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
           X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
           X86.stackBytes sp1 (cap - 104) ∗
           X86.ptsTo curPtr qTmpl [0xc0#8] ∗
           X86.ptsTo (curPtr + 1#64) qTmpl (encodeFmtTemplate rest) ∗
           X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx)) qArgs valPtr ∗
           X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx) + 8#64) qArgs fmtFn ∗
           fmtArgsAt argsPtr (argIdx + 1) qArgs (FmtPiece.argsOf rest) ∗
           Inv rest ∗ F)) ∗
          (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ ⌜valPtr = valPtr ∧ rbp - 0x48#64 = rbp - 0x48#64⌝)))
        (X86.sepConj_elim_left _ _)) ?_
    refine X86.reaches_pure_elim fun hAl16a => ?_
    have hReclaimFmt : defaultFormatterAt (rbp - 0x48#64) outputData outputVtable ⊢
        |==> X86.ptsToUninit (rbp - 0x48#64) 24 := by
      rw [hFmtEq]
      refine bupd_ptsToU64_head ?_
      refine X86.Entails.trans (by sep_perm :
        (X86.ptsToUninit (rbp - 0x48#64) 8 ∗ X86.ptsToU64 (rbp - 0x40#64) .full outputVtable ∗
         X86.ptsToU64 (rbp - 0x38#64) .full 0x60000020#64) ⊢
        (X86.ptsToU64 (rbp - 0x40#64) .full outputVtable ∗
         (X86.ptsToUninit (rbp - 0x48#64) 8 ∗ X86.ptsToU64 (rbp - 0x38#64) .full 0x60000020#64))) ?_
      refine bupd_ptsToU64_head ?_
      refine X86.Entails.trans (by sep_perm :
        (X86.ptsToUninit (rbp - 0x40#64) 8 ∗ X86.ptsToUninit (rbp - 0x48#64) 8 ∗
         X86.ptsToU64 (rbp - 0x38#64) .full 0x60000020#64) ⊢
        (X86.ptsToU64 (rbp - 0x38#64) .full 0x60000020#64 ∗
         (X86.ptsToUninit (rbp - 0x40#64) 8 ∗ X86.ptsToUninit (rbp - 0x48#64) 8))) ?_
      refine bupd_ptsToU64_head ?_
      refine X86.Entails.trans ?_ (X86.bupd_intro _)
      have j1 := X86.stackFrame_join_uninit_pair (base := rbp - 0x48#64) (addr2 := rbp - 0x40#64)
        (m := 8) (n := 8) (outSz := 16) (by symm; apply bv64_sub_add_eq; decide) rfl (by decide)
      have j2 := X86.stackFrame_join_uninit_pair (base := rbp - 0x48#64) (addr2 := rbp - 0x38#64)
        (m := 16) (n := 8) (outSz := 24) (by symm; apply bv64_sub_add_eq; decide) rfl (by decide)
      rw [← j2, ← j1]; sep_perm
    refine X86.Reaches.bupd_left
      (X86.Entails.trans (by sep_perm :
        _ ⊢ (defaultFormatterAt (rbp - 0x48#64) outputData outputVtable ∗
          (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb16a ∗
           X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
           X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
           X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
           X86.stackBytes sp1 (cap - 104) ∗
           X86.ptsTo curPtr qTmpl [0xc0#8] ∗
           X86.ptsTo (curPtr + 1#64) qTmpl (encodeFmtTemplate rest) ∗
           X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx)) qArgs valPtr ∗
           X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx) + 8#64) qArgs fmtFn ∗
           fmtArgsAt argsPtr (argIdx + 1) qArgs (FmtPiece.argsOf rest) ∗
           Inv rest ∗ F)))
        (X86.Entails.trans (X86.sepConj_mono_left _ hReclaimFmt) (X86.bupd_frame_r _ _))) ?_
    have h16a := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x16a#64) (r1 := .al) (r2 := .al)
      (bs := [0x84#8, 0xc0#8]) (rb := rb16a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x16a 2 [0x84#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h16a) (by sep_perm) fun rb16c hAgree16c => ?_
    have hzf16c : rb16c.rflags.zf = true := by
      have hz := agree_zf hAgree16c
      rw [← hz]; have hal : rb16a.readReg8 .al = 0#8 := hAl16a
      simp [rflags_setRFlags', computeLogicFlags, hal]
    have h16c := step_jcc_rel (cfg := runCfg) (pc := base + 0x16c#64) (cc := .ne) (disp := 0x41#64)
      (bs := [0x75#8, 0x41#8]) (rb := rb16c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .ne rb16c.rflags = false by simp [X86.evalCond, hzf16c]] at h16c
    refine step_bind (fmtWrite_noReloc hreal 0x16c 2 [0x75#8, 0x41#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h16c) (by sep_perm) ?_
    have h16e := X86.step_inc_reg (cfg := runCfg) (pc := base + 0x16e#64) (sz := .Q64) (dst := .r15)
      (bs := [0x49#8, 0xff#8, 0xc7#8]) (rb := rb16c) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x16e 3 [0x49#8, 0xff#8, 0xc7#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h16e) (by sep_perm) ?_
    refine reaches_abstract_rb fun rb171 hrb171 => ?_
    have hRbp171 : rb171.readReg64 .rbp = rbp := by
      have h1 := agree_gpr hAgree16c .rbp
      have h2 := sysvPreserved_gpr' hPres16a .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      rw [hrb171]; simp [readReg64_setRFlags, X86Regs.writeRegSize, readReg64_writeReg64_of_ne]
      rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
      simpa [readReg64_writeReg64_of_ne] using hRbp166
    have hR15_171 : rb171.readReg64 .r15 = BitVec.ofNat 64 (argIdx + 1) := by
      have h1 := agree_gpr hAgree16c .r15
      have h2 := sysvPreserved_gpr' hPres16a .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
      rw [hrb171]; simp only [readReg64_setRFlags, X86Regs.writeRegSize, X86Regs.readRegSize,
        readReg64_writeReg64_self, computeAdd, opSizeMask, bv64_and_mask64']
      rw [← h1]; simp only [readReg64_setRFlags]; rw [h2, readReg64_writeReg64_of_ne _ (by decide), hR15_166]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, Nat.add_mod]
    have h171 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := base + 0x171#64)
      (base := .rbp) (disp := 0xffffffffffffffd0#64) (src := .r15)
      (bs := [0x4c#8, 0x89#8, 0x7d#8, 0xd0#8]) (rb := rb171) (vOld := BitVec.ofNat 64 argIdx)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had171 : rb171.readReg64 .rbp + 0xffffffffffffffd0#64 = rbp - 0x30#64 := by rw [hRbp171]; bv_omega
    rw [had171, hR15_171] at h171
    refine step_bind (fmtWrite_noReloc hreal 0x171 4 [0x4c#8, 0x89#8, 0x7d#8, 0xd0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h171) (by sep_perm) ?_
    have h175 := step_jmp_rel (cfg := runCfg) (pc := base + 0x175#64) (disp := 0xfffffffffffffed6#64)
      (bs := [0xe9#8, 0xd6#8, 0xfe#8, 0xff#8, 0xff#8]) (rb := rb171)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have hpc175 : base + 0x175#64 + 5#64 + 0xfffffffffffffed6#64 = base + 0x50#64 := by bv_omega
    refine step_bind (fmtWrite_noReloc hreal 0x175 5 [0xe9#8, 0xd6#8, 0xfe#8, 0xff#8, 0xff#8] (by decide +kernel) (by decide +kernel))
      (by simpa [hpc175] using h175) (by sep_perm) ?_
    have hC := hCont rb171
      (by have h1 := agree_gpr hAgree16c .rsp
          rw [hrb171]; simp [readReg64_setRFlags, X86Regs.writeRegSize, readReg64_writeReg64_of_ne]
          rw [← h1]; simpa [readReg64_setRFlags] using hRsp16a)
      hRbp171
      (by have h1 := agree_gpr hAgree16c .rbx
          have h2 := sysvPreserved_gpr' hPres16a .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          rw [hrb171]; simp [readReg64_setRFlags, X86Regs.writeRegSize, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne] using hRbx166)
      (by have h1 := agree_gpr hAgree16c .r12
          have h2 := sysvPreserved_gpr' hPres16a .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          rw [hrb171]; simp [readReg64_setRFlags, X86Regs.writeRegSize, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne, FmtPiece.encLen, FmtPiece.encode] using hR12_166)
      (by have h1 := agree_gpr hAgree16c .r14
          have h2 := sysvPreserved_gpr' hPres16a .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
          rw [hrb171]; simp [readReg64_setRFlags, X86Regs.writeRegSize, readReg64_writeReg64_of_ne]
          rw [← h1]; simp only [readReg64_setRFlags]; rw [h2]
          simpa [readReg64_writeReg64_of_ne] using hR14_166)
      (by have h1 := agree_df hAgree16c
          have h2 := hPres16a.df_eq
          rw [hrb171]; simp only [rflags_setRFlags', computeAdd]
          rw [← h1]; simp only [rflags_setRFlags', computeLogicFlags]
          rw [h2]; simpa [rflags_writeReg64'] using hDf166)
    refine X86.Reaches.mono_pre (by
      simp only [FmtPiece.encLen, FmtPiece.encode, FmtPiece.argDelta, FmtPiece.argsOf, fmtArgsAt]; sep_perm) hC

private theorem fmtWrite_tagByte_ne_zero (p : FmtPiece) : p.tagByte ≠ 0#8 := by
  cases p with
  | lit bs hpos hlt =>
    intro h; have := congrArg BitVec.toNat h
    simp only [FmtPiece.tagByte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show bs.length < 256 by omega)] at this; omega
  | lit16 _ _ => simp [FmtPiece.tagByte]
  | placeholder _ _ => simp [FmtPiece.tagByte]

private theorem fmtWrite_encode_head (p : FmtPiece) (rest : List FmtPiece) :
    ∃ tail : List (BitVec 8), encodeFmtTemplate (p :: rest) = p.tagByte :: tail := by
  cases p with
  | lit bs _ _ => exact ⟨bs ++ encodeFmtTemplate rest, by simp [encodeFmtTemplate, FmtPiece.encode, FmtPiece.tagByte]⟩
  | lit16 bs _ =>
    let n16 : BitVec 16 := BitVec.ofNat 16 bs.length
    exact ⟨n16.truncate 8 :: (n16 >>> 8).truncate 8 :: bs ++ encodeFmtTemplate rest,
      by simp [encodeFmtTemplate, FmtPiece.encode, FmtPiece.tagByte, n16]⟩
  | placeholder _ _ => exact ⟨encodeFmtTemplate rest, by simp [encodeFmtTemplate, FmtPiece.encode, FmtPiece.tagByte]⟩

private theorem fmtWrite_ptsTo_cons_eq {curPtr : BitVec 64} {qTmpl : Dfrac}
    {p : FmtPiece} {rest : List FmtPiece}
    (hLen : (encodeFmtTemplate (p :: rest)).length ≤ 2 ^ 64) :
    X86.ptsTo curPtr qTmpl (encodeFmtTemplate (p :: rest)) =
      (X86.ptsTo curPtr qTmpl p.encode ∗
       X86.ptsTo (curPtr + BitVec.ofNat 64 p.encLen) qTmpl (encodeFmtTemplate rest)) := by
  have hApp : encodeFmtTemplate (p :: rest) = p.encode ++ encodeFmtTemplate rest := by
    simp [encodeFmtTemplate]
  rw [hApp]
  exact X86.ptsTo_append (by rw [hApp, List.length_append] at hLen; exact hLen)

/-- Execute the template interpreter loop starting at `0x50` for any remaining `pieces`. -/
private theorem fmtWrite_loop_at_50 {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {outputData outputVtable writeStrFn argsPtr retAddr : BitVec 64}
    {qTmpl qArgs : Dfrac} {calleeStackNeed cap : Nat}
    {rb0 : X86Regs} {Inv : List FmtPiece → X86.SepProp}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice coreFmtWriteAtom pl slice = true)
    (hAlign : X86.rspAlignedEntry (rb0.readReg64 .rsp))
    (hDf0 : rb0.rflags.df = false)
    (hCap : 112 + calleeStackNeed ≤ cap)
    (hCapLe : cap ≤ (rb0.readReg64 .rsp).toNat)
    (hCap264 : cap ≤ 2 ^ 64)
    (hWriteStr : ∀ (piecePtr : BitVec 64) (bs : List (BitVec 8)) (rem : List FmtPiece),
      (∀ (hpos : 1 ≤ bs.length) (hlt : bs.length < 128),
        FnSpecAt runCfg writeStrFn ctx
          (dynWriteStrOkFnSpec outputData piecePtr (BitVec.ofNat 64 bs.length)
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv (.lit bs hpos hlt :: rem))
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv rem) calleeStackNeed tls)) ∧
      (∀ (hlt : bs.length < 65536),
        FnSpecAt runCfg writeStrFn ctx
          (dynWriteStrOkFnSpec outputData piecePtr (BitVec.ofNat 64 bs.length)
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv (.lit16 bs hlt :: rem))
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv rem) calleeStackNeed tls)))
    (hFmtArg : ∀ (valPtr fmtFn fmtPtr : BitVec 64) (rem : List FmtPiece),
      FnSpecAt runCfg fmtFn ctx
        (fmtArgOkFnSpec valPtr fmtPtr outputData outputVtable
          (Inv (.placeholder valPtr fmtFn :: rem)) (Inv rem) calleeStackNeed tls))
    (pieces : List FmtPiece) :
    ∀ (curPtr : BitVec 64) (argIdx : Nat) (rb : X86Regs),
      (encodeFmtTemplate pieces).length ≤ 2 ^ 64 →
      16 * (argIdx + (FmtPiece.argsOf pieces).length) < 2 ^ 64 →
      let sp0 := rb0.readReg64 .rsp
      let rbp := sp0 - 8#64
      let sp1 := sp0 - 104#64
      rb.readReg64 .rsp = sp1 →
      rb.readReg64 .rbp = rbp →
      rb.readReg64 .rbx = argsPtr →
      rb.readReg64 .r12 = curPtr →
      rb.readReg64 .r14 = outputData →
      rb.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr coreFmtWriteAtom.id + 0x50#64)
        (X86.codeAt (pl.atomAddr coreFmtWriteAtom.id) slice ∗ ctx ∗ tlsRes tls ∗
          X86.regsOwn rb ∗
          X86.retSlot sp0 retAddr ∗
          X86.ptsToU64 (sp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (sp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (sp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (sp0 - 32#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (sp0 - 40#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (sp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
          X86.ptsToUninit (rbp - 0x48#64) 24 ∗
          X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
          X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
          X86.ptsToUninit (rbp - 0x60#64) 8 ∗
          X86.stackBytes sp1 (cap - 104) ∗
          X86.ptsTo curPtr qTmpl (encodeFmtTemplate pieces) ∗
          fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf pieces) ∗
          Inv pieces)
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs, ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot sp0 retAddr ∗
            X86.stackBytes sp0 cap ∗
            ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
            X86.ptsTo curPtr qTmpl (encodeFmtTemplate pieces) ∗
            fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf pieces) ∗
            Inv []) := by
  let base := pl.atomAddr coreFmtWriteAtom.id
  let sp0 := rb0.readReg64 .rsp
  let rbp := sp0 - 8#64
  let sp1 := sp0 - 104#64
  have hCap104 : 104 ≤ cap := by omega
  have hSp0Le : cap ≤ sp0.toNat := hCapLe
  have hAlignSp1 : X86.rspAligned16 sp1 := by
    have h8 : 8 ≤ sp0.toNat := by omega
    have h96 : 96 ≤ (sp0 - 8#64).toNat := by rw [bv64_toNat_sub_of_le h8]; omega
    have hEq : sp1 = (sp0 - 8#64) - BitVec.ofNat 64 96 := by simp only [sp1]; symm; apply bv64_sub_sub_eq; decide
    rw [hEq]
    exact rspAligned16_sub_aligned16 (rspAlignedEntry_sub8_aligned16 hAlign h8) (by decide) h96
  have hSp1Ge8 : 8 ≤ sp1.toNat := by
    have hsub : sp1.toNat = sp0.toNat - 104 := bv64_toNat_sub_of_le (by omega)
    omega
  have hReclaimLocals : ∀ (idx : Nat),
      (X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 idx) ∗
       X86.ptsToUninit (rbp - 0x48#64) 24 ∗
       X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
       X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
       X86.ptsToUninit (rbp - 0x60#64) 8) ⊢ |==> X86.ptsToUninit sp1 56 := fun idx => by
    refine bupd_ptsToU64_head ?_
    refine X86.Entails.trans (by sep_perm :
      (X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x48#64) 24 ∗
       X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
       X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
       X86.ptsToUninit (rbp - 0x60#64) 8) ⊢
      (X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
       (X86.ptsToUninit (rbp - 0x30#64) 8 ∗ X86.ptsToUninit (rbp - 0x48#64) 24 ∗
        X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗ X86.ptsToUninit (rbp - 0x60#64) 8))) ?_
    refine bupd_ptsToU64_head ?_
    refine X86.Entails.trans (by sep_perm :
      (X86.ptsToUninit (rbp - 0x50#64) 8 ∗ X86.ptsToUninit (rbp - 0x30#64) 8 ∗
       X86.ptsToUninit (rbp - 0x48#64) 24 ∗
       X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗ X86.ptsToUninit (rbp - 0x60#64) 8) ⊢
      (X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
       (X86.ptsToUninit (rbp - 0x50#64) 8 ∗ X86.ptsToUninit (rbp - 0x30#64) 8 ∗
        X86.ptsToUninit (rbp - 0x48#64) 24 ∗ X86.ptsToUninit (rbp - 0x60#64) 8))) ?_
    refine bupd_ptsToU64_head ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    have j1 := X86.stackFrame_join_uninit_pair (base := sp1) (addr2 := rbp - 0x58#64)
      (m := 8) (n := 8) (outSz := 16) (by simp only [sp1, rbp]; rw [bv64_sub_sub_eq sp0 8#64 0x58#64 96#64 (by decide)]; symm; apply bv64_sub_add_eq; decide) rfl (by decide)
    have j2 := X86.stackFrame_join_uninit_pair (base := sp1) (addr2 := rbp - 0x50#64)
      (m := 16) (n := 8) (outSz := 24) (by simp only [sp1, rbp]; rw [bv64_sub_sub_eq sp0 8#64 0x50#64 88#64 (by decide)]; symm; apply bv64_sub_add_eq; decide) rfl (by decide)
    have j3 := X86.stackFrame_join_uninit_pair (base := sp1) (addr2 := rbp - 0x48#64)
      (m := 24) (n := 24) (outSz := 48) (by simp only [sp1, rbp]; rw [bv64_sub_sub_eq sp0 8#64 0x48#64 80#64 (by decide)]; symm; apply bv64_sub_add_eq; decide) rfl (by decide)
    have j4 := X86.stackFrame_join_uninit_pair (base := sp1) (addr2 := rbp - 0x30#64)
      (m := 48) (n := 8) (outSz := 56) (by simp only [sp1, rbp]; rw [bv64_sub_sub_eq sp0 8#64 0x30#64 56#64 (by decide)]; symm; apply bv64_sub_add_eq; decide) rfl (by decide)
    have hsp1eq : rbp - 0x60#64 = sp1 := by simp only [sp1, rbp]; apply bv64_sub_sub_eq; decide
    rw [hsp1eq, ← j4, ← j3, ← j2, ← j1]
    sep_perm
  induction pieces with
  | nil =>
    intro curPtr argIdx rb _ _; dsimp only []; intro hRsp hRbp hRbx hR12 hR14 hDf
    have h50 := step_movzx_reg32_mem8 (cfg := runCfg) (pc := base + 0x50#64) (dst := .rax)
      (base := .r12) (disp := 0#64) (bs := [0x41#8, 0x0f#8, 0xb6#8, 0x04#8, 0x24#8]) (rb := rb)
      (q := qTmpl) (b := 0#8) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [hR12, BitVec.add_zero] at h50
    refine step_bind (fmtWrite_noReloc hreal 0x50 5 [0x41#8, 0x0f#8, 0xb6#8, 0x04#8, 0x24#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat, encodeFmtTemplate] using h50) (by sep_perm) ?_
    let rb55 := rb.writeReg64 .rax ((0#8 : BitVec 8).zeroExtend 64)
    have h55 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x55#64) (dst := .r13) (src := .r12)
      (bs := [0x4d#8, 0x89#8, 0xe5#8]) (rb := rb55) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x55 3 [0x4d#8, 0x89#8, 0xe5#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h55) (by sep_perm) ?_
    let rb58 := rb55.writeReg64 .r13 (rb55.readReg64 .r12)
    have h58 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x58#64) (r1 := .al) (r2 := .al)
      (bs := [0x84#8, 0xc0#8]) (rb := rb58) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x58 2 [0x84#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h58) (by sep_perm) fun rb5a hAgree5a => ?_
    have hzf : rb5a.rflags.zf = true := by
      have hz := agree_zf hAgree5a
      rw [← hz]
      have hal : rb58.readReg8 .al = 0#8 := by
        change (rb58.readReg64 .rax).truncate 8 = 0#8
        simp [rb58, rb55, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      simp [rflags_setRFlags', computeLogicFlags, hal]
    have h5a := step_jcc_rel (cfg := runCfg) (pc := base + 0x5a#64) (cc := .e) (disp := 0x14b#64)
      (bs := [0x0f#8, 0x84#8, 0x4b#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb5a)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .e rb5a.rflags = true by simp [X86.evalCond, hzf]] at h5a
    refine step_bind (fmtWrite_noReloc hreal 0x5a 6 [0x0f#8, 0x84#8, 0x4b#8, 0x01#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h5a) (by sep_perm) ?_
    refine X86.Reaches.bupd_left
      (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
              X86.ptsToUninit (rbp - 0x48#64) 24 ∗
              X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
              X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
              X86.ptsToUninit (rbp - 0x60#64) 8) ∗
             (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb5a ∗
              X86.retSlot sp0 retAddr ∗
              X86.ptsToU64 (sp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
              X86.ptsToU64 (sp0 - 16#64) .full (rb0.readReg64 .r15) ∗
              X86.ptsToU64 (sp0 - 24#64) .full (rb0.readReg64 .r14) ∗
              X86.ptsToU64 (sp0 - 32#64) .full (rb0.readReg64 .r13) ∗
              X86.ptsToU64 (sp0 - 40#64) .full (rb0.readReg64 .r12) ∗
              X86.ptsToU64 (sp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
              X86.stackBytes sp1 (cap - 104) ∗
              X86.ptsTo curPtr qTmpl [0#8] ∗ fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf []) ∗ Inv [])))
        (X86.Entails.trans (X86.sepConj_mono_left _ (hReclaimLocals argIdx)) (X86.bupd_frame_r _ _))) ?_
    have hRsp5a : rb5a.readReg64 .rsp = sp1 := by
      have := agree_gpr hAgree5a .rsp
      simpa [rb58, rb55, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp] using this.symm
    have hDf5a : rb5a.rflags.df = rb0.rflags.df := by
      have := agree_df hAgree5a
      simpa [rb58, rb55, rflags_setRFlags', rflags_writeReg64', computeLogicFlags, hDf, hDf0] using this.symm
    refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb5a ∗ X86.retSlot sp0 retAddr ∗
              X86.ptsToU64 (sp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
              X86.ptsToU64 (sp0 - 16#64) .full (rb0.readReg64 .r15) ∗
              X86.ptsToU64 (sp0 - 24#64) .full (rb0.readReg64 .r14) ∗
              X86.ptsToU64 (sp0 - 32#64) .full (rb0.readReg64 .r13) ∗
              X86.ptsToU64 (sp0 - 40#64) .full (rb0.readReg64 .r12) ∗
              X86.ptsToU64 (sp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
              X86.ptsToUninit sp1 56 ∗ X86.stackBytes sp1 (cap - 104) ∗ ctx ∗ tlsRes tls) ∗
             (X86.ptsTo curPtr qTmpl [0#8] ∗ fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf []) ∗ Inv []))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _
        (X86.pure_sepConj_intro_left (show readCallConvRets sysv6Cc (rb5a.writeReg64 .rax 0#64) = [.int .w64 0#64] by
          simp [readCallConvRets_sysv6, readReg64_writeReg64_self]) (X86.Entails.refl _))) ?_
      simp only [encodeFmtTemplate, List.flatMap_nil, List.nil_append]; sep_perm)
      (fmtWrite_ret_ok (rb0 := rb0) (rb := rb5a) (retAddr := retAddr) (cap := cap)
        (PostFn := fun r => ⌜readCallConvRets sysv6Cc r = [.int .w64 0#64]⌝ ∗
          X86.ptsTo curPtr qTmpl (encodeFmtTemplate []) ∗
          fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf []) ∗ Inv [])
        (Drop := ctx ∗ tlsRes tls) hNoExt hreal hCap104 hCap264 hRsp5a hDf5a
        (fun r' hrax => by simp [readCallConvRets_sysv6, hrax, readReg64_writeReg64_self]))
  | cons p rest ih =>
    intro curPtr argIdx rb hLen hArgsBound; dsimp only []; intro hRsp hRbp hRbx hR12 hR14 hDf
    rcases fmtWrite_encode_head p rest with ⟨tail, hTmplCons⟩
    have hSplit0 : X86.ptsTo curPtr qTmpl (encodeFmtTemplate (p :: rest)) =
        (X86.ptsTo curPtr qTmpl [p.tagByte] ∗ X86.ptsTo (curPtr + 1#64) qTmpl tail) := by
      rw [hTmplCons, ptsTo_append_single (by rw [← hTmplCons]; exact hLen)]
    have h50 := step_movzx_reg32_mem8 (cfg := runCfg) (pc := base + 0x50#64) (dst := .rax)
      (base := .r12) (disp := 0#64) (bs := [0x41#8, 0x0f#8, 0xb6#8, 0x04#8, 0x24#8]) (rb := rb)
      (q := qTmpl) (b := p.tagByte) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [hR12, BitVec.add_zero] at h50
    refine step_bind (fmtWrite_noReloc hreal 0x50 5 [0x41#8, 0x0f#8, 0xb6#8, 0x04#8, 0x24#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h50) (by rw [hSplit0]; sep_perm) ?_
    let rb55 := rb.writeReg64 .rax (p.tagByte.zeroExtend 64)
    have h55 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x55#64) (dst := .r13) (src := .r12)
      (bs := [0x4d#8, 0x89#8, 0xe5#8]) (rb := rb55) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x55 3 [0x4d#8, 0x89#8, 0xe5#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h55) (by sep_perm) ?_
    let rb58 := rb55.writeReg64 .r13 (rb55.readReg64 .r12)
    have h58 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x58#64) (r1 := .al) (r2 := .al)
      (bs := [0x84#8, 0xc0#8]) (rb := rb58) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x58 2 [0x84#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h58) (by sep_perm) fun rb5a hAgree5a => ?_
    have hal58 : rb58.readReg8 .al = p.tagByte := by
      change (rb58.readReg64 .rax).truncate 8 = p.tagByte
      simp [rb58, rb55, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hzf5a : rb5a.rflags.zf = false := by
      have hz := agree_zf hAgree5a
      rw [← hz, rflags_setRFlags', hal58]
      exact logicFlags_b8_zf_false p.tagByte (fmtWrite_tagByte_ne_zero p) _
    have h5a := step_jcc_rel (cfg := runCfg) (pc := base + 0x5a#64) (cc := .e) (disp := 0x14b#64)
      (bs := [0x0f#8, 0x84#8, 0x4b#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb5a)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .e rb5a.rflags = false by simp [X86.evalCond, hzf5a]] at h5a
    refine step_bind (fmtWrite_noReloc hreal 0x5a 6 [0x0f#8, 0x84#8, 0x4b#8, 0x01#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h5a) (by sep_perm) ?_
    -- Re-join `curPtr ↦ encodeFmtTemplate (p :: rest)` and step piece `p` at `0x60`!
    refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo curPtr qTmpl [p.tagByte] ∗ X86.ptsTo (curPtr + 1#64) qTmpl tail) ∗
          (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb5a ∗
           X86.retSlot sp0 retAddr ∗
           X86.ptsToU64 (sp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
           X86.ptsToU64 (sp0 - 16#64) .full (rb0.readReg64 .r15) ∗
           X86.ptsToU64 (sp0 - 24#64) .full (rb0.readReg64 .r14) ∗
           X86.ptsToU64 (sp0 - 32#64) .full (rb0.readReg64 .r13) ∗
           X86.ptsToU64 (sp0 - 40#64) .full (rb0.readReg64 .r12) ∗
           X86.ptsToU64 (sp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
           X86.ptsToU64 (rbp - 0x30#64) .full (BitVec.ofNat 64 argIdx) ∗
           X86.ptsToUninit (rbp - 0x48#64) 24 ∗
           X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
           X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
           X86.ptsToUninit (rbp - 0x60#64) 8 ∗
           X86.stackBytes sp1 (cap - 104) ∗
           fmtArgsAt argsPtr argIdx qArgs (FmtPiece.argsOf (p :: rest)) ∗ Inv (p :: rest)))) ?_
      rw [← hSplit0]; sep_perm)
      (fmtWrite_step_at_60 (runCfg := runCfg) (tls := tls) (pl := pl) (slice := slice)
        (ctx := ctx) (outputData := outputData) (outputVtable := outputVtable)
        (writeStrFn := writeStrFn) (argsPtr := argsPtr) (curPtr := curPtr)
        (qTmpl := qTmpl) (qArgs := qArgs) (calleeStackNeed := calleeStackNeed) (cap := cap)
        (argIdx := argIdx) (sp0 := sp0) (rb := rb5a) (Inv := Inv) (p := p) (rest := rest)
      hNoExt hreal hAlignSp1 hSp1Ge8 hCap hLen hArgsBound
      (by have := agree_gpr hAgree5a .rsp
          simpa [rb58, rb55, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp] using this.symm)
      (by have := agree_gpr hAgree5a .rbp
          simpa [rb58, rb55, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp] using this.symm)
      (by have := agree_gpr hAgree5a .rbx
          simpa [rb58, rb55, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx] using this.symm)
      (by have := agree_gpr hAgree5a .r13
          simpa [rb58, rb55, readReg64_setRFlags, readReg64_writeReg64_self,
            readReg64_writeReg64_of_ne, hR12] using this.symm)
      (by have := agree_gpr hAgree5a .r14
          simpa [rb58, rb55, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR14] using this.symm)
      (by have h1 := agree_gpr hAgree5a .rax
          change (rb5a.readReg64 .rax).truncate 8 = p.tagByte
          rw [← h1, readReg64_setRFlags]; exact hal58)
      (by have := agree_df hAgree5a
          simpa [rb58, rb55, rflags_setRFlags', rflags_writeReg64', computeLogicFlags, hDf] using this.symm)
      hWriteStr hFmtArg fun rbNext hRspN hRbpN hRbxN hR12N hR14N hDfN => ?_)
    have hLenRest : (encodeFmtTemplate rest).length ≤ 2 ^ 64 := by
      have hApp : encodeFmtTemplate (p :: rest) = p.encode ++ encodeFmtTemplate rest := by simp [encodeFmtTemplate]
      rw [hApp, List.length_append] at hLen; omega
    have hArgsRest : 16 * (argIdx + p.argDelta + (FmtPiece.argsOf rest).length) < 2 ^ 64 := by
      cases p <;> simp only [FmtPiece.argDelta, FmtPiece.argsOf, List.length_cons] at hArgsBound ⊢ <;> omega
    have hIH := ih (curPtr + BitVec.ofNat 64 p.encLen) (argIdx + p.argDelta) rbNext
      hLenRest hArgsRest hRspN hRbpN hRbxN hR12N hR14N hDfN
    -- Split any head arg out of `fmtArgsAt` if `p` is `.placeholder`, frame it across `hIH`, and re-join!
    cases p with
    | lit bs hpos hlt =>
      refine X86.Reaches.conseq (by simp only [FmtPiece.argDelta, FmtPiece.argsOf, Nat.add_zero]; sep_perm)
        (fun pc' => ?_) (X86.Reaches.frame (X86.ptsTo curPtr qTmpl (FmtPiece.encode (.lit bs hpos hlt))) hIH)
      rw [X86.sepConj_assoc]
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      rw [fmtWrite_ptsTo_cons_eq hLen]
      simp only [FmtPiece.argDelta, FmtPiece.argsOf, Nat.add_zero]; sep_perm
    | lit16 bs hlt =>
      refine X86.Reaches.conseq (by simp only [FmtPiece.argDelta, FmtPiece.argsOf, Nat.add_zero]; sep_perm)
        (fun pc' => ?_) (X86.Reaches.frame (X86.ptsTo curPtr qTmpl (FmtPiece.encode (.lit16 bs hlt))) hIH)
      rw [X86.sepConj_assoc]
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      rw [fmtWrite_ptsTo_cons_eq hLen]
      simp only [FmtPiece.argDelta, FmtPiece.argsOf, Nat.add_zero]; sep_perm
    | placeholder valPtr fmtFn =>
      refine X86.Reaches.conseq (by simp only [FmtPiece.argDelta, FmtPiece.argsOf, fmtArgsAt]; sep_perm)
        (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsTo curPtr qTmpl (FmtPiece.encode (.placeholder valPtr fmtFn)) ∗
          X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx)) qArgs valPtr ∗
          X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * argIdx) + 8#64) qArgs fmtFn) hIH)
      rw [X86.sepConj_assoc]
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      rw [fmtWrite_ptsTo_cons_eq hLen]
      simp only [FmtPiece.argDelta, FmtPiece.argsOf, fmtArgsAt]; sep_perm

public theorem coreFmtWrite_template_fnSpecAt {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (outputData outputVtable writeStrFn templatePtr argsPtr : BitVec 64)
    (qVt qTmpl qArgs : Dfrac) (pieces : List FmtPiece)
    (Inv : List FmtPiece → X86.SepProp) (calleeStackNeed : Nat)
    (hAddr : pl.symAddr coreFmtWriteSym = pl.atomAddr coreFmtWriteAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded coreFmtWriteAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hWriteStr : ∀ (piecePtr : BitVec 64) (bs : List (BitVec 8)) (rem : List FmtPiece),
      (∀ (hpos : 1 ≤ bs.length) (hlt : bs.length < 128),
        FnSpecAt runCfg writeStrFn ctx
          (dynWriteStrOkFnSpec outputData piecePtr (BitVec.ofNat 64 bs.length)
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv (.lit bs hpos hlt :: rem))
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv rem) calleeStackNeed tls)) ∧
      (∀ (hlt : bs.length < 65536),
        FnSpecAt runCfg writeStrFn ctx
          (dynWriteStrOkFnSpec outputData piecePtr (BitVec.ofNat 64 bs.length)
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv (.lit16 bs hlt :: rem))
            (X86.ptsTo piecePtr qTmpl bs ∗ Inv rem) calleeStackNeed tls)))
    (hFmtArg : ∀ (valPtr fmtFn fmtPtr : BitVec 64) (rem : List FmtPiece),
      FnSpecAt runCfg fmtFn ctx
        (fmtArgOkFnSpec valPtr fmtPtr outputData outputVtable
          (Inv (.placeholder valPtr fmtFn :: rem)) (Inv rem) calleeStackNeed tls)) :
    FnSpecAt runCfg (pl.symAddr coreFmtWriteSym) ctx
      (coreFmtWriteTemplateFnSpec outputData outputVtable writeStrFn templatePtr argsPtr
        qVt qTmpl qArgs pieces Inv calleeStackNeed tls) := by
  intro rb retAddr cap hAlign hDf hCap
  rw [hAddr]
  dsimp only [coreFmtWriteTemplateFnSpec]
  rw [Helpers.readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb.readReg64 .rdi = outputData ∧ rb.readReg64 .rsi = outputVtable ∧
          rb.readReg64 .rdx = templatePtr ∧ rb.readReg64 .rcx = argsPtr ∧
          argsPtr &&& 1#64 = 0#64 ∧ (encodeFmtTemplate pieces).length ≤ 2 ^ 64 ∧
          16 * (FmtPiece.argsOf pieces).length < 2 ^ 64⌝ ∗
         (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
          X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
          fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗ Inv pieces))) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, hrsi, hrdx, hrcx, hEven, hLen, hArgsBound⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (X86.stackBytes (rb.readReg64 .rsp) cap ∗
         (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
          X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
          fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗ Inv pieces))) ?_
  refine reaches_stackBytes_bounds fun hCapLe hCap264 => ?_
  have hCap104 : 104 ≤ cap := by dsimp only [coreFmtWriteTemplateFnSpec] at hCap; omega
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗ (X86.stackBytes (rb.readReg64 .rsp) cap ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
        X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
        fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗ Inv pieces)))
      (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
        (X86.sepConj_mono_left _ hCode)))) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (CodeAtomLoaded coreFmtWriteAtom pl ∗
         (ctx ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
          X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
          fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗ Inv pieces))) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  let base := pl.atomAddr coreFmtWriteAtom.id
  let sp0 := rb.readReg64 .rsp
  let rbp := sp0 - 8#64
  let sp1 := sp0 - 104#64
  refine X86.Reaches.mono_pre (by sep_perm)
    (fmtWrite_prologue (rb := rb) (F := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
      X86.ptsTo templatePtr qTmpl (encodeFmtTemplate pieces) ∗
      fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf pieces) ∗ Inv pieces) hNoExt hreal hCap104 hCap264 ?_)
  dsimp only []; intro rb1d hRsp1d hRbp1d hRbx1d' hR13_1d' hR14_1d' hRsi1d' hzf1d' hDf1d'
  have hzf1d : rb1d.rflags.zf = true := by
    rw [hzf1d', hrcx]
    rw [bv64_test_bit0_even hEven]; simp [computeLogicFlags, opSizeMask]
  have h1d := step_jcc_rel (cfg := runCfg) (pc := base + 0x1d#64) (cc := .ne) (disp := 0x168#64)
    (bs := [0x0f#8, 0x85#8, 0x68#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb1d)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [show X86.evalCond .ne rb1d.rflags = false by simp [X86.evalCond, hzf1d]] at h1d
  refine step_bind (fmtWrite_noReloc hreal 0x1d 6 [0x0f#8, 0x85#8, 0x68#8, 0x01#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
    (by simpa [bv64_add_ofNat] using h1d) (by sep_perm) ?_
  have hR13_1d : rb1d.readReg64 .r13 = templatePtr := hR13_1d'.trans hrdx
  have hRsi1d : rb1d.readReg64 .rsi = outputVtable := hRsi1d'.trans hrsi
  have hRbx1d : rb1d.readReg64 .rbx = argsPtr := hRbx1d'.trans hrcx
  have hR14_1d : rb1d.readReg64 .r14 = outputData := hR14_1d'.trans hrdi
  have hDf1d : rb1d.rflags.df = false := hDf1d'.trans hDf
  cases pieces with
  | nil =>
    have h23 := step_movzx_reg32_mem8 (cfg := runCfg) (pc := base + 0x23#64) (dst := .rax)
      (base := .r13) (disp := 0#64) (bs := [0x41#8, 0x0f#8, 0xb6#8, 0x45#8, 0x00#8]) (rb := rb1d)
      (q := qTmpl) (b := 0#8) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [hR13_1d, BitVec.add_zero] at h23
    refine step_bind (fmtWrite_noReloc hreal 0x23 5 [0x41#8, 0x0f#8, 0xb6#8, 0x45#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat, encodeFmtTemplate] using h23) (by sep_perm) ?_
    let rb28 := rb1d.writeReg64 .rax ((0#8 : BitVec 8).zeroExtend 64)
    have h28 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x28#64) (r1 := .al) (r2 := .al)
      (bs := [0x84#8, 0xc0#8]) (rb := rb28) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x28 2 [0x84#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h28) (by sep_perm) fun rb2a hAgree2a => ?_
    have hzf2a : rb2a.rflags.zf = true := by
      have hz := agree_zf hAgree2a
      rw [← hz]
      have hal : rb28.readReg8 .al = 0#8 := by
        change (rb28.readReg64 .rax).truncate 8 = 0#8
        simp [rb28, readReg64_writeReg64_self]
      simp [rflags_setRFlags', computeLogicFlags, hal]
    have h2a := step_jcc_rel (cfg := runCfg) (pc := base + 0x2a#64) (cc := .e) (disp := 0x17b#64)
      (bs := [0x0f#8, 0x84#8, 0x7b#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb2a)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .e rb2a.rflags = true by simp [X86.evalCond, hzf2a]] at h2a
    refine step_bind (fmtWrite_noReloc hreal 0x2a 6 [0x0f#8, 0x84#8, 0x7b#8, 0x01#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h2a) (by sep_perm) ?_
    have hRsp2a : rb2a.readReg64 .rsp = sp1 := by
      have := agree_gpr hAgree2a .rsp
      simpa [rb28, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp1d] using this.symm
    have hDf2a : rb2a.rflags.df = rb.rflags.df := by
      have := agree_df hAgree2a
      simpa [rb28, rflags_setRFlags', rflags_writeReg64', computeLogicFlags, hDf1d, hDf] using this.symm
    refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb2a ∗ X86.retSlot sp0 retAddr ∗
              X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbp) ∗
              X86.ptsToU64 (sp0 - 16#64) .full (rb.readReg64 .r15) ∗
              X86.ptsToU64 (sp0 - 24#64) .full (rb.readReg64 .r14) ∗
              X86.ptsToU64 (sp0 - 32#64) .full (rb.readReg64 .r13) ∗
              X86.ptsToU64 (sp0 - 40#64) .full (rb.readReg64 .r12) ∗
              X86.ptsToU64 (sp0 - 48#64) .full (rb.readReg64 .rbx) ∗
              X86.ptsToUninit sp1 56 ∗ X86.stackBytes sp1 (cap - 104) ∗
              ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased) ∗
             (X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
              X86.ptsTo templatePtr qTmpl [0#8] ∗ fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf []) ∗ Inv []))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _
        (X86.pure_sepConj_intro_left (show readCallConvRets sysv6Cc (rb2a.writeReg64 .rax 0#64) = [.int .w64 0#64] by
          simp [readCallConvRets_sysv6, readReg64_writeReg64_self]) (X86.Entails.refl _))) ?_
      simp only [encodeFmtTemplate, List.flatMap_nil, List.nil_append]; sep_perm)
      (fmtWrite_ret_ok (rb0 := rb) (rb := rb2a) (retAddr := retAddr) (cap := cap)
        (PostFn := fun r => ⌜readCallConvRets sysv6Cc r = [.int .w64 0#64]⌝ ∗
          X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
          X86.ptsTo templatePtr qTmpl (encodeFmtTemplate []) ∗
          fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf []) ∗ Inv [])
        (Drop := ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased) hNoExt hreal hCap104 hCap264 hRsp2a hDf2a
        (fun r' hrax => by simp [readCallConvRets_sysv6, hrax, readReg64_writeReg64_self]))
  | cons p rest =>
    have hSplitLocals : X86.ptsToUninit sp1 56 ⊢
        (X86.ptsToUninit (rbp - 0x60#64) 8 ∗
         X86.ptsToUninit (rbp - 0x58#64) 8 ∗
         X86.ptsToUninit (rbp - 0x50#64) 8 ∗
         X86.ptsToUninit (rbp - 0x48#64) 24 ∗
         X86.ptsToUninit (rbp - 0x30#64) 8) := by
      have s1 := X86.stackFrame_split_step (base := sp1) (sz := 8) (cap := 56) (rem := 48)
        (nextAddr := rbp - 0x58#64) (by omega) rfl (by simp only [sp1, rbp]; rw [bv64_sub_sub_eq sp0 8#64 0x58#64 96#64 (by decide)]; apply bv64_sub_add_eq; decide)
      have s2 := X86.stackFrame_split_step (base := rbp - 0x58#64) (sz := 8) (cap := 48) (rem := 40)
        (nextAddr := rbp - 0x50#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
      have s3 := X86.stackFrame_split_step (base := rbp - 0x50#64) (sz := 8) (cap := 40) (rem := 32)
        (nextAddr := rbp - 0x48#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
      have s4 := X86.stackFrame_split_step (base := rbp - 0x48#64) (sz := 24) (cap := 32) (rem := 8)
        (nextAddr := rbp - 0x30#64) (by omega) rfl (by apply bv64_sub_add_eq; decide)
      have hsp1eq : sp1 = rbp - 0x60#64 := by simp only [sp1, rbp]; symm; apply bv64_sub_sub_eq; decide
      rw [← hsp1eq]
      exact X86.Entails.trans s1 (X86.sepConj_mono_right _
        (X86.Entails.trans s2 (X86.sepConj_mono_right _
          (X86.Entails.trans s3 (X86.sepConj_mono_right _ s4)))))
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToUninit sp1 56 ∗
        (X86.codeAt base slice ∗ X86.regsOwn rb1d ∗ X86.retSlot sp0 retAddr ∗
         X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbp) ∗
         X86.ptsToU64 (sp0 - 16#64) .full (rb.readReg64 .r15) ∗
         X86.ptsToU64 (sp0 - 24#64) .full (rb.readReg64 .r14) ∗
         X86.ptsToU64 (sp0 - 32#64) .full (rb.readReg64 .r13) ∗
         X86.ptsToU64 (sp0 - 40#64) .full (rb.readReg64 .r12) ∗
         X86.ptsToU64 (sp0 - 48#64) .full (rb.readReg64 .rbx) ∗
         X86.stackBytes sp1 (cap - 104) ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗
         X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
         X86.ptsTo templatePtr qTmpl (encodeFmtTemplate (p :: rest)) ∗
         fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf (p :: rest)) ∗ Inv (p :: rest))))
      (X86.sepConj_mono_left _ hSplitLocals)) ?_
    rcases fmtWrite_encode_head p rest with ⟨tail, hTmplCons⟩
    have hSplit0 : X86.ptsTo templatePtr qTmpl (encodeFmtTemplate (p :: rest)) =
        (X86.ptsTo templatePtr qTmpl [p.tagByte] ∗ X86.ptsTo (templatePtr + 1#64) qTmpl tail) := by
      rw [hTmplCons, ptsTo_append_single (by rw [← hTmplCons]; exact hLen)]
    have h23 := step_movzx_reg32_mem8 (cfg := runCfg) (pc := base + 0x23#64) (dst := .rax)
      (base := .r13) (disp := 0#64) (bs := [0x41#8, 0x0f#8, 0xb6#8, 0x45#8, 0x00#8]) (rb := rb1d)
      (q := qTmpl) (b := p.tagByte) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [hR13_1d, BitVec.add_zero] at h23
    refine step_bind (fmtWrite_noReloc hreal 0x23 5 [0x41#8, 0x0f#8, 0xb6#8, 0x45#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h23) (by rw [hSplit0]; sep_perm) ?_
    let rb28 := rb1d.writeReg64 .rax (p.tagByte.zeroExtend 64)
    have h28 := step_test_reg8_reg8 (cfg := runCfg) (pc := base + 0x28#64) (r1 := .al) (r2 := .al)
      (bs := [0x84#8, 0xc0#8]) (rb := rb28) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind_exists_pure (fmtWrite_noReloc hreal 0x28 2 [0x84#8, 0xc0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h28) (by sep_perm) fun rb2a hAgree2a => ?_
    have hal28 : rb28.readReg8 .al = p.tagByte := by
      change (rb28.readReg64 .rax).truncate 8 = p.tagByte
      simp [rb28, readReg64_writeReg64_self]
    have hzf2a : rb2a.rflags.zf = false := by
      have hz := agree_zf hAgree2a
      rw [← hz, rflags_setRFlags', hal28]
      exact logicFlags_b8_zf_false p.tagByte (fmtWrite_tagByte_ne_zero p) _
    have h2a := step_jcc_rel (cfg := runCfg) (pc := base + 0x2a#64) (cc := .e) (disp := 0x17b#64)
      (bs := [0x0f#8, 0x84#8, 0x7b#8, 0x01#8, 0x00#8, 0x00#8]) (rb := rb2a)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [show X86.evalCond .e rb2a.rflags = false by simp [X86.evalCond, hzf2a]] at h2a
    refine step_bind (fmtWrite_noReloc hreal 0x2a 6 [0x0f#8, 0x84#8, 0x7b#8, 0x01#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h2a) (by sep_perm) ?_
    have hRbp2a : rb2a.readReg64 .rbp = rbp := by
      have h1 := agree_gpr hAgree2a .rbp
      rw [← h1]; simp [rb28, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbp1d, rbp, sp0]
    have hRsi2a : rb2a.readReg64 .rsi = outputVtable := by
      have h1 := agree_gpr hAgree2a .rsi
      rw [← h1]; simp [rb28, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsi1d]
    have h30 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x30#64)
      (base := .rbp) (disp := 0xffffffffffffffb0#64) (src := .rsi)
      (bs := [0x48#8, 0x89#8, 0x75#8, 0xb0#8]) (rb := rb2a) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had30 : rb2a.readReg64 .rbp + 0xffffffffffffffb0#64 = rbp - 0x50#64 := by rw [hRbp2a]; bv_omega
    rw [had30, hRsi2a] at h30
    refine step_bind (fmtWrite_noReloc hreal 0x30 4 [0x48#8, 0x89#8, 0x75#8, 0xb0#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h30) (by sep_perm) ?_
    have h34 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x34#64) (dst := .rcx)
      (base := .rsi) (disp := 0x18#64) (bs := [0x48#8, 0x8b#8, 0x4e#8, 0x18#8]) (rb := rb2a)
      (q := qVt) (v := writeStrFn) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    rw [hRsi2a] at h34
    refine step_bind (fmtWrite_noReloc hreal 0x34 4 [0x48#8, 0x8b#8, 0x4e#8, 0x18#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h34) (by sep_perm) ?_
    let rb38 := rb2a.writeReg64 .rcx writeStrFn
    have h38 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x38#64)
      (base := .rbp) (disp := 0xffffffffffffffa8#64) (src := .rcx)
      (bs := [0x48#8, 0x89#8, 0x4d#8, 0xa8#8]) (rb := rb38) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had38 : rb38.readReg64 .rbp + 0xffffffffffffffa8#64 = rbp - 0x58#64 := by
      simp [rb38, readReg64_writeReg64_of_ne, hRbp2a]; bv_omega
    have hrcx38 : rb38.readReg64 .rcx = writeStrFn := by simp [rb38, readReg64_writeReg64_self]
    rw [had38, hrcx38] at h38
    refine step_bind (fmtWrite_noReloc hreal 0x38 4 [0x48#8, 0x89#8, 0x4d#8, 0xa8#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h38) (by sep_perm) ?_
    have h3c := step_mov_mem64_imm_uninit (cfg := runCfg) (pc := base + 0x3c#64)
      (base := .rbp) (disp := 0xffffffffffffffd0#64) (imm := 0#64)
      (bs := [0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb38)
      (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    have had3c : rb38.readReg64 .rbp + 0xffffffffffffffd0#64 = rbp - 0x30#64 := by
      simp [rb38, readReg64_writeReg64_of_ne, hRbp2a]; bv_omega
    rw [had3c] at h3c
    refine step_bind (fmtWrite_noReloc hreal 0x3c 8 [0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h3c) (by sep_perm) ?_
    have h44 := step_jmp_rel (cfg := runCfg) (pc := base + 0x44#64) (disp := 0x1a#64)
      (bs := [0xeb#8, 0x1a#8]) (rb := rb38) (hNoExt _) (by decide +kernel) (by decide +kernel) (by decide)
    refine step_bind (fmtWrite_noReloc hreal 0x44 2 [0xeb#8, 0x1a#8] (by decide +kernel) (by decide +kernel))
      (by simpa [bv64_add_ofNat] using h44) (by sep_perm) ?_
    have hSp0Le : cap ≤ sp0.toNat := hCapLe
    have hCap112 : 112 + calleeStackNeed ≤ cap := hCap
    have hAlignSp1 : X86.rspAligned16 sp1 := by
      have h8 : 8 ≤ sp0.toNat := by omega
      have h96 : 96 ≤ (sp0 - 8#64).toNat := by rw [bv64_toNat_sub_of_le h8]; omega
      have hEq : sp1 = (sp0 - 8#64) - BitVec.ofNat 64 96 := by simp only [sp1]; symm; apply bv64_sub_sub_eq; decide
      rw [hEq]
      exact rspAligned16_sub_aligned16 (rspAlignedEntry_sub8_aligned16 hAlign h8) (by decide) h96
    have hSp1Ge8 : 8 ≤ sp1.toNat := by
      have hsub : sp1.toNat = sp0.toNat - 104 := bv64_toNat_sub_of_le (by omega)
      omega
    -- Re-join `templatePtr ↦ encodeFmtTemplate (p :: rest)` and invoke `fmtWrite_step_at_60`!
    refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo templatePtr qTmpl [p.tagByte] ∗ X86.ptsTo (templatePtr + 1#64) qTmpl tail) ∗
          (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb38 ∗
           X86.retSlot sp0 retAddr ∗
           X86.ptsToU64 (sp0 - 8#64) .full (rb.readReg64 .rbp) ∗
           X86.ptsToU64 (sp0 - 16#64) .full (rb.readReg64 .r15) ∗
           X86.ptsToU64 (sp0 - 24#64) .full (rb.readReg64 .r14) ∗
           X86.ptsToU64 (sp0 - 32#64) .full (rb.readReg64 .r13) ∗
           X86.ptsToU64 (sp0 - 40#64) .full (rb.readReg64 .r12) ∗
           X86.ptsToU64 (sp0 - 48#64) .full (rb.readReg64 .rbx) ∗
           X86.ptsToU64 (rbp - 0x30#64) .full 0#64 ∗
           X86.ptsToUninit (rbp - 0x48#64) 24 ∗
           X86.ptsToU64 (rbp - 0x50#64) .full outputVtable ∗
           X86.ptsToU64 (rbp - 0x58#64) .full writeStrFn ∗
           X86.ptsToUninit (rbp - 0x60#64) 8 ∗
           X86.stackBytes sp1 (cap - 104) ∗
           X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
           fmtArgsAt argsPtr 0 qArgs (FmtPiece.argsOf (p :: rest)) ∗ Inv (p :: rest)))) ?_
      rw [← hSplit0]; sep_perm)
      (fmtWrite_step_at_60 (runCfg := runCfg) (tls := tls) (pl := pl) (slice := slice)
        (ctx := ctx) (outputData := outputData) (outputVtable := outputVtable)
        (writeStrFn := writeStrFn) (argsPtr := argsPtr) (curPtr := templatePtr)
        (qTmpl := qTmpl) (qArgs := qArgs) (calleeStackNeed := calleeStackNeed) (cap := cap)
        (argIdx := 0) (sp0 := sp0) (rb := rb38) (Inv := Inv) (p := p) (rest := rest)
      hNoExt hreal hAlignSp1 hSp1Ge8 hCap hLen (by simpa using hArgsBound)
      (by have h1 := agree_gpr hAgree2a .rsp
          simp [rb38, readReg64_writeReg64_of_ne]; rw [← h1]
          simp [rb28, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRsp1d, sp0])
      (by simp [rb38, readReg64_writeReg64_of_ne, hRbp2a, rbp])
      (by have h1 := agree_gpr hAgree2a .rbx
          simp [rb38, readReg64_writeReg64_of_ne]; rw [← h1]
          simp [rb28, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRbx1d])
      (by have h1 := agree_gpr hAgree2a .r13
          simp [rb38, readReg64_writeReg64_of_ne]; rw [← h1]
          simp [rb28, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR13_1d])
      (by have h1 := agree_gpr hAgree2a .r14
          simp [rb38, readReg64_writeReg64_of_ne]; rw [← h1]
          simp [rb28, readReg64_setRFlags, readReg64_writeReg64_of_ne, hR14_1d])
      (by have h1 := agree_gpr hAgree2a .rax
          change (rb38.readReg64 .rax).truncate 8 = p.tagByte
          simp [rb38, readReg64_writeReg64_of_ne]; rw [← h1, readReg64_setRFlags]; exact hal28)
      (by have h1 := agree_df hAgree2a
          simp only [rb38, rflags_writeReg64']; rw [← h1]
          simp [rb28, rflags_setRFlags', rflags_writeReg64', computeLogicFlags, hDf1d])
      hWriteStr hFmtArg fun rbNext hRspN hRbpN hRbxN hR12N hR14N hDfN => ?_)
    have hLenRest : (encodeFmtTemplate rest).length ≤ 2 ^ 64 := by
      have hApp : encodeFmtTemplate (p :: rest) = p.encode ++ encodeFmtTemplate rest := by simp [encodeFmtTemplate]
      rw [hApp, List.length_append] at hLen; omega
    have hArgsRest : 16 * (0 + p.argDelta + (FmtPiece.argsOf rest).length) < 2 ^ 64 := by
      cases p <;> simp only [FmtPiece.argDelta, FmtPiece.argsOf, List.length_cons] at hArgsBound ⊢ <;> omega
    have hLoop := fmtWrite_loop_at_50 (runCfg := runCfg) (tls := tls) (pl := pl) (slice := slice)
      (ctx := ctx) (outputData := outputData) (outputVtable := outputVtable)
      (writeStrFn := writeStrFn) (argsPtr := argsPtr) (retAddr := retAddr)
      (qTmpl := qTmpl) (qArgs := qArgs) (calleeStackNeed := calleeStackNeed) (cap := cap)
      (rb0 := rb) (Inv := Inv) hNoExt hreal hAlign hDf hCap hCapLe hCap264 hWriteStr hFmtArg
      rest (templatePtr + BitVec.ofNat 64 p.encLen) (0 + p.argDelta) rbNext
      hLenRest hArgsRest hRspN hRbpN hRbxN hR12N hR14N hDfN
    cases p with
    | lit bs hpos hlt =>
      refine X86.Reaches.conseq (by simp only [FmtPiece.argDelta, FmtPiece.argsOf, Nat.add_zero]; sep_perm)
        (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
          X86.ptsTo templatePtr qTmpl (FmtPiece.encode (.lit bs hpos hlt)) ∗
          x86V4Arch.ditInv .erased) hLoop)
      rw [X86.sepConj_assoc]
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      rw [fmtWrite_ptsTo_cons_eq hLen]
      have hdit : (x86V4Arch.ditInv .erased : X86.SepProp) = X86.emp := rfl
      rw [hdit]; simp only [FmtPiece.argDelta, FmtPiece.argsOf, Nat.add_zero]; sep_perm
    | lit16 bs hlt =>
      refine X86.Reaches.conseq (by simp only [FmtPiece.argDelta, FmtPiece.argsOf, Nat.add_zero]; sep_perm)
        (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
          X86.ptsTo templatePtr qTmpl (FmtPiece.encode (.lit16 bs hlt)) ∗
          x86V4Arch.ditInv .erased) hLoop)
      rw [X86.sepConj_assoc]
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      rw [fmtWrite_ptsTo_cons_eq hLen]
      have hdit : (x86V4Arch.ditInv .erased : X86.SepProp) = X86.emp := rfl
      rw [hdit]; simp only [FmtPiece.argDelta, FmtPiece.argsOf, Nat.add_zero]; sep_perm
    | placeholder valPtr fmtFn =>
      refine X86.Reaches.conseq (by simp only [FmtPiece.argDelta, FmtPiece.argsOf, fmtArgsAt]; sep_perm)
        (fun pc' => ?_)
        (X86.Reaches.frame (X86.ptsToU64 (outputVtable + 0x18#64) qVt writeStrFn ∗
          X86.ptsTo templatePtr qTmpl (FmtPiece.encode (.placeholder valPtr fmtFn)) ∗
          X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * 0)) qArgs valPtr ∗
          X86.ptsToU64 (argsPtr + BitVec.ofNat 64 (16 * 0) + 8#64) qArgs fmtFn ∗
          x86V4Arch.ditInv .erased) hLoop)
      rw [X86.sepConj_assoc]
      refine X86.sepConj_mono_right _ ?_
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rbOut => ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
      rw [fmtWrite_ptsTo_cons_eq hLen]
      have hdit : (x86V4Arch.ditInv .erased : X86.SepProp) = X86.emp := rfl
      rw [hdit]; simp only [FmtPiece.argDelta, FmtPiece.argsOf, fmtArgsAt]; sep_perm

end VerifiedLibraries.RustStdX86
