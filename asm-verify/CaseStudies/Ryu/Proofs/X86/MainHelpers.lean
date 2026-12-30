/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Generated.RyuCliMainX86Atoms
public import CaseStudies.Ryu.Proofs.X86.RoTables
public import CaseStudies.Ryu.Proofs.X86.MainSteps

/-!
# Prologue, Epilogue, & Condition-Code Helpers for `CaseStudies.Ryu.Proofs.X86.Main`

Provides bitvector/flag lemmas, `lea` specializations, and reusable prologue (`0x00..0x19`)
and epilogue (`0x158..0x16a`) proofs for `mainAtom`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86

open AtomSep (Dfrac)
open _root_.X86 (X86Regs X86_USER_VA_LIMIT Reg64 XmmReg OpSize AluOp CondCode RFlagsMask
  MemAddr baseDispAddr)
open _root_.X86.ObjLink (LinkPlacement codeAtomRealizesSlice)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open scoped X86.SepNotation

public section

theorem word32_le_eq (b0 b1 b2 b3 : BitVec 8) :
    AsmCore.word32OfBytesLE [b0, b1, b2, b3] 0 = u32OfLeBytes b0 b1 b2 b3 := by
  simp [AsmCore.word32OfBytesLE, u32OfLeBytes]

theorem word64_le_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    AsmCore.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 =
      u64OfLeBytes b0 b1 b2 b3 b4 b5 b6 b7 := by
  simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, u64OfLeBytes,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hc with h | h | h | h | h | h | h | h <;>
    (repeat first
      | rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      | rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
     try first | rfl | (congr 1; omega))

theorem reaches_reuninit_ptsTo {cfg : X86.RunCfg} {pc a : BitVec 64}
    {bs : List (BitVec 8)} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : X86.Reaches cfg pc (X86.ptsToUninit a bs.length ∗ F) Q) :
    X86.Reaches cfg pc (X86.ptsTo a .full bs ∗ F) Q :=
  X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left F (X86.ptsTo_to_uninit a bs)) (X86.bupd_frame_r _ _)) h

theorem reaches_extract_pure {cfg : X86.RunCfg} {pc : BitVec 64} {P F : X86.SepProp}
    {φ : Prop} {Q : BitVec 64 → X86.SepProp}
    (hex : P ⊢ ⌜φ⌝) (h : φ → X86.Reaches cfg pc (P ∗ F) Q) :
    X86.Reaches cfg pc (P ∗ F) Q :=
  X86.Reaches.mono_pre (P' := ⌜φ⌝ ∗ (P ∗ F))
    (X86.Entails.trans (X86.sepConj_mono_left F (X86.extract_pers hex)) (by sep_perm))
    (X86.Reaches.pure_left h)

theorem rspAligned16_sub_88 {rsp0 : BitVec 64} (h : X86.rspAlignedEntry rsp0) :
    X86.rspAligned16 (rsp0 - 88#64) := by
  simp only [X86.rspAlignedEntry, X86.rspAligned16] at h ⊢; bv_omega

theorem sysvPreserved_of_regs {cc : CallConv X86Loc} {rb0 rb1 : X86Regs}
    (hRsp : rb1.readReg64 .rsp = rb0.readReg64 .rsp + 8#64)
    (hB : rb1.readReg64 .rbx = rb0.readReg64 .rbx)
    (hP : rb1.readReg64 .rbp = rb0.readReg64 .rbp)
    (h12 : rb1.readReg64 .r12 = rb0.readReg64 .r12)
    (h13 : rb1.readReg64 .r13 = rb0.readReg64 .r13)
    (h14 : rb1.readReg64 .r14 = rb0.readReg64 .r14)
    (h15 : rb1.readReg64 .r15 = rb0.readReg64 .r15)
    (hDf : rb1.rflags.df = rb0.rflags.df)
    (hCal : cc.preservedLocs = [.gpr .rbx, .gpr .rbp, .gpr .r12, .gpr .r13, .gpr .r14, .gpr .r15]) :
    SysvPreserved cc rb0 rb1 := by
  refine ⟨hRsp, hDf, ?_⟩; intro l hl; rw [hCal] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [x86LocEnv, X86Regs.readReg64]

theorem evalCond_eq_sub64 (a b : BitVec 64) (df : Bool) :
    X86.evalCond .e (X86.computeSub .Q64 a b false df).2 = (a == b) := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, X86.OpSize.bits,
    show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
    BitVec.and_allOnes, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a - b == 0#64) = false := by
      cases hq : a - b == 0#64
      · rfl
      · exfalso; have := eq_of_beq hq; exact h (by bv_omega)
    simp [hne, beq_false_of_ne h]

theorem evalCond_be_sub64 (a b : BitVec 64) (df : Bool) :
    X86.evalCond .be (X86.computeSub .Q64 a b false df).2 = decide (a.toNat ≤ b.toNat) := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, X86.OpSize.bits,
    show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
    BitVec.and_allOnes, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, Nat.add_zero]
  by_cases hlt : a.toNat < b.toNat
  · simp [decide_eq_true hlt, decide_eq_true (by omega : a.toNat ≤ b.toNat)]
  · by_cases heq : a = b
    · subst heq; simp
    · have hne : (a - b == 0#64) = false := by
        cases h : a - b == 0#64
        · rfl
        · exfalso; have := eq_of_beq h; exact heq (by bv_omega)
      have hgt : b.toNat < a.toNat := by
        have : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h); omega
      simp [decide_eq_false (by omega : ¬ a.toNat < b.toNat), hne, decide_eq_false (by omega : ¬ a.toNat ≤ b.toNat)]

theorem evalCond_a_sub64 (a b : BitVec 64) (df : Bool) :
    X86.evalCond .a (X86.computeSub .Q64 a b false df).2 = decide (b.toNat < a.toNat) := by
  have hbe := evalCond_be_sub64 a b df
  simp only [X86.evalCond] at hbe ⊢
  rw [← Bool.not_or, hbe]; cases h : decide (a.toNat ≤ b.toNat) <;> simp_all <;> omega

theorem evalCond_eq_sub32_byte (b : BitVec 8) (c : BitVec 64) (hc : c.toNat < 256) (df : Bool) :
    let v := ((b.zeroExtend 64).truncate 32).zeroExtend 64
    let rhs := c &&& X86.opSizeMask .D32
    X86.evalCond .e (X86.computeSub .D32 v rhs false df).2 = decide (b.toNat = c.toNat) := by
  intro v rhs
  have hmask : ∀ x : BitVec 64, x.toNat < 256 → (x &&& X86.opSizeMask .D32) = x := fun x hx => by
    apply BitVec.eq_of_toNat_eq
    simp only [X86.opSizeMask, BitVec.toNat_and]
    have : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hv : v = BitVec.ofNat 64 b.toNat := by apply BitVec.eq_of_toNat_eq; simp [v]
  have hr : rhs = BitVec.ofNat 64 c.toNat := by
    rw [show rhs = c from hmask c hc]; apply BitVec.eq_of_toNat_eq; simp
  have hv_lt : (BitVec.ofNat 64 b.toNat).toNat < 256 := by
    have := b.isLt; simp [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]; omega
  have hr_lt : (BitVec.ofNat 64 c.toNat).toNat < 256 := by simp; omega
  simp only [X86.evalCond, X86.computeSub, X86.OpSize.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.sub_zero, hv, hr, hmask _ hv_lt, hmask _ hr_lt]
  have hne : b.toNat ≠ c.toNat → (BitVec.setWidth 64 b - c) &&& X86.opSizeMask .D32 ≠ 0#64 := fun h h0 => by
    have ht := congrArg BitVec.toNat h0
    simp only [X86.opSizeMask, BitVec.toNat_and] at ht
    have hm : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
    have hz : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [hm, hz, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub] at ht
    have hb : b.toNat < 256 := b.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)] at ht
    omega
  by_cases h : b.toNat = c.toNat
  · rw [h]; simp
  · have hbz : BitVec.setWidth 64 b = BitVec.ofNat 64 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
    have hcz : c = BitVec.ofNat 64 c.toNat := by apply BitVec.eq_of_toNat_eq; simp
    simp only [← hbz, ← hcz, h, decide_false, beq_eq_false_iff_ne]
    exact hne h

theorem evalCond_ne_sub32_byte (b : BitVec 8) (c : BitVec 64) (hc : c.toNat < 256) (df : Bool) :
    let v := ((b.zeroExtend 64).truncate 32).zeroExtend 64
    let rhs := c &&& X86.opSizeMask .D32
    X86.evalCond .ne (X86.computeSub .D32 v rhs false df).2 = decide (b.toNat ≠ c.toNat) := by
  have he := evalCond_eq_sub32_byte b c hc df
  simp only [X86.evalCond] at he ⊢; rw [he]; cases h : decide (b.toNat = c.toNat) <;> simp_all

theorem evalCond_g_small {v : Nat} (hv : v ≤ 24) :
    (!(BitVec.ofNat 64 v == 0#64) && ((BitVec.ofNat 64 v).msb == false)) = decide (0 < v) := by
  have hmsb : (BitVec.ofNat 64 v).msb = false := by
    rw [BitVec.msb_eq_decide]; simp [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]; omega
  by_cases h0 : v = 0
  · subst h0; simp
  · have hne : (BitVec.ofNat 64 v == 0#64) = false := by
      cases hq : BitVec.ofNat 64 v == 0#64
      · rfl
      · exfalso; have := congrArg BitVec.toNat (eq_of_beq hq)
        simp [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)] at this; omega
    simp [hne, hmsb, decide_eq_true (by omega : 0 < v)]

theorem pc_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem pc_jcc_add (base : BitVec 64) (a b : Nat) (d : BitVec 64) (c : Nat)
    (h : BitVec.ofNat 64 a + BitVec.ofNat 64 b + d = BitVec.ofNat 64 c) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b + d = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 a), h]

theorem sysvPres_reg {cc : CallConv X86Loc} {rb1 rb2 : X86Regs} {r : Reg64}
    (hp : SysvPreserved cc rb1 rb2) (hr : X86Loc.gpr r ∈ cc.preservedLocs) :
    rb2.readReg64 r = rb1.readReg64 r := by
  have := hp.2.2 (.gpr r) hr; simpa [x86LocEnv] using this

@[simp] theorem readReg64_writeReg64 (rb : X86Regs) (r r' : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r' = if r' = r then v else rb.readReg64 r' := by
  cases r <;> cases r' <;> rfl

theorem readReg64_writeReg64_eq (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by simp

theorem readReg64_writeReg64_ne (rb : X86Regs) {r r' : Reg64} (h : r' ≠ r) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r' = rb.readReg64 r' := by simp [h]

@[simp] theorem readReg64_writeXmm (rb : X86Regs) (x : XmmReg) (v : BitVec 128) (r : Reg64) :
    (rb.writeXmm x v).readReg64 r = rb.readReg64 r := rfl

@[simp] theorem readXmm_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) (x : XmmReg) :
    (rb.writeReg64 r v).readXmm x = rb.readXmm x := rfl

@[simp] theorem readXmm_writeXmm_eq (rb : X86Regs) (x : XmmReg) (v : BitVec 128) :
    (rb.writeXmm x v).readXmm x = v := by cases x <;> rfl

@[simp] theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

@[simp] theorem rflags_writeXmm (rb : X86Regs) (x : XmmReg) (v : BitVec 128) :
    (rb.writeXmm x v).rflags = rb.rflags := rfl

theorem step_lea_baseDisp {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst (baseDispAddr base disp), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + disp))) :=
  step_lea (dst := dst) (addr := baseDispAddr base disp) (val := rb.readReg64 base + disp)
    hext hpos hle15 hdec fun s hs => by
      have hr : s.regs = rb.regs := congrArg X86Regs.regs hs
      simp [X86.evalEffectiveOffset, baseDispAddr, X86.CpuState.readReg64, hr, X86Regs.readReg64]

theorem step_lea_sib1 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some base, index := some (idx, .s1), disp := 0#64 }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + rb.readReg64 idx))) :=
  step_lea (dst := dst) (addr := { base := some base, index := some (idx, .s1), disp := 0#64 })
    (val := rb.readReg64 base + rb.readReg64 idx) hext hpos hle15 hdec fun s hs => by
      have hr : s.regs = rb.regs := congrArg X86Regs.regs hs
      simp [X86.evalEffectiveOffset, X86.Scale.shift, X86.CpuState.readReg64, hr, X86Regs.readReg64]

private theorem main_prologue_saves {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {rb0 : X86Regs} {F : X86.SepProp}
    {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) (hDf0 : rb0.rflags.df = false)
    (hCont : ∀ rb7 : X86Regs,
      let rbp := rb0.readReg64 .rsp - 8#64
      rb7.readReg64 .rsp = rbp - 40#64 → rb7.readReg64 .rbp = rbp → rb7.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x0d#64)
        (X86.regsOwn rb7 ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
          X86.ptsToU64 (rbp - 40#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rbp - 32#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rbp - 24#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rbp - 16#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rbp - 8#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 rbp .full (rb0.readReg64 .rbp) ∗
          X86.ptsToUninit (rbp - 41#64) 1 ∗ F) Post) :
    let rbp := rb0.readReg64 .rsp - 8#64
    X86.Reaches runCfg (pl.atomAddr mainAtom.id)
      (X86.regsOwn rb0 ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
        X86.ptsToUninit (rbp - 41#64) 1 ∗
        X86.ptsToUninit (rbp - 40#64) 8 ∗ X86.ptsToUninit (rbp - 32#64) 8 ∗
        X86.ptsToUninit (rbp - 24#64) 8 ∗ X86.ptsToUninit (rbp - 16#64) 8 ∗
        X86.ptsToUninit (rbp - 8#64) 8 ∗ X86.ptsToUninit rbp 8 ∗ F) Post := by
  intro rbp
  let base := pl.atomAddr mainAtom.id
  let C : X86.SepProp := X86.codeAt base linkedBytes ∗ ctx
  let vP := rb0.readReg64 .rbp; let v15 := rb0.readReg64 .r15; let v14 := rb0.readReg64 .r14
  let v13 := rb0.readReg64 .r13; let v12 := rb0.readReg64 .r12; let vB := rb0.readReg64 .rbx
  have hSl : ∀ off len bs, sliceHasNoReloc mainAtom.relocs off len = true →
      (mainAtom.bytes.drop off).take len = bs → off + len ≤ mainAtom.bytes.length →
      C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs :=
    fun off len bs h1 h2 h3 => main_code_slice off len bs hReal h1 h2 h3
  suffices h0 : X86.Reaches runCfg (base + 0x00#64)
      (X86.regsOwn rb0 ∗ C ∗
        X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗
        X86.ptsToUninit (rbp - 32#64) 8 ∗ X86.ptsToUninit (rbp - 24#64) 8 ∗
        X86.ptsToUninit (rbp - 16#64) 8 ∗ X86.ptsToUninit (rbp - 8#64) 8 ∗
        X86.ptsToUninit rbp 8 ∗ F) Post by
    simpa [base, C] using h0
  let rb1 := rb0.writeReg64 .rsp rbp
  let rb2 := rb1.writeReg64 .rbp (rb1.readReg64 .rsp)
  let rb3 := rb2.writeReg64 .rsp (rbp - 8#64)
  let rb4 := rb3.writeReg64 .rsp (rbp - 16#64)
  let rb5 := rb4.writeReg64 .rsp (rbp - 24#64)
  let rb6 := rb5.writeReg64 .rsp (rbp - 32#64)
  let rb7 := rb6.writeReg64 .rsp (rbp - 40#64)
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb0 ∗ X86.ptsToUninit rbp 8 ∗ C ∗
    (X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗ X86.ptsToUninit (rbp - 32#64) 8 ∗
     X86.ptsToUninit (rbp - 24#64) 8 ∗ X86.ptsToUninit (rbp - 16#64) 8 ∗ X86.ptsToUninit (rbp - 8#64) 8 ∗ F)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x00 1 [0x55#8] (by decide) (by decide +kernel) (by decide +kernel))
    (X86.step_push_reg64 (src := .rbp) (rb := rb0) (hNoExt _) (by decide) (by decide) (by decide)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb1 ∗ C ∗
    (X86.ptsToU64 rbp .full vP ∗ X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗
     X86.ptsToUninit (rbp - 32#64) 8 ∗ X86.ptsToUninit (rbp - 24#64) 8 ∗ X86.ptsToUninit (rbp - 16#64) 8 ∗
     X86.ptsToUninit (rbp - 8#64) 8 ∗ F)) (by dsimp only [rb1, rbp, vP]; sep_perm) ?_
  refine reaches_step_det (hSl 0x01 3 [0x48#8, 0x89#8, 0xe5#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_mov_rr64 (dst := .rbp) (src := .rsp) (hNoExt _) (by decide) (by decide) (by decide)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  have hrb2_rsp : rb2.readReg64 .rsp = rbp := by simp [rb2, rb1]
  have hrb2_rbp : rb2.readReg64 .rbp = rbp := by simp [rb2, rb1]
  have hrb2_r15 : rb2.readReg64 .r15 = v15 := by simp [rb2, rb1, v15]
  have hrb3_r14 : rb3.readReg64 .r14 = v14 := by simp [rb3, rb2, rb1, v14]
  have hrb4_r13 : rb4.readReg64 .r13 = v13 := by simp [rb4, rb3, rb2, rb1, v13]
  have hrb5_r12 : rb5.readReg64 .r12 = v12 := by simp [rb5, rb4, rb3, rb2, rb1, v12]
  have hrb6_rbx : rb6.readReg64 .rbx = vB := by simp [rb6, rb5, rb4, rb3, rb2, rb1, vB]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb2 ∗ X86.ptsToUninit (rbp - 8#64) 8 ∗ C ∗
    (X86.ptsToU64 rbp .full vP ∗ X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗
     X86.ptsToUninit (rbp - 32#64) 8 ∗ X86.ptsToUninit (rbp - 24#64) 8 ∗ X86.ptsToUninit (rbp - 16#64) 8 ∗ F)) (by dsimp only [rb2]; sep_perm) ?_
  refine reaches_step_mem (hSl 0x04 2 [0x41#8, 0x57#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_push_reg64 (pc := base + 0x04#64) (bs := [0x41#8, 0x57#8]) (src := .r15) (rb := rb2) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h; rwa [hrb2_rsp, hrb2_r15] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb3 ∗ X86.ptsToUninit (rbp - 16#64) 8 ∗ C ∗
    (X86.ptsToU64 (rbp - 8#64) .full v15 ∗ X86.ptsToU64 rbp .full vP ∗ X86.ptsToUninit (rbp - 41#64) 1 ∗
     X86.ptsToUninit (rbp - 40#64) 8 ∗ X86.ptsToUninit (rbp - 32#64) 8 ∗ X86.ptsToUninit (rbp - 24#64) 8 ∗ F)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x06 2 [0x41#8, 0x56#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_push_reg64 (pc := base + 0x06#64) (bs := [0x41#8, 0x56#8]) (src := .r14) (rb := rb3) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb3.readReg64 .rsp - 8#64 = rbp - 16#64 := by simp [rb3]; bv_omega
      rwa [hr, hrb3_r14] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb4 ∗ X86.ptsToUninit (rbp - 24#64) 8 ∗ C ∗
    (X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗ X86.ptsToU64 rbp .full vP ∗
     X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗ X86.ptsToUninit (rbp - 32#64) 8 ∗ F)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x08 2 [0x41#8, 0x55#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_push_reg64 (pc := base + 0x08#64) (bs := [0x41#8, 0x55#8]) (src := .r13) (rb := rb4) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb4.readReg64 .rsp - 8#64 = rbp - 24#64 := by simp [rb4]; bv_omega
      rwa [hr, hrb4_r13] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb5 ∗ X86.ptsToUninit (rbp - 32#64) 8 ∗ C ∗
    (X86.ptsToU64 (rbp - 24#64) .full v13 ∗ X86.ptsToU64 (rbp - 16#64) .full v14 ∗
     X86.ptsToU64 (rbp - 8#64) .full v15 ∗ X86.ptsToU64 rbp .full vP ∗
     X86.ptsToUninit (rbp - 41#64) 1 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗ F)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x0a 2 [0x41#8, 0x54#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_push_reg64 (pc := base + 0x0a#64) (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb5) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb5.readReg64 .rsp - 8#64 = rbp - 32#64 := by simp [rb5]; bv_omega
      rwa [hr, hrb5_r12] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb6 ∗ X86.ptsToUninit (rbp - 40#64) 8 ∗ C ∗
    (X86.ptsToU64 (rbp - 32#64) .full v12 ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗
     X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗ X86.ptsToU64 rbp .full vP ∗
     X86.ptsToUninit (rbp - 41#64) 1 ∗ F)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x0c 1 [0x53#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_push_reg64 (pc := base + 0x0c#64) (bs := [0x53#8]) (src := .rbx) (rb := rb6) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb6.readReg64 .rsp - 8#64 = rbp - 40#64 := by simp [rb6]; bv_omega
      rwa [hr, hrb6_rbx] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb7 ∗ C ∗
    (X86.ptsToU64 (rbp - 40#64) .full vB ∗ X86.ptsToU64 (rbp - 32#64) .full v12 ∗
     X86.ptsToU64 (rbp - 24#64) .full v13 ∗ X86.ptsToU64 (rbp - 16#64) .full v14 ∗
     X86.ptsToU64 (rbp - 8#64) .full v15 ∗ X86.ptsToU64 rbp .full vP ∗
     X86.ptsToUninit (rbp - 41#64) 1 ∗ F)) (by sep_perm) ?_
  exact hCont rb7 (by simp [rb7, rbp]) (by simp [rb7, rb6, rb5, rb4, rb3, hrb2_rbp, rbp])
    (by simp [rb7, rb6, rb5, rb4, rb3, rb2, rb1, hDf0])

private theorem dec_sub_rsp_28 :
    X86.decode [0x48#8, 0x83#8, 0xec#8, 0x28#8] =
      some (.alu .sub .Q64 (.reg .rsp) (.imm 0x28#64), [0x48#8, 0x83#8, 0xec#8, 0x28#8].length) := by
  decide +kernel

private theorem dec_store8_nl :
    X86.decode [0xc6#8, 0x45#8, 0xd7#8, 0x0a#8] =
      some (.mov .B8 (.mem (baseDispAddr .rbp 0xffffffffffffffd7#64)) (.imm 0x0a#64),
        [0xc6#8, 0x45#8, 0xd7#8, 0x0a#8].length) := by
  decide +kernel

private theorem dec_lea_rbx :
    X86.decode [0x48#8, 0x8d#8, 0x5d#8, 0xd6#8] =
      some (.lea .Q64 .rbx (baseDispAddr .rbp 0xffffffffffffffd6#64),
        [0x48#8, 0x8d#8, 0x5d#8, 0xd6#8].length) := by
  decide +kernel

private theorem main_prologue_sub {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {rb7 : X86Regs} {rbp : BitVec 64} {F : X86.SepProp}
    {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (h7_rsp : rb7.readReg64 .rsp = rbp - 40#64) (h7_rbp : rb7.readReg64 .rbp = rbp) (h7_df : rb7.rflags.df = false)
    (hCont : ∀ rbP : X86Regs,
      rbP.readReg64 .rsp = rbp - 80#64 → rbP.readReg64 .rbp = rbp → rbP.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x11#64)
        (X86.regsOwn rbP ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Post) :
    X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x0d#64)
      (X86.regsOwn rb7 ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Post := by
  let base := pl.atomAddr mainAtom.id
  let C : X86.SepProp := X86.codeAt base linkedBytes ∗ ctx
  refine reaches_step_ex (main_code_slice 0x0d 4 [0x48#8, 0x83#8, 0xec#8, 0x28#8] hReal (by decide) (by decide +kernel) (by decide +kernel))
    (step_alu_imm64 (op := .sub) (dst := .rsp) (imm := 0x28#64) (rb := rb7) (hNoExt _) (by decide) (by decide) dec_sub_rsp_28 (Or.inr rfl))
    fun rbP hrbP => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  have hEq7 : rbP.regs = (rb7.writeReg64 .rsp (rb7.readReg64 .rsp - 0x28#64)).regs := by
    have h := hrbP.1; rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : AluOp.sub ≠ AluOp.add))] at h; exact h
  have hP_rsp : rbP.readReg64 .rsp = rbp - 80#64 := by
    have h1 : rbP.readReg64 .rsp = (rb7.writeReg64 .rsp (rb7.readReg64 .rsp - 0x28#64)).readReg64 .rsp :=
      congrArg (fun rf => rf.get .rsp) hEq7
    rw [h1]; simp [h7_rsp]; bv_omega
  have hP_rbp : rbP.readReg64 .rbp = rbp := by
    have h1 : rbP.readReg64 .rbp = (rb7.writeReg64 .rsp (rb7.readReg64 .rsp - 0x28#64)).readReg64 .rbp :=
      congrArg (fun rf => rf.get .rbp) hEq7
    rw [h1]; simp [h7_rbp]
  exact hCont rbP hP_rsp hP_rbp (hrbP.2.2.trans h7_df)

private theorem main_prologue_nl {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {rbP : X86Regs} {rbp : BitVec 64} {F : X86.SepProp}
    {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) (hP_rbp : rbP.readReg64 .rbp = rbp)
    (hCont : X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x15#64)
      (X86.regsOwn rbP ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
        X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ F) Post) :
    X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x11#64)
      (X86.regsOwn rbP ∗ X86.ptsToUninit (rbp - 41#64) 1 ∗
        (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Post := by
  let base := pl.atomAddr mainAtom.id
  let C : X86.SepProp := X86.codeAt base linkedBytes ∗ ctx
  refine reaches_step_mem (main_code_slice 0x11 4 [0xc6#8, 0x45#8, 0xd7#8, 0x0a#8] hReal (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := step_store8_imm_uninit (pc := base + 0x11#64) (bs := [0xc6#8, 0x45#8, 0xd7#8, 0x0a#8])
        (base := .rbp) (disp := 0xffffffffffffffd7#64) (imm := 0x0a#64) (rb := rbP) (hNoExt _) (by decide) (by decide) dec_store8_nl
      dsimp only at h
      have hAddr : rbp + 0xffffffffffffffd7#64 = rbp - 41#64 := (BitVec.sub_eq_add_neg rbp 41#64).symm
      rwa [hP_rbp, hAddr] at h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rbP ∗ C ∗ (X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ F))
    (by dsimp only [C, base]; rw [show (0x0a#64 : BitVec 64).truncate 8 = 0x0a#8 from rfl]; sep_perm) ?_
  exact hCont

private theorem slice_0x15 {pl : LinkPlacement} {linkedBytes : List (BitVec 8)} {ctx : X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true) :
    (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ⊢
      X86.codeAt (pl.atomAddr mainAtom.id + BitVec.ofNat 64 0x15) [0x48#8, 0x8d#8, 0x5d#8, 0xd6#8] :=
  main_code_slice 0x15 4 [0x48#8, 0x8d#8, 0x5d#8, 0xd6#8] hReal (by decide) (by decide +kernel) (by decide +kernel)

private theorem sub42_eq_add_neg (rbp : BitVec 64) : rbp + 0xffffffffffffffd6#64 = rbp - 42#64 :=
  (BitVec.sub_eq_add_neg rbp 42#64).symm

private theorem main_prologue_lea_raw {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {rbP : X86Regs} {F : X86.SepProp}
    {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCont : X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x19#64)
      (X86.regsOwn (rbP.writeReg64 .rbx (rbP.readReg64 .rbp + 0xffffffffffffffd6#64)) ∗
        (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Post) :
    X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x15#64)
      (X86.regsOwn rbP ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Post := by
  refine reaches_step_det (slice_0x15 hReal)
    (step_lea_baseDisp (dst := .rbx) (base := .rbp) (disp := 0xffffffffffffffd6#64) (hNoExt _) (by decide) (by decide) dec_lea_rbx) ?_
  rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  have hPc : BitVec.ofNat 64 (0x15 + (0 + 1 + 1 + 1 + 1)) = 0x19#64 := rfl
  rw [hPc]; exact hCont

private theorem lea_arg1 {rbP : X86Regs} {rbp : BitVec 64} (h : rbP.readReg64 .rsp = rbp - 80#64) :
    (rbP.writeReg64 .rbx (rbP.readReg64 .rbp + 0xffffffffffffffd6#64)).readReg64 .rsp = rbp - 80#64 := by
  rw [readReg64_writeReg64_ne _ (by decide), h]

private theorem lea_arg2 {rbP : X86Regs} {rbp : BitVec 64} (h : rbP.readReg64 .rbp = rbp) :
    (rbP.writeReg64 .rbx (rbP.readReg64 .rbp + 0xffffffffffffffd6#64)).readReg64 .rbp = rbp := by
  rw [readReg64_writeReg64_ne _ (by decide), h]

private theorem lea_arg3 {rbP : X86Regs} {rbp : BitVec 64} (h : rbP.readReg64 .rbp = rbp) :
    (rbP.writeReg64 .rbx (rbP.readReg64 .rbp + 0xffffffffffffffd6#64)).readReg64 .rbx = rbp - 42#64 := by
  rw [readReg64_writeReg64_eq, h]; exact sub42_eq_add_neg rbp

private theorem lea_arg4 {rbP : X86Regs} (h : rbP.rflags.df = false) :
    (rbP.writeReg64 .rbx (rbP.readReg64 .rbp + 0xffffffffffffffd6#64)).rflags.df = false := by
  rw [rflags_writeReg64]; exact h

private theorem main_prologue_lea {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {rbP : X86Regs} {rbp : BitVec 64} {F : X86.SepProp}
    {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hP_rsp : rbP.readReg64 .rsp = rbp - 80#64) (hP_rbp : rbP.readReg64 .rbp = rbp) (hP_df : rbP.rflags.df = false)
    (hCont : ∀ rbQ : X86Regs,
      rbQ.readReg64 .rsp = rbp - 80#64 → rbQ.readReg64 .rbp = rbp →
      rbQ.readReg64 .rbx = rbp - 42#64 → rbQ.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x19#64)
        (X86.regsOwn rbQ ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Post) :
    X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x15#64)
      (X86.regsOwn rbP ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗ F) Post :=
  main_prologue_lea_raw hReal hNoExt (hCont _ (lea_arg1 hP_rsp) (lea_arg2 hP_rbp) (lea_arg3 hP_rbp) (lea_arg4 hP_df))

/-- Execute `mainAtom`'s prologue (`0x00..0x19`): saves `rbp, r15, r14, r13, r12, rbx`,
    allocates 40 bytes (`rsp = rsp0 - 88`), initializes `nl = 0x0a`, and loads `rbx = rbp - 42`. -/
theorem main_prologue {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {rb0 : X86Regs} {F : X86.SepProp}
    {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) (hDf0 : rb0.rflags.df = false)
    (hCont : ∀ rbP : X86Regs,
      let rbp := rb0.readReg64 .rsp - 8#64
      rbP.readReg64 .rsp = rbp - 80#64 → rbP.readReg64 .rbp = rbp →
      rbP.readReg64 .rbx = rbp - 42#64 → rbP.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x19#64)
        (X86.regsOwn rbP ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
          X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
          X86.ptsToU64 (rbp - 40#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rbp - 32#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rbp - 24#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rbp - 16#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rbp - 8#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 rbp .full (rb0.readReg64 .rbp) ∗ F) Post) :
    let rbp := rb0.readReg64 .rsp - 8#64
    X86.Reaches runCfg (pl.atomAddr mainAtom.id)
      (X86.regsOwn rb0 ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
        X86.ptsToUninit (rbp - 41#64) 1 ∗
        X86.ptsToUninit (rbp - 40#64) 8 ∗ X86.ptsToUninit (rbp - 32#64) 8 ∗
        X86.ptsToUninit (rbp - 24#64) 8 ∗ X86.ptsToUninit (rbp - 16#64) 8 ∗
        X86.ptsToUninit (rbp - 8#64) 8 ∗ X86.ptsToUninit rbp 8 ∗ F) Post := by
  refine main_prologue_saves hReal hNoExt hDf0 fun rb7 h7_rsp h7_rbp h7_df => ?_
  refine main_prologue_sub hReal hNoExt h7_rsp h7_rbp h7_df fun rbP hP_rsp hP_rbp hP_df => ?_
  let rbp := rb0.readReg64 .rsp - 8#64
  refine X86.Reaches.mono_pre
    (P' := X86.regsOwn rbP ∗ X86.ptsToUninit (rbp - 41#64) 1 ∗
      (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
      (X86.ptsToU64 (rbp - 40#64) .full (rb0.readReg64 .rbx) ∗
       X86.ptsToU64 (rbp - 32#64) .full (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (rbp - 24#64) .full (rb0.readReg64 .r13) ∗
       X86.ptsToU64 (rbp - 16#64) .full (rb0.readReg64 .r14) ∗
       X86.ptsToU64 (rbp - 8#64) .full (rb0.readReg64 .r15) ∗
       X86.ptsToU64 rbp .full (rb0.readReg64 .rbp) ∗ F)) (by dsimp only [rbp]; sep_perm) ?_
  exact main_prologue_nl hReal hNoExt hP_rbp (main_prologue_lea hReal hNoExt hP_rsp hP_rbp hP_df hCont)

/-- Execute `mainAtom`'s epilogue (`0x158..0x16a`): copies `r12d` to `eax`, frees 40 bytes,
    restores all 6 callee-saved GPRs, reclaims the 88-byte frame into `stackBytes rsp0 cap`, and returns. -/
theorem main_epilogue {runCfg : X86.RunCfg} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {rb0 rb : X86Regs} {retAddr code : BitVec 64}
    {cap : Nat} {bufBs : List (BitVec 8)} {F : X86.SepProp} {Post : BitVec 64 → X86.SepProp}
    (hReal : codeAtomRealizesSlice mainAtom pl linkedBytes = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDf0 : rb0.rflags.df = false) (hCapGe88 : 88 ≤ cap) (hCap64 : cap ≤ 2 ^ 64)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 88#64)
    (hR12 : rb.readReg64 .r12 = code) (hCode32 : (code.truncate 32).zeroExtend 64 = code)
    (hDf : rb.rflags.df = false) (hBufLen : bufBs.length = 24)
    (hFinish : ∀ rbEnd : X86Regs,
      rbEnd.readReg64 .rax = code → SysvPreserved sysv6Cc rb0 rbEnd →
      (X86.regsOwn rbEnd ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb0.readReg64 .rsp) cap ∗ F) ⊢ Post retAddr) :
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg (pl.atomAddr mainAtom.id + 0x158#64)
      (X86.regsOwn rb ∗ (X86.codeAt (pl.atomAddr mainAtom.id) linkedBytes ∗ ctx) ∗
        X86.stackBytes (rsp0 - 88#64) (cap - 88) ∗
        X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
        X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
        X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗
        X86.ptsToU64 (rbp - 40#64) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rbp - 32#64) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rbp - 24#64) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rbp - 16#64) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rbp - 8#64) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 rbp .full (rb0.readReg64 .rbp) ∗
        X86.ptsToU64 rsp0 .full retAddr ∗ F) Post := by
  intro rsp0 rbp
  let base := pl.atomAddr mainAtom.id
  let C : X86.SepProp := X86.codeAt base linkedBytes ∗ ctx
  let vP := rb0.readReg64 .rbp; let v15 := rb0.readReg64 .r15; let v14 := rb0.readReg64 .r14
  let v13 := rb0.readReg64 .r13; let v12 := rb0.readReg64 .r12; let vB := rb0.readReg64 .rbx
  have hSl : ∀ off len bs, sliceHasNoReloc mainAtom.relocs off len = true →
      (mainAtom.bytes.drop off).take len = bs → off + len ≤ mainAtom.bytes.length →
      C ⊢ X86.codeAt (base + BitVec.ofNat 64 off) bs :=
    fun off len bs h1 h2 h3 => main_code_slice off len bs hReal h1 h2 h3
  refine reaches_step_det (hSl 0x158 3 [0x44#8, 0x89#8, 0xe0#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_mov_rr32 (dst := .rax) (src := .r12) (hNoExt _) (by decide) (by decide) (by decide)) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine reaches_step_ex (hSl 0x15b 4 [0x48#8, 0x83#8, 0xc4#8, 0x28#8] (by decide) (by decide +kernel) (by decide +kernel))
    (step_alu_imm64 (op := .add) (dst := .rsp) (imm := 0x28#64) (hNoExt _) (by decide) (by decide) (by decide) (Or.inl rfl))
    fun rb1 hrb1 => ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  have hrb1_rsp : rb1.readReg64 .rsp = rbp - 40#64 := by
    simp only [X86Regs.readReg64, hrb1.1, X86Regs.writeReg64, X86.RegFile.get, X86.RegFile.set]
    change rb.readReg64 .rsp + 0x28#64 = _; rw [hRsp]; dsimp only [rbp, rsp0]; bv_omega
  have hrb1_rax : rb1.readReg64 .rax = code := by
    simp only [X86Regs.readReg64, hrb1.1, X86Regs.writeReg64, X86.RegFile.get, X86.RegFile.set]
    change ((rb.readReg64 .r12).truncate 32).zeroExtend 64 = _; rw [hR12, hCode32]
  let Body : X86.SepProp :=
    X86.stackBytes (rsp0 - 88#64) (cap - 88) ∗ X86.ptsTo (rbp - 80#64) .full bufBs ∗
    X86.ptsToUninit (rbp - 56#64) 8 ∗ X86.ptsToUninit (rbp - 48#64) 6 ∗
    X86.ptsToUninit (rbp - 42#64) 1 ∗ X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ F
  let rb2 := (rb1.writeReg64 .rsp (rbp - 32#64)).writeReg64 .rbx vB
  let rb3 := (rb2.writeReg64 .rsp (rbp - 24#64)).writeReg64 .r12 v12
  let rb4 := (rb3.writeReg64 .rsp (rbp - 16#64)).writeReg64 .r13 v13
  let rb5 := (rb4.writeReg64 .rsp (rbp - 8#64)).writeReg64 .r14 v14
  let rb6 := (rb5.writeReg64 .rsp rbp).writeReg64 .r15 v15
  let rb7 := (rb6.writeReg64 .rsp rsp0).writeReg64 .rbp vP
  let rbEnd := rb7.writeReg64 .rsp (rsp0 + 8#64)
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb1 ∗ X86.ptsToU64 (rbp - 40#64) .full vB ∗ C ∗
    (X86.ptsToU64 (rbp - 32#64) .full v12 ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗
     X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗
     X86.ptsToU64 rbp .full vP ∗ X86.ptsToU64 rsp0 .full retAddr ∗ Body))
    (by dsimp only [C, Body, vB, v12, v13, v14, v15, vP, base]; sep_perm) ?_
  refine reaches_step_mem (hSl 0x15f 1 [0x5b#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_pop_reg64 (pc := base + 0x15f#64) (bs := [0x5b#8]) (dst := .rbx) (rb := rb1) (q := .full) (v := vB) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      rw [hrb1_rsp, show rbp - 40#64 + 8#64 = rbp - 32#64 by bv_omega] at h; exact h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb2 ∗ X86.ptsToU64 (rbp - 32#64) .full v12 ∗ C ∗
    (X86.ptsToU64 (rbp - 40#64) .full vB ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗
     X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗
     X86.ptsToU64 rbp .full vP ∗ X86.ptsToU64 rsp0 .full retAddr ∗ Body)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x160 2 [0x41#8, 0x5c#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_pop_reg64 (pc := base + 0x160#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb2) (q := .full) (v := v12) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb2.readReg64 .rsp = rbp - 32#64 := by
        rw [show rb2 = (rb1.writeReg64 .rsp (rbp - 32#64)).writeReg64 .rbx vB from rfl,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      rw [hr, show rbp - 32#64 + 8#64 = rbp - 24#64 by bv_omega] at h; exact h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb3 ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗ C ∗
    (X86.ptsToU64 (rbp - 32#64) .full v12 ∗ X86.ptsToU64 (rbp - 40#64) .full vB ∗
     X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗
     X86.ptsToU64 rbp .full vP ∗ X86.ptsToU64 rsp0 .full retAddr ∗ Body)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x162 2 [0x41#8, 0x5d#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_pop_reg64 (pc := base + 0x162#64) (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb3) (q := .full) (v := v13) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb3.readReg64 .rsp = rbp - 24#64 := by
        rw [show rb3 = (rb2.writeReg64 .rsp (rbp - 24#64)).writeReg64 .r12 v12 from rfl,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      rw [hr, show rbp - 24#64 + 8#64 = rbp - 16#64 by bv_omega] at h; exact h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb4 ∗ X86.ptsToU64 (rbp - 16#64) .full v14 ∗ C ∗
    (X86.ptsToU64 (rbp - 24#64) .full v13 ∗ X86.ptsToU64 (rbp - 32#64) .full v12 ∗
     X86.ptsToU64 (rbp - 40#64) .full vB ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗
     X86.ptsToU64 rbp .full vP ∗ X86.ptsToU64 rsp0 .full retAddr ∗ Body)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x164 2 [0x41#8, 0x5e#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_pop_reg64 (pc := base + 0x164#64) (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb4) (q := .full) (v := v14) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb4.readReg64 .rsp = rbp - 16#64 := by
        rw [show rb4 = (rb3.writeReg64 .rsp (rbp - 16#64)).writeReg64 .r13 v13 from rfl,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      rw [hr, show rbp - 16#64 + 8#64 = rbp - 8#64 by bv_omega] at h; exact h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb5 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗ C ∗
    (X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗
     X86.ptsToU64 (rbp - 32#64) .full v12 ∗ X86.ptsToU64 (rbp - 40#64) .full vB ∗
     X86.ptsToU64 rbp .full vP ∗ X86.ptsToU64 rsp0 .full retAddr ∗ Body)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x166 2 [0x41#8, 0x5f#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_pop_reg64 (pc := base + 0x166#64) (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb5) (q := .full) (v := v15) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb5.readReg64 .rsp = rbp - 8#64 := by
        rw [show rb5 = (rb4.writeReg64 .rsp (rbp - 8#64)).writeReg64 .r14 v14 from rfl,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      rw [hr, show rbp - 8#64 + 8#64 = rbp by bv_omega] at h; exact h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb6 ∗ X86.ptsToU64 rbp .full vP ∗ C ∗
    (X86.ptsToU64 (rbp - 8#64) .full v15 ∗ X86.ptsToU64 (rbp - 16#64) .full v14 ∗
     X86.ptsToU64 (rbp - 24#64) .full v13 ∗ X86.ptsToU64 (rbp - 32#64) .full v12 ∗
     X86.ptsToU64 (rbp - 40#64) .full vB ∗ X86.ptsToU64 rsp0 .full retAddr ∗ Body)) (by sep_perm) ?_
  refine reaches_step_mem (hSl 0x168 1 [0x5d#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_pop_reg64 (pc := base + 0x168#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb6) (q := .full) (v := vP) (hNoExt _) (by decide) (by decide) (by decide)
      dsimp only at h
      have hr : rb6.readReg64 .rsp = rbp := by
        rw [show rb6 = (rb5.writeReg64 .rsp rbp).writeReg64 .r15 v15 from rfl,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      rw [hr, show rbp + 8#64 = rsp0 by dsimp only [rbp]; bv_omega] at h; exact h) ?_; rw [pc_add]; dsimp only [List.length_cons, List.length_nil]
  refine X86.Reaches.mono_pre (P' := X86.regsOwn rb7 ∗ X86.ptsToU64 rsp0 .full retAddr ∗ C ∗
    ((X86.ptsTo (rbp - 80#64) .full bufBs ∗ X86.ptsToUninit (rbp - 56#64) 8 ∗
      X86.ptsToUninit (rbp - 48#64) 6 ∗ X86.ptsToUninit (rbp - 42#64) 1 ∗
      X86.ptsTo (rbp - 41#64) .full [0x0a#8] ∗ X86.ptsToU64 (rbp - 40#64) .full vB ∗
      X86.ptsToU64 (rbp - 32#64) .full v12 ∗ X86.ptsToU64 (rbp - 24#64) .full v13 ∗
      X86.ptsToU64 (rbp - 16#64) .full v14 ∗ X86.ptsToU64 (rbp - 8#64) .full v15 ∗
      X86.ptsToU64 rbp .full vP) ∗ X86.stackBytes (rsp0 - 88#64) (cap - 88) ∗ F)) (by dsimp only [Body]; sep_perm) ?_
  refine reaches_step_mem (hSl 0x169 1 [0xc3#8] (by decide) (by decide +kernel) (by decide +kernel))
    (by
      have h := X86.step_ret (pc := base + 0x169#64) (retAddr := retAddr) (rb := rb7) (q := .full) (hNoExt _)
      dsimp only at h
      have hr : rb7.readReg64 .rsp = rsp0 := by
        rw [show rb7 = (rb6.writeReg64 .rsp rsp0).writeReg64 .rbp vP from rfl,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      rwa [hr] at h) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ (stack88_reclaim rbp vB v12 v13 v14 v15 vP bufBs hBufLen)))))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _))))
        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)))
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _)) (X86.bupd_frame_l _ _))))) ?_
  refine X86.Reaches.mono_post (fun pc' => X86.pure_sepConj_elim_left fun hpc => ?_) (X86.Reaches.refl _ _ _)
  rw [hpc]
  have hJoin : (X86.stackBytes (rsp0 - 88#64) (cap - 88) ∗ X86.ptsToUninit (rbp - 80#64) 88) = X86.stackBytes rsp0 cap := by
    rw [show rbp - 80#64 = rsp0 - 88#64 by dsimp only [rbp]; bv_omega]
    exact X86.stackBytes_join hCapGe88 hCap64
  have hPres : SysvPreserved sysv6Cc rb0 rbEnd := by
    apply sysvPreserved_of_regs _ _ _ _ _ _ _ _ rfl
    · simp [rbEnd, rsp0]
    · simp [rbEnd, rb7, rb6, rb5, rb4, rb3, rb2, vB]
    · simp [rbEnd, rb7, vP]
    · simp [rbEnd, rb7, rb6, rb5, rb4, rb3, v12]
    · simp [rbEnd, rb7, rb6, rb5, rb4, v13]
    · simp [rbEnd, rb7, rb6, rb5, v14]
    · simp [rbEnd, rb7, rb6, v15]
    · simp only [rbEnd, rb7, rb6, rb5, rb4, rb3, rb2, rflags_writeReg64, hrb1.2.2, hDf, hDf0]
  have hRax : rbEnd.readReg64 .rax = code := by
    simp [rbEnd, rb7, rb6, rb5, rb4, rb3, rb2, hrb1_rax]
  refine X86.Entails.trans ?_ (hFinish rbEnd hRax hPres)
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_elim_right C _))) ?_
  dsimp only [X86.retSlot, rsp0]; rw [← hJoin]; sep_perm

end

end CaseStudies.Ryu.X86
