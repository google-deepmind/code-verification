/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel
public import ProofLib.X86.SymExec.StepShapes

/-!
# ProofLib V4 x86-64 L0 → L1 Instruction Lifting Rules (`ProofLib.X86.V4.L1Rules`)

Kernel-checked L0 → L1 lifting rules grounded in `ProofLib.X86.SymExec.StepShapes`,
`ProofLib.X86.Logic.Hoare`, and `X86.decode` covering all 8 mandatory adversarial CISC shapes,
SysV stack operations, and pure islands (`pxor` `.ditSafe`, `addsd` `.varTime`).
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.V4

open ProofLib.V4
open _root_.X86 (X86Regs Reg64 XmmReg SseMoveKind baseDispAddr)
open AtomSep
open AtomSep.IPM
open scoped X86.SepNotation

/-! ## 0. Bitvector, Register-File, & Lifting Helpers -/

private theorem x86Ipm_sepConj (P Q : X86.SepProp) : x86IpmLogic.sepConj P Q = (P ∗ Q) := rfl
private theorem x86Ipm_pure (P : Prop) : x86IpmLogic.pure P = ⌜P⌝ := rfl
private theorem x86Ipm_sepForall {α : Type} (f : α → X86.SepProp) : x86IpmLogic.sepForallT f = (∀ₛ x, f x) := rfl
private theorem x86Ipm_sepImp (P Q : X86.SepProp) : x86IpmLogic.sepImp P Q = (P -∗ Q) := rfl
private theorem envGet_cons_zero (x : Val) (env : List Val) : envGet (x :: env) 0 = x := rfl
private theorem envGet_shift_cons {locMap : X86LocMap} {env : List Val} {rb : X86Regs} (hag : x86EnvAgrees locMap env rb)
    {k : Nat} {l : X86Loc} {v : VarId} (hl : shiftLocMap k locMap l = some v) : ∃ v0, v = v0 + k ∧ envGet env v0 = x86LocEnv rb l := by
  simp only [shiftLocMap, Option.map_eq_some_iff] at hl; rcases hl with ⟨v0, hv0, rfl⟩; exact ⟨v0, rfl, hag l v0 hv0⟩
private theorem regFile_get_set_same (rf : X86.RegFile) (r : Reg64) (v : BitVec 64) : (rf.set r v).get r = v := by cases r <;> rfl
private theorem regFile_get_set_ne (rf : X86.RegFile) {r1 r2 : Reg64} (h : r1 ≠ r2) (v : BitVec 64) : (rf.set r2 v).get r1 = rf.get r1 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl
private theorem xmm_get_set_same (xf : X86.XmmRegFile) (r : XmmReg) (v : BitVec 128) : (xf.set r v).get r = v := by cases r <;> rfl
private theorem xmm_get_set_ne (xf : X86.XmmRegFile) {r1 r2 : XmmReg} (h : r1 ≠ r2) (v : BitVec 128) : (xf.set r2 v).get r1 = xf.get r1 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl h | rfl
private theorem bv_parity8_eq (b : BitVec 8) : (bvPopcnt b % 2 == 0) = X86.parity8 b := by revert b; decide
private theorem bv_slt_zero_eq_msb {w : W} (v : BitVec w.bits) : v.slt (BitVec.ofNat w.bits 0) = v.getLsbD (w.bits - 1) := by
  cases w <;> (have hlt : v.toNat < 2 ^ _ := v.isLt; simp only [W.bits, BitVec.slt] at hlt ⊢; rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last]; cases v.getLsbD _ <;> simp <;> omega)
private theorem bv_sInt_Q64 (a : BitVec 64) : X86.sInt .Q64 a = a.toInt := by
  simp only [X86.sInt, X86.OpSize.bits, show X86.opSizeMask .Q64 = BitVec.allOnes 64 by rfl, BitVec.and_allOnes,
    show (1 <<< (64 - 1) : Nat) = 2 ^ 63 by rfl, show (1 <<< 64 : Nat) = 2 ^ 64 by rfl, Int.ofNat_eq_natCast]
  rw [BitVec.toInt_eq_toNat_cond]; have hlt := a.isLt; split <;> split <;> omega
private theorem bv_addS_ovf_eq {n : Nat} (hn : 0 < n) (a b : BitVec n) :
    ((a.getLsbD (n - 1) == b.getLsbD (n - 1)) && ((a + b).getLsbD (n - 1) != a.getLsbD (n - 1))) =
      decide (a.toInt + b.toInt < -((2 ^ (n - 1) : Nat) : Int) ∨ ((2 ^ (n - 1) : Nat) : Int) ≤ a.toInt + b.toInt) := by
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have ha := a.isLt; have hb := b.isLt; rw [h2] at ha hb
  have hmsb : ∀ x : BitVec n, x.getLsbD (n - 1) = decide (2 ^ (n - 1) ≤ x.toNat) := fun x => by rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
  rw [hmsb a, hmsb b, hmsb (a + b), BitVec.toNat_add, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, h2]
  have hmod : (a.toNat + b.toNat) % (2 * 2 ^ (n - 1)) = if 2 * 2 ^ (n - 1) ≤ a.toNat + b.toNat then a.toNat + b.toNat - 2 * 2 ^ (n - 1) else a.toNat + b.toNat := by
    split
    · rename_i hge; rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    · rename_i hlt; exact Nat.mod_eq_of_lt (by omega)
  have hM : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
  rw [hmod, Int.natCast_mul, show ((2 : Nat) : Int) = 2 by rfl]; generalize 2 ^ (n - 1) = M at ha hb hM ⊢
  have hltA : (2 * a.toNat < 2 * M) ↔ ¬ M ≤ a.toNat := by omega
  have hltB : (2 * b.toNat < 2 * M) ↔ ¬ M ≤ b.toNat := by omega
  by_cases hA : M ≤ a.toNat <;> by_cases hB : M ≤ b.toNat <;> by_cases hC : 2 * M ≤ a.toNat + b.toNat <;>
    simp only [hA, hB, hC, hltA, hltB, not_true_eq_false, not_false_eq_true, ↓reduceIte, decide_true, decide_false, Bool.true_beq, Bool.false_beq, Bool.bne_true, Bool.bne_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false]
  all_goals first | (rw [← decide_not, decide_eq_decide]; omega) | (rw [decide_eq_decide]; omega) | (rw [eq_comm, decide_eq_false_iff_not]; omega)
private theorem bv_imul64_ovf_eq (a b : BitVec 64) :
    (X86.sInt .Q64 a * X86.sInt .Q64 b != X86.sInt .Q64 (BitVec.ofInt 64 (X86.sInt .Q64 a * X86.sInt .Q64 b) &&& X86.opSizeMask .Q64)) = evalOvfPred .mulS .w64 a b := by
  rw [bv_sInt_Q64, bv_sInt_Q64, show X86.opSizeMask .Q64 = BitVec.allOnes 64 by rfl, BitVec.and_allOnes, bv_sInt_Q64, BitVec.toInt_ofInt]; unfold evalOvfPred W.bits
  have hbm : ∀ z : Int, (z.bmod (2 ^ 64 : Nat) = z) ↔ (-((2 ^ 63 : Nat) : Int) ≤ z ∧ z < ((2 ^ 63 : Nat) : Int)) := fun z => by rw [Int.bmod_def]; omega
  by_cases h : a.toInt * b.toInt < -((2 ^ 63 : Nat) : Int) ∨ ((2 ^ 63 : Nat) : Int) ≤ a.toInt * b.toInt
  · simp only [show (64 - 1 : Nat) = 63 by rfl, h, decide_true, bne_iff_ne, ne_eq]; intro heq; have := (hbm _).mp heq.symm; omega
  · simp only [show (64 - 1 : Nat) = 63 by rfl, h, decide_false, bne_eq_false_iff_eq]; exact ((hbm _).mpr (by omega)).symm
private theorem bv_ofInt_mul64 (a b : BitVec 64) : BitVec.ofInt 64 (X86.sInt .Q64 a * X86.sInt .Q64 b) &&& X86.opSizeMask .Q64 = a * b := by
  rw [bv_sInt_Q64, bv_sInt_Q64, show X86.opSizeMask .Q64 = BitVec.allOnes 64 by rfl, BitVec.and_allOnes, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
private theorem bv_getLsbD_lowMask {k i : Nat} (hi : i < 64) : (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi]
private theorem bv_insertBits_low8_eq (a b : BitVec 64) :
    bvInsertBits 0 8 a ((b.truncate 8).zeroExtend 64) = (a &&& 0xffffffffffffff00#64) ||| (b.extractLsb' 0 8).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hn : (0xffffffffffffff00#64 : BitVec 64) = ~~~(BitVec.ofNat 64 (2 ^ 8 - 1)) := rfl
  unfold bvInsertBits; simp only [BitVec.shiftLeft_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hn, bv_getLsbD_lowMask hi, hi, decide_true, Bool.true_and, Nat.zero_add]; by_cases h8 : i < 8 <;> simp [h8]
private theorem div128_noOvf_of_ult (rdx rax d : BitVec 64) (hne0 : d ≠ 0#64) (hult : rdx.ult d = true) :
    ((rdx.toNat <<< 64) ||| rax.toNat) / d.toNat < 2 ^ 64 := by
  have hd : 0 < d.toNat := Nat.pos_of_ne_zero fun h0 => hne0 (BitVec.eq_of_toNat_eq h0)
  have hlt : rdx.toNat < d.toNat := by simpa [BitVec.ult] using hult
  have hor : (rdx.toNat <<< 64) ||| rax.toNat = 2 ^ 64 * rdx.toNat + rax.toNat := by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_two_pow_mul_add _ rax.isLt, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 64
    · simp [hk, Nat.not_le.mpr hk]
    · have h0 : rax.toNat.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le rax.isLt (Nat.pow_le_pow_right (by omega) (by omega))); simp [hk, Nat.le_of_not_lt hk, h0]
  rw [hor, Nat.div_lt_iff_lt_mul hd]; have hmul : 2 ^ 64 * (rdx.toNat + 1) ≤ 2 ^ 64 * d.toNat := Nat.mul_le_mul_left _ (by omega); have := rax.isLt; omega
private theorem wpWritable_of_ptsTo (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) : X86.ptsTo a .full bs ⊢ wpWritable x86IpmLogic a n := by
  change X86.ptsTo a .full bs ⊢ X86.sepOr (X86.ptsToUninit a n) (∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = n⌝ ∗ X86.ptsTo a .full oldBs)
  exact X86.Entails.trans (X86.Entails.trans (X86.pure_sepConj_intro_left h (X86.Entails.refl _)) (X86.sepExists_intro (fun oldBs : List (BitVec 8) => ⌜oldBs.length = n⌝ ∗ X86.ptsTo a .full oldBs) bs)) (X86.sepOr_intro_right _ _)
private theorem undef1_elim {t : Ty} {v : Val} {P : Val → X86.SepProp} (h : v.ty = t) : (∀ₛ x : Val, ⌜x.ty = t⌝ -∗ P x) ⊢ P v :=
  X86.Entails.trans (X86.sepForall_elim _ v) (X86.Entails.trans (X86.pure_sepConj_intro_left h (X86.Entails.refl _)) (X86.sepImp_mp_symm _ _))
private theorem undef2_elim {t1 t2 : Ty} {v1 v2 : Val} {P : Val → Val → X86.SepProp} (h1 : v1.ty = t1) (h2 : v2.ty = t2) :
    (∀ₛ x1 : Val, ⌜x1.ty = t1⌝ -∗ ∀ₛ x2 : Val, ⌜x2.ty = t2⌝ -∗ P x1 x2) ⊢ P v1 v2 := X86.Entails.trans (undef1_elim h1) (undef1_elim h2)
private theorem reaches_l1_assert {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {pc : BitVec 64} {codeCtx P : X86.SepProp} {rb : X86Regs} {Q : Prop} {post : BitVec 64 → X86.SepProp}
    (h : Q → X86.Reaches ctx.runCfg pc (codeCtx ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ P) post) :
    X86.Reaches ctx.runCfg pc (codeCtx ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ (⌜Q⌝ ∗ P)) post :=
  X86.Reaches.mono_pre (P' := ⌜Q⌝ ∗ (codeCtx ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ P)) (by sep_perm) (X86.Reaches.pure_left h)
private theorem reaches_lift_stateRel {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {pc nextPc : BitVec 64} {bs : List (BitVec 8)}
    {rb rb' : X86Regs} {locMap locMap' : X86LocMap} {env env' : List Val} {M M' F : X86.SepProp}
    (hstep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ M) (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ M'))
    (hag' : x86EnvAgrees locMap env rb → x86EnvAgrees locMap' env' rb') :
    X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ x86StateRel A ctx.lm locMap env rb M F)
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ⌜pc' = nextPc⌝ ∗ x86StateRel A ctx.lm locMap' env' rb1 M' F) := by
  have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) := X86.extract_pers (X86.Entails.refl _)
  unfold x86StateRel x86EnvMatch
  refine X86.Reaches.mono_pre (P' := ⌜x86EnvAgrees locMap env rb⌝ ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ M) ∗ (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗ F))
    (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) (X86.Reaches.pure_left fun hag => ?_)
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗ F) hstep)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.pure_sepConj_elim_left fun hpc' => ?_)
  exact X86.Entails.trans (Q := X86.codeAt pc bs ∗ ((X86.regsOwn rb' ∗ A.ditInv ctx.lm) ∗ M' ∗ F)) (by sep_perm)
    (X86.sepConj_mono_right _ (X86.Entails.trans (X86.pure_sepConj_intro_left hpc' (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left (hag' hag) (X86.Entails.refl _))))
      (X86.sepExists_intro (fun rb1 => ⌜pc' = nextPc⌝ ∗ (⌜x86EnvAgrees locMap' env' rb1⌝ ∗ X86.regsOwn rb1 ∗ A.ditInv ctx.lm) ∗ M' ∗ F) rb')))
private theorem agrees_writeRsp {locMap : X86LocMap} {env : List Val} {rb : X86Regs} {xs : List Val} {v : VarId} {newRsp : BitVec 64}
    (hag : x86EnvAgrees locMap env rb) (hAt : envGet (xs ++ env) v = .int .w64 newRsp) :
    x86EnvAgrees (setLocMap (shiftLocMap xs.length locMap) (.gpr .rsp) v) (xs ++ env) (rb.writeReg64 .rsp newRsp) := by
  intro l w hl; simp only [setLocMap] at hl; split at hl
  · rename_i heq; subst heq; injection hl with hw; subst hw; simpa [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_same] using hAt
  · rename_i hne; rw [envGet_shift_agree hag hl]; cases l with
    | gpr r => simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_ne _ (fun h => hne (congrArg X86Loc.gpr h))]
    | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl

/-! ## 1. Shape 1: Multi-Effect RMW (`add [base + disp], src32`) -/

@[expose] def addMem32Ops (disp : BitVec 64) (vBase vSrc : VarId) : List Op :=
  [.pure (.const .w64 disp) [], .pure (.bin .add .w64) [vBase + 1, 0], .load .w32 0, .pure (.trunc .w64 .w32) [vSrc + 3], .pure (.bin .add .w32) [1, 0],
   .store .w32 3 0, .pure (.ovf .addU .w32) [2, 1], .pure (.ovf .addS .w32) [3, 2], .pure (.const .w32 0#32) [], .pure (.cmp .eq .w32) [3, 0], .pure (.cmp .slt .w32) [4, 1], .pure (.trunc .w32 .w8) [5], .pure .parity8 [0]]
@[expose] def addMem32LocMap (locMap : X86LocMap) : X86LocMap :=
  setLocsMap (killLocMap (shiftLocMap 12 locMap) (.flag .af)) [(.flag .cf, 6), (.flag .of, 5), (.flag .zf, 3), (.flag .sf, 2), (.flag .pf, 0)]

private theorem computeAdd_D32_eq (vOld src32 : BitVec 32) (df : Bool) :
    let af := X86.computeAdd .D32 (vOld.zeroExtend 64) (src32.zeroExtend 64) false df
    af.1.truncate 32 = vOld + src32 ∧ af.2.cf = evalOvfPred .addU .w32 vOld src32 ∧ af.2.of = evalOvfPred .addS .w32 vOld src32 ∧
    af.2.zf = evalCmpPred .eq .w32 (vOld + src32) 0#32 ∧ af.2.sf = evalCmpPred .slt .w32 (vOld + src32) 0#32 ∧ af.2.pf = (bvPopcnt ((vOld + src32).truncate 8) % 2 == 0) ∧ af.2.df = df := by
  have hmask : ∀ x : BitVec 32, x.zeroExtend 64 &&& X86.opSizeMask .D32 = x.zeroExtend 64 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_and, show X86.opSizeMask .D32 = BitVec.ofNat 64 (2 ^ 32 - 1) by rfl, bv_getLsbD_lowMask hi, BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · have h0 : x.getLsbD i = false := by rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h32, h0]
  have hres : (BitVec.ofNat 64 (vOld.toNat + src32.toNat + 0) &&& X86.opSizeMask .D32) = (vOld + src32).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, show (X86.opSizeMask .D32).toNat = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add]; have := vOld.isLt; have := src32.isLt; omega
  have htrunc : ((vOld + src32).zeroExtend 64).truncate 32 = vOld + src32 := by apply BitVec.eq_of_toNat_eq; simp
  have hbit31 : ∀ x : BitVec 32, (x.zeroExtend 64).getLsbD 31 = x.getLsbD 31 := fun x => by simp
  have hzero : ((vOld + src32).zeroExtend 64 == 0#64) = (vOld + src32 == 0#32) := by
    by_cases h : vOld + src32 = 0#32
    · simp [h]
    · have hne : (vOld + src32).zeroExtend 64 ≠ 0#64 := fun heq => h (by have := congrArg (BitVec.truncate 32) heq; simpa [htrunc] using this); simp [beq_false_of_ne h, beq_false_of_ne hne]
  have hlow8 : ((vOld + src32).zeroExtend 64).truncate 8 = (vOld + src32).truncate 8 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]
  have hV : (vOld.zeroExtend 64).toNat = vOld.toNat := by simp [Nat.mod_eq_of_lt (Nat.lt_trans vOld.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
  have hS : (src32.zeroExtend 64).toNat = src32.toNat := by simp [Nat.mod_eq_of_lt (Nat.lt_trans src32.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
  simp only [X86.computeAdd, X86.OpSize.bits, Bool.false_eq_true, ↓reduceIte, hmask, hV, hS, hres]
  refine ⟨htrunc, by unfold evalOvfPred W.bits; simp [show (1 <<< 32 : Nat) = 2 ^ 32 by rfl], ?_, hzero, ?_, by rw [hlow8, ← bv_parity8_eq], trivial⟩
  · simp only [show (32 - 1 : Nat) = 31 by rfl, hbit31]; exact bv_addS_ovf_eq (by omega) vOld src32
  · simp only [show (32 - 1 : Nat) = 31 by rfl, hbit31, evalCmpPred, bv_slt_zero_eq_msb (w := .w32)]

private theorem wpOp_pure_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (op : CorePureOp) (args : List VarId)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.pure op args) env k =
      match op with
      | .bin .udiv w =>
          wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.pure (.bin .udiv w) args) env k
      | .bin .sdiv w =>
          wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.pure (.bin .sdiv w) args) env k
      | .bin .urem w =>
          wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.pure (.bin .urem w) args) env k
      | .bin .srem w =>
          wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.pure (.bin .srem w) args) env k
      | _ => k (evalCorePureOp (A.symAddr ctx.envCtx) ctx.ab (A.tlsBase ctx.v4Cfg) op (envGetList env args) :: env) := by
  cases op with
  | bin b w => cases b <;> rfl
  | _ => rfl

private theorem wpOp_assert_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (cond : VarId)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.assert cond) env k =
      A.logic.sepConj (A.logic.pure ((envGet env cond).asBool = true)) (k env) := rfl

private theorem wpOp_load_elim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW) (vAddr : VarId)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load w vAddr) env k ⊢
      (A.emitLeak ctx.lm (.memRead (envGet env vAddr).as64 w) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = w.bytes⌝ ∗
            X86.ptsTo (envGet env vAddr).as64 dq memBs ∗
            (X86.ptsTo (envGet env vAddr).as64 dq memBs -∗ k (Val.decodeLE w memBs :: env))) ∨ₛ
           (X86.ptsToUninit (envGet env vAddr).as64 w.bytes ∗
            ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = w.bytes⌝ -∗
              X86.ptsTo (envGet env vAddr).as64 .full memBs -∗ k (Val.decodeLE w memBs :: env)))) := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; exact X86.Entails.refl _
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)

private theorem wpOp_load_intro {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW) (vAddr : VarId)
    (env : List Val) (k : List Val → X86.SepProp) :
    (A.emitLeak ctx.lm (.memRead (envGet env vAddr).as64 w) ∗
        ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = w.bytes⌝ ∗
          X86.ptsTo (envGet env vAddr).as64 dq memBs ∗
          (X86.ptsTo (envGet env vAddr).as64 dq memBs -∗ k (Val.decodeLE w memBs :: env))) ∨ₛ
         (X86.ptsToUninit (envGet env vAddr).as64 w.bytes ∗
          ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = w.bytes⌝ -∗
            X86.ptsTo (envGet env vAddr).as64 .full memBs -∗ k (Val.decodeLE w memBs :: env)))) ⊢
      wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load w vAddr) env k := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; exact X86.Entails.refl _

private theorem wpOp_store_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW) (vAddr vVal : VarId)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.store w vAddr vVal) env k =
      (A.emitLeak ctx.lm (.memWrite (envGet env vAddr).as64 w) ∗
        |==> (wpWritable x86IpmLogic (envGet env vAddr).as64 w.bytes ∗
          (X86.ptsTo (envGet env vAddr).as64 .full (Val.encodeLE w (envGet env vVal)) -∗ k env))) := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; rfl
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; rfl

private theorem wpOp_udiv_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : W) (args : List VarId)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.pure (.bin .udiv w) args) env k =
      (let argVals := envGetList env args
       let v := evalCorePureOp (A.symAddr ctx.envCtx) ctx.ab (A.tlsBase ctx.v4Cfg) (.bin .udiv w) argVals
       A.emitLeak ctx.lm (.divOp w false (((argAt argVals 0).asInt w).zeroExtend 64) (((argAt argVals 1).asInt w).zeroExtend 64)) ∗ k (v :: env)) := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp, BinOp.isDiv, BinOp.isSignedDiv, ↓reduceIte]; rw [ctx.hLogic]; rfl
  | traced => simp only [wpOp, BinOp.isDiv, BinOp.isSignedDiv, ↓reduceIte, ctx.emitLeakTraced_eq hlm]

/-- **Shape 1 (`add [base + disp], src32`)**: lifts single RMW step into V4 `addMem32Ops` over `x86StateRel` + `wpOps`. -/
theorem l1_rule_add_mem32_reg32 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc disp : BitVec 64} {bs : List (BitVec 8)} {base src : Reg64} {locMap : X86LocMap} {vBase vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .D32 (.mem (baseDispAddr base disp)) (.reg src), bs.length)) (hBase : locMap (.gpr base) = some vBase) (hSrc : locMap (.gpr src) = some vSrc)
    (rb : X86Regs) (env : List Val) (vOld : BitVec 32) (k : List Val → X86.SepProp) (F : X86.SepProp) :
    let addr := rb.readReg64 base + disp; let src32 := rb.readReg32 src; let sum32 := vOld + src32
    let env' : List Val := [.bool (bvPopcnt (sum32.truncate 8) % 2 == 0), .int .w8 (sum32.truncate 8), .bool (evalCmpPred .slt .w32 sum32 0#32), .bool (evalCmpPred .eq .w32 sum32 0#32), .int .w32 0#32, .bool (evalOvfPred .addS .w32 vOld src32), .bool (evalOvfPred .addU .w32 vOld src32), .int .w32 sum32, .int .w32 src32, .int .w32 vOld, .int .w64 addr, .int .w64 disp] ++ env
    X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ x86StateRel A ctx.lm locMap env rb (X86.ptsToU32 addr .full vOld) F)
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb' : X86Regs, ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ x86StateRel A ctx.lm (addMem32LocMap locMap) env' rb' (X86.ptsToU32 addr .full sum32) F) ∧
    (x86EnvAgrees locMap env rb → (A.emitLeak ctx.lm (.memRead addr .w32) ∗ A.emitLeak ctx.lm (.memWrite addr .w32) ∗ X86.ptsToU32 addr .full vOld ∗ (X86.ptsToU32 addr .full sum32 -∗ k env')) ⊢ wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (addMem32Ops disp vBase vSrc) env k) := by
  intro addr src32 sum32 env'; rcases computeAdd_D32_eq vOld src32 rb.rflags.df with ⟨hSum, hcf, hof, hzf, hsf, hpf, hdf⟩
  dsimp only [src32, sum32] at hSum hcf hof hzf hsf hpf hdf; constructor
  · have hstep := X86.step_add_mem32_reg32 (cfg := ctx.runCfg) (rb := rb) (vOld := vOld) hext hpos hle15 hdec; dsimp only at hstep; rw [hSum] at hstep
    refine reaches_lift_stateRel hstep fun hag => x86EnvAgrees_setLocs _ (fun l v hm => ?_) (fun l v hl hnot => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [env', envGet, x86LocEnv, X86Regs.setRFlags, src32, sum32, hcf, hof, hzf, hsf, hpf]
    · simp only [killLocMap] at hl; split at hl
      · cases hl
      · rename_i hne; rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [env', List.cons_append, List.nil_append, envGet_cons_succ, hv0]
        cases l with
        | gpr _ | xmm _ | ymmHi _ => rfl
        | flag f => cases f with
          | cf => exact absurd (by simp) (hnot 6) | of => exact absurd (by simp) (hnot 5) | zf => exact absurd (by simp) (hnot 3)
          | sf => exact absurd (by simp) (hnot 2) | pf => exact absurd (by simp) (hnot 0) | af => exact absurd rfl hne | df => simp [x86LocEnv, X86Regs.setRFlags, hdf]
  · intro hag; have hB := x86EnvAgrees_lookup_gpr hag hBase; have hS := x86EnvAgrees_lookup_gpr hag hSrc
    simp only [addMem32Ops, wpOps, wpOp_store_eq ctx]
    simp only [wpOp_pure_eq, evalCorePureOp, envGetList, List.map, envGet_cons_succ, envGet_cons_zero, hB, argAt, Val.asInt, Val.as64, evalBinOp, ↓reduceDIte]
    refine X86.Entails.trans ?_ (wpOp_load_intro ctx _ _ _ _)
    simp only [envGet_cons_zero, envGet_cons_succ, hS, Val.as64, Val.asInt, Val.decodeLE, Val.encodeLE, ↓reduceDIte]
    change (A.emitLeak ctx.lm (.memRead addr .w32) ∗ A.emitLeak ctx.lm (.memWrite addr .w32) ∗ X86.ptsTo addr .full (AsmCore.leBytes32 vOld) ∗ (X86.ptsTo addr .full (AsmCore.leBytes32 sum32) -∗ k env')) ⊢
      (A.emitLeak ctx.lm (.memRead addr .w32) ∗ ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = 4⌝ ∗ X86.ptsTo addr dq memBs ∗ (X86.ptsTo addr dq memBs -∗ A.emitLeak ctx.lm (.memWrite addr .w32) ∗ |==> (wpWritable x86IpmLogic addr 4 ∗ (X86.ptsTo addr .full (AsmCore.leBytes32 (AsmCore.word32OfBytesLE memBs 0 + src32)) -∗ k _)))) ∨ₛ _))
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans ?_ (X86.sepOr_intro_left _ _)
    refine X86.Entails.trans (X86.Entails.trans ?_ (X86.sepExists_intro (fun memBs : List (BitVec 8) => ⌜memBs.length = 4⌝ ∗ X86.ptsTo addr Dfrac.full memBs ∗ _) (AsmCore.leBytes32 vOld))) (X86.sepExists_intro (fun dq : Dfrac => ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = 4⌝ ∗ X86.ptsTo addr dq memBs ∗ _) Dfrac.full)
    refine X86.pure_sepConj_intro_left rfl ?_; simp only [word32OfBytesLE_leBytes32]
    exact X86.Entails.trans (Q := X86.ptsTo addr .full (AsmCore.leBytes32 vOld) ∗ (A.emitLeak ctx.lm (.memWrite addr .w32) ∗ (X86.ptsTo addr .full (AsmCore.leBytes32 sum32) -∗ k env'))) (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepImp_intro (X86.Entails.trans (Q := A.emitLeak ctx.lm (.memWrite addr .w32) ∗ (X86.ptsTo addr .full (AsmCore.leBytes32 vOld) ∗ (X86.ptsTo addr .full (AsmCore.leBytes32 sum32) -∗ k env'))) (by sep_perm) (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_mono (wpWritable_of_ptsTo addr _ 4 rfl) (X86.Entails.refl _)) (X86.bupd_intro _))))))

/-! ## 2. Shape 2: Partial-Register Write (`mov al, bl`) & L2 Fold -/

@[expose] def movAlBlOps (vRax vRbx : VarId) : List Op :=
  [.pure (.trunc .w64 .w8) [vRbx], .pure (.zext .w8 .w64) [0], .pure (.insertBits .w64 0 8) [vRax + 2, 0]]

/-- **Shape 2 (`mov al, bl`)**: lifts 8-bit partial-register write into V4 `insertBits .w64 0 8`. -/
theorem l1_rule_mov_al_bl {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap} {vRax vRbx : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.reg8 .al) (.reg8 .bl), bs.length)) (hRax : locMap (.gpr .rax) = some vRax) (hRbx : locMap (.gpr .rbx) = some vRbx) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 3 locMap) (.gpr .rax) 0) (movAlBlOps vRax vRbx) := by
  intro rb env k _; refine l1_start fun hag => ?_
  have hA := x86EnvAgrees_lookup_gpr hag hRax; have hB := x86EnvAgrees_lookup_gpr hag hRbx
  simp only [movAlBlOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hA, hB, envGet_cons_zero, argAt, Val.asInt, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  refine reaches_lift_det (X86.step_mov_reg8_reg8 (cfg := ctx.runCfg) hext hpos hle15 hdec) ?_ rfl
  have hIns := bv_insertBits_low8_eq (rb.readReg64 .rax) (rb.readReg64 .rbx)
  refine x86EnvAgrees_setLocs (locMap := shiftLocMap 3 locMap) [(.gpr .rax, 0)] (fun l v hm => ?_) (fun l v hl hnot => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, x86LocEnv, X86Regs.writeReg8, X86Regs.readReg8, X86Regs.readReg64, X86.Reg8.toReg64, X86.Reg8.isHigh, regFile_get_set_same, ↓reduceIte, Bool.false_eq_true]; exact congrArg (Val.int .w64) hIns
  · rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [envGet_cons_succ, hv0]
    cases l with | gpr r => simp [x86LocEnv, X86Regs.writeReg8, X86Regs.readReg64, X86.Reg8.toReg64, regFile_get_set_ne _ (fun h : r = .rax => hnot 0 (by subst h; simp))] | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl

/-- L2 fold for Shape 2: `trunc .w64 .w8` after `movAlBlOps` folds via `trunc_w8_insertBits_low8`. -/
theorem l1_rule_mov_al_bl_trunc_fold {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {locMap : X86LocMap} {vRax vRbx : VarId} {rb : X86Regs} {env : List Val}
    (hag : x86EnvAgrees locMap env rb) (hRax : locMap (.gpr .rax) = some vRax) (hRbx : locMap (.gpr .rbx) = some vRbx) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (movAlBlOps vRax vRbx ++ [.pure (.trunc .w64 .w8) [0]]) env k =
    k (.int .w8 ((rb.readReg64 .rbx).truncate 8) :: .int .w64 (bvInsertBits 0 8 (rb.readReg64 .rax) (((rb.readReg64 .rbx).truncate 8).zeroExtend 64)) :: .int .w64 (((rb.readReg64 .rbx).truncate 8).zeroExtend 64) :: .int .w8 ((rb.readReg64 .rbx).truncate 8) :: env) := by
  have hA := x86EnvAgrees_lookup_gpr hag hRax; have hB := x86EnvAgrees_lookup_gpr hag hRbx
  simp only [movAlBlOps, List.cons_append, List.nil_append, wpOps, wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hA, hB, envGet_cons_zero, argAt, Val.asInt, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, trunc_w8_insertBits_low8]

/-! ## 3. Shape 3: Flag Tri-State (`inc`, `imul`, `bsf`, `shl cl`) -/

@[expose] def incReg64Ops (vDst : VarId) : List Op :=
  [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [vDst + 1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1], .pure (.ovf .addS .w64) [vDst + 5, 4], .pure (.trunc .w64 .w8) [4], .pure .parity8 [0]]
@[expose] def incReg64LocMap (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocsMap (killLocMap (shiftLocMap 8 locMap) (.flag .af)) [(.gpr dst, 6), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 0)]

/-- **Shape 3a (`inc reg64`)**: updates `dst, zf, sf, of, pf` while preserving `cf` unchanged. -/
theorem l1_rule_inc_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .inc .Q64 (.reg dst), bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    incReg64LocMap locMap dst (.flag .cf) = (locMap (.flag .cf)).map (· + 8) ∧
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (incReg64LocMap locMap dst) (incReg64Ops vDst) := by
  refine ⟨by simp [incReg64LocMap, setLocsMap, setLocMap, killLocMap, shiftLocMap], fun rb env k _ => l1_start fun hag => ?_⟩
  have hD := x86EnvAgrees_lookup_gpr hag hDst
  simp only [incReg64Ops, wpOps, wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hD, envGet_cons_zero, argAt, Val.asInt, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  refine reaches_lift_det (X86.step_inc_reg (cfg := ctx.runCfg) (sz := .Q64) hext hpos hle15 hdec) ?_ rfl
  have hAndAll : ∀ x : BitVec 64, x &&& X86.opSizeMask .Q64 = x := fun x => by rw [show X86.opSizeMask .Q64 = BitVec.allOnes 64 by rfl, BitVec.and_allOnes]
  have hRes : BitVec.ofNat 64 ((rb.readReg64 dst).toNat + 1 + 0) = rb.readReg64 dst + 1#64 := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  refine x86EnvAgrees_setLocs _ (fun l v hm => ?_) (fun l v hl hnot => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, x86LocEnv, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64, X86Regs.readRegSize, X86Regs.readReg64, X86.computeAdd, regFile_get_set_same, hAndAll, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 by rfl, Bool.false_eq_true, ↓reduceIte]; exact (congrArg (Val.int .w64) hRes).symm
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, x86LocEnv, X86Regs.setRFlags, X86.computeAdd, X86Regs.readRegSize, hAndAll, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 by rfl, Bool.false_eq_true, ↓reduceIte, hRes, evalCmpPred]
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, x86LocEnv, X86Regs.setRFlags, X86.computeAdd, X86Regs.readRegSize, X86.OpSize.bits, hAndAll, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 by rfl, Bool.false_eq_true, ↓reduceIte, hRes, evalCmpPred, bv_slt_zero_eq_msb (w := .w64)]
    · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, x86LocEnv, X86Regs.setRFlags, X86.computeAdd, X86Regs.readRegSize, X86.OpSize.bits, hAndAll, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 by rfl, Bool.false_eq_true, ↓reduceIte, hRes]; exact (congrArg Val.bool (bv_addS_ovf_eq (by omega) (rb.readReg64 dst) 1#64)).symm
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, x86LocEnv, X86Regs.setRFlags, X86.computeAdd, X86Regs.readRegSize, hAndAll, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 by rfl, Bool.false_eq_true, ↓reduceIte, hRes, bv_parity8_eq]
  · simp only [killLocMap] at hl; split at hl
    · cases hl
    · rename_i hne; rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [envGet_cons_succ, hv0]
      cases l with
      | gpr r => simp [x86LocEnv, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64, X86Regs.readReg64, regFile_get_set_ne _ (fun h : r = dst => hnot 6 (by subst h; simp))]
      | xmm _ | ymmHi _ => rfl
      | flag f => cases f with
        | cf => rfl | df => rfl | af => exact absurd rfl hne
        | zf => exact absurd (by simp) (hnot 4) | sf => exact absurd (by simp) (hnot 3) | of => exact absurd (by simp) (hnot 2) | pf => exact absurd (by simp) (hnot 0)

@[expose] def imulReg64Ops (vDst vSrc : VarId) : List Op :=
  [.pure (.bin .mul .w64) [vDst, vSrc], .pure (.ovf .mulS .w64) [vDst + 1, vSrc + 1], .undef .bool, .undef .bool, .undef .bool, .undef .bool]
@[expose] def imulReg64LocMap (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocsMap (shiftLocMap 6 locMap) [(.gpr dst, 5), (.flag .cf, 4), (.flag .of, 4), (.flag .sf, 3), (.flag .zf, 2), (.flag .af, 1), (.flag .pf, 0)]

/-- **Shape 3b (`imul reg64, reg64`)**: `dst := dst * src`, `cf/of := mulS`, `sf/zf/af/pf` via `Op.undef .bool`. -/
theorem l1_rule_imul_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.imul2 .Q64 dst (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (imulReg64LocMap locMap dst) (imulReg64Ops vDst vSrc) := by
  intro rb env k _; refine l1_start fun hag => ?_; have hD := x86EnvAgrees_lookup_gpr hag hDst; have hS := x86EnvAgrees_lookup_gpr hag hSrc
  refine reaches_lift_undef (X86.step_imul2_reg (cfg := ctx.runCfg) (sz := .Q64) hext hpos hle15 hdec) fun rbF hAgEx => ?_
  let xs : List Val := [.bool rbF.rflags.pf, .bool rbF.rflags.af, .bool rbF.rflags.zf, .bool rbF.rflags.sf, .bool (evalOvfPred .mulS .w64 (rb.readReg64 dst) (rb.readReg64 src)), .int .w64 (rb.readReg64 dst * rb.readReg64 src)]
  refine ⟨xs ++ env, ?_, ?_, rfl⟩
  · simp only [imulReg64Ops, wpOps, wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hD, hS, argAt, Val.asInt, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    rw [ctx.hLogic]; simp only [x86Ipm_sepForall, x86Ipm_sepImp, x86Ipm_pure]
    exact X86.Entails.trans (undef2_elim (v1 := .bool rbF.rflags.sf) (v2 := .bool rbF.rflags.zf) rfl rfl) (undef2_elim (v1 := .bool rbF.rflags.af) (v2 := .bool rbF.rflags.pf) rfl rfl)
  · have hMul := bv_ofInt_mul64 (rb.readReg64 dst) (rb.readReg64 src); have hOvf := bv_imul64_ovf_eq (rb.readReg64 dst) (rb.readReg64 src)
    rcases hAgEx with ⟨hr, hxm, ⟨hcf, _, _, _, _, hof, hdf⟩, _, hvh⟩
    refine x86EnvAgrees_update hag (xs := xs) (fun l v hm => ?_) (fun l hnot _ => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [xs, envGet, List.getD, x86LocEnv, X86Regs.readReg64, (hr dst (by simp)).symm, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64, X86Regs.readRegSize, regFile_get_set_same]; exact (congrArg (Val.int .w64) hMul).symm
      · simp [xs, envGet, x86LocEnv, (hcf rfl).symm, X86Regs.setRFlags, X86Regs.readRegSize, hOvf]
      · simp [xs, envGet, x86LocEnv, (hof rfl).symm, X86Regs.setRFlags, X86Regs.readRegSize, hOvf]
      all_goals rfl
    · cases l with
      | gpr r => simp [x86LocEnv, X86Regs.readReg64, (hr r (by simp)).symm, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64, regFile_get_set_ne _ (fun h : r = dst => hnot 5 (by subst h; simp))]
      | xmm x => simp [x86LocEnv, X86Regs.readXmm, hxm, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64]
      | ymmHi x => simp [x86LocEnv, X86Regs.readYmmHi, hvh, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64]
      | flag f => cases f with
        | df => simp [x86LocEnv, hdf.symm, X86Regs.setRFlags]
        | cf => exact absurd (by simp) (hnot 4) | of => exact absurd (by simp) (hnot 4) | sf => exact absurd (by simp) (hnot 3) | zf => exact absurd (by simp) (hnot 2) | af => exact absurd (by simp) (hnot 1) | pf => exact absurd (by simp) (hnot 0)

@[expose] def bsfReg64LocMap (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocsMap (shiftLocMap 7 locMap) [(.gpr dst, 6), (.flag .zf, 5), (.flag .cf, 4), (.flag .pf, 3), (.flag .af, 2), (.flag .sf, 1), (.flag .of, 0)]

/-- **Shape 3c (`bsf reg64, reg64`)**: lifts bit-scan-forward into `Op.isaRaw rawBsf64` + undef flags
    over `x86V4Arch` in `.erased` mode (under `.traced` mode, `Op.isaRaw rawBsf64` advances
    `X86.ctTraceOwn` via CPS `x86EmitLeakTraced` with `[.nonDit [srcVal]]`). -/
theorem l1_rule_bsf_reg64 (ctx : X86L1Ctx x86V4Arch) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsf .Q64 dst (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (bsfReg64LocMap locMap dst) [.isaRaw rawBsf64 [vDst, vSrc]] := by
  intro rb env k _; refine l1_start fun hag => ?_; have hD := x86EnvAgrees_lookup_gpr hag hDst; have hS := x86EnvAgrees_lookup_gpr hag hSrc
  refine reaches_lift_undef (X86.step_bsf_reg (cfg := ctx.runCfg) (sz := .Q64) hext hpos hle15 hdec) fun rbF hAgEx => ?_
  rcases hAgEx with ⟨hr, hxm, ⟨_, _, _, hzf, _, _, hdf⟩, _, hvh⟩
  let outs : List Val := [.int .w64 (rbF.readReg64 dst), .bool rbF.rflags.zf, .bool rbF.rflags.cf, .bool rbF.rflags.pf, .bool rbF.rflags.af, .bool rbF.rflags.sf, .bool rbF.rflags.of]
  refine ⟨outs.reverse ++ env, ?_, ?_, rfl⟩
  · rw [hlm]
    simp only [wpOps, wpOp, x86V4Arch, x86V4ArchWith, x86IslandSpec, rawBsf64, x86RawTable, x86RawRel, envGetList, List.map, hD, hS, argAt, Val.as64]
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepForall_elim _ outs) ?_)
    have hRel : (∃ cf' pf' af' sf' of' : Bool, match X86.lowestSetBitAux (rb.readReg64 src) 64 64 with
        | none => outs = [.int .w64 (rb.readReg64 dst), .bool true, .bool cf', .bool pf', .bool af', .bool sf', .bool of']
        | some idx => outs = [.int .w64 (BitVec.ofNat 64 idx), .bool false, .bool cf', .bool pf', .bool af', .bool sf', .bool of']) ∧ outs.length = 7 := by
      refine ⟨⟨rbF.rflags.cf, rbF.rflags.pf, rbF.rflags.af, rbF.rflags.sf, rbF.rflags.of, ?_⟩, rfl⟩
      have hrf := (hr dst (by simp)).symm; have hz := (hzf rfl).symm
      cases hScan : X86.lowestSetBitAux (rb.readReg64 src) 64 64 <;> simp only [X86Regs.readRegSize, X86.OpSize.bits, hScan] at hrf hz <;> simp [outs, X86Regs.readReg64, hrf, hz, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64, regFile_get_set_same]
    exact X86.Entails.trans (X86.pure_sepConj_intro_left hRel (X86.Entails.refl _)) (X86.sepImp_mp_symm _ _)
  · refine x86EnvAgrees_update hag (xs := outs.reverse) (fun l v hm => ?_) (fun l hnot _ => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · cases l with
      | gpr r => have hrf := (hr r (by simp)).symm; have hne : r ≠ dst := fun h => hnot 6 (by subst h; simp); cases hScan : X86.lowestSetBitAux (rb.readReg64 src) 64 64 <;> simp only [X86Regs.readRegSize, X86.OpSize.bits, hScan] at hrf <;> simp [x86LocEnv, X86Regs.readReg64, hrf, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64, regFile_get_set_ne _ hne]
      | xmm x => cases hScan : X86.lowestSetBitAux (rb.readReg64 src) 64 64 <;> simp only [X86Regs.readRegSize, X86.OpSize.bits, hScan] at hxm <;> simp [x86LocEnv, X86Regs.readXmm, hxm, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64]
      | ymmHi x => cases hScan : X86.lowestSetBitAux (rb.readReg64 src) 64 64 <;> simp only [X86Regs.readRegSize, X86.OpSize.bits, hScan] at hvh <;> simp [x86LocEnv, X86Regs.readYmmHi, hvh, X86Regs.setRFlags, X86Regs.writeRegSize, X86Regs.writeReg64]
      | flag f => cases f with
        | df => cases hScan : X86.lowestSetBitAux (rb.readReg64 src) 64 64 <;> simp only [X86Regs.readRegSize, X86.OpSize.bits, hScan] at hdf <;> simp [x86LocEnv, hdf.symm, X86Regs.setRFlags]
        | zf => exact absurd (by simp) (hnot 5) | cf => exact absurd (by simp) (hnot 4) | pf => exact absurd (by simp) (hnot 3) | af => exact absurd (by simp) (hnot 2) | sf => exact absurd (by simp) (hnot 1) | of => exact absurd (by simp) (hnot 0)

@[expose] def shl64ClOps (vDst vRcx vCf vOf : VarId) : List Op :=
  [.pure (.const .w64 63#64) [], .pure (.bin .and .w64) [vRcx + 1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .pure (.const .w64 1#64) [], .pure (.bin .shl .w64) [vDst + 5, 3], .pure (.bin .sub .w64) [4, 1], .pure (.bin .shl .w64) [vDst + 7, 0], .pure (.cmp .slt .w64) [0, 5], .pure (.select .bool) [5, vCf + 9, 0], .undef .bool, .pure (.select .bool) [7, vOf + 11, 0]]
@[expose] def shl64ClLocMap (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocsMap (killLocsMap (shiftLocMap 12 locMap) [.flag .pf, .flag .af, .flag .zf, .flag .sf]) [(.gpr dst, 6), (.flag .cf, 2), (.flag .of, 0)]

private theorem rcx_and_63_eq_cl (rb : X86Regs) : (rb.readReg64 .rcx &&& 63#64).toNat = (rb.readReg8 .cl).toNat &&& 63 := by
  apply Nat.eq_of_testBit_eq; intro k; rw [BitVec.toNat_and, Nat.testBit_and, Nat.testBit_and]
  simp only [X86Regs.readReg8, X86Regs.readReg64, X86.Reg8.toReg64, X86.Reg8.isHigh, Bool.false_eq_true, ↓reduceIte, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by rfl, show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 6
  · simp only [hk, decide_true, Bool.and_true]; rw [← BitVec.getLsbD, ← BitVec.getLsbD, BitVec.getLsbD_extractLsb']; simp [show k < 8 by omega]
  · simp [hk]

/-- **Shape 3d-zero (`shl dst, cl`, `(cl &&& 63) = 0`)**: `select .bool` preserves `dst`, `cf`, `of`.
    Gated on `ctx.lm = .erased` because `shl r, cl` emits `.nonDit [cl]` in `X86.stepEffects` (not modeled by pure L1 ops). -/
theorem l1_rule_shl64_cl_zero {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {locMap : X86LocMap} {vDst vRcx vCf vOf : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) .cl, bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hRcx : locMap (.gpr .rcx) = some vRcx) (hCf : locMap (.flag .cf) = some vCf) (hOf : locMap (.flag .of) = some vOf) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => ((rb.readReg8 .cl).toNat &&& 63) = 0) (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shl64ClLocMap locMap dst) (shl64ClOps vDst vRcx vCf vOf) := by
  have _ := hlm
  intro rb env k hcnt0; refine l1_start fun hag => ?_
  have hCnt : rb.readReg64 .rcx &&& 63#64 = 0#64 := BitVec.eq_of_toNat_eq ((rcx_and_63_eq_cl rb).trans hcnt0)
  have hD := x86EnvAgrees_lookup_gpr hag hDst; have hC := x86EnvAgrees_lookup_gpr hag hRcx; have h1 := x86EnvAgrees_lookup hag hCf; have h6 := x86EnvAgrees_lookup hag hOf
  let env' : List Val := [.bool rb.rflags.of, .bool false, .bool rb.rflags.cf, .bool ((rb.readReg64 dst <<< ((0#64 - 1#64).toNat % 64)).slt 0#64), .int .w64 (rb.readReg64 dst <<< ((0#64 - 1#64).toNat % 64)), .int .w64 (0#64 - 1#64), .int .w64 (rb.readReg64 dst), .int .w64 1#64, .bool true, .int .w64 0#64, .int .w64 0#64, .int .w64 63#64] ++ env
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))) (reaches_lift_det (env' := env') (X86.step_shl64_reg_cl_zero (cfg := ctx.runCfg) hext hpos hle15 hdec hcnt0) ?_ rfl)
  · simp only [shl64ClOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hD, hC, h1, h6, x86LocEnv, envGet_cons_zero, argAt, Val.asInt, Val.asBool, evalBinOp, evalCmpPred, BinOp.isDiv, Bool.false_eq_true, hCnt, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, ↓reduceIte, beq_self_eq_true, BitVec.toNat_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero]
    rw [ctx.hLogic]; simp only [x86Ipm_sepForall, x86Ipm_sepImp, x86Ipm_pure]; exact undef1_elim (v := .bool false) rfl
  · refine x86EnvAgrees_setLocs _ (fun l v hm => ?_) (fun l v hl _ => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · simp only [killLocsMap] at hl; split at hl
      · cases hl
      · rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [env', List.cons_append, List.nil_append, envGet_cons_succ, hv0]

/-- **Shape 3d-nonzero (`shl dst, cl`, `(cl &&& 63) ≠ 0`)**: shifts `dst`, sets `cf` via `select .bool`, `of` via `Op.undef .bool`.
    Gated on `ctx.lm = .erased` because `shl r, cl` emits `.nonDit [cl]` in `X86.stepEffects`. -/
theorem l1_rule_shl64_cl_nonzero {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {locMap : X86LocMap} {vDst vRcx vCf vOf : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.shift .shl .Q64 (.reg dst) .cl, bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hRcx : locMap (.gpr .rcx) = some vRcx) (hCf : locMap (.flag .cf) = some vCf) (hOf : locMap (.flag .of) = some vOf) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => ((rb.readReg8 .cl).toNat &&& 63) ≠ 0) (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shl64ClLocMap locMap dst) (shl64ClOps vDst vRcx vCf vOf) := by
  have _ := hlm
  intro rb env k hcntNz; refine l1_start fun hag => ?_
  have hD := x86EnvAgrees_lookup_gpr hag hDst; have hC := x86EnvAgrees_lookup_gpr hag hRcx; have h1 := x86EnvAgrees_lookup hag hCf; have h6 := x86EnvAgrees_lookup hag hOf
  refine reaches_lift_undef (X86.step_shl64_reg_cl_nonzero (cfg := ctx.runCfg) hext hpos hle15 hdec hcntNz) fun rbF hAgEx => ?_
  have hCntNat := rcx_and_63_eq_cl rb
  have hCntLt : (rb.readReg64 .rcx &&& 63#64).toNat < 64 := by rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
  have hCntPos : 0 < (rb.readReg64 .rcx &&& 63#64).toNat := by omega
  have hIsZeroF : ((rb.readReg64 .rcx &&& 63#64) == 0#64) = false := beq_false_of_ne fun heq => hcntNz (hCntNat.symm.trans (congrArg BitVec.toNat heq))
  have hCfEq : ((rb.readReg64 dst <<< (((rb.readReg64 .rcx &&& 63#64) - 1#64).toNat % 64)).slt 0#64) = (rb.readReg64 dst).getLsbD (64 - ((rb.readReg8 .cl).toNat &&& 63)) := by
    rw [bv_slt_zero_eq_msb (w := .w64), BitVec.getLsbD_shiftLeft, BitVec.toNat_sub]
    have h1m : (2 ^ 64 - 1 + (rb.readReg64 .rcx &&& 63#64).toNat) % 2 ^ 64 = (rb.readReg64 .rcx &&& 63#64).toNat - 1 := by omega
    have hsub : (2 ^ 64 - 1 + (rb.readReg64 .rcx &&& 63#64).toNat) % 2 ^ 64 % 64 = (rb.readReg64 .rcx &&& 63#64).toNat - 1 := by rw [h1m, Nat.mod_eq_of_lt (by omega)]
    simp only [W.bits, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 by rfl, hsub]; rw [decide_eq_true (by omega), decide_eq_false (by omega), Bool.not_false, Bool.true_and, Bool.true_and, ← hCntNat]; congr 1; omega
  have hMask : X86.opSizeMask .Q64 = BitVec.allOnes 64 := rfl; have hGe64 : ¬(((rb.readReg8 .cl).toNat &&& 63) ≥ 64) := by omega
  have hLe64 : ((rb.readReg8 .cl).toNat &&& 63) ≤ 64 := by omega
  have hMod : (rb.readReg64 .rcx &&& 63#64).toNat % 64 = (rb.readReg8 .cl).toNat &&& 63 := by rw [Nat.mod_eq_of_lt hCntLt, hCntNat]
  rcases hAgEx with ⟨hr, hxm, ⟨hcf, _, _, _, _, _, hdf⟩, _, hvh⟩; let cnt := rb.readReg64 .rcx &&& 63#64
  let env' : List Val := [.bool rbF.rflags.of, .bool rbF.rflags.of, .bool ((rb.readReg64 dst <<< ((cnt - 1#64).toNat % 64)).slt 0#64), .bool ((rb.readReg64 dst <<< ((cnt - 1#64).toNat % 64)).slt 0#64), .int .w64 (rb.readReg64 dst <<< ((cnt - 1#64).toNat % 64)), .int .w64 (cnt - 1#64), .int .w64 (rb.readReg64 dst <<< (cnt.toNat % 64)), .int .w64 1#64, .bool false, .int .w64 0#64, .int .w64 cnt, .int .w64 63#64] ++ env
  refine ⟨env', ?_, ?_, rfl⟩
  · simp only [shl64ClOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hD, hC, h1, h6, x86LocEnv, envGet_cons_zero, argAt, Val.asInt, Val.asBool, evalBinOp, evalCmpPred, BinOp.isDiv, hIsZeroF, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    rw [ctx.hLogic]; simp only [x86Ipm_sepForall, x86Ipm_sepImp, x86Ipm_pure]
    refine X86.Entails.trans (undef1_elim (v := .bool rbF.rflags.of) rfl) ?_; simp only [Val.ty, ↓reduceIte]; exact X86.Entails.refl _
  · refine x86EnvAgrees_setLocs _ (fun l v hm => ?_) (fun l v hl hnot => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [env', cnt, envGet, List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, x86LocEnv, X86Regs.readReg64, (hr dst (by simp)).symm, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_same, hGe64, ↓reduceIte]; rw [show (rb.regs.get .rcx &&& 63#64).toNat % 64 = (rb.readReg8 .cl).toNat &&& 63 from hMod, hMask, BitVec.and_allOnes]
      · simp only [env', cnt, envGet, List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, x86LocEnv, (hcf (by simp [hGe64])).symm, X86Regs.setRFlags, hLe64, ↓reduceIte]; exact congrArg Val.bool hCfEq
      · rfl
    · simp only [killLocsMap] at hl; split at hl
      · cases hl
      · rename_i hnk; rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [env', List.cons_append, List.nil_append, envGet_cons_succ, hv0]
        cases l with
        | gpr r => simp [x86LocEnv, X86Regs.readReg64, (hr r (by simp)).symm, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ (fun h : r = dst => hnot 6 (by subst h; simp))]
        | xmm x => simp [x86LocEnv, X86Regs.readXmm, hxm, X86Regs.setRFlags, X86Regs.writeReg64]
        | ymmHi x => simp [x86LocEnv, X86Regs.readYmmHi, hvh, X86Regs.setRFlags, X86Regs.writeReg64]
        | flag f => cases f with | df => simp [x86LocEnv, hdf.symm, X86Regs.setRFlags] | cf => exact absurd (by simp) (hnot 2) | of => exact absurd (by simp) (hnot 0) | _ => simp at hnk

/-! ## 4. Shape 4: Self-Looping String Op (`rep movsq`) -/

/-- **Shape 4a (`rep movsq`, `rcx = 0`)**: exits immediately to `pc + 3`.
    Gated on `ctx.lm = .erased` because `rep movsq` emits `.nonDit [0, dfBit]` even on zero-trip exit. -/
theorem l1_rule_rep_movsq_zero {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} (hext : ctx.runCfg.prog.externAt? pc = none) :
    X86L1StepSimG ctx (X86.codeAt pc X86.repMovsqBytes) pc (fun rb _ => rb.readReg64 .rcx = 0#64) (fun pc' _ _ => pc' = pc + 3#64) locMap locMap [] :=
  let _ := hlm; fun _ _ _ hrcx => l1_start fun hag => reaches_lift_det (X86.step_rep_movsq_zero (cfg := ctx.runCfg) hext hrcx) hag rfl

@[expose] def repMovsqStepOps (vRsi vRdi vRcx : VarId) : List Op :=
  [.load .w64 vRsi, .store .w64 (vRdi + 1) 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRsi + 2, 0], .pure (.bin .add .w64) [vRdi + 3, 1], .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [vRcx + 5, 0]]
@[expose] def repMovsqStepLocMap (locMap : X86LocMap) : X86LocMap :=
  setLocsMap (shiftLocMap 6 locMap) [(.gpr .rsi, 3), (.gpr .rdi, 2), (.gpr .rcx, 0)]

/-- **Shape 4b (`rep movsq`, non-zero step)**: 1-block self-loop copying 8B (`[rsi] → [rdi]`, `rsi/rdi += 8`, `rcx -= 1`, back-edge to `pc`).
    Gated on `ctx.lm = .erased` because `rep movsq` emits `.nonDit [rcx, dfBit, val]` in `X86.stepEffects`. -/
theorem l1_rule_rep_movsq_step {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {locMap : X86LocMap} {vRsi vRdi vRcx : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hRsi : locMap (.gpr .rsi) = some vRsi) (hRdi : locMap (.gpr .rdi) = some vRdi) (hRcx : locMap (.gpr .rcx) = some vRcx)
    (rb : X86Regs) (env : List Val) (q : Dfrac) (val oldDst : BitVec 64) (k : List Val → X86.SepProp) (F : X86.SepProp) (hdf : rb.rflags.df = false) (hrcx : rb.readReg64 .rcx ≠ 0#64) :
    let rsi := rb.readReg64 .rsi; let rdi := rb.readReg64 .rdi; let rcx' := rb.readReg64 .rcx - 1#64; let nextPc := if rcx' == 0#64 then pc + 3#64 else pc
    let env' : List Val := [.int .w64 rcx', .int .w64 1#64, .int .w64 (rdi + 8#64), .int .w64 (rsi + 8#64), .int .w64 8#64, .int .w64 val] ++ env
    X86.Reaches ctx.runCfg pc (X86.codeAt pc X86.repMovsqBytes ∗ x86StateRel A ctx.lm locMap env rb (X86.ptsToU64 rsi q val ∗ X86.ptsToU64 rdi .full oldDst) F)
      (fun pc' => X86.codeAt pc X86.repMovsqBytes ∗ ∃ₛ rb' : X86Regs, ⌜pc' = nextPc⌝ ∗ x86StateRel A ctx.lm (repMovsqStepLocMap locMap) env' rb' (X86.ptsToU64 rsi q val ∗ X86.ptsToU64 rdi .full val) F) ∧
    (x86EnvAgrees locMap env rb → (A.emitLeak ctx.lm (.memRead rsi .w64) ∗ A.emitLeak ctx.lm (.memWrite rdi .w64) ∗ X86.ptsToU64 rsi q val ∗ X86.ptsToU64 rdi .full oldDst ∗ ((X86.ptsToU64 rsi q val ∗ X86.ptsToU64 rdi .full val) -∗ k env')) ⊢ wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (repMovsqStepOps vRsi vRdi vRcx) env k) := by
  have _ := hlm
  intro rsi rdi rcx' nextPc env'; constructor
  · dsimp only [env']
    refine reaches_lift_stateRel (X86.step_rep_movsq_step (cfg := ctx.runCfg) (rb := rb) (q := q) (val := val) (oldDst := oldDst) hext hdf hrcx)
      fun hag => x86EnvAgrees_update hag (xs := [.int .w64 rcx', .int .w64 1#64, .int .w64 (rdi + 8#64), .int .w64 (rsi + 8#64), .int .w64 8#64, .int .w64 val]) (fun l v hm => ?_) (fun l hnot _ => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · cases l with
      | gpr r => cases r with | rsi => exact absurd (by simp) (hnot 3) | rdi => exact absurd (by simp) (hnot 2) | rcx => exact absurd (by simp) (hnot 0) | _ => rfl
      | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl
  · intro hag; have hS := x86EnvAgrees_lookup_gpr hag hRsi; have hD := x86EnvAgrees_lookup_gpr hag hRdi; have hC := x86EnvAgrees_lookup_gpr hag hRcx
    simp only [repMovsqStepOps, wpOps, wpOp_store_eq ctx]
    refine X86.Entails.trans ?_ (wpOp_load_intro ctx _ _ _ _)
    simp only [wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hS, hD, hC, envGet_cons_zero, argAt, Val.asInt, Val.as64, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
    change (A.emitLeak ctx.lm (.memRead rsi .w64) ∗ A.emitLeak ctx.lm (.memWrite rdi .w64) ∗ X86.ptsTo rsi q (AsmCore.leBytes64 val) ∗ X86.ptsTo rdi .full (AsmCore.leBytes64 oldDst) ∗ ((X86.ptsTo rsi q (AsmCore.leBytes64 val) ∗ X86.ptsTo rdi .full (AsmCore.leBytes64 val)) -∗ k env')) ⊢
      (A.emitLeak ctx.lm (.memRead rsi .w64) ∗ ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = 8⌝ ∗ X86.ptsTo rsi dq memBs ∗ (X86.ptsTo rsi dq memBs -∗ A.emitLeak ctx.lm (.memWrite rdi .w64) ∗ |==> (wpWritable x86IpmLogic rdi 8 ∗ (X86.ptsTo rdi .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE memBs 0)) -∗ k _)))) ∨ₛ _))
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans ?_ (X86.sepOr_intro_left _ _)
    refine X86.Entails.trans (X86.Entails.trans ?_ (X86.sepExists_intro (fun memBs : List (BitVec 8) => ⌜memBs.length = 8⌝ ∗ X86.ptsTo rsi q memBs ∗ _) (AsmCore.leBytes64 val))) (X86.sepExists_intro (fun dq : Dfrac => ∃ₛ memBs : List (BitVec 8), ⌜memBs.length = 8⌝ ∗ X86.ptsTo rsi dq memBs ∗ _) q)
    refine X86.pure_sepConj_intro_left rfl ?_; simp only [Val.decodeLE, word64OfBytesLE_leBytes64]
    exact X86.Entails.trans (Q := X86.ptsTo rsi q (AsmCore.leBytes64 val) ∗ (A.emitLeak ctx.lm (.memWrite rdi .w64) ∗ X86.ptsTo rdi .full (AsmCore.leBytes64 oldDst) ∗ ((X86.ptsTo rsi q (AsmCore.leBytes64 val) ∗ X86.ptsTo rdi .full (AsmCore.leBytes64 val)) -∗ k env'))) (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepImp_intro (X86.Entails.trans (Q := A.emitLeak ctx.lm (.memWrite rdi .w64) ∗ (X86.ptsTo rdi .full (AsmCore.leBytes64 oldDst) ∗ (X86.ptsTo rsi q (AsmCore.leBytes64 val) ∗ ((X86.ptsTo rsi q (AsmCore.leBytes64 val) ∗ X86.ptsTo rdi .full (AsmCore.leBytes64 val)) -∗ k env')))) (by sep_perm)
        (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_mono (wpWritable_of_ptsTo rdi _ 8 rfl) (X86.sepImp_intro (X86.Entails.trans (Q := ((X86.ptsTo rsi q (AsmCore.leBytes64 val) ∗ X86.ptsTo rdi .full (AsmCore.leBytes64 val)) -∗ k env') ∗ (X86.ptsTo rsi q (AsmCore.leBytes64 val) ∗ X86.ptsTo rdi .full (AsmCore.leBytes64 val))) (by sep_perm) (X86.sepImp_mp _ _)))) (X86.bupd_intro _))))))

/-! ## 5. Shape 5: Implicit-Stack `push` / `pop` / `call` / `ret` -/

/-- **Shape 5a (`push reg64`)**: decrements `rsp -= 8` and stores `src` at `[rsp - 8]`. -/
theorem l1_rule_push_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {src : Reg64} {locMap : X86LocMap} {vRsp vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.push .Q64 (.reg src), bs.length)) (hRsp : locMap (.gpr .rsp) = some vRsp) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 2 locMap) (.gpr .rsp) 0) [.pure (.const .w64 8#64) [], .pure (.bin .sub .w64) [vRsp + 1, 0], .store .w64 0 (vSrc + 2)] := by
  intro rb env k _; refine l1_start fun hag => ?_; have hR := x86EnvAgrees_lookup_gpr hag hRsp; have hS := x86EnvAgrees_lookup_gpr hag hSrc
  simp only [wpOps, wpOp_store_eq ctx]
  simp only [wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hR, hS, envGet_cons_zero, argAt, Val.asInt, Val.as64, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  exact reaches_lift_store (X86.step_push_reg64 (cfg := ctx.runCfg) hext hpos hle15 hdec) (agrees_writeRsp (xs := [.int .w64 _, .int .w64 _]) hag rfl) rfl

/-- **Shape 5b (`pop reg64`)**: loads 64-bit word from `[rsp]` into `dst` and increments `rsp += 8`. -/
theorem l1_rule_pop_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {locMap : X86LocMap} {vRsp : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.pop .Q64 (.reg dst), bs.length)) (hRsp : locMap (.gpr .rsp) = some vRsp) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocsMap (shiftLocMap 3 locMap) [(.gpr .rsp, 0), (.gpr dst, 2)]) [.load .w64 vRsp, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRsp + 2, 0]] := by
  intro rb env k _; refine l1_start fun hag => ?_; have hR := x86EnvAgrees_lookup_gpr hag hRsp
  simp only [wpOps]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (wpOp_load_elim ctx _ _ _ _)))) ?_
  simp only [wpOp, hR, Val.as64]
  refine reaches_lift_load fun dq memBs hlen => ?_; let v := AsmCore.word64OfBytesLE memBs 0; have hBytes : memBs = AsmCore.leBytes64 v := (leBytes64_word64OfBytesLE hlen).symm
  refine ⟨pc + BitVec.ofNat 64 bs.length, (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 dst v, [.int .w64 (rb.readReg64 .rsp + 8#64), .int .w64 8#64, .int .w64 v] ++ env, ?_, ?_, ?_, rfl⟩
  · rw [hBytes]; exact X86.step_pop_reg64 (cfg := ctx.runCfg) (q := dq) (v := v) hext hpos hle15 hdec
  · simp only [evalCorePureOp, envGetList, envGet_cons_succ, hR, envGet_cons_zero, argAt, Val.asInt, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, Val.decodeLE, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, v]; exact X86.Entails.refl _
  · intro l w hl; simp only [setLocsMap, List.foldl_cons, List.foldl_nil, setLocMap] at hl; split at hl
    · rename_i heq; subst heq; injection hl with hw; subst hw; simp [envGet, x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_same]
    · rename_i hnd; split at hl
      · rename_i hsp; subst hsp; injection hl with hw; subst hw; simp [envGet, x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_ne _ (fun h => hnd (congrArg X86Loc.gpr h)), regFile_get_set_same]
      · rename_i hns; rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [List.cons_append, List.nil_append, envGet_cons_succ, hv0]
        cases l with | gpr r => simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, regFile_get_set_ne _ (fun h => hnd (congrArg X86Loc.gpr h)), regFile_get_set_ne _ (fun h => hns (congrArg X86Loc.gpr h))] | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl

/-- **Shape 5c (`call rel`)**: pushes `pc + bs.length` to implicit return slot `[rsp - 8]` (`callerReturnSlot = true`) and jumps to `nextRip + disp`. -/
theorem l1_rule_call_rel {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc disp : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap} {vRsp : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.callRel disp, bs.length)) (hRsp : locMap (.gpr .rsp) = some vRsp) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = nextRip + disp) locMap (setLocMap (shiftLocMap 3 locMap) (.gpr .rsp) 1) [.pure (.const .w64 8#64) [], .pure (.bin .sub .w64) [vRsp + 1, 0], .pure (.const .w64 nextRip) [], .store .w64 1 0] := by
  intro nextRip rb env k _; refine l1_start fun hag => ?_; have hR := x86EnvAgrees_lookup_gpr hag hRsp
  simp only [wpOps, wpOp_store_eq ctx]
  simp only [wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hR, envGet_cons_zero, argAt, Val.asInt, Val.as64, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  exact reaches_lift_store (X86.step_call_rel (cfg := ctx.runCfg) hext hpos hle15 hdec) (agrees_writeRsp (xs := [.int .w64 _, .int .w64 _, .int .w64 _]) hag rfl) rfl

/-- **Shape 5d (`ret`)**: loads return address from `[rsp]`, increments `rsp += 8`, and jumps to it. -/
theorem l1_rule_ret {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {locMap : X86LocMap} {vRsp : VarId} (hext : ctx.runCfg.prog.externAt? pc = none) (hRsp : locMap (.gpr .rsp) = some vRsp) :
    X86L1StepSim ctx (X86.codeAt pc [0xC3#8]) pc (fun pc' _ env' => pc' = (envGet env' 2).as64) locMap (setLocMap (shiftLocMap 3 locMap) (.gpr .rsp) 0) [.load .w64 vRsp, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRsp + 2, 0]] := by
  intro rb env k _; refine l1_start fun hag => ?_; have hR := x86EnvAgrees_lookup_gpr hag hRsp
  simp only [wpOps]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (wpOp_load_elim ctx _ _ _ _)))) ?_
  simp only [wpOp, hR, Val.as64]
  refine reaches_lift_load fun dq memBs hlen => ?_; let retAddr := AsmCore.word64OfBytesLE memBs 0; have hBytes : memBs = AsmCore.leBytes64 retAddr := (leBytes64_word64OfBytesLE hlen).symm
  refine ⟨retAddr, rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64), .int .w64 (rb.readReg64 .rsp + 8#64) :: .int .w64 8#64 :: .int .w64 retAddr :: env, ?_, ?_, agrees_writeRsp (xs := [.int .w64 _, .int .w64 _, .int .w64 _]) hag rfl, rfl⟩
  · rw [hBytes]; exact X86.step_ret (cfg := ctx.runCfg) (retAddr := retAddr) (q := dq) hext
  · simp only [evalCorePureOp, envGetList, envGet_cons_succ, hR, envGet_cons_zero, argAt, Val.asInt, evalBinOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, Val.decodeLE, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, retAddr]; exact X86.Entails.refl _

/-! ## 6. Shape 6: Guarded 128-by-64 Division (`div rcx`) -/

@[expose] def divReg64Ops (vRdx vRax vSrc : VarId) : List Op :=
  [.pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [vSrc + 1, 0], .assert 0, .pure (.cmp .ult .w64) [vRdx + 2, vSrc + 2], .assert 0, .pure (.bin .udiv .w64) [vRax + 3, vSrc + 3], .undef (.int .w64), .undef (.int .w64), .undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool]
@[expose] def divReg64LocMap (locMap : X86LocMap) : X86LocMap :=
  setLocsMap (shiftLocMap 12 locMap) [(.gpr .rax, 7), (.gpr .rdx, 6), (.flag .cf, 5), (.flag .pf, 4), (.flag .af, 3), (.flag .zf, 2), (.flag .sf, 1), (.flag .of, 0)]

/-- **Shape 6 (`div src`, 128÷64)**: `Op.assert` discharges `#DE` (`src ≠ 0`, `rdx <u src`), tracks
    `rax`/`rdx` + all-undef flags. Gated on `ctx.lm = .erased` because `divReg64Ops` uses 64-bit
    `.udiv` (hardcoding `RDX = 0#64` in `.divOp`), whereas `X86.stepEffects` exposes `s.readReg64 .rdx`. -/
theorem l1_rule_div_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {src : Reg64} {locMap : X86LocMap} {vRdx vRax vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.mulDiv .div .Q64 (.reg src), bs.length))
    (hRdx : locMap (.gpr .rdx) = some vRdx) (hRax : locMap (.gpr .rax) = some vRax) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' rb' env' => pc' = pc + BitVec.ofNat 64 bs.length ∧ (envGet env' 7).as64 = rb'.readReg64 .rax ∧ (envGet env' 6).as64 = rb'.readReg64 .rdx) locMap (divReg64LocMap locMap) (divReg64Ops vRdx vRax vSrc) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_; have hD := x86EnvAgrees_lookup_gpr hag hRdx; have hA := x86EnvAgrees_lookup_gpr hag hRax; have hS := x86EnvAgrees_lookup_gpr hag hSrc
  simp only [divReg64Ops, wpOps, wpOp_udiv_eq ctx]
  simp only [wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hD, hA, hS, envGet_cons_zero, argAt, Val.asInt, Val.asBool, evalCmpPred, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]; rw [ctx.hLogic]
  simp only [x86Ipm_sepConj, x86Ipm_pure, x86Ipm_sepForall, x86Ipm_sepImp]
  refine reaches_l1_assert fun hneB => reaches_l1_assert fun hult => ?_
  have hne0 : rb.readReg64 src ≠ 0#64 := by simpa [bne_iff_ne] using hneB
  have hnoOvf := div128_noOvf_of_ult (rb.readReg64 .rdx) (rb.readReg64 .rax) (rb.readReg64 src) hne0 hult
  refine reaches_lift_undef (X86.step_div_reg64_ok (cfg := ctx.runCfg) hext hpos hle15 hdec hne0 hnoOvf) fun rbF hAgEx => ?_
  let env' : List Val := [.bool rbF.rflags.of, .bool rbF.rflags.sf, .bool rbF.rflags.zf, .bool rbF.rflags.af, .bool rbF.rflags.pf, .bool rbF.rflags.cf, .int .w64 (rbF.readReg64 .rdx), .int .w64 (rbF.readReg64 .rax), .int .w64 (evalBinOp .udiv .w64 (rb.readReg64 .rax) (rb.readReg64 src)), .bool ((rb.readReg64 .rdx).ult (rb.readReg64 src)), .bool (rb.readReg64 src != 0#64), .int .w64 0#64] ++ env
  refine ⟨env', ?_, ?_, ⟨rfl, rfl, rfl⟩⟩
  · exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (undef2_elim (v1 := .int .w64 (rbF.readReg64 .rax)) (v2 := .int .w64 (rbF.readReg64 .rdx)) rfl rfl) (X86.Entails.trans (undef2_elim (v1 := .bool rbF.rflags.cf) (v2 := .bool rbF.rflags.pf) rfl rfl) (X86.Entails.trans (undef2_elim (v1 := .bool rbF.rflags.af) (v2 := .bool rbF.rflags.zf) rfl rfl) (undef2_elim (v1 := .bool rbF.rflags.sf) (v2 := .bool rbF.rflags.of) rfl rfl))))
  · rcases hAgEx with ⟨hr, hxm, ⟨_, _, _, _, _, _, hdf⟩, _, hvh⟩
    refine x86EnvAgrees_setLocs _ (fun l v hm => ?_) (fun l v hl hnot => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [env', List.cons_append, List.nil_append, envGet_cons_succ, hv0]
      cases l with
      | gpr r => have hrf := (hr r (by simp)).symm; cases r with | rax => exact absurd (by simp) (hnot 7) | rdx => exact absurd (by simp) (hnot 6) | _ => simp only [x86LocEnv, X86Regs.readReg64, hrf, X86Regs.writeReg64]; rfl
      | xmm x => simp [x86LocEnv, X86Regs.readXmm, hxm, X86Regs.writeReg64]
      | ymmHi x => simp [x86LocEnv, X86Regs.readYmmHi, hvh, X86Regs.writeReg64]
      | flag f => cases f with | df => simp [x86LocEnv, hdf.symm, X86Regs.writeReg64] | cf => exact absurd (by simp) (hnot 5) | pf => exact absurd (by simp) (hnot 4) | af => exact absurd (by simp) (hnot 3) | zf => exact absurd (by simp) (hnot 2) | sf => exact absurd (by simp) (hnot 1) | of => exact absurd (by simp) (hnot 0)

/-! ## 7. Shape 7: Aligned 128-Bit SSE `movaps` / `movdqa` Load & Store -/

@[expose] def sseAlignOps (disp : BitVec 64) (vBase : VarId) : List Op :=
  [.pure (.const .w64 disp) [], .pure (.bin .add .w64) [vBase + 1, 0], .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .assert 0]

/-- **Shape 7a (`movaps`/`movdqa dst, [base + disp]`)**: `Op.assert ((addr &&& 15) == 0)` → `Op.load .w128`. -/
theorem l1_rule_sse_load128_aligned {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc disp : BitVec 64} {bs : List (BitVec 8)} {kind : SseMoveKind} {dst : XmmReg} {base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.sseMove128 kind (.xmm dst) (.mem (baseDispAddr base disp)), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 7 locMap) (.xmm dst) 0) (sseAlignOps disp vBase ++ [.load .w128 4]) := by
  intro rb env k _; refine l1_start fun hag => ?_; have hB := x86EnvAgrees_lookup_gpr hag hBase
  simp only [sseAlignOps, List.cons_append, List.nil_append, wpOps]
  simp only [wpOp_pure_eq, wpOp_assert_eq, evalCorePureOp, envGetList, List.map, envGet_cons_succ, envGet_cons_zero, hB, argAt, Val.asInt, Val.asBool, evalBinOp, evalCmpPred, ↓reduceDIte]; rw [ctx.hLogic]
  simp only [x86Ipm_sepConj, x86Ipm_pure]; refine reaches_l1_assert fun hAlB => ?_
  have halign : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64 := by simpa [beq_iff_eq] using hAlB
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (wpOp_load_elim ctx _ _ _ _)))) ?_
  simp only [envGet_cons_zero, envGet_cons_succ, Val.as64]
  refine reaches_lift_load fun dq memBs hlen => ?_; let v := AsmCore.word128OfBytesLE memBs 0; have hBytes : memBs = AsmCore.leBytes128 v := (leBytes128_word128OfBytesLE hlen).symm
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeXmm dst v, _, ?_, X86.Entails.refl _, ?_, rfl⟩
  · rw [hBytes]; exact X86.step_sse_load128_aligned (cfg := ctx.runCfg) (q := dq) (v := v) hext hpos hle15 hdec halign
  · intro l w hl; simp only [setLocMap] at hl; split at hl
    · rename_i heq; subst heq; injection hl with hw; subst hw; simp [envGet, Val.decodeLE, x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmm_get_set_same, v]
    · rename_i hne; rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [envGet_cons_succ, hv0]
      cases l with | xmm x => simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmm_get_set_ne _ (fun h => hne (congrArg X86Loc.xmm h))] | gpr _ | ymmHi _ => rfl | flag f => cases f <;> rfl

/-- **Shape 7b (`movaps`/`movdqa [base + disp], src`)**: `Op.assert ((addr &&& 15) == 0)` → `Op.store .w128`. -/
theorem l1_rule_sse_store128_aligned {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc disp : BitVec 64} {bs : List (BitVec 8)} {kind : SseMoveKind} {base : Reg64} {src : XmmReg} {locMap : X86LocMap} {vBase vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.sseMove128 kind (.mem (baseDispAddr base disp)) (.xmm src), bs.length)) (hBase : locMap (.gpr base) = some vBase) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shiftLocMap 6 locMap) (sseAlignOps disp vBase ++ [.store .w128 4 (vSrc + 6)]) := by
  intro rb env k _; refine l1_start fun hag => ?_; have hB := x86EnvAgrees_lookup_gpr hag hBase; have hS := x86EnvAgrees_lookup_xmm hag hSrc
  simp only [sseAlignOps, List.cons_append, List.nil_append, wpOps, wpOp_store_eq ctx]
  simp only [wpOp, evalCorePureOp, envGetList, envGet_cons_succ, hB, hS, envGet_cons_zero, argAt, Val.asInt, Val.as64, Val.asBool, evalBinOp, evalCmpPred, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]; rw [ctx.hLogic]
  simp only [x86Ipm_sepConj, x86Ipm_pure]; refine reaches_l1_assert fun hAlB => ?_
  have halign : ((rb.readReg64 base + disp) &&& 0xf#64) = 0#64 := by simpa [beq_iff_eq] using hAlB
  refine reaches_lift_store (X86.step_sse_store128_aligned_uninit (cfg := ctx.runCfg) hext hpos hle15 hdec halign) ?_ rfl
  intro l v hl; rcases envGet_shift_cons hag hl with ⟨v0, rfl, hv0⟩; simp only [envGet_cons_succ, hv0]

/-! ## 8. Shape 8: 6-Argument `syscall` Killing `rcx` & `r11` -/

@[expose] def syscall6LocMap (locMap : X86LocMap) : X86LocMap := setLocsMap (shiftLocMap 3 locMap) [(.gpr .rax, 2), (.gpr .rcx, 1), (.gpr .r11, 0)]

private theorem reaches_lift_syscall {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs} {ret : BitVec 64}
    {locMap' : X86LocMap} {env : List Val} {k : List Val → X86.SepProp}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    (hstep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.Reaches.afterSyscallRegsOwn rb ret))
    (hag : ∀ rcx' r11' : BitVec 64,
      x86EnvAgrees locMap' ([.int .w64 r11', .int .w64 rcx', .int .w64 ret] ++ env)
        (X86.Reaches.afterSyscallRegs rb rcx' r11' ret))
    (hpc : ∀ rcx' r11' : BitVec 64,
      pcPost nextPc (X86.Reaches.afterSyscallRegs rb rcx' r11' ret)
        ([.int .w64 r11', .int .w64 rcx', .int .w64 ret] ++ env)) :
    X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
      (∀ₛ x1 : Val, ⌜x1.ty = .int .w64⌝ -∗ ∀ₛ x2 : Val, ⌜x2.ty = .int .w64⌝ -∗
        k (x2 :: x1 :: .int .w64 ret :: env)))
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
        ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := by
  have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) := X86.extract_pers (X86.Entails.refl _)
  refine X86.Reaches.conseq (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun pc' => ?_)
    (X86.Reaches.frame (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗
      (∀ₛ x1 : Val, ⌜x1.ty = .int .w64⌝ -∗ ∀ₛ x2 : Val, ⌜x2.ty = .int .w64⌝ -∗
        k (x2 :: x1 :: .int .w64 ret :: env))) hstep)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.pure_sepConj_elim_left fun hpc' => ?_)
  subst hpc'
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun r11' => ?_
  refine X86.Entails.trans (Q := X86.codeAt pc bs ∗ X86.regsOwn (X86.Reaches.afterSyscallRegs rb rcx' r11' ret) ∗
      A.ditInv ctx.lm ∗ (∀ₛ x1 : Val, ⌜x1.ty = .int .w64⌝ -∗ ∀ₛ x2 : Val, ⌜x2.ty = .int .w64⌝ -∗
        k (x2 :: x1 :: .int .w64 ret :: env))) (by sep_perm) ?_
  exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (undef2_elim (v1 := .int .w64 rcx') (v2 := .int .w64 r11') rfl rfl))))
    (l1_pack_post (hag rcx' r11') (hpc rcx' r11'))

/-- **Shape 8 (`syscall`, 6-arg)**: `Op.syscall` → `rax` + `Op.undef` kills of `rcx` & `r11` over
    `x86V4Arch` in `.erased` mode (in `.traced` mode `x86V4Arch.wpSyscall` fails closed). -/
theorem l1_rule_syscall_6arg (ctx : X86L1Ctx x86V4Arch) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {h : AsmCore.SyscallHandler} {ret : BitVec 64} {locMap : X86LocMap} {vRax vRdi vRsi vRdx vR10 vR8 vR9 : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hRax : locMap (.gpr .rax) = some vRax)
    (hsvc : ∀ rb (s : X86.State), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → ∀ sRaw : X86.State, ctx.runCfg.prog.svc (X86.syscallPreState 2 s) sRaw ↔ sRaw = X86.liftHandler h (X86.syscallPreState 2 s))
    (hret : ∀ rb (s : X86.State), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → h X86.x86Abi (AsmCore.SyscallArgs.mk (rb.readReg64 .rdi) (rb.readReg64 .rsi) (rb.readReg64 .rdx) (rb.readReg64 .r10) (rb.readReg64 .r8) (rb.readReg64 .r9) (rb.readReg64 .rsp)) s.mem s.os = AsmCore.SyscallResult.retVal s.mem s.os ret) :
    X86L1StepSimG ctx (X86.codeAt pc X86.Reaches.syscallBytes) pc (fun rb _ => ∀ sc, x86SyscallContract.whitelist (rb.readReg64 .rax) = some sc → sc.isExiting = false)
      (fun pc' _ _ => pc' = pc + 2#64) locMap (syscall6LocMap locMap) [.syscall vRax [vRdi, vRsi, vRdx, vR10, vR8, vR9], .undef (.int .w64), .undef (.int .w64)] := by
  intro rb env k hNE; refine l1_start fun hag => ?_; have hA := x86EnvAgrees_lookup_gpr hag hRax
  cases hWl : x86SyscallContract.whitelist (rb.readReg64 .rax) with
  | none =>
      refine X86.Reaches.mono_pre (P' := ⌜False⌝)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _) ?_))) X86.Reaches.false_left
      rw [hlm]; simp only [wpOps, wpOp, x86V4Arch, x86V4ArchWith, hA, Val.as64, hWl]
      exact X86.sepConj_elim_right _ _
  | some sc =>
      have hStep := X86.step_syscall_6arg_ret (cfg := ctx.runCfg) (h := h) (ret := ret) hext (hsvc rb) (hret rb)
      refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))
        (reaches_lift_syscall (ctx := ctx) (env := env) hStep (fun rcx' r11' => ?_) (fun _ _ => rfl))
      · rw [hlm]; simp only [wpOps, wpOp, x86V4Arch, x86V4ArchWith, hA, Val.as64, hWl, hNE sc hWl, Bool.false_eq_true, ↓reduceIte]
        exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepForall_elim _ ret)
      · refine x86EnvAgrees_update hag (xs := [.int .w64 r11', .int .w64 rcx', .int .w64 ret]) (fun l v hm => ?_) (fun l hnot _ => ?_)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · cases l with
          | gpr r => cases r with | rax => exact absurd (by simp) (hnot 2) | rcx => exact absurd (by simp) (hnot 1) | r11 => exact absurd (by simp) (hnot 0) | _ => rfl
          | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl

/-! ## 9. Raw Islands & CT Discipline (`pxor` `.ditSafe` vs `addsd` `.varTime`) -/

/-- **Raw Island `.ditSafe` (`pxor xmm, xmm`)**: lifts into `Op.isaRaw rawPxor` over real CPS
    `x86V4Arch` with zero leakage in both `.erased` and `.traced` modes. -/
theorem l1_rule_pxor_ditSafe (ctx : X86L1Ctx x86V4Arch) {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : XmmReg} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : X86.decode bs = some (.sseBitwise .pxor dst (.xmm src), bs.length)) (hDst : locMap (.xmm dst) = some vDst) (hSrc : locMap (.xmm src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (pushBindLoc locMap (.xmm dst)) [.isaRaw rawPxor [vDst, vSrc]] := by
  intro rb env k _; refine l1_start fun hag => ?_; have hD := x86EnvAgrees_lookup_xmm hag hDst; have hS := x86EnvAgrees_lookup_xmm hag hSrc
  have hStep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb) (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.writeXmm dst (rb.readXmm dst ^^^ rb.readXmm src))) := by
    refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
    refine ⟨hrun, by (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseBitwise, X86.readXmmRm128, X86.EvalResult.pure, X86.CpuState.setRip, hrip]), ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply X86Regs.ext <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86Regs.ofState, X86.evalSseBitwise, X86.readXmmRm128, X86.EvalResult.pure, X86.CpuState.writeXmm, X86.CpuState.readXmm, X86.CpuState.setRip, X86Regs.writeXmm, X86Regs.readXmm, ← hrb])
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))) (reaches_lift_det (env' := .v128 (rb.readXmm dst ^^^ rb.readXmm src) :: env) hStep ?_ rfl)
  · simp only [wpOps, wpOp, x86V4Arch, x86V4ArchWith, x86IslandSpec, rawPxor, x86RawTable, x86RawRel, envGetList, List.map, hD, hS, argAt, Val.as128]
    exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.Entails.trans (X86.sepForall_elim _ [.v128 (rb.readXmm dst ^^^ rb.readXmm src)]) (X86.Entails.trans (X86.pure_sepConj_intro_left ⟨rfl, rfl⟩ (X86.Entails.refl _)) (X86.sepImp_mp_symm _ _)))
  · exact x86EnvAgrees_pushBind hag (by simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmm_get_set_same]) (fun l' hne _ => by cases l' with | gpr _ | ymmHi _ => rfl | flag f => cases f <;> rfl | xmm x => simp [x86LocEnv, X86Regs.readXmm, X86Regs.writeXmm, xmm_get_set_ne _ (fun h => hne (congrArg X86Loc.xmm h))])

/-- **Raw Island `.varTime` (`addsd xmm, xmm`)**: under `x86V4Arch` in `.traced` CT mode, `wpOp` on `Op.isaRaw rawAddsd` fails closed to `X86.pure False`. -/
theorem l1_rule_addsd_varTime_traced_fails_closed (envCtx : X86EnvCtx) (v4Cfg : X86CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop) (args : List VarId) (env : List Val) (k : List Val → X86.SepProp) :
    wpOp x86V4Arch .traced envCtx v4Cfg ab onExit (.isaRaw rawAddsd args) env k = X86.pure False := by
  simp only [wpOp, x86V4Arch, x86V4ArchWith, x86IslandSpec, rawAddsd, x86RawTable]
  exact x86EmitLeakTraced_rawVarTime _ _

end ProofLib.X86.V4
