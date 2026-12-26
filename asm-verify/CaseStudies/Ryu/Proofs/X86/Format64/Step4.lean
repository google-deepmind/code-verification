/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format64.Common
public import CaseStudies.Ryu.Proofs.Math.D2DModel

import CaseStudies.Ryu.Proofs.X86.Format64.Step3

/-!
# Step 4 (Shortest Decimal & Rounding) of `format64` (`CaseStudies.Ryu.Proofs.X86.Format64.Step4`)

Proves the common path (`blk 30..31, 37..43`) and general path (`blk 32..36, 44..48`) of Step 4,
discharging `blk 30` and `blk 32` against the `blk 49` continuation with exact `(d, k) = d2dStep4`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format64

open AsmCore AtomSep
open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Program
open CaseStudies.Ryu CaseStudies.Ryu.X86
open scoped X86.SepNotation

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, W.bits, evalBinOp,
    show (BitVec.ofNat 64 (3#8).toNat).toNat % 64 = 3 from rfl,
    show (BitVec.ofNat 64 (2#8).toNat).toNat % 64 = 2 from rfl])

/-! ## 1. x86-64 Division-by-10, Division-by-100 & Modulo Lemmas -/

private theorem x86_div10 (v : Nat) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 v).toNat * (0xcccccccccccccccd#64).toNat / 2 ^ 64) >>> 3 =
      BitVec.ofNat 64 (v / 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    show (14757395258967641293 : Nat) % 2 ^ 64 = 14757395258967641293 by omega]
  have hlt : v * 14757395258967641293 / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v / 10 < 2 ^ 64)]
  omega

private theorem x86_div100 (v : Nat) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 v >>> 2).toNat * (0x28f5c28f5c28f5c3#64).toNat / 2 ^ 64) >>> 2 =
      BitVec.ofNat 64 (v / 100) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    show (2951479051793528259 : Nat) % 2 ^ 64 = 2951479051793528259 by omega,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hlt : v / 4 * 2951479051793528259 / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v / 100 < 2 ^ 64)]
  omega

private theorem x86_rem100_u32 (v : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 (v / 100)) * 4294967196#32 +
      BitVec.truncate 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 (v % 100) := by
  have h1 : BitVec.truncate 32 (BitVec.ofNat 64 (v / 100)) = BitVec.ofNat 32 (v / 100) := by
    simp [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  have h2 : BitVec.truncate 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
    simp [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  rw [h1, h2]
  have hNeg : (4294967196#32 : BitVec 32) = 0#32 - 100#32 := by decide
  rw [hNeg, BitVec.mul_sub, BitVec.mul_zero, BitVec.zero_sub, BitVec.add_comm,
    ← BitVec.sub_eq_add_neg, show BitVec.ofNat 32 (v / 100) * 100#32 = BitVec.ofNat 32 (100 * (v / 100)) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem x86_mul10_u32 (q : Nat) :
    let x2 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 q + BitVec.ofNat 64 q))
    BitVec.truncate 32 (x2 + (x2 <<< 2)) = BitVec.ofNat 32 (10 * q) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  have hMod : ∀ a b : Nat, (a % 2 ^ 32 + b) % 2 ^ 64 % 2 ^ 32 = (a + b) % 2 ^ 32 := fun a b => by omega
  have hSh : ∀ a : Nat, a % 2 ^ 32 * 4 % 2 ^ 64 % 2 ^ 32 = (4 * a) % 2 ^ 32 := fun a => by omega
  have hAdd : (q % 2 ^ 64 + q % 2 ^ 64) % 2 ^ 64 % 2 ^ 32 = (2 * q) % 2 ^ 32 := by omega
  rw [hAdd]
  omega

private theorem x86_rem10_u32 (v : Nat) :
    let x2 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v / 10) + BitVec.ofNat 64 (v / 10)))
    BitVec.truncate 32 (BitVec.ofNat 64 v) - BitVec.truncate 32 (x2 + (x2 <<< 2)) =
      BitVec.ofNat 32 (v % 10) := by
  dsimp only
  rw [x86_mul10_u32 (v / 10)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem x86_rem10_eq0 (v : Nat) :
    let x2 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v / 10) + BitVec.ofNat 64 (v / 10)))
    (BitVec.truncate 32 (x2 + (x2 <<< 2)) == BitVec.truncate 32 (BitVec.ofNat 64 v)) = (v % 10 == 0) := by
  dsimp only
  rw [x86_mul10_u32 (v / 10)]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  constructor
  · intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hto
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

private theorem x86_rem10_u8 (v : Nat) :
    let x2 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (v / 10) + BitVec.ofNat 64 (v / 10)))
    BitVec.truncate 8 (0#32 - BitVec.truncate 32 (x2 + (x2 <<< 2))) + BitVec.truncate 8 (BitVec.ofNat 64 v) =
      BitVec.ofNat 8 (v % 10) := by
  dsimp only
  rw [x86_mul10_u32 (v / 10)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64),
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (0#32).toNat = 0 from rfl]
  omega

private theorem u64_ule_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true_eq]

private theorem u64_ugt_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalCmpPred (L2.cmpPredInvert CmpPred.ule) W.w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
      decide (b < a) := by
  simp only [L2.cmpPredInvert, evalCmpPred]
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true_eq]

private theorem u64_beq_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hto; exact hto
  · intro h; rw [h]

private theorem trunc8_trunc32 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; omega

private theorem bv_bool_and_eq (b1 b2 : Bool) :
    BitVec.ofNat 8 b1.toNat &&& BitVec.truncate 8 (if b2 = true then 1#64 else 0#64) =
      BitVec.ofNat 8 (b1 && b2).toNat := by
  cases b1 <;> cases b2 <;> rfl

private theorem bv_bool_self_and_eq0 (b : Bool) :
    (BitVec.ofNat 8 b.toNat &&& BitVec.ofNat 8 b.toNat == 0#8) = !b := by
  cases b <;> rfl

private theorem u8_self_and_eq0_ofNat (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n &&& BitVec.ofNat 8 n == 0#8) = (n == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.and_self, beq_iff_eq]
  constructor
  · intro h; have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hto; exact hto
  · intro h; rw [h]

private theorem common_up_bit (a b : Bool) (junk : BitVec 64) :
    (bvInsertBits 0 8 junk (BitVec.zeroExtend 64
      (BitVec.truncate 8 (if a = true then 1#64 else 0#64) ||| BitVec.ofNat 8 b.toNat))).toNat % 2 =
      (a || b).toNat := by
  have hT : ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64
      (BitVec.truncate 8 (if a = true then 1#64 else 0#64) ||| BitVec.ofNat 8 b.toNat))).truncate 8).toNat =
      (bvInsertBits 0 8 junk (BitVec.zeroExtend 64
        (BitVec.truncate 8 (if a = true then 1#64 else 0#64) ||| BitVec.ofNat 8 b.toNat))).toNat % 256 := by
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have hMod : ∀ x : Nat, x % 256 % 2 = x % 2 := fun x => by omega
  rw [← hMod, ← hT, bvInsertBits_0_8_truncate8_pub]
  cases a <;> cases b <;> rfl

private theorem d2dCommonLoop_unfold (vr vp vm removed : Nat) (ru : Bool) :
    d2dCommonLoop vr vp vm removed ru =
      if vp / 10 ≤ vm / 10 then (vr, vp, vm, removed, ru)
      else d2dCommonLoop (vr / 10) (vp / 10) (vm / 10) (removed + 1) (decide (5 ≤ vr % 10)) := by
  conv => lhs; unfold d2dCommonLoop
  simp only [dite_eq_ite]

private theorem d2dGeneralLoop1_unfold (vr vp vm removed lrd : Nat) (vmTz vrTz : Bool) :
    d2dGeneralLoop1 vr vp vm removed lrd vmTz vrTz =
      if vp / 10 ≤ vm / 10 then (vr, vp, vm, removed, lrd, vmTz, vrTz)
      else d2dGeneralLoop1 (vr / 10) (vp / 10) (vm / 10) (removed + 1) (vr % 10)
        (vmTz && vm % 10 == 0) (vrTz && lrd == 0) := by
  conv => lhs; unfold d2dGeneralLoop1
  simp only [dite_eq_ite]

private theorem d2dGeneralLoop2_unfold (vr vp vm removed lrd : Nat) (vrTz : Bool) :
    d2dGeneralLoop2 vr vp vm removed lrd vrTz =
      if vm % 10 ≠ 0 ∨ vm = 0 then (vr, vp, vm, removed, lrd, vrTz)
      else d2dGeneralLoop2 (vr / 10) (vp / 10) (vm / 10) (removed + 1) (vr % 10) (vrTz && lrd == 0) := by
  conv => lhs; unfold d2dGeneralLoop2
  simp only [dite_eq_ite]

private theorem div10_lt_pow10 {n k : Nat} (h : n < 10 ^ (k + 1)) : n / 10 < 10 ^ k := by
  rw [Nat.pow_succ] at h; omega

private theorem lt_pow10_20 {n : Nat} (h : n < 2 ^ 64) : n < 10 ^ 20 := by omega

private theorem u8_mod2_eq0 (m2 : Nat) :
    ((BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8) == 0#8) = (m2 % 2 == 0) := by
  have hAnd : (BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8).toNat = m2 % 2 := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64),
      BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  constructor
  · intro h; have hto := congrArg BitVec.toNat h; rw [hAnd] at hto; exact hto
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hAnd, h]; rfl

private theorem general_lrd3_u8 (vr lrd : Nat) (vrTz : Bool) (hlrd : lrd < 10) :
    let c1 : BitVec 8 := (BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 vr)) &&& 1#8) ||| 4#8
    let l1 : BitVec 32 := if (BitVec.ofNat 8 lrd != 5#8) = true then
        BitVec.zeroExtend 32 (BitVec.ofNat 8 lrd) else BitVec.zeroExtend 32 c1
    let l2 : BitVec 32 := if ((BitVec.ofNat 8 vrTz.toNat &&& 1#8) == 0#8) = true then
        BitVec.zeroExtend 32 (BitVec.ofNat 8 lrd) else l1
    BitVec.truncate 8 l2 =
      BitVec.ofNat 8 (if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd) := by
  dsimp only
  have hVrAnd : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 vr)) &&& 1#8 =
      BitVec.ofNat 8 (vr % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),
      BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 32), BitVec.toNat_and, BitVec.toNat_ofNat,
      show (1 : Nat) % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  rw [hVrAnd]
  cases vrTz
  · simp only [Bool.toNat_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show (BitVec.ofNat 8 0 &&& 1#8 == 0#8) = true from rfl]
    apply BitVec.eq_of_toNat_eq; simp
  · simp only [Bool.toNat_true, Bool.true_and,
      show (BitVec.ofNat 8 1 &&& 1#8 == 0#8) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hcases : lrd = 5 ∨ lrd ≠ 5 := Decidable.em _
    rcases hcases with rfl | hne
    · simp only [show (BitVec.ofNat 8 5 != 5#8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.true_and]
      have hpar : vr % 2 = 0 ∨ vr % 2 = 1 := by omega
      rcases hpar with hp | hp <;> rw [hp] <;> rfl
    · have hneBv : (BitVec.ofNat 8 lrd != 5#8) = true := by
        rw [bne_iff_ne]; intro heq
        have hto := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lrd < 2 ^ 8)] at hto
        exact hne hto
      have hneB : (lrd == 5) = false := Bool.eq_false_iff.mpr fun h => hne (eq_of_beq h)
      simp only [hneBv, hneB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp

private theorem general_up_bit (ab vmTz vrEqVm ge5 : Bool) (junk : BitVec 64) :
    (bvInsertBits 0 8 junk (BitVec.zeroExtend 64
      ((((BitVec.truncate 8 (if ab = true then 1#64 else 0#64) &&& BitVec.ofNat 8 vmTz.toNat) ^^^ 1#8) &&&
        BitVec.truncate 8 (if vrEqVm = true then 1#64 else 0#64)) |||
       BitVec.truncate 8 (if ge5 = true then 1#64 else 0#64)))).toNat % 2 =
      ((vrEqVm && (!ab || !vmTz)) || ge5).toNat := by
  have hMod : ∀ x : BitVec 64, x.toNat % 2 = (x.truncate 8).toNat % 2 := fun x => by
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [hMod, bvInsertBits_0_8_truncate8_pub]
  cases ab <;> cases vmTz <;> cases vrEqVm <;> cases ge5 <;> rfl

private def genAfter2 (e10 : Int) (ab vmTz1 : Bool)
    (r2 : Nat × Nat × Nat × Nat × Nat × Bool) : Nat × Int :=
  let (vr2, _, vm2, rem2, lrd2, vrTz2) := r2
  let lrd3 := if vrTz2 && lrd2 == 5 && vr2 % 2 == 0 then 4 else lrd2
  let up := (vr2 == vm2 && (!ab || !vmTz1)) || decide (5 ≤ lrd3)
  ((vr2 + up.toNat) % 2 ^ 64, e10 + rem2)

private def genAfter1 (e10 : Int) (ab : Bool)
    (r1 : Nat × Nat × Nat × Nat × Nat × Bool × Bool) : Nat × Int :=
  let (vr1, vp1, vm1, rem1, lrd1, vmTz1, vrTz1) := r1
  genAfter2 e10 ab vmTz1
    (if vmTz1 then d2dGeneralLoop2 vr1 vp1 vm1 rem1 lrd1 vrTz1
     else (vr1, vp1, vm1, rem1, lrd1, vrTz1))

public section

set_option maxRecDepth 16384 in
/-- Step 4 common path (`s.vmTz = false ∧ s.vrTz = false`, `blk 30..31, 37..43`):
    reaches `blk 49` with `(vr, removed, upReg)` yielding `d2dStep4 s (m2 % 2 == 0)`. -/
theorem step4_common_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {bufS : List (BitVec 8)} {sign : Bool}
    (m2 : Nat) (s : D2DStep3)
    (hvr : s.vr < 2 ^ 64) (hvp : s.vp < 2 ^ 64) (hvm : s.vm < 2 ^ 64)
    (hVmF : s.vmTz = false) (hVrF : s.vrTz = false)
    (hCont : ∀ (upReg junk1 junk2 : BitVec 64) (vr removed : Nat),
      vr < 2 ^ 64 → removed < 2 ^ 30 →
      (vr + upReg.toNat % 2) % 2 ^ 64 = (d2dStep4 s (m2 % 2 == 0)).1 →
      s.e10 + (removed : Int) = (d2dStep4 s (m2 % 2 == 0)).2 →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 49
          [.int .w64 upReg,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 (BitVec.ofNat 64 sign.toNat),
           .int .w64 (BitVec.ofNat 64 vr),
           .int .w64 junk1,
           .int .w64 junk2,
           .int .w64 p,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))]) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
      f64Wp runCfg pl ctx tls x p ab 30
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 (BitVec.ofNat 64 s.vr),
         .int .w64 (BitVec.ofNat 64 s.vm),
         .int .w64 (BitVec.ofNat 64 s.vp)] := by
  let P43 := X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
    f64Ro pl ∗ X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
    X86.ptsTo p .full bufS
  have hBlk43 : ∀ (vr vm removed : Nat) (ru : Bool) (junkA junk1 junk2 ruReg : BitVec 64),
      vr < 2 ^ 64 → vm < 2 ^ 64 → removed < 2 ^ 30 →
      ruReg.truncate 8 = BitVec.ofNat 8 ru.toNat →
      (vr + (vr == vm || ru).toNat) % 2 ^ 64 = (d2dStep4 s (m2 % 2 == 0)).1 →
      s.e10 + (removed : Int) = (d2dStep4 s (m2 % 2 == 0)).2 →
      P43 ⊢ f64Wp runCfg pl ctx tls x p ab 43
        [.int .w64 junkA, .int .w64 (BitVec.ofNat 64 vm),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
         .int .w64 (BitVec.ofNat 64 vr), .int .w64 ruReg,
         .int .w64 junk1, .int .w64 junk2, .int .w64 p,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))] := by
    intro vr vm removed ru junkA junk1 junk2 ruReg hvr' hvm' hrem hRu hD hK
    unfold f64Wp
    refine X86.Entails.trans (by unfold P43; sep_perm :
      P43 ⊢ (X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
        (f64Ro pl ∗ X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
         X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗ X86.ptsTo p .full bufS))) ?_
    prog_steps_block; norm_l2
    have hPerm : (X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
        (f64Ro pl ∗ X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
         X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗ X86.ptsTo p .full bufS)) ⊢
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) := by
      unfold f64Stack3; sep_perm
    refine X86.Entails.trans hPerm ?_
    rw [u64_beq_ofNat vr vm hvr' hvm', hRu]
    refine hCont _ _ _ vr removed hvr' hrem ?_ hK
    rw [common_up_bit (vr == vm) ru junkA]; exact hD
  have hLoop40 : ∀ (k : Nat) (vr vp10 vm10 removed : Nat) (ruReg : BitVec 64),
      vr < 2 ^ 64 → vp10 < 10 ^ k → vp10 < 2 ^ 64 → vm10 < vp10 → removed + k < 2 ^ 30 →
      (let r := d2dCommonLoop (vr / 10) vp10 vm10 (removed + 1) (decide (5 ≤ vr % 10))
       (r.1 + (r.1 == r.2.2.1 || r.2.2.2.2).toNat) % 2 ^ 64 = (d2dStep4 s (m2 % 2 == 0)).1 ∧
       s.e10 + (r.2.2.2.1 : Int) = (d2dStep4 s (m2 % 2 == 0)).2) →
      P43 ⊢ f64Wp runCfg pl ctx tls x p ab 40
        [.int .w64 (BitVec.ofNat 64 vm10),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 (BitVec.ofNat 64 vr),
         .int .w64 ruReg,
         .int .w64 (BitVec.ofNat 64 vp10),
         .int .w64 p,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))] := by
    intro k
    induction k with
    | zero => intro vr vp10 vm10 _ _ _ hvpK _ hlt _ _; simp at hvpK; omega
    | succ k ih =>
      intro vr vp10 vm10 removed ruReg hvr' hvpK hvp' hlt hrem ⟨hD, hK⟩
      unfold f64Wp
      prog_steps_block; norm_l2
      rw [x86_div10 vr hvr', x86_div10 vp10 hvp', x86_div10 vm10 (by omega),
        u64_ugt_ofNat (vp10 / 10) (vm10 / 10) (by omega) (by omega)]
      have hInc : BitVec.ofNat 32 removed + 1#32 = BitVec.ofNat 32 (removed + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [hInc]
      by_cases hContLoop : vm10 / 10 < vp10 / 10
      · simp only [hContLoop, decide_true, ↓reduceIte]
        rw [d2dCommonLoop_unfold] at hD hK
        simp only [show ¬(vp10 / 10 ≤ vm10 / 10) by omega, ↓reduceIte] at hD hK
        exact ih (vr / 10) (vp10 / 10) (vm10 / 10) (removed + 1) ruReg
          (by omega) (div10_lt_pow10 hvpK) (by omega) hContLoop (by omega) ⟨hD, hK⟩
      · simp only [hContLoop, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [d2dCommonLoop_unfold] at hD hK
        simp only [show vp10 / 10 ≤ vm10 / 10 by omega, ↓reduceIte] at hD hK
        prog_steps_block; norm_l2
        rw [x86_rem10_u32 vr, show BitVec.truncate 32 5#64 = 5#32 from rfl,
          u32_cmp_ge_ofNat (vr % 10) 5 (by omega) (by decide)]
        exact hBlk43 (vr / 10) vm10 (removed + 1) (decide (5 ≤ vr % 10)) _ _ _ _
          (by omega) (by omega) (by omega)
          (by rw [bvInsertBits_0_8_truncate8_pub]; cases decide (5 ≤ vr % 10) <;> rfl)
          hD hK
  have hBlk38 : ∀ (vr vp vm removed : Nat) (ru : Bool) (ruReg junkVp : BitVec 64),
      vr < 2 ^ 64 → vp < 2 ^ 64 → vm < 2 ^ 64 → removed < 2 ^ 29 →
      ruReg.truncate 8 = BitVec.ofNat 8 ru.toNat →
      (let r := d2dCommonLoop vr vp vm removed ru
       (r.1 + (r.1 == r.2.2.1 || r.2.2.2.2).toNat) % 2 ^ 64 = (d2dStep4 s (m2 % 2 == 0)).1 ∧
       s.e10 + (r.2.2.2.1 : Int) = (d2dStep4 s (m2 % 2 == 0)).2) →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 38
          [.int .w64 (BitVec.ofNat 64 vm),
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 0xcccccccccccccccd#64,
           .int .w64 (BitVec.ofNat 64 vr),
           .int .w64 ruReg,
           .int .w64 junkVp,
           .int .w64 (BitVec.ofNat 64 vp),
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))] := by
    intro vr vp vm removed ru ruReg junkVp hvr' hvp' hvm' hrem hRu ⟨hD, hK⟩
    unfold f64Wp
    prog_steps_block; norm_l2
    rw [x86_div10 vp hvp', x86_div10 vm hvm',
      u64_ule_ofNat (vp / 10) (vm / 10) (by omega) (by omega)]
    by_cases hLe : vp / 10 ≤ vm / 10
    · simp only [hLe, decide_true, ↓reduceIte]
      rw [d2dCommonLoop_unfold] at hD hK
      simp only [hLe, ↓reduceIte] at hD hK
      prog_steps
      unfold f64Stack3
      refine X86.Entails.trans (by unfold P43; sep_perm : _ ⊢ P43) ?_
      refine f64_load_slot64 (addr := ab 0 + 8#64) (v := p) (by simp [envGet]) ?_
      prog_term
      exact hBlk43 vr vm removed ru _ _ _ ruReg hvr' hvm' (by omega) hRu hD hK
    · simp only [hLe, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [d2dCommonLoop_unfold] at hD hK
      simp only [hLe, ↓reduceIte] at hD hK
      prog_steps
      unfold f64Stack3
      refine X86.Entails.trans (by unfold P43; sep_perm : _ ⊢ P43) ?_
      refine f64_load_slot64 (addr := ab 0 + 8#64) (v := p) (by simp [envGet]) ?_
      prog_term
      exact hLoop40 20 vr (vp / 10) (vm / 10) removed ruReg hvr'
        (lt_pow10_20 (by omega)) (by omega) (by omega) (by omega) ⟨hD, hK⟩
  have hStep4 : d2dStep4 s (m2 % 2 == 0) =
      let (vr0, vp0, vm0, rem0, ru0) :=
        if s.vm / 100 < s.vp / 100 then
          (s.vr / 100, s.vp / 100, s.vm / 100, 2, decide (50 ≤ s.vr % 100))
        else (s.vr, s.vp, s.vm, 0, false)
      let (vr1, _, vm1, rem1, ru1) := d2dCommonLoop vr0 vp0 vm0 rem0 ru0
      ((vr1 + (vr1 == vm1 || ru1).toNat) % 2 ^ 64, s.e10 + rem1) := by
    unfold d2dStep4
    simp only [hVmF, hVrF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases d2dCommonLoop _ _ _ _ _ with
    | mk vr1 rest => rcases rest with ⟨vp1, vm1, rem1, ru1⟩; cases (vr1 == vm1 || ru1) <;> rfl
  unfold f64Wp
  prog_steps_block; norm_l2
  rw [x86_div100 s.vp hvp, x86_div100 s.vm hvm,
    u64_ule_ofNat (s.vp / 100) (s.vm / 100) (by omega) (by omega)]
  by_cases hLe100 : s.vp / 100 ≤ s.vm / 100
  · simp only [hLe100, decide_true, ↓reduceIte]
    simp only [show ¬(s.vm / 100 < s.vp / 100) by omega, ↓reduceIte] at hStep4
    prog_steps_block
    exact hBlk38 s.vr s.vp s.vm 0 false 0#64 (BitVec.ofNat 64 s.vp) hvr hvp hvm (by omega) rfl
      ⟨by rw [hStep4], by rw [hStep4]⟩
  · simp only [hLe100, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp only [show s.vm / 100 < s.vp / 100 by omega, ↓reduceIte] at hStep4
    prog_steps_block; norm_l2
    rw [x86_div100 s.vr hvr, x86_rem100_u32 s.vr, show BitVec.truncate 32 50#64 = 50#32 from rfl,
      u32_cmp_ge_ofNat (s.vr % 100) 50 (by omega) (by decide)]
    exact hBlk38 (s.vr / 100) (s.vp / 100) (s.vm / 100) 2 (decide (50 ≤ s.vr % 100)) _ _
      (by omega) (by omega) (by omega) (by omega)
      (by rw [bvInsertBits_0_8_truncate8_pub]; cases decide (50 ≤ s.vr % 100) <;> rfl)
      ⟨by rw [hStep4], by rw [hStep4]⟩

set_option maxRecDepth 32768 in
/-- Step 4 general path (`s.vmTz = true ∨ s.vrTz = true`, `blk 32..36, 44..48`):
    reaches `blk 49` with `(vr, removed, upReg)` yielding `d2dStep4 s (m2 % 2 == 0)`. -/
theorem step4_general_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {bufS : List (BitVec 8)} {sign : Bool}
    (m2 : Nat) (s : D2DStep3) (vmTzReg vrTzReg : BitVec 64)
    (hvr : s.vr < 2 ^ 64) (hvp : s.vp < 2 ^ 64) (hvm : s.vm < 2 ^ 64)
    (hGen : s.vmTz = true ∨ s.vrTz = true) (hSane : s.Sane)
    (hVmReg : vmTzReg.truncate 8 = BitVec.ofNat 8 s.vmTz.toNat)
    (hVrReg : vrTzReg.truncate 8 = BitVec.ofNat 8 s.vrTz.toNat)
    (hCont : ∀ (upReg junk1 junk2 : BitVec 64) (vr removed : Nat),
      vr < 2 ^ 64 → removed < 2 ^ 30 →
      (vr + upReg.toNat % 2) % 2 ^ 64 = (d2dStep4 s (m2 % 2 == 0)).1 →
      s.e10 + (removed : Int) = (d2dStep4 s (m2 % 2 == 0)).2 →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 49
          [.int .w64 upReg,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 (BitVec.ofNat 64 sign.toNat),
           .int .w64 (BitVec.ofNat 64 vr),
           .int .w64 junk1,
           .int .w64 junk2,
           .int .w64 p,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))]) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
      f64Wp runCfg pl ctx tls x p ab 32
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 (BitVec.ofNat 64 s.vr),
         .int .w64 vmTzReg,
         .int .w64 (BitVec.ofNat 64 s.vm),
         .int .w64 (BitVec.ofNat 64 s.vp),
         .int .w64 vrTzReg] := by
  have hStep4 : genAfter1 s.e10 (m2 % 2 == 0) (d2dGeneralLoop1 s.vr s.vp s.vm 0 0 s.vmTz s.vrTz) =
      d2dStep4 s (m2 % 2 == 0) := by
    unfold d2dStep4 genAfter1 genAfter2
    have hOr : (s.vmTz || s.vrTz) = true := by rcases hGen with h | h <;> simp [h]
    simp only [hOr, ↓reduceIte]
    cases d2dGeneralLoop1 s.vr s.vp s.vm 0 0 s.vmTz s.vrTz with
    | mk vr1 r1 =>
      rcases r1 with ⟨vp1, vm1, rem1, lrd1, vmTz1, vrTz1⟩
      cases (if vmTz1 = true then d2dGeneralLoop2 vr1 vp1 vm1 rem1 lrd1 vrTz1
             else (vr1, vp1, vm1, rem1, lrd1, vrTz1)) with
      | mk vr2 r2 =>
        rcases r2 with ⟨vp2, vm2, rem2, lrd2, vrTz2⟩
        cases ((vr2 == vm2 && (!(m2 % 2 == 0) || !vmTz1)) ||
          decide (5 ≤ if vrTz2 && lrd2 == 5 && vr2 % 2 == 0 then 4 else lrd2)) <;> rfl
  -- Helper for `blk 48` -> `blk 49`
  have hBlk48 : ∀ (vr vm lrd removed : Nat) (vmTz vrTz : Bool) (junkA junkVp vmR vrR lrdR : BitVec 64),
      vr < 2 ^ 64 → vm < 2 ^ 64 → lrd < 10 → removed < 2 ^ 30 →
      vmR.truncate 8 = BitVec.ofNat 8 vmTz.toNat →
      vrR.truncate 8 = BitVec.ofNat 8 vrTz.toNat →
      lrdR.truncate 8 = BitVec.ofNat 8 lrd →
      genAfter2 s.e10 (m2 % 2 == 0) vmTz (vr, 0, vm, removed, lrd, vrTz) = d2dStep4 s (m2 % 2 == 0) →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 48
          [.int .w64 junkA,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 (BitVec.ofNat 64 vr),
           .int .w64 vmR,
           .int .w64 (BitVec.ofNat 64 vm),
           .int .w64 junkVp,
           .int .w64 vrR,
           .int .w64 lrdR,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))] := by
    intro vr vm lrd removed vmTz vrTz junkA junkVp vmR vrR lrdR hvr' hvm' hlrd hrem hVmR hVrR hLrdR hEq
    have hD := congrArg Prod.fst hEq
    have hK := congrArg Prod.snd hEq
    unfold genAfter2 at hD hK
    dsimp only at hD hK
    unfold f64Wp
    prog_steps
    unfold f64Stack3
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
        (f64Ro pl ∗ X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
         X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
         X86.ptsTo p .full bufS))) ?_
    refine f64_load_slot64_u8 (addr := ab 0) (v := BitVec.ofNat 64 m2) (by simp [envGet]) ?_
    repeat (first | prog_pure_n 200 | prog_load)
    prog_term
    norm_l2
    have hPerm : (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
        (f64Ro pl ∗ X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
         X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
         X86.ptsTo p .full bufS)) ⊢
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) := by
      unfold f64Stack3; sep_perm
    refine X86.Entails.trans hPerm ?_
    simp only [L2.cmpPredInvert, u8_mod2_eq0 m2, hLrdR, hVrR, hVmR,
      u64_beq_ofNat vr vm hvr' hvm', general_lrd3_u8 vr lrd vrTz hlrd]
    have hGe5 : (5#8).ule (BitVec.ofNat 8 (if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd)) =
        decide (5 ≤ if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd) := by
      apply Bool.eq_iff_iff.mpr
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, decide_eq_true_eq]
      split <;> omega
    rw [hGe5]
    refine hCont _ _ _ vr removed hvr' hrem ?_ hK
    rw [general_up_bit (m2 % 2 == 0) vmTz (vr == vm)
      (decide (5 ≤ if vrTz && lrd == 5 && vr % 2 == 0 then 4 else lrd)) _]
    exact hD
  -- Helper for `blk 47` loop (`d2dGeneralLoop2`, `vmTz = true`, `1 ≤ vm`)
  have hLoop47 : ∀ (k : Nat) (vr vp vm removed lrd : Nat) (vrTz : Bool) (junkVp vmR vrR lrdR : BitVec 64),
      vr < 2 ^ 64 → 1 ≤ vm → vm < 10 ^ k → vm < 2 ^ 64 → lrd < 10 → removed + k < 2 ^ 30 →
      vmR.truncate 8 = BitVec.ofNat 8 true.toNat →
      vrR.truncate 8 = BitVec.ofNat 8 vrTz.toNat →
      lrdR.truncate 8 = BitVec.ofNat 8 lrd →
      genAfter2 s.e10 (m2 % 2 == 0) true (d2dGeneralLoop2 vr vp vm removed lrd vrTz) = d2dStep4 s (m2 % 2 == 0) →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 47
          [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 0xcccccccccccccccd#64,
           .int .w64 (BitVec.ofNat 64 vr),
           .int .w64 vmR,
           .int .w64 (BitVec.ofNat 64 vm),
           .int .w64 junkVp,
           .int .w64 vrR,
           .int .w64 lrdR,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))] := by
    intro k
    induction k with
    | zero => intro _ _ vm _ _ _ _ _ _ _ _ hvm1 hvmK _ _ _ _ _ _ _; simp at hvmK; omega
    | succ k ih =>
      intro vr vp vm removed lrd vrTz junkVp vmR vrR lrdR hvr' hvm1 hvmK hvm' hlrd hrem hVmR hVrR hLrdR hEq
      unfold f64Wp
      prog_steps_block; norm_l2
      rw [x86_div10 vm hvm', x86_rem10_eq0 vm]
      by_cases hMod10 : vm % 10 = 0
      · simp only [hMod10, beq_self_eq_true, ↓reduceIte]
        rw [d2dGeneralLoop2_unfold] at hEq
        simp only [show ¬(vm % 10 ≠ 0 ∨ vm = 0) by omega, ↓reduceIte] at hEq
        prog_steps_block; norm_l2
        rw [x86_div10 vr hvr', x86_rem10_u8 vr, trunc8_trunc32 lrdR, hLrdR,
          u8_self_and_eq0_ofNat lrd (by omega), hVrR, bv_bool_and_eq vrTz (lrd == 0)]
        have hInc : BitVec.ofNat 32 removed + 1#32 = BitVec.ofNat 32 (removed + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [hInc]
        exact ih (vr / 10) (vp / 10) (vm / 10) (removed + 1) (vr % 10) (vrTz && lrd == 0)
          _ vmR _ _ (by omega) (by omega) (div10_lt_pow10 hvmK) (by omega) (by omega) (by omega)
          hVmR (by rw [bvInsertBits_0_8_truncate8_pub]; simp) (by rw [bvInsertBits_0_8_truncate8_pub]; simp) hEq
      · have hModF : (vm % 10 == 0) = false := Bool.eq_false_iff.mpr fun h => hMod10 (eq_of_beq h)
        simp only [hModF, Bool.false_eq_true, ↓reduceIte]
        rw [d2dGeneralLoop2_unfold] at hEq
        simp only [show vm % 10 ≠ 0 ∨ vm = 0 by omega, ↓reduceIte] at hEq
        exact hBlk48 vr vm lrd removed true vrTz _ _ vmR vrR lrdR hvr' hvm' hlrd (by omega)
          hVmR hVrR hLrdR hEq
  -- Helper for `blk 34` loop (`d2dGeneralLoop1`, `vm / 10 < vp / 10`)
  have hLoop34 : ∀ (k : Nat) (vr vp10 vm vm10 removed lrd : Nat) (vmTz vrTz : Bool) (vmR vrR lrdR : BitVec 64),
      vr < 2 ^ 64 → vp10 < 10 ^ k → vp10 < 2 ^ 64 → vm < 2 ^ 64 → vm10 = vm / 10 → vm10 < vp10 →
      lrd < 10 → removed + k < 2 ^ 29 → (vmTz = true → 1 ≤ vm) →
      vmR.truncate 8 = BitVec.ofNat 8 vmTz.toNat →
      vrR.truncate 8 = BitVec.ofNat 8 vrTz.toNat →
      lrdR.truncate 8 = BitVec.ofNat 8 lrd →
      genAfter1 s.e10 (m2 % 2 == 0)
        (d2dGeneralLoop1 (vr / 10) vp10 vm10 (removed + 1) (vr % 10) (vmTz && vm % 10 == 0) (vrTz && lrd == 0)) =
        d2dStep4 s (m2 % 2 == 0) →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 34
          [.int .w64 (BitVec.ofNat 64 vp10),
           .int .w64 (BitVec.ofNat 64 vm10),
           .int .w64 0xcccccccccccccccd#64,
           .int .w64 (BitVec.ofNat 64 vr),
           .int .w64 vmR,
           .int .w64 (BitVec.ofNat 64 vm),
           .int .w64 vrR,
           .int .w64 lrdR,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 removed))] := by
    intro k
    induction k with
    | zero => intro _ vp10 _ _ _ _ _ _ _ _ _ _ hvpK _ _ _ hlt _ _ _ _ _ _ _; simp at hvpK; omega
    | succ k ih =>
      intro vr vp10 vm vm10 removed lrd vmTz vrTz vmR vrR lrdR
        hvr' hvpK hvp' hvm' hvm10 hlt hlrd hrem hPos hVmR hVrR hLrdR hEq
      subst hvm10
      unfold f64Wp
      prog_steps_block; norm_l2
      rw [x86_div10 vr hvr', x86_div10 vp10 hvp', x86_div10 (vm / 10) (by omega),
        x86_rem10_eq0 vm, x86_rem10_u8 vr, trunc8_trunc32 lrdR, hLrdR,
        u8_self_and_eq0_ofNat lrd (by omega), hVmR, hVrR, bv_bool_and_eq vmTz (vm % 10 == 0),
        bv_bool_and_eq vrTz (lrd == 0), u64_ugt_ofNat (vp10 / 10) (vm / 10 / 10) (by omega) (by omega)]
      have hInc : BitVec.ofNat 32 removed + 1#32 = BitVec.ofNat 32 (removed + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [hInc]
      have hPos' : (vmTz && vm % 10 == 0) = true → 1 ≤ vm / 10 := by
        intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        have := hPos h.1; omega
      by_cases hContLoop : vm / 10 / 10 < vp10 / 10
      · simp only [hContLoop, decide_true, ↓reduceIte]
        rw [d2dGeneralLoop1_unfold] at hEq
        simp only [show ¬(vp10 / 10 ≤ vm / 10 / 10) by omega, ↓reduceIte] at hEq
        exact ih (vr / 10) (vp10 / 10) (vm / 10) (vm / 10 / 10) (removed + 1) (vr % 10)
          (vmTz && vm % 10 == 0) (vrTz && lrd == 0) _ _ _
          (by omega) (div10_lt_pow10 hvpK) (by omega) (by omega) rfl hContLoop (by omega) (by omega) hPos'
          (by rw [bvInsertBits_0_8_truncate8_pub]; simp)
          (by rw [bvInsertBits_0_8_truncate8_pub]; simp)
          (by rw [bvInsertBits_0_8_truncate8_pub]; simp) hEq
      · simp only [hContLoop, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [d2dGeneralLoop1_unfold] at hEq
        simp only [show vp10 / 10 ≤ vm / 10 / 10 by omega, ↓reduceIte] at hEq
        prog_steps_block; norm_l2
        simp only [L2.cmpPredInvert, evalCmpPred, bvInsertBits_0_8_truncate8_pub]
        cases hVmTz1 : (vmTz && vm % 10 == 0)
        · simp only [genAfter1, hVmTz1, Bool.false_eq_true, ↓reduceIte] at hEq
          simp only [show (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.ofNat 8 false.toNat)) &&&
              BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.ofNat 8 false.toNat)) != 0#8) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          exact hBlk48 (vr / 10) (vm / 10) (vr % 10) (removed + 1) false (vrTz && lrd == 0) _ _ _ _ _
            (by omega) (by omega) (by omega) (by omega)
            (by rw [bvInsertBits_0_8_truncate8_pub]; rfl)
            (by rw [bvInsertBits_0_8_truncate8_pub]; simp)
            (by rw [bvInsertBits_0_8_truncate8_pub]; simp) hEq
        · simp only [genAfter1, hVmTz1, ↓reduceIte] at hEq
          simp only [show (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.ofNat 8 true.toNat)) &&&
              BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.ofNat 8 true.toNat)) != 0#8) = true from rfl,
            ↓reduceIte]
          exact hLoop47 20 (vr / 10) vp10 (vm / 10) (removed + 1) (vr % 10) (vrTz && lrd == 0) _ _ _ _
            (by omega) (hPos' hVmTz1) (lt_pow10_20 (by omega)) (by omega) (by omega) (by omega)
            (by rw [bvInsertBits_0_8_truncate8_pub]; rfl)
            (by rw [bvInsertBits_0_8_truncate8_pub]; simp)
            (by rw [bvInsertBits_0_8_truncate8_pub]; simp) hEq
  -- Entry `blk 32` -> `blk 44` or `blk 33` -> `blk 34`
  unfold f64Wp
  prog_steps_block; norm_l2
  rw [x86_div10 s.vp hvp, x86_div10 s.vm hvm,
    u64_ule_ofNat (s.vp / 10) (s.vm / 10) (by omega) (by omega)]
  by_cases hLe10 : s.vp / 10 ≤ s.vm / 10
  · simp only [hLe10, decide_true, ↓reduceIte]
    rw [d2dGeneralLoop1_unfold] at hStep4
    simp only [hLe10, ↓reduceIte] at hStep4
    prog_steps_block
    rw [hVmReg, bv_bool_self_and_eq0 s.vmTz]
    cases hVm0 : s.vmTz
    · simp only [Bool.not_false, ↓reduceIte]
      simp only [genAfter1, hVm0, Bool.false_eq_true, ↓reduceIte] at hStep4
      exact hBlk48 s.vr s.vm 0 0 false s.vrTz _ _ vmTzReg vrTzReg 0#64
        hvr hvm (by omega) (by omega) (by rw [hVmReg, hVm0]) hVrReg rfl hStep4
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [genAfter1, hVm0, ↓reduceIte] at hStep4
      prog_steps_block
      exact hLoop47 20 s.vr s.vp s.vm 0 0 s.vrTz _ vmTzReg vrTzReg 0#64
        hvr (hSane hVm0) (lt_pow10_20 hvm) hvm (by omega) (by omega)
        (by rw [hVmReg, hVm0]) hVrReg rfl hStep4
  · simp only [hLe10, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [d2dGeneralLoop1_unfold] at hStep4
    simp only [hLe10, ↓reduceIte] at hStep4
    prog_steps_block
    exact hLoop34 20 s.vr (s.vp / 10) s.vm (s.vm / 10) 0 0 s.vmTz s.vrTz vmTzReg vrTzReg 0#64
      hvr (lt_pow10_20 (by omega)) (by omega) hvm rfl (by omega) (by omega) (by omega) hSane
      hVmReg hVrReg rfl hStep4

end

end CaseStudies.Ryu.X86.Format64
