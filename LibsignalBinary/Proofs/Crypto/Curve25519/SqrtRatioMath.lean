/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Pure Mathematical, `.rodata`, & Memory Helpers for `FieldElement51::sqrt_ratio_i` (`SqrtRatioMath`)

Proves `0-sorry` field-exponentiation chains (`(p - 5) / 8` and `p - 2`), pure `sqrt_ratio_i`
case analysis discharging `SqrtRatioIPost`, `.rodata` constant extraction helpers, and 128-bit
`ptsToU128` / bitwise limb lemmas for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath

open AtomSep (
  SepProp Dfrac Entails ptsTo ptsToU64 ptsToU128 emp sepConj sepExists
  sepConj_mono sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_noRelocs dataAtomRealizesSlice_bounds
)
open VerifiedLibraries.Common (
  p25519 fpNeg fpMul fpSq fpPow fpInv sqrtM1 leBytesToNat natToLeBytes
)
open LibsignalBinary.Generated.Crypto (
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51Val fe51ToFp Fe51Wide fe51SqrtM1
  fe51WeakReduce fe51Quot fe51CanonLimbs fe51CanonLimbs_spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (SqrtRatioIPost)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (iterFpSq)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field (
  fpNeg_lt fpMul_lt sqrtM1_lt
  fpSq_mod_p sqrtM1_mod_p
  fpMul_eq_mul_mod fpSq_eq_pow2_mod
  fpMul_comm fpMul_assoc fpMul_zero zero_fpMul fpMul_one
  fpMul_fpNeg fpNeg_fpMul fpNeg_fpNeg
  fpSq_zero fpSq_one fpSq_fpMul fpSq_mod fpMul_mod_left fpMul_mod_right
  fpInv_eq_pow_mod
  fpMul_eq_zero_iff fpSq_eq_zero_iff pow_p25519_sub_one_mod
  fpMul_cancel_left fpSq_eq_fpSq_iff euler_nonsquare fpSq_sqrtM1_eq_fpNeg_one
  fpEvenRep fpEvenRep_of_lt fpEvenRep_lt fpEvenRep_mod_two fpSq_fpEvenRep
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt
)

/-! ## 1. `.rodata` Constant Extraction Lemmas -/

theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left hb.2 (Entails.rfl (P := emp)))

theorem roData_fe51SqrtM1 (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.id) .discarded
        (fe51Bytes fe51SqrtM1) := by
  have hb : lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.bytes = fe51Bytes fe51SqrtM1 := by decide
  have ha : Nat.max lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.align 1 = 8 := by decide
  have hs : lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom.size = 40 := by decide
  refine Entails.trans (roDataAtomLoaded_ptsTo_bounds
    (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom) (pl := pl)) ?_
  rw [hb, ha, hs]; exact Entails.rfl

theorem roData_cst16_off140 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off140Atom pl ⊢
      ⌜(pl.atomAddr cst16_off140Atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr cst16_off140Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      ptsToU128 (pl.atomAddr cst16_off140Atom.id) .discarded (bias16_k ++ bias16_0) := by
  have hb : cst16_off140Atom.bytes = Arm64.leBytes128 (bias16_k ++ bias16_0) := by decide
  have ha : Nat.max cst16_off140Atom.align 1 = 16 := by decide
  have hs : cst16_off140Atom.size = 16 := by decide
  unfold ptsToU128
  refine Entails.trans (roDataAtomLoaded_ptsTo_bounds (atom := cst16_off140Atom) (pl := pl)) ?_
  rw [hb, ha, hs]; exact Entails.rfl

/-! ## 2. 128-Bit `ptsToU128` Memory Splitting & Bitwise Limb Helpers -/

theorem extractLsb_lo64 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  change (BitVec.extractLsb' 0 64 (hi ++ lo)).getLsbD i = lo.getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]

theorem extractLsb_hi64 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  change (BitVec.extractLsb' 64 64 (hi ++ lo)).getLsbD i = hi.getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi64, show ¬(64 + i < 64) by omega]

theorem ptsToU128_pair64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  rw [AtomSep.ptsToU128_split64 addr dq (hi ++ lo), extractLsb_lo64, extractLsb_hi64]

theorem fe51Bytes_ptsToU128_lo (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
       ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq, ptsToU128_pair64 ptr, ptsToU128_pair64 (ptr + 16#64)]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

theorem fe51Bytes_ptsToU128_hi (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU64 ptr dq fe.l0 ∗
       ptsToU128 (ptr + 8#64) dq (fe.l2 ++ fe.l1) ∗
       ptsToU128 (ptr + 24#64) dq (fe.l4 ++ fe.l3)) := by
  rw [ptsTo_fe51Bytes_eq, ptsToU128_pair64 (ptr + 8#64), ptsToU128_pair64 (ptr + 24#64)]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

/-- Bitwise identity `(2^51 - 304 - x) & mask51 = (bias16_0 - x) & mask51`. -/
theorem sub_bias1_0_and_mask51 (x : BitVec 64) :
    (0x0007fffffffffed0#64 - x) &&& mask51 = (bias16_0 - x) &&& mask51 := by
  apply BitVec.eq_of_toNat_eq
  have hm := Field51Base.bv64_and_mask51_toNat
  rw [hm, hm, BitVec.toNat_sub, BitVec.toNat_sub]
  have hx := x.isLt
  change ((2 ^ 64 - x.toNat + 2251799813684944) % 2 ^ 64) % 2 ^ 51 =
    ((2 ^ 64 - x.toNat + 36028797018963664) % 2 ^ 64) % 2 ^ 51
  omega

/-- Bitwise identity `(2^51 - 16 - x) & mask51 = (bias16_k - x) & mask51`. -/
theorem sub_bias1_k_and_mask51 (x : BitVec 64) :
    (0x0007fffffffffff0#64 - x) &&& mask51 = (bias16_k - x) &&& mask51 := by
  apply BitVec.eq_of_toNat_eq
  have hm := Field51Base.bv64_and_mask51_toNat
  rw [hm, hm, BitVec.toNat_sub, BitVec.toNat_sub]
  have hx := x.isLt
  change ((2 ^ 64 - x.toNat + 2251799813685232) % 2 ^ 64) % 2 ^ 51 =
    ((2 ^ 64 - x.toNat + 36028797018963952) % 2 ^ 64) % 2 ^ 51
  omega

/-- `is_negative()` bit identity: `(r.l0 + fe51Quot r) & 1` equals `fe51ToFp fe % 2`. -/
theorem fe51_is_negative_bit {fe : Fe51} (hw : Fe51Wide fe) :
    let r := fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4
    let q := fe51Quot r
    ((r.l0 + q) &&& 1#64) = if (fe51ToFp fe) % 2 == 1 then 1#64 else 0#64 := by
  intro r q
  have hspec := fe51CanonLimbs_spec hw
  let c := fe51CanonLimbs fe
  have hc_val : fe51Val c = fe51ToFp fe := hspec.2.2.2.2.2
  have hmod2 : (fe51ToFp fe) % 2 = c.l0.toNat % 2 := by
    rw [← hc_val]; unfold fe51Val; omega
  have hc_l0 : c.l0 = (r.l0 + q * 19#64) &&& mask51 := rfl
  have hpar : c.l0.toNat % 2 = (r.l0 + q).toNat % 2 := by
    rw [hc_l0, Field51Base.bv64_and_mask51_toNat, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_add]
    change (((r.l0.toNat + (q.toNat * 19) % 2 ^ 64) % 2 ^ 64) % 2 ^ 51) % 2 =
      ((r.l0.toNat + q.toNat) % 2 ^ 64) % 2
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (r.l0 + q).toNat &&& 1 = (if fe51ToFp fe % 2 == 1 then 1#64 else 0#64).toNat
  rw [Nat.and_one_is_mod, hmod2, hpar]
  rcases Nat.mod_two_eq_zero_or_one (r.l0 + q).toNat with h | h <;> (rw [h]; rfl)

/-! ## 3. Exponentiation Chains (`iterFpSq`, `(p - 5) / 8`, and `p - 2`) -/

private theorem pow_mod_p (a b : Nat) : (a % p25519) ^ b % p25519 = a ^ b % p25519 :=
  (Nat.pow_mod a b p25519).symm

private theorem modPowLoop_eq (fuel : Nat) :
    ∀ (base exp m acc : Nat), exp < 2 ^ fuel →
      VerifiedLibraries.Common.modPowLoop fuel base exp m acc = (acc * base ^ exp) % m := by
  induction fuel with
  | zero =>
    intro base exp m acc hexp; (have h0 : exp = 0 := by omega); subst h0
    simp [VerifiedLibraries.Common.modPowLoop]
  | succ fuel ih =>
    intro base exp m acc hexp; unfold VerifiedLibraries.Common.modPowLoop
    by_cases h0 : exp = 0
    · subst h0; simp
    · have hne : (exp == 0) = false := Bool.eq_false_iff.mpr (fun h => h0 (beq_iff_eq.mp h))
      have hdiv : exp / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hexp; omega
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsq : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
        rw [(Nat.pow_mod (base * base) (exp / 2) m).symm, ← Nat.pow_two, ← Nat.pow_mul]
      rcases Nat.mod_two_eq_zero_or_one exp with heven | hodd
      · rw [show (exp % 2 == 1) = false by rw [heven]; rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih _ _ _ _ hdiv, Nat.mul_mod, hsq, show 2 * (exp / 2) = exp by omega, ← Nat.mul_mod]
      · rw [show (exp % 2 == 1) = true by rw [hodd]; rfl]
        simp only [↓reduceIte]
        rw [ih _ _ _ _ hdiv, Nat.mul_mod ((acc * base) % m), Nat.mod_mod, hsq, ← Nat.mul_mod,
            Nat.mul_assoc acc, ← Nat.pow_succ', show (2 * (exp / 2)).succ = exp by omega]

theorem fpPow_eq_pow_mod_local (a e : Nat) (he : e < 2 ^ 256) :
    fpPow a e = a ^ e % p25519 := by
  unfold fpPow VerifiedLibraries.Common.modPow
  rw [modPowLoop_eq 256 (a % p25519) e p25519 1 he, Nat.one_mul, pow_mod_p]

theorem iterFpSq_eq_pow_mod (k x : Nat) :
    iterFpSq k x = x ^ (2 ^ k) % p25519 := by
  induction k generalizing x with
  | zero => simp [iterFpSq]
  | succ k ih =>
    simp only [iterFpSq]
    rw [ih (fpSq x), fpSq_eq_pow2_mod, pow_mod_p, ← Nat.pow_mul,
        show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

theorem iterFpSq_one (x : Nat) : iterFpSq 1 x = fpSq x := by
  simp [iterFpSq, fpSq_mod_p]

private theorem fpMul_iterFpSq_fpPow_left {x e1 k eOut : Nat}
    (he1 : e1 < 2 ^ 256) (heOut : eOut < 2 ^ 256) (hexp : 1 + e1 * 2 ^ k = eOut) :
    fpMul x (iterFpSq k (fpPow x e1)) = fpPow x eOut := by
  rw [iterFpSq_eq_pow_mod, fpPow_eq_pow_mod_local x e1 he1,
      fpPow_eq_pow_mod_local x eOut heOut, pow_mod_p,
      (Nat.pow_mul x e1 (2 ^ k)).symm,
      fpMul_eq_mul_mod, Nat.mul_mod_mod, ← hexp, Nat.pow_add, Nat.pow_one]

private theorem fpMul_iterFpSq_fpPow_right {x e1 e2 k : Nat}
    (he1 : e1 < 2 ^ 256) (he2 : e2 < 2 ^ 256) (hexp : e1 * 2 ^ k + e2 = p25519 - 2) :
    fpMul (iterFpSq k (fpPow x e1)) (fpPow x e2) = fpInv x := by
  rw [iterFpSq_eq_pow_mod, fpPow_eq_pow_mod_local x e1 he1,
      fpPow_eq_pow_mod_local x e2 he2, fpInv_eq_pow_mod, pow_mod_p,
      (Nat.pow_mul x e1 (2 ^ k)).symm,
      fpMul_eq_mul_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add, hexp]

private theorem exp_250_lt : 2 ^ 250 - 1 < 2 ^ 256 := by decide
private theorem exp_p58_lt : (p25519 - 5) / 8 < 2 ^ 256 := by unfold p25519; decide
private theorem exp_p58_eq : 1 + (2 ^ 250 - 1) * 2 ^ 2 = (p25519 - 5) / 8 := by
  unfold p25519; decide
private theorem exp_inv_eq : (2 ^ 250 - 1) * 2 ^ 5 + 11 = p25519 - 2 := by
  unfold p25519; decide

theorem p58_chain_eq (x t19 t20 out : Nat)
    (ht19 : t19 = fpPow x (2 ^ 250 - 1))
    (ht20 : t20 = iterFpSq 2 t19)
    (hout : out = fpMul x t20) :
    out = fpPow x ((p25519 - 5) / 8) := by
  rw [hout, ht20, ht19]
  exact fpMul_iterFpSq_fpPow_left exp_250_lt exp_p58_lt exp_p58_eq

theorem inv_chain_eq (x t19 t3 t20 out : Nat)
    (ht19 : t19 = fpPow x (2 ^ 250 - 1))
    (ht3 : t3 = fpPow x 11)
    (ht20 : t20 = iterFpSq 5 t19)
    (hout : out = fpMul t20 t3) :
    out = fpInv x := by
  rw [hout, ht20, ht19, ht3]
  exact fpMul_iterFpSq_fpPow_right exp_250_lt (by decide) exp_inv_eq

/-! ## 4. Pure `sqrt_ratio_i` Correctness (`SqrtRatioIPost`) -/

theorem natToLeBytes_32_beq_iff {a b : Nat} (ha : a < p25519) (hb : b < p25519) :
    (natToLeBytes 32 a == natToLeBytes 32 b) = decide (a = b) := by
  have hp : p25519 < 256 ^ 32 := by unfold p25519; decide
  cases h : decide (a = b)
  · have hne : a ≠ b := of_decide_eq_false h
    apply Bool.eq_false_iff.mpr
    intro heq
    have hinj := congrArg leBytesToNat (beq_iff_eq.mp heq)
    rw [leBytesToNat_natToLeBytes_of_lt (Nat.lt_trans ha hp),
        leBytesToNat_natToLeBytes_of_lt (Nat.lt_trans hb hp)] at hinj
    exact hne hinj
  · rw [of_decide_eq_true h, beq_self_eq_true]

set_option maxRecDepth 20000 in
theorem sqrtM1_euler : fpPow sqrtM1 ((p25519 - 1) / 2) = p25519 - 1 := by
  unfold fpPow VerifiedLibraries.Common.modPow sqrtM1 p25519; decide

theorem sqrtM1_nonsquare : ¬ ∃ r : Nat, fpSq r = sqrtM1 := by
  rw [← sqrtM1_mod_p]; exact euler_nonsquare sqrtM1_euler

private theorem one_lt_p25519 : 1 < p25519 := by unfold p25519; decide
private theorem fpSq_one_eq_one : fpSq 1 = 1 := by unfold fpSq fpMul p25519; decide
private theorem exp_p4_eq : 1 + (p25519 - 5) / 8 * 2 = (p25519 - 1) / 4 := by
  unfold p25519; decide
private theorem exp_p1_eq : (p25519 - 1) / 4 * 2 * 2 = p25519 - 1 := by
  unfold p25519; decide
private theorem fpNeg_mod_local (a : Nat) : fpNeg (a % p25519) = fpNeg a := by
  unfold fpNeg; rw [Nat.mod_mod]

private theorem sqrtM1_distinct :
    1 ≠ fpNeg 1 ∧
    1 ≠ sqrtM1 ∧
    1 ≠ fpNeg sqrtM1 ∧
    fpNeg 1 ≠ sqrtM1 ∧
    fpNeg 1 ≠ fpNeg sqrtM1 ∧
    sqrtM1 ≠ fpNeg sqrtM1 := by
  unfold fpNeg sqrtM1 p25519; decide

/-- Main pure mathematical theorem for `FieldElement51::sqrt_ratio_i`:
    regardless of which fourth root of unity `(U * V^7)^((p - 1) / 4)` equals, the four-way
    constant-time selection produces `(ok, r_final)` satisfying `SqrtRatioIPost U V ok r_final`. -/
theorem sqrt_ratio_i_pure_spec {U V : Nat} (hU : U < p25519) (hV : V < p25519) :
    let v3 := fpMul (fpSq V) V
    let v7 := fpMul (fpSq v3) V
    let r0 := fpMul (fpMul U v3) (fpPow (fpMul U v7) ((p25519 - 5) / 8))
    let check := fpMul V (fpSq r0)
    let c1 := (natToLeBytes 32 check == natToLeBytes 32 U)
    let c2 := (natToLeBytes 32 check == natToLeBytes 32 (fpNeg U))
    let c3 := (natToLeBytes 32 check == natToLeBytes 32 (fpMul (fpNeg U) sqrtM1))
    let r_sel := if (c3 || c2) then fpMul sqrtM1 r0 else r0
    let r_final := if r_sel % 2 == 1 then fpNeg r_sel else r_sel
    let ok := c2 || c1
    SqrtRatioIPost U V ok r_final := by
  intro v3 v7 r0 check c1 c2 c3 r_sel r_final ok
  have hchk_lt : check < p25519 := fpMul_lt _ _
  have hr_sel_lt : r_sel < p25519 := by
    dsimp only [r_sel]; split <;> exact fpMul_lt _ _
  have hr_even : r_final = fpEvenRep r_sel := fpEvenRep_of_lt hr_sel_lt
  refine ⟨hr_even ▸ fpEvenRep_lt r_sel, hr_even ▸ fpEvenRep_mod_two r_sel, ?_⟩
  have hc1 : c1 = decide (check = U) := natToLeBytes_32_beq_iff hchk_lt hU
  have hc2 : c2 = decide (check = fpNeg U) := natToLeBytes_32_beq_iff hchk_lt (fpNeg_lt U)
  have hc3 : c3 = decide (check = fpMul (fpNeg U) sqrtM1) :=
    natToLeBytes_32_beq_iff hchk_lt (fpMul_lt _ _)
  by_cases hU0 : U = 0
  · simp only [hU0, ↓reduceIte]
    have hr0_0 : r0 = 0 := by dsimp only [r0]; rw [hU0, zero_fpMul, zero_fpMul]
    have hchk_0 : check = 0 := by dsimp only [check]; rw [hr0_0, fpSq_zero, fpMul_zero]
    have hc1_t : c1 = true := by rw [hc1, hchk_0, hU0]; rfl
    have hrsel_0 : r_sel = 0 := by
      dsimp only [r_sel]; rw [hr0_0, fpMul_zero]; split <;> rfl
    refine ⟨by dsimp only [ok]; rw [hc1_t, Bool.or_true], ?_⟩
    rw [hr_even, hrsel_0]; unfold fpEvenRep; simp
  · simp only [hU0, ↓reduceIte]
    by_cases hV0 : V = 0
    · simp only [hV0, ↓reduceIte]
      have hv3_0 : v3 = 0 := by dsimp only [v3]; rw [hV0, fpMul_zero]
      have hr0_0 : r0 = 0 := by dsimp only [r0]; rw [hv3_0, fpMul_zero, zero_fpMul]
      have hchk_0 : check = 0 := by dsimp only [check]; rw [hV0, zero_fpMul]
      have hnegU_ne : fpNeg U ≠ 0 := by
        unfold fpNeg
        rw [Nat.mod_eq_of_lt hU, Nat.mod_eq_of_lt (by omega : p25519 - U < p25519)]
        omega
      have hc1_f : c1 = false := by
        rw [hc1]; exact decide_eq_false (by rw [hchk_0]; exact Ne.symm hU0)
      have hc2_f : c2 = false := by
        rw [hc2]; exact decide_eq_false (by rw [hchk_0]; exact Ne.symm hnegU_ne)
      have hrsel_0 : r_sel = 0 := by
        dsimp only [r_sel]; rw [hr0_0, fpMul_zero]; split <;> rfl
      refine ⟨by dsimp only [ok]; rw [hc1_f, hc2_f]; rfl, ?_⟩
      rw [hr_even, hrsel_0]; unfold fpEvenRep; simp
    · simp only [hV0, ↓reduceIte]
      have hU_mod : U % p25519 = U := Nat.mod_eq_of_lt hU
      have hV_mod : V % p25519 = V := Nat.mod_eq_of_lt hV
      have hUm_ne : U % p25519 ≠ 0 := by rw [hU_mod]; exact hU0
      have hVm_ne : V % p25519 ≠ 0 := by rw [hV_mod]; exact hV0
      have hv3_ne : v3 % p25519 ≠ 0 := by
        rw [Nat.mod_eq_of_lt (fpMul_lt _ _)]; intro h0
        rcases (fpMul_eq_zero_iff (fpSq V) V).mp h0 with hsq0 | hv0
        · rw [fpSq_mod_p] at hsq0; exact hVm_ne ((fpSq_eq_zero_iff V).mp hsq0)
        · exact hVm_ne hv0
      have hv7_ne : v7 % p25519 ≠ 0 := by
        rw [Nat.mod_eq_of_lt (fpMul_lt _ _)]; intro h0
        rcases (fpMul_eq_zero_iff (fpSq v3) V).mp h0 with hsq0 | hv0
        · rw [fpSq_mod_p] at hsq0; exact hv3_ne ((fpSq_eq_zero_iff v3).mp hsq0)
        · exact hVm_ne hv0
      let w := fpMul U v7
      have hw_ne : w % p25519 ≠ 0 := by
        rw [Nat.mod_eq_of_lt (fpMul_lt _ _)]; intro h0
        rcases (fpMul_eq_zero_iff U v7).mp h0 with hu0 | hv70
        · exact hUm_ne hu0
        · exact hv7_ne hv70
      let z := fpMul w (fpSq (fpPow w ((p25519 - 5) / 8)))
      have hchk_z : check = fpMul U z := by
        dsimp only [check, r0, z, w, v7, v3]
        rw [fpSq_fpMul, ← fpMul_assoc V, fpSq_fpMul U (fpMul (fpSq V) V),
            ← fpMul_assoc V (fpSq U), fpMul_comm V (fpSq U), fpMul_assoc (fpSq U) V,
            fpMul_comm V (fpSq (fpMul (fpSq V) V)),
            show fpSq U = fpMul U U from rfl,
            fpMul_assoc U U, fpMul_assoc U]
      have hz_pow : z = w ^ ((p25519 - 1) / 4) % p25519 := by
        dsimp only [z]
        have he8 : (p25519 - 5) / 8 < 2 ^ 256 := exp_p58_lt
        have he4 : 1 + (p25519 - 5) / 8 * 2 = (p25519 - 1) / 4 := exp_p4_eq
        generalize (p25519 - 5) / 8 = k8, (p25519 - 1) / 4 = k4 at he8 he4 ⊢
        rw [fpPow_eq_pow_mod_local w k8 he8, fpSq_mod, fpSq_eq_pow2_mod,
            (Nat.pow_mul w k8 2).symm, fpMul_eq_mul_mod, Nat.mul_mod_mod,
            ← he4, Nat.pow_add, Nat.pow_one]
      have hz_lt : z < p25519 := fpMul_lt _ _
      have hz4 : fpSq (fpSq z) = fpSq 1 := by
        have he1 : (p25519 - 1) / 4 * 2 * 2 = p25519 - 1 := exp_p1_eq
        generalize (p25519 - 1) / 4 = k4 at hz_pow he1
        rw [hz_pow, fpSq_mod, fpSq_eq_pow2_mod (fpSq _), fpSq_eq_pow2_mod (w ^ k4),
            pow_mod_p, (Nat.pow_mul w k4 2).symm,
            (Nat.pow_mul w (k4 * 2) 2).symm, he1,
            pow_p25519_sub_one_mod hw_ne, fpSq_one]
      have hz_mod : z % p25519 = z := Nat.mod_eq_of_lt hz_lt
      have h1_mod : 1 % p25519 = 1 := Nat.mod_eq_of_lt one_lt_p25519
      have hz_cases : z = 1 ∨ z = fpNeg 1 ∨ z = sqrtM1 ∨ z = fpNeg sqrtM1 := by
        clear_value z r0 check c1 c2 c3 r_sel r_final ok
        rcases (fpSq_eq_fpSq_iff (fpSq z) 1).mp hz4 with hsq1 | hsq_m1
        · rw [fpSq_mod_p, h1_mod, ← fpSq_one_eq_one] at hsq1
          rcases (fpSq_eq_fpSq_iff z 1).mp hsq1 with h1 | hm1
          · left; rw [hz_mod, h1_mod] at h1; exact h1
          · right; left; rw [hz_mod] at hm1; exact hm1
        · rw [fpSq_mod_p, ← fpSq_sqrtM1_eq_fpNeg_one] at hsq_m1
          rcases (fpSq_eq_fpSq_iff z sqrtM1).mp hsq_m1 with hi | hmi
          · right; right; left; rw [hz_mod, sqrtM1_mod_p] at hi; exact hi
          · right; right; right; rw [hz_mod] at hmi; exact hmi
      have hU_inj : ∀ a b : Nat, a < p25519 → b < p25519 → a ≠ b → fpMul U a ≠ fpMul U b := by
        intro a b ha hb hab heq
        have h := (fpMul_cancel_left hUm_ne).mp heq
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
        exact hab h
      have hchk_r1 : fpMul (fpSq (fpMul sqrtM1 r0)) V = fpNeg check := by
        rw [fpMul_comm _ V, fpSq_fpMul, fpMul_comm (fpSq sqrtM1) (fpSq r0),
            ← fpMul_assoc V (fpSq r0), show fpMul V (fpSq r0) = check from rfl,
            fpSq_sqrtM1_eq_fpNeg_one, fpMul_fpNeg, fpMul_one, fpNeg_mod_local]
      have dok : ok = (c2 || c1) := rfl
      have drsel : r_sel = (if (c3 || c2) then fpMul sqrtM1 r0 else r0) := rfl
      have dchk : fpMul (fpSq r0) V = check := fpMul_comm (fpSq r0) V
      clear hz_pow hz4 hz_lt hz_mod hw_ne hv7_ne hv3_ne hVm_ne hV_mod
      clear_value z w v7 v3 r0 check c1 c2 c3 r_sel r_final ok
      rcases sqrtM1_distinct with ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩
      have h1_lt : 1 < p25519 := one_lt_p25519
      have hm1_lt : fpNeg 1 < p25519 := fpNeg_lt 1
      have hi_lt : sqrtM1 < p25519 := sqrtM1_lt
      have hmi_lt : fpNeg sqrtM1 < p25519 := fpNeg_lt sqrtM1
      have hU1 : fpMul U 1 = U := by rw [fpMul_one, hU_mod]
      have hUm1 : fpMul U (fpNeg 1) = fpNeg U := by rw [fpMul_fpNeg, fpMul_one, fpNeg_mod_local]
      have hUmi : fpMul U (fpNeg sqrtM1) = fpMul (fpNeg U) sqrtM1 := by
        rw [fpMul_fpNeg, ← fpNeg_fpMul]
      rcases hz_cases with rfl | rfl | rfl | rfl
      · have hchk_eq : check = U := hchk_z.trans hU1
        have hc1_v : c1 = true := by rw [hc1]; exact decide_eq_true hchk_eq
        have hc2_v : c2 = false := by
          rw [hc2]; apply decide_eq_false; rw [hchk_z, ← hUm1]; exact hU_inj 1 (fpNeg 1) h1_lt hm1_lt hd1
        have hc3_v : c3 = false := by
          rw [hc3]; apply decide_eq_false
          rw [hchk_z, ← hUmi]; exact hU_inj 1 (fpNeg sqrtM1) h1_lt hmi_lt hd3
        have hok : ok = true := by rw [dok, hc2_v, hc1_v]; rfl
        have hrsel : r_sel = r0 := by rw [drsel, hc3_v, hc2_v]; rfl
        rw [hok]; simp only [↓reduceIte, hr_even, hrsel, fpSq_fpEvenRep, dchk, hchk_eq]
      · have hchk_eq : check = fpNeg U := hchk_z.trans hUm1
        have hc2_v : c2 = true := by rw [hc2]; exact decide_eq_true hchk_eq
        have hok : ok = true := by rw [dok, hc2_v]; rfl
        have hrsel : r_sel = fpMul sqrtM1 r0 := by rw [drsel, hc2_v, Bool.or_true]; rfl
        rw [hok]; simp only [↓reduceIte, hr_even, hrsel, fpSq_fpEvenRep, hchk_r1, hchk_eq,
          fpNeg_fpNeg, hU_mod]
      · have hc1_v : c1 = false := by
          rw [hc1]; apply decide_eq_false
          intro heq; exact hU_inj sqrtM1 1 hi_lt h1_lt hd2.symm ((hchk_z.symm.trans heq).trans hU1.symm)
        have hc2_v : c2 = false := by
          rw [hc2]; apply decide_eq_false
          intro heq
          exact hU_inj sqrtM1 (fpNeg 1) hi_lt hm1_lt hd4.symm ((hchk_z.symm.trans heq).trans hUm1.symm)
        have hc3_v : c3 = false := by
          rw [hc3]; apply decide_eq_false
          intro heq
          exact hU_inj sqrtM1 (fpNeg sqrtM1) hi_lt hmi_lt hd6 ((hchk_z.symm.trans heq).trans hUmi.symm)
        have hok : ok = false := by rw [dok, hc2_v, hc1_v]; rfl
        have hrsel : r_sel = r0 := by rw [drsel, hc3_v, hc2_v]; rfl
        rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte, hr_even, hrsel, fpSq_fpEvenRep,
          dchk, hchk_z, fpMul_comm sqrtM1 U]
      · have hchk_eq : check = fpMul (fpNeg U) sqrtM1 := hchk_z.trans hUmi
        have hc1_v : c1 = false := by
          rw [hc1]; apply decide_eq_false
          intro heq
          exact hU_inj (fpNeg sqrtM1) 1 hmi_lt h1_lt hd3.symm ((hchk_z.symm.trans heq).trans hU1.symm)
        have hc2_v : c2 = false := by
          rw [hc2]; apply decide_eq_false
          intro heq
          exact hU_inj (fpNeg sqrtM1) (fpNeg 1) hmi_lt hm1_lt hd5.symm
            ((hchk_z.symm.trans heq).trans hUm1.symm)
        have hc3_v : c3 = true := by rw [hc3]; exact decide_eq_true hchk_eq
        have hok : ok = false := by rw [dok, hc2_v, hc1_v]; rfl
        have hrsel : r_sel = fpMul sqrtM1 r0 := by rw [drsel, hc3_v, Bool.true_or]; rfl
        rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte, hr_even, hrsel, fpSq_fpEvenRep,
          hchk_r1, hchk_eq, ← fpNeg_fpMul, fpNeg_fpNeg]
        rw [fpMul_mod_left, fpMul_comm]

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
