/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9Shr
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpRound
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpExtract
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpBody

/-!
# Unconditional Musl `fmt_fp` Characterization & Dyadic-to-Limb Bridges (`VerifiedLibraries.Musl.Pure.FmtFp`)

Exports:
- `fmtFpDecBytes_g_f128_musl`: unconditional musl-faithful `%.*g` characterization for ALL
  finite nonzero `y : BitVec 128` and `1 ≤ prec ≤ 36`.
- `dyadicEqDecimal_shift_m_norm`, `dyadicEqDecimal_of_limb_exact`, `half_dec_eq_of_dyadic`,
  `nat_or_pow2_112`, `head_eq_getD_zero`, `length_pos_of_ne`: exact dyadic/limb algebraic
  bridge lemmas used by `FmtFpBridge`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

private theorem formatG_trim_congr (sign : Bool) (ds1 ds2 : List Nat) (e : Int) (prec : Nat)
    (h : trimTrailingZeros ds1 = trimTrailingZeros ds2) :
    formatG sign ds1 e prec = formatG sign ds2 e prec := by
  unfold formatG
  rw [h]

theorem head_eq_getD_zero (ls : List (BitVec 32)) (hne : ls ≠ []) :
    ls.head hne = ls.getD 0 0#32 := by
  cases ls with | nil => exact absurd rfl hne | cons _ _ => rfl

theorem length_pos_of_ne (ls : List (BitVec 32)) (hne : ls ≠ []) :
    1 ≤ ls.length := by
  cases ls with | nil => exact absurd rfl hne | cons _ _ => simp

theorem nat_or_pow2_112 (n : Nat) (h : n < 2 ^ 112) :
    (1 <<< 112) ||| n = 2 ^ 112 + n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i < 112
  · have hne : ¬ (112 = i) := by omega
    simp only [hne, decide_false, Bool.false_or]
    have hdiv : (2 ^ 112 + n) / 2 ^ i = 2 * 2 ^ (111 - i) + n / 2 ^ i := by
      have : 2 ^ 112 = (2 * 2 ^ (111 - i)) * 2 ^ i := by
        rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']; apply congrArg (2 ^ ·); omega
      rw [this, Nat.mul_comm _ (2 ^ i), Nat.mul_add_div (Nat.pow_pos (by omega))]
    have h1and : ∀ x, 1 &&& x = x % 2 := fun x => by
      rw [Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, h1and, Nat.mul_add_mod]
  · have hn_tb : n.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hn_tb, Bool.or_false]
    have hdiv : (2 ^ 112 + n) / 2 ^ i = 2 ^ 112 / 2 ^ i := by
      have hpow : 2 ^ i = 2 ^ 112 * 2 ^ (i - 112) := by rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have : (2 ^ 112 + n) / 2 ^ 112 = 1 := by
        rw [show 2 ^ 112 + n = 2 ^ 112 * 1 + n by omega, Nat.mul_add_div (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt h, Nat.add_zero]
      rw [this, Nat.div_self (Nat.pow_pos (by omega))]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    by_cases heq : i = 112
    · subst heq; simp
    · have hgt : 112 < i := by omega
      have hlt : 2 ^ 112 < 2 ^ i := Nat.pow_lt_pow_right (by omega) hgt
      have hne : ¬ (112 = i) := by omega
      rw [Nat.div_eq_of_lt hlt]; simp [hne]

/-- Clean unfolding of `fmtFpDecBytes y 0#32 (ofNat 32 prec) 0#32 0x67#32` for non-special `y`
    and `1 ≤ prec ≤ 36`. -/
private theorem fmtFpDecBytes_g_unfold (y : BitVec 128) (prec : Nat)
    (hNotSpecial : f128Exp y ≠ 0x7fff#15) (hp1 : 1 ≤ prec) (hp36 : prec ≤ 36) :
    let yAbs := f128Abs y
    let (y1, e2_0) := f128FrexpNonneg yAbs
    let y2 := f128AddSpecFn y1 y1
    let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
    let dCap : Nat := (prec + 45) / 9 + 1
    let (y3, e2_2) : BitVec 128 × Int :=
      if f128CmpLe y2 0#128 != 0#32 then (f128MulSpecFn y2 f128Pow2_28, e2_1 - 28)
      else (y2, e2_1)
    let rIdx : Nat := if e2_2 ≥ 0 then 1728 else 0
    let limbs0 := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 y3
    let (aIdx1, limbs1) := if e2_2 > 0 then shlLoop e2_2.toNat rIdx limbs0 else (rIdx, limbs0)
    let (aIdx2, limbs2) := if e2_2 < 0 then shrLoop false rIdx dCap (-e2_2).toNat aIdx1 limbs1 else (aIdx1, limbs1)
    let (aIdx3, limbs3, e3) := fmtFpRoundPhase rIdx aIdx2 prec true 0x67#32 limbs2
    let (t', p') := fmtFpAdjustG rIdx aIdx3 prec 0#32 0x67#32 limbs3 e3
    let body :=
      if (t' ||| 0x20#32) == 0x66#32 then fmtFpBodyF rIdx aIdx3 p' 0#32 limbs3
      else fmtFpBodyE p' 0#32 t' e3 limbs3
    fmtFpDecBytes y 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 =
      (if f128Sign y then [0x2d#8] else []) ++ body := by
  have hp_toInt : (BitVec.ofNat 32 prec).toInt = Int.ofNat prec := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt32 : prec < 2 ^ 32 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
    have hcond : 2 * prec < 2 ^ 32 := by omega
    simp only [hcond, ↓reduceIte, Int.ofNat_eq_natCast]
  have hp_nneg : ¬ ((BitVec.ofNat 32 prec).toInt < 0) := by rw [hp_toInt]; simp only [Int.ofNat_eq_natCast]; omega
  have hp_ne0_d : decide ((BitVec.ofNat 32 prec).toInt ≠ 0) = true := by
    rw [hp_toInt]; simp only [Int.ofNat_eq_natCast]; exact decide_eq_true (by omega)
  have hp_toNat : (BitVec.ofNat 32 prec).toInt.toNat = prec := by rw [hp_toInt]; simp
  have hnotSp_b : (f128Exp y == 0x7fff#15) = false := beq_false_of_ne hNotSpecial
  have ht_lower : ((0x67#32 : BitVec 32) ||| 0x20#32) = 0x67#32 := by decide
  have ht_isF : ((0x67#32 : BitVec 32) == 0x66#32) = false := by decide
  have hfl_mask : flPadMask 0#32 = 0#32 := by decide
  have hpref_eq : fmtFpPrefixBytes y 0#32 = if f128Sign y then [0x2d#8] else [] := by
    unfold fmtFpPrefixBytes
    by_cases hs : f128Sign y = true <;> simp [hs, flMarkPos, flPadPos]
  have hw0 : (0#32 : BitVec 32).toInt = 0 := by decide
  have hpad0 : ∀ (n : Nat), ¬ (Int.ofNat n < (0#32 : BitVec 32).toInt) := by
    intro n; rw [hw0]; simp only [Int.ofNat_eq_natCast]; omega
  unfold fmtFpDecBytes
  dsimp only []
  generalize f128FrexpNonneg (f128Abs y) = p
  rcases p with ⟨y1, e2_0⟩
  dsimp only []
  simp only [hnotSp_b, Bool.false_eq_true, ↓reduceIte, hpref_eq, hp_nneg, hp_ne0_d, hp_toNat,
    decide_false, Bool.false_or,
    ht_lower, ht_isF, hfl_mask, hpad0, List.replicate_zero, List.nil_append, List.append_nil,
    flZeroPad, flLeftAdj, show ((0#32 : BitVec 32) == 0x2000#32) = false by decide,
    show ((0#32 : BitVec 32) == 0x10000#32) = false by decide,
    show ((0#32 : BitVec 32) == 0#32) = true by decide]

private theorem shlLoop_aIdx_lb :
    ∀ (e a : Nat) (ls : List (BitVec 32)), (e + 28) / 29 ≤ a → a - (e + 28) / 29 ≤ (shlLoop e a ls).1 := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ihe =>
    intro a ls ha
    cases e with
    | zero => simp [shlLoop]
    | succ e' =>
      let eV := e' + 1
      let sh := min 29 eV
      have hrec := ihe (eV - sh) (by omega)
      have hdiv : ((e' + 1 - min 29 (e' + 1)) + 28) / 29 + 1 = (e' + 1 + 28) / 29 := by omega
      dsimp only [eV, sh] at hrec
      unfold shlLoop
      dsimp only
      by_cases hc : ((shlInner (min 29 (e' + 1)) ls).1 != 0#32) = true
      · simp only [hc, ↓reduceIte]
        have h1 := hrec (a - 1) (stripTrailingZeroLimbs ((shlInner (min 29 (e' + 1)) ls).1 :: (shlInner (min 29 (e' + 1)) ls).2)) (by omega)
        omega
      · have hc_f : ((shlInner (min 29 (e' + 1)) ls).1 != 0#32) = false := by
          cases h : ((shlInner (min 29 (e' + 1)) ls).1 != 0#32) <;> simp [h] at hc ⊢
        simp only [hc_f, Bool.false_eq_true, ↓reduceIte]
        have h1 := hrec a (stripTrailingZeroLimbs (shlInner (min 29 (e' + 1)) ls).2) (by omega)
        omega

/-- Unconditional musl-faithful `fmt_fp` `%.*g` characterization for ALL finite nonzero `y : BitVec 128`
    and `1 ≤ prec ≤ 36`. -/
theorem fmtFpDecBytes_g_f128_musl (y : BitVec 128) (prec : Nat)
    (hNotSpecial : f128Exp y ≠ 0x7fff#15)
    (hNotZero : f128IsZero y = false)
    (hp1 : 1 ≤ prec) (hp36 : prec ≤ 36) :
    let yAbs := f128Abs y
    let (y1, e2_0) := f128FrexpNonneg yAbs
    let y2 := f128AddSpecFn y1 y1
    let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
    let dCap : Nat := (prec + 45) / 9 + 1
    let (y3, e2_2) : BitVec 128 × Int :=
      if f128CmpLe y2 0#128 != 0#32 then (f128MulSpecFn y2 f128Pow2_28, e2_1 - 28)
      else (y2, e2_1)
    let rIdx : Nat := if e2_2 ≥ 0 then 1728 else 0
    let limbs0 := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 y3
    let (aIdx1, limbs1) := if e2_2 > 0 then shlLoop e2_2.toNat rIdx limbs0 else (rIdx, limbs0)
    let (aIdx2, limbs2) := if e2_2 < 0 then shrLoop false rIdx dCap (-e2_2).toNat aIdx1 limbs1 else (aIdx1, limbs1)
    ∃ (l2 : BitVec 32) (rest2 : List (BitVec 32)) (tieForceUp : Bool),
      limbs2 = l2 :: rest2 ∧
      LimbsLtBase (l2 :: rest2) ∧
      0 < l2.toNat ∧
      (limbs2.getLastD 0#32 ≠ 0#32 → tieForceUp = false) ∧
      let K2 := 9 * rest2.length + floorLog10Limb l2.toNat
      let e0 := fmtFpCalcE aIdx2 rIdx (l2 :: rest2)
      let rd := roundLimbVal (limbVal (l2 :: rest2)) K2 prec e0 tieForceUp
      fmtFpDecBytes y 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 = formatG (f128Sign y) rd.1 rd.2 prec := by
  have hext := fmtFp_extract_exact y hNotSpecial hNotZero
  have hunf := fmtFpDecBytes_g_unfold y prec hNotSpecial hp1 hp36
  dsimp only [] at hext hunf ⊢
  generalize f128FrexpNonneg (f128Abs y) = p at hext hunf ⊢
  rcases p with ⟨y1, e2_0⟩
  dsimp only [] at hext hunf ⊢
  let y2 := f128AddSpecFn y1 y1
  let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
  let dCap : Nat := (prec + 45) / 9 + 1
  let y3 := (if f128CmpLe y2 0#128 != 0#32 then (f128MulSpecFn y2 f128Pow2_28, e2_1 - 28) else (y2, e2_1)).1
  let e2_2 := (if f128CmpLe y2 0#128 != 0#32 then (f128MulSpecFn y2 f128Pow2_28, e2_1 - 28) else (y2, e2_1)).2
  let rIdx : Nat := if e2_2 ≥ 0 then 1728 else 0
  let limbs0 := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 y3
  let aIdx1 := (if e2_2 > 0 then shlLoop e2_2.toNat rIdx limbs0 else (rIdx, limbs0)).1
  let limbs1 := (if e2_2 > 0 then shlLoop e2_2.toNat rIdx limbs0 else (rIdx, limbs0)).2
  let aIdx2 := (if e2_2 < 0 then shrLoop false rIdx dCap (-e2_2).toNat aIdx1 limbs1 else (aIdx1, limbs1)).1
  let limbs2 := (if e2_2 < 0 then shrLoop false rIdx dCap (-e2_2).toNat aIdx1 limbs1 else (aIdx1, limbs1)).2
  rcases hext with ⟨_, _, _, _, he2_lo, he2_hi, hne0, _, hlt0, hhd0_ge, hhd0_lt, hlast0, _⟩
  change -16522 ≤ e2_2 at he2_lo
  change e2_2 ≤ 16355 at he2_hi
  change limbs0 ≠ [] at hne0
  change LimbsLtBase limbs0 at hlt0
  change 2 ^ 28 ≤ (limbs0.getD 0 0#32).toNat at hhd0_ge
  change (limbs0.getD 0 0#32).toNat < 2 ^ 29 at hhd0_lt
  change limbs0.getLastD 0#32 ≠ 0#32 at hlast0
  have hhd0_pos : 0 < (limbs0.head hne0).toNat := by
    rw [head_eq_getD_zero limbs0 hne0]
    exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hhd0_ge
  have hhd0_lt29 : (limbs0.head hne0).toNat < 2 ^ 29 := by
    rw [head_eq_getD_zero limbs0 hne0]; exact hhd0_lt
  have hinv2 : LimbsLtBase limbs2 ∧ (∃ hne2 : limbs2 ≠ [], 0 < (limbs2.head hne2).toNat) ∧
      (1 ≤ aIdx2 ∨ (limbs2.getD 0 0#32).toNat < 500000000) := by
    by_cases hgt : e2_2 > 0
    · have hge : e2_2 ≥ 0 := by omega
      have hnlt : ¬ (e2_2 < 0) := by omega
      have hr1728 : rIdx = 1728 := by simp [rIdx, hge]
      have ha_ok : (e2_2.toNat + 28) / 29 ≤ 1728 := by omega
      have hshl := shlLoop_spec e2_2.toNat 1728 limbs0 hlt0 ha_ok hne0 hhd0_pos
      have ha2_eq : aIdx2 = (shlLoop e2_2.toNat 1728 limbs0).1 := by simp [aIdx2, aIdx1, hgt, hnlt, hr1728]
      have hl2_eq : limbs2 = (shlLoop e2_2.toNat 1728 limbs0).2 := by simp [limbs2, limbs1, hgt, hnlt, hr1728]
      have ha_ge1 : 1 ≤ (shlLoop e2_2.toNat 1728 limbs0).1 := by
        have := shlLoop_aIdx_lb e2_2.toNat 1728 limbs0 ha_ok; omega
      rw [ha2_eq, hl2_eq]
      exact ⟨hshl.2.2.1, hshl.2.2.2.1, Or.inl ha_ge1⟩
    · by_cases hlt_e : e2_2 < 0
      · have hnge : ¬ (e2_2 ≥ 0) := by omega
        have hr0 : rIdx = 0 := by simp [rIdx, hnge]
        have ha1_0 : aIdx1 = 0 := by simp [aIdx1, hgt, hr0]
        have hl1_0 : limbs1 = limbs0 := by simp [limbs1, hgt]
        have hdCap2 : 2 ≤ dCap := by dsimp only [dCap]; omega
        have hshr := shrLoop_nonF_spec 0 dCap hdCap2 (-e2_2).toNat 0 limbs0 hlt0 hne0 hhd0_pos
        have htail := shrLoop_nonF_exact_tail (-e2_2).toNat 0 dCap 0 limbs0 hdCap2 hlt0 hne0 hhd0_pos hlast0
        have ha2_eq : aIdx2 = (shrLoop false 0 dCap (-e2_2).toNat 0 limbs0).1 := by
          simp [aIdx2, hlt_e, hr0, ha1_0, hl1_0]
        have hl2_eq : limbs2 = (shrLoop false 0 dCap (-e2_2).toNat 0 limbs0).2 := by
          simp [limbs2, hlt_e, hr0, ha1_0, hl1_0]
        rw [ha2_eq, hl2_eq]
        refine ⟨hshr.2.2.1, hshr.2.2.2.1, ?_⟩
        by_cases ha0 : (shrLoop false 0 dCap (-e2_2).toNat 0 limbs0).1 = 0
        · right
          have h28 := htail.2 rfl (by omega) hhd0_lt29 ha0
          have : 2 ^ 28 < 500000000 := by decide
          omega
        · left; omega
      · have hge : e2_2 ≥ 0 := by omega
        have hr1728 : rIdx = 1728 := by simp [rIdx, hge]
        have ha2_eq : aIdx2 = 1728 := by simp [aIdx2, aIdx1, hgt, hlt_e, hr1728]
        have hl2_eq : limbs2 = limbs0 := by simp [limbs2, limbs1, hgt, hlt_e]
        rw [ha2_eq, hl2_eq]
        exact ⟨hlt0, ⟨hne0, hhd0_pos⟩, Or.inl (by omega)⟩
  rcases hinv2 with ⟨hlt2, ⟨hne2, hhd2⟩, ha_safe⟩
  obtain ⟨l2, rest2, hl2_cons⟩ : ∃ l2 rest2, limbs2 = l2 :: rest2 := by
    cases h : limbs2 with | nil => exact absurd h hne2 | cons a b => exact ⟨a, b, rfl⟩
  have hlt2' : LimbsLtBase (l2 :: rest2) := by rwa [← hl2_cons]
  have hl2_pos : 0 < l2.toNat := by
    have : limbs2.head hne2 = l2 := by simp [hl2_cons]
    rwa [← this]
  have ha_safe' : 1 ≤ aIdx2 ∨ l2.toNat < 500000000 := by
    rcases ha_safe with h | h
    · exact Or.inl h
    · right; rwa [hl2_cons, List.getD_cons_zero] at h
  have hround := fmtFpRoundPhase_g_spec rIdx aIdx2 prec l2 rest2 hp1 hlt2' hl2_pos ha_safe'
  rcases hround with ⟨l3, rest3, tieForceUp, hl3_eq, hlt3, hl3_pos, hlast3, he3_eq, htie_exact, htrim_eq, he3_val, hlen3_le⟩
  let resR := fmtFpRoundPhase rIdx aIdx2 prec true 0x67#32 (l2 :: rest2)
  have hbody' := fmtFp_g_body_eq_formatG (f128Sign y) rIdx resR.1 prec l3 rest3 hp1 hlt3 hl3_pos hlast3 hlen3_le
  refine ⟨l2, rest2, tieForceUp, hl2_cons, hlt2', hl2_pos, ?_, ?_⟩
  · intro hlast2; change limbs2.getLastD 0#32 ≠ 0#32 at hlast2; rw [hl2_cons] at hlast2; exact htie_exact hlast2
  · have hresR_split : fmtFpRoundPhase rIdx aIdx2 prec true 0x67#32 limbs2 =
        (resR.1, l3 :: rest3, fmtFpCalcE resR.1 rIdx (l3 :: rest3)) := by
      rw [hl2_cons]; exact Prod.ext rfl (Prod.ext hl3_eq he3_eq)
    rw [hunf]
    change (if f128Sign y = true then [0x2d#8] else []) ++
      (let (aIdx3, limbs3, e3) := fmtFpRoundPhase rIdx aIdx2 prec true 0x67#32 limbs2
       let (t', p') := fmtFpAdjustG rIdx aIdx3 prec 0#32 0x67#32 limbs3 e3
       if (t' ||| 0x20#32) == 0x66#32 then fmtFpBodyF rIdx aIdx3 p' 0#32 limbs3
       else fmtFpBodyE p' 0#32 t' e3 limbs3) = _
    rw [hresR_split]
    dsimp only [] at hbody' ⊢
    rcases hadj : fmtFpAdjustG rIdx resR.1 prec 0#32 0x67#32 (l3 :: rest3) (fmtFpCalcE resR.1 rIdx (l3 :: rest3)) with ⟨t', p'⟩
    rw [hadj] at hbody'
    dsimp only [] at hbody' ⊢
    rw [hbody']
    change formatG (f128Sign y) (limbsToDecDigits (l3 :: rest3))
        (fmtFpCalcE (fmtFpRoundPhase rIdx aIdx2 prec true 0x67#32 (l2 :: rest2)).1 rIdx (l3 :: rest3)) prec =
      formatG (f128Sign y)
        (roundLimbVal (limbVal (l2 :: rest2)) (9 * rest2.length + floorLog10Limb l2.toNat) prec
          (fmtFpCalcE aIdx2 rIdx (l2 :: rest2)) tieForceUp).1
        (roundLimbVal (limbVal (l2 :: rest2)) (9 * rest2.length + floorLog10Limb l2.toNat) prec
          (fmtFpCalcE aIdx2 rIdx (l2 :: rest2)) tieForceUp).2 prec
    rw [← he3_eq, he3_val]
    exact formatG_trim_congr (f128Sign y) _ _ _ prec htrim_eq

/-- Convert `DyadicEqDecimal m_raw e_raw num den exp10` and `m_norm = m_raw * 2^(e_raw - (e2_2 - 84))`
    into `DyadicEqDecimal m_norm (e2_2 - 84) num den exp10`. -/
theorem dyadicEqDecimal_shift_m_norm (m_raw m_norm num den : Nat) (e_raw e2_2 exp10 : Int)
    (hle : e2_2 - 84 ≤ e_raw)
    (hm_eq : m_norm = m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat)
    (hdyad : DyadicEqDecimal m_raw e_raw num den exp10) :
    DyadicEqDecimal m_norm (e2_2 - 84) num den exp10 := by
  unfold DyadicEqDecimal at hdyad ⊢
  let dE := (e_raw - (e2_2 - 84)).toNat
  have hm_eq' : m_norm = m_raw * 2 ^ dE := hm_eq
  by_cases he_r : e_raw ≥ 0
  · by_cases he_n : e2_2 - 84 ≥ 0
    · simp only [he_r, he_n, ↓reduceIte] at hdyad ⊢
      have hpow : m_norm * 2 ^ (e2_2 - 84).toNat = m_raw * 2 ^ e_raw.toNat := by
        rw [hm_eq', Nat.mul_assoc, ← Nat.pow_add]; apply congrArg (m_raw * 2 ^ ·); dsimp only [dE]; omega
      rw [hpow]; exact hdyad
    · simp only [he_r, he_n, ↓reduceIte, Nat.one_mul] at hdyad ⊢
      have hdE_sp : dE = e_raw.toNat + (-(e2_2 - 84)).toNat := by dsimp only [dE]; omega
      by_cases hx : exp10 ≥ 0
      · have hnx : ¬ (exp10 < 0) := by omega
        simp only [hx, hnx, ↓reduceIte, Nat.mul_one] at hdyad ⊢
        rw [hm_eq', hdE_sp, Nat.pow_add]
        calc m_raw * (2 ^ e_raw.toNat * 2 ^ (-(e2_2 - 84)).toNat) * den
            = (m_raw * 2 ^ e_raw.toNat * den) * 2 ^ (-(e2_2 - 84)).toNat := by ac_rfl
          _ = (num * 10 ^ exp10.toNat) * 2 ^ (-(e2_2 - 84)).toNat := by rw [hdyad]
          _ = 2 ^ (-(e2_2 - 84)).toNat * num * 10 ^ exp10.toNat := by ac_rfl
      · have hlt : exp10 < 0 := by omega
        simp only [hx, hlt, ↓reduceIte, Nat.mul_one] at hdyad ⊢
        rw [hm_eq', hdE_sp, Nat.pow_add]
        calc m_raw * (2 ^ e_raw.toNat * 2 ^ (-(e2_2 - 84)).toNat) * den * 10 ^ (-exp10).toNat
            = (m_raw * 2 ^ e_raw.toNat * den * 10 ^ (-exp10).toNat) * 2 ^ (-(e2_2 - 84)).toNat := by ac_rfl
          _ = num * 2 ^ (-(e2_2 - 84)).toNat := by rw [hdyad]
          _ = 2 ^ (-(e2_2 - 84)).toNat * num := Nat.mul_comm _ _
  · have he_n : ¬ (e2_2 - 84 ≥ 0) := by omega
    simp only [he_r, he_n, ↓reduceIte] at hdyad ⊢
    have hpow : 2 ^ (-(e2_2 - 84)).toNat = 2 ^ (-e_raw).toNat * 2 ^ dE := by
      rw [← Nat.pow_add]; apply congrArg (2 ^ ·); dsimp only [dE]; omega
    by_cases hx : exp10 ≥ 0
    · have hnx : ¬ (exp10 < 0) := by omega
      simp only [hx, hnx, ↓reduceIte, Nat.mul_one] at hdyad ⊢
      rw [hm_eq', hpow]
      calc m_raw * 2 ^ dE * den = (m_raw * den) * 2 ^ dE := by ac_rfl
        _ = (2 ^ (-e_raw).toNat * num * 10 ^ exp10.toNat) * 2 ^ dE := by rw [hdyad]
        _ = 2 ^ (-e_raw).toNat * 2 ^ dE * num * 10 ^ exp10.toNat := by ac_rfl
    · have hlt : exp10 < 0 := by omega
      simp only [hx, hlt, ↓reduceIte, Nat.mul_one] at hdyad ⊢
      rw [hm_eq', hpow]
      calc m_raw * 2 ^ dE * den * 10 ^ (-exp10).toNat = (m_raw * den * 10 ^ (-exp10).toNat) * 2 ^ dE := by ac_rfl
        _ = (2 ^ (-e_raw).toNat * num) * 2 ^ dE := by rw [hdyad]
        _ = 2 ^ (-e_raw).toNat * 2 ^ dE * num := by ac_rfl

/-- Convert an exact shifted-limb equation `V * BASE^E_b * 2^(84 + negS) = m_norm * BASE^S_b * 2^posS`
    into `DyadicEqDecimal m_norm (e2_2 - 84) V (10^K2) e0`. -/
theorem dyadicEqDecimal_of_limb_exact (m_norm V K2 negS posS E_b S_b : Nat) (e2_2 e0 : Int)
    (he2_sp : e2_2 = Int.ofNat posS - Int.ofNat negS)
    (hKe0 : Int.ofNat K2 - e0 = 9 * (Int.ofNat S_b - Int.ofNat E_b))
    (hmul : V * BASE ^ E_b * 2 ^ (84 + negS) = m_norm * BASE ^ S_b * 2 ^ posS) :
    DyadicEqDecimal m_norm (e2_2 - 84) V (10 ^ K2) e0 := by
  have hBpow : ∀ n, BASE ^ n = 10 ^ (9 * n) := fun n => by rw [Nat.pow_mul]; rfl
  rw [hBpow E_b, hBpow S_b] at hmul
  have he2_sub : e2_2 - 84 = Int.ofNat posS - Int.ofNat (84 + negS) := by
    simp only [Int.ofNat_eq_natCast] at he2_sp ⊢; omega
  unfold DyadicEqDecimal
  by_cases h2 : e2_2 - 84 ≥ 0 <;> by_cases h10 : e0 ≥ 0
  · have h10n : ¬ (e0 < 0) := by omega
    simp only [h2, h10, h10n, ↓reduceIte, Nat.mul_one, Nat.one_mul]
    have hp2 : posS = (84 + negS) + (e2_2 - 84).toNat := by simp only [Int.ofNat_eq_natCast] at he2_sub; omega
    have hp10 : 9 * S_b + e0.toNat = 9 * E_b + K2 := by simp only [Int.ofNat_eq_natCast] at hKe0; omega
    have h1 : (m_norm * 2 ^ (e2_2 - 84).toNat * 10 ^ K2) * (10 ^ (9 * E_b) * 2 ^ (84 + negS)) =
        (V * 10 ^ e0.toNat) * (10 ^ (9 * E_b) * 2 ^ (84 + negS)) := by
      calc m_norm * 2 ^ (e2_2 - 84).toNat * 10 ^ K2 * (10 ^ (9 * E_b) * 2 ^ (84 + negS))
          = m_norm * (2 ^ (84 + negS) * 2 ^ (e2_2 - 84).toNat) * (10 ^ (9 * E_b) * 10 ^ K2) := by
              rw [Nat.mul_assoc (m_norm * 2 ^ (e2_2 - 84).toNat) (10 ^ K2),
                  ← Nat.mul_assoc (10 ^ K2) (10 ^ (9 * E_b)) (2 ^ (84 + negS)),
                  Nat.mul_comm (10 ^ K2 * 10 ^ (9 * E_b)) (2 ^ (84 + negS)),
                  ← Nat.mul_assoc (m_norm * 2 ^ (e2_2 - 84).toNat) (2 ^ (84 + negS)),
                  Nat.mul_assoc m_norm (2 ^ (e2_2 - 84).toNat) (2 ^ (84 + negS)),
                  Nat.mul_comm (2 ^ (e2_2 - 84).toNat) (2 ^ (84 + negS)),
                  Nat.mul_comm (10 ^ K2) (10 ^ (9 * E_b))]
        _ = m_norm * 2 ^ posS * (10 ^ (9 * S_b) * 10 ^ e0.toNat) := by
            rw [← Nat.pow_add, ← hp2, ← Nat.pow_add, ← hp10, Nat.pow_add]
        _ = (m_norm * 10 ^ (9 * S_b) * 2 ^ posS) * 10 ^ e0.toNat := by
            rw [← Nat.mul_assoc (m_norm * 2 ^ posS) (10 ^ (9 * S_b)) (10 ^ e0.toNat),
                Nat.mul_assoc m_norm (2 ^ posS) (10 ^ (9 * S_b)),
                Nat.mul_comm (2 ^ posS) (10 ^ (9 * S_b)),
                ← Nat.mul_assoc m_norm (10 ^ (9 * S_b)) (2 ^ posS)]
        _ = (V * 10 ^ (9 * E_b) * 2 ^ (84 + negS)) * 10 ^ e0.toNat := by rw [← hmul]
        _ = V * 10 ^ e0.toNat * (10 ^ (9 * E_b) * 2 ^ (84 + negS)) := by
            rw [Nat.mul_assoc V (10 ^ (9 * E_b)) (2 ^ (84 + negS)),
                Nat.mul_assoc V (10 ^ (9 * E_b) * 2 ^ (84 + negS)) (10 ^ e0.toNat),
                Nat.mul_comm (10 ^ (9 * E_b) * 2 ^ (84 + negS)) (10 ^ e0.toNat),
                ← Nat.mul_assoc V (10 ^ e0.toNat)]
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) h1
  · have h10lt : e0 < 0 := by omega
    simp only [h2, h10, h10lt, ↓reduceIte, Nat.mul_one, Nat.one_mul]
    have hp2 : posS = (84 + negS) + (e2_2 - 84).toNat := by simp only [Int.ofNat_eq_natCast] at he2_sub; omega
    have hp10 : 9 * S_b = 9 * E_b + K2 + (-e0).toNat := by simp only [Int.ofNat_eq_natCast] at hKe0; omega
    have h1 : (m_norm * 2 ^ (e2_2 - 84).toNat * 10 ^ K2 * 10 ^ (-e0).toNat) * (10 ^ (9 * E_b) * 2 ^ (84 + negS)) =
        V * (10 ^ (9 * E_b) * 2 ^ (84 + negS)) := by
      calc m_norm * 2 ^ (e2_2 - 84).toNat * 10 ^ K2 * 10 ^ (-e0).toNat * (10 ^ (9 * E_b) * 2 ^ (84 + negS))
          = m_norm * (10 ^ (9 * E_b) * 10 ^ K2 * 10 ^ (-e0).toNat) * (2 ^ (84 + negS) * 2 ^ (e2_2 - 84).toNat) := by
              rw [Nat.mul_assoc (m_norm * 2 ^ (e2_2 - 84).toNat) (10 ^ K2) (10 ^ (-e0).toNat),
                  Nat.mul_assoc (m_norm * 2 ^ (e2_2 - 84).toNat) (10 ^ K2 * 10 ^ (-e0).toNat),
                  ← Nat.mul_assoc (10 ^ K2 * 10 ^ (-e0).toNat) (10 ^ (9 * E_b)) (2 ^ (84 + negS)),
                  Nat.mul_comm (10 ^ K2 * 10 ^ (-e0).toNat) (10 ^ (9 * E_b)),
                  ← Nat.mul_assoc (10 ^ (9 * E_b)) (10 ^ K2) (10 ^ (-e0).toNat),
                  ← Nat.mul_assoc (m_norm * 2 ^ (e2_2 - 84).toNat) _ (2 ^ (84 + negS)),
                  Nat.mul_assoc m_norm (2 ^ (e2_2 - 84).toNat),
                  Nat.mul_comm (2 ^ (e2_2 - 84).toNat) (10 ^ (9 * E_b) * 10 ^ K2 * 10 ^ (-e0).toNat),
                  ← Nat.mul_assoc m_norm (10 ^ (9 * E_b) * 10 ^ K2 * 10 ^ (-e0).toNat),
                  Nat.mul_assoc (m_norm * (10 ^ (9 * E_b) * 10 ^ K2 * 10 ^ (-e0).toNat)),
                  Nat.mul_comm (2 ^ (e2_2 - 84).toNat) (2 ^ (84 + negS))]
        _ = m_norm * 10 ^ (9 * S_b) * 2 ^ posS := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← hp10, ← Nat.pow_add, ← hp2]
        _ = V * 10 ^ (9 * E_b) * 2 ^ (84 + negS) := hmul.symm
        _ = V * (10 ^ (9 * E_b) * 2 ^ (84 + negS)) := Nat.mul_assoc _ _ _
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) h1
  · have h10n : ¬ (e0 < 0) := by omega
    simp only [h2, h10, h10n, ↓reduceIte, Nat.mul_one]
    have hp2 : 84 + negS = posS + (-(e2_2 - 84)).toNat := by simp only [Int.ofNat_eq_natCast] at he2_sub; omega
    have hp10 : 9 * S_b + e0.toNat = 9 * E_b + K2 := by simp only [Int.ofNat_eq_natCast] at hKe0; omega
    have h1 : (m_norm * 10 ^ K2) * (10 ^ (9 * E_b) * 2 ^ posS) =
        (2 ^ (-(e2_2 - 84)).toNat * V * 10 ^ e0.toNat) * (10 ^ (9 * E_b) * 2 ^ posS) := by
      calc m_norm * 10 ^ K2 * (10 ^ (9 * E_b) * 2 ^ posS)
          = m_norm * (10 ^ (9 * E_b) * 10 ^ K2) * 2 ^ posS := by
              rw [← Nat.mul_assoc (m_norm * 10 ^ K2) (10 ^ (9 * E_b)) (2 ^ posS),
                  Nat.mul_assoc m_norm (10 ^ K2) (10 ^ (9 * E_b)),
                  Nat.mul_comm (10 ^ K2) (10 ^ (9 * E_b))]
        _ = m_norm * (10 ^ (9 * S_b) * 10 ^ e0.toNat) * 2 ^ posS := by rw [← Nat.pow_add, ← hp10, Nat.pow_add]
        _ = (m_norm * 10 ^ (9 * S_b) * 2 ^ posS) * 10 ^ e0.toNat := by
            rw [← Nat.mul_assoc m_norm (10 ^ (9 * S_b)) (10 ^ e0.toNat),
                Nat.mul_assoc (m_norm * 10 ^ (9 * S_b)) (10 ^ e0.toNat) (2 ^ posS),
                Nat.mul_comm (10 ^ e0.toNat) (2 ^ posS),
                ← Nat.mul_assoc (m_norm * 10 ^ (9 * S_b)) (2 ^ posS) (10 ^ e0.toNat)]
        _ = (V * 10 ^ (9 * E_b) * 2 ^ (84 + negS)) * 10 ^ e0.toNat := by rw [← hmul]
        _ = 2 ^ (-(e2_2 - 84)).toNat * V * 10 ^ e0.toNat * (10 ^ (9 * E_b) * 2 ^ posS) := by
            rw [hp2, Nat.pow_add,
                Nat.mul_comm (2 ^ posS) (2 ^ (-(e2_2 - 84)).toNat),
                ← Nat.mul_assoc (V * 10 ^ (9 * E_b)) (2 ^ (-(e2_2 - 84)).toNat) (2 ^ posS),
                Nat.mul_assoc V (10 ^ (9 * E_b)) (2 ^ (-(e2_2 - 84)).toNat),
                Nat.mul_comm (10 ^ (9 * E_b)) (2 ^ (-(e2_2 - 84)).toNat),
                ← Nat.mul_assoc V (2 ^ (-(e2_2 - 84)).toNat) (10 ^ (9 * E_b)),
                Nat.mul_comm V (2 ^ (-(e2_2 - 84)).toNat),
                Nat.mul_assoc (2 ^ (-(e2_2 - 84)).toNat * V) (10 ^ (9 * E_b)) (2 ^ posS),
                Nat.mul_assoc (2 ^ (-(e2_2 - 84)).toNat * V) (10 ^ (9 * E_b) * 2 ^ posS) (10 ^ e0.toNat),
                Nat.mul_comm (10 ^ (9 * E_b) * 2 ^ posS) (10 ^ e0.toNat),
                ← Nat.mul_assoc (2 ^ (-(e2_2 - 84)).toNat * V) (10 ^ e0.toNat)]
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) h1
  · have h10lt : e0 < 0 := by omega
    simp only [h2, h10, h10lt, ↓reduceIte, Nat.mul_one]
    have hp2 : 84 + negS = posS + (-(e2_2 - 84)).toNat := by simp only [Int.ofNat_eq_natCast] at he2_sub; omega
    have hp10 : 9 * S_b = 9 * E_b + K2 + (-e0).toNat := by simp only [Int.ofNat_eq_natCast] at hKe0; omega
    have h1 : (m_norm * 10 ^ K2 * 10 ^ (-e0).toNat) * (10 ^ (9 * E_b) * 2 ^ posS) =
        (2 ^ (-(e2_2 - 84)).toNat * V) * (10 ^ (9 * E_b) * 2 ^ posS) := by
      calc m_norm * 10 ^ K2 * 10 ^ (-e0).toNat * (10 ^ (9 * E_b) * 2 ^ posS)
          = m_norm * (10 ^ (9 * E_b) * 10 ^ K2 * 10 ^ (-e0).toNat) * 2 ^ posS := by
              rw [← Nat.mul_assoc (m_norm * 10 ^ K2 * 10 ^ (-e0).toNat) (10 ^ (9 * E_b)) (2 ^ posS),
                  Nat.mul_assoc m_norm (10 ^ K2) (10 ^ (-e0).toNat),
                  Nat.mul_assoc m_norm (10 ^ K2 * 10 ^ (-e0).toNat) (10 ^ (9 * E_b)),
                  Nat.mul_comm (10 ^ K2 * 10 ^ (-e0).toNat) (10 ^ (9 * E_b)),
                  ← Nat.mul_assoc (10 ^ (9 * E_b)) (10 ^ K2) (10 ^ (-e0).toNat)]
        _ = m_norm * 10 ^ (9 * S_b) * 2 ^ posS := by rw [← Nat.pow_add, ← Nat.pow_add, ← hp10]
        _ = V * 10 ^ (9 * E_b) * 2 ^ (84 + negS) := hmul.symm
        _ = 2 ^ (-(e2_2 - 84)).toNat * V * (10 ^ (9 * E_b) * 2 ^ posS) := by
            rw [hp2, Nat.pow_add,
                Nat.mul_comm (2 ^ posS) (2 ^ (-(e2_2 - 84)).toNat),
                ← Nat.mul_assoc (V * 10 ^ (9 * E_b)) (2 ^ (-(e2_2 - 84)).toNat) (2 ^ posS),
                Nat.mul_assoc V (10 ^ (9 * E_b)) (2 ^ (-(e2_2 - 84)).toNat),
                Nat.mul_comm (10 ^ (9 * E_b)) (2 ^ (-(e2_2 - 84)).toNat),
                ← Nat.mul_assoc V (2 ^ (-(e2_2 - 84)).toNat) (10 ^ (9 * E_b)),
                Nat.mul_comm V (2 ^ (-(e2_2 - 84)).toNat),
                Nat.mul_assoc (2 ^ (-(e2_2 - 84)).toNat * V) (10 ^ (9 * E_b)) (2 ^ posS)]
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) h1

/-- Extract the exact half-decimal equation needed by `exact_half_dec_bounded` from
    `DyadicEqDecimal m_norm (e2_2 - 84) num den exp10` and `2 * num * 10^(prec - 1) = M * den`. -/
theorem half_dec_eq_of_dyadic (m_norm num den prec M negE2 : Nat) (e2_2 exp10 : Int)
    (hp1 : 1 ≤ prec) (hden_pos : 0 < den)
    (he2_neg : e2_2 < 0) (hnegE2 : negE2 = (-e2_2).toNat)
    (hdyad : DyadicEqDecimal m_norm (e2_2 - 84) num den exp10)
    (hnum_M : 2 * num * 10 ^ (prec - 1) = M * den) :
    let t := exp10 - Int.ofNat prec + 1
    (if t ≥ 0 then m_norm else m_norm * 5 ^ (-t).toNat) * (if t ≥ 0 then 1 else 2 ^ ((-t).toNat + 1)) =
    (if t ≥ 0 then M * 5 ^ t.toNat * 2 ^ (t.toNat + 83 + negE2) else M * 2 ^ (84 + negE2)) := by
  have h2_neg : ¬ (e2_2 - 84 ≥ 0) := by omega
  have h2_toNat : (-(e2_2 - 84)).toNat = 84 + negE2 := by rw [hnegE2]; omega
  unfold DyadicEqDecimal at hdyad
  simp only [h2_neg, h2_toNat, ↓reduceIte] at hdyad
  intro t
  by_cases ht : t ≥ 0
  · have hexp_nn : exp10 ≥ 0 := by dsimp only [t] at ht; simp only [Int.ofNat_eq_natCast] at ht; omega
    have hexp_nlt : ¬ (exp10 < 0) := by omega
    simp only [hexp_nn, hexp_nlt, ↓reduceIte, Nat.mul_one] at hdyad
    simp only [ht, ↓reduceIte, Nat.mul_one]
    have hexp_sp : exp10.toNat = (prec - 1) + t.toNat := by
      dsimp only [t] at ht ⊢; simp only [Int.ofNat_eq_natCast] at ht ⊢; omega
    have h1 : m_norm * (2 * den) = (M * 5 ^ t.toNat * 2 ^ (t.toNat + 83 + negE2)) * (2 * den) := by
      calc m_norm * (2 * den) = 2 * (m_norm * den) := by
              rw [Nat.mul_comm 2 den, ← Nat.mul_assoc, Nat.mul_comm (m_norm * den) 2]
        _ = 2 * (2 ^ (84 + negE2) * num * 10 ^ exp10.toNat) := by rw [hdyad]
        _ = (2 * num * 10 ^ (prec - 1)) * 10 ^ t.toNat * 2 ^ (84 + negE2) := by
            rw [hexp_sp, Nat.pow_add 10,
                Nat.mul_comm (2 ^ (84 + negE2)) num,
                ← Nat.mul_assoc 2 (num * 2 ^ (84 + negE2)),
                ← Nat.mul_assoc 2 num (2 ^ (84 + negE2)),
                Nat.mul_assoc (2 * num) (2 ^ (84 + negE2)),
                Nat.mul_comm (2 ^ (84 + negE2)) (10 ^ (prec - 1) * 10 ^ t.toNat),
                ← Nat.mul_assoc (2 * num) (10 ^ (prec - 1) * 10 ^ t.toNat),
                ← Nat.mul_assoc (2 * num) (10 ^ (prec - 1)) (10 ^ t.toNat)]
        _ = (M * den) * (2 ^ t.toNat * 5 ^ t.toNat) * 2 ^ (84 + negE2) := by
            rw [hnum_M, show 10 ^ t.toNat = 2 ^ t.toNat * 5 ^ t.toNat by rw [← Nat.mul_pow]]
        _ = M * 5 ^ t.toNat * (2 ^ t.toNat * 2 ^ (84 + negE2)) * den := by
            rw [Nat.mul_comm (2 ^ t.toNat) (5 ^ t.toNat),
                Nat.mul_assoc M den (5 ^ t.toNat * 2 ^ t.toNat),
                Nat.mul_comm den (5 ^ t.toNat * 2 ^ t.toNat),
                ← Nat.mul_assoc M (5 ^ t.toNat * 2 ^ t.toNat) den,
                Nat.mul_assoc (M * (5 ^ t.toNat * 2 ^ t.toNat)) den (2 ^ (84 + negE2)),
                Nat.mul_comm den (2 ^ (84 + negE2)),
                ← Nat.mul_assoc (M * (5 ^ t.toNat * 2 ^ t.toNat)) (2 ^ (84 + negE2)) den,
                ← Nat.mul_assoc M (5 ^ t.toNat) (2 ^ t.toNat),
                Nat.mul_assoc (M * 5 ^ t.toNat) (2 ^ t.toNat) (2 ^ (84 + negE2))]
        _ = M * 5 ^ t.toNat * (2 ^ (t.toNat + 83 + negE2) * 2) * den := by
            rw [← Nat.pow_add, ← Nat.pow_succ, show t.toNat + (84 + negE2) = t.toNat + 83 + negE2 + 1 by omega]
        _ = M * 5 ^ t.toNat * 2 ^ (t.toNat + 83 + negE2) * (2 * den) := by
            rw [← Nat.mul_assoc (M * 5 ^ t.toNat) (2 ^ (t.toNat + 83 + negE2)) 2,
                Nat.mul_assoc (M * 5 ^ t.toNat * 2 ^ (t.toNat + 83 + negE2)) 2 den]
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) hden_pos) h1
  · simp only [ht, ↓reduceIte]
    by_cases hexp_nn : exp10 ≥ 0
    · have hexp_nlt : ¬ (exp10 < 0) := by omega
      simp only [hexp_nn, hexp_nlt, ↓reduceIte, Nat.mul_one] at hdyad
      have hadd : exp10.toNat + (-t).toNat = prec - 1 := by
        dsimp only [t] at ht ⊢; simp only [Int.ofNat_eq_natCast] at ht ⊢; omega
      have h1 : (m_norm * 5 ^ (-t).toNat * 2 ^ ((-t).toNat + 1)) * den = (M * 2 ^ (84 + negE2)) * den := by
        calc m_norm * 5 ^ (-t).toNat * 2 ^ ((-t).toNat + 1) * den
            = (m_norm * den) * (2 ^ (-t).toNat * 5 ^ (-t).toNat) * 2 := by
                rw [Nat.pow_succ,
                    ← Nat.mul_assoc (m_norm * 5 ^ (-t).toNat) (2 ^ (-t).toNat) 2,
                    Nat.mul_assoc (m_norm * 5 ^ (-t).toNat * 2 ^ (-t).toNat) 2 den,
                    Nat.mul_comm 2 den,
                    ← Nat.mul_assoc (m_norm * 5 ^ (-t).toNat * 2 ^ (-t).toNat) den 2,
                    Nat.mul_assoc m_norm (5 ^ (-t).toNat) (2 ^ (-t).toNat),
                    Nat.mul_comm (5 ^ (-t).toNat) (2 ^ (-t).toNat),
                    Nat.mul_assoc m_norm (2 ^ (-t).toNat * 5 ^ (-t).toNat) den,
                    Nat.mul_comm (2 ^ (-t).toNat * 5 ^ (-t).toNat) den,
                    ← Nat.mul_assoc m_norm den (2 ^ (-t).toNat * 5 ^ (-t).toNat)]
          _ = (2 ^ (84 + negE2) * num * 10 ^ exp10.toNat) * 10 ^ (-t).toNat * 2 := by
              rw [hdyad, ← Nat.mul_pow]
          _ = (2 * num * (10 ^ exp10.toNat * 10 ^ (-t).toNat)) * 2 ^ (84 + negE2) := by
              rw [Nat.mul_assoc (2 ^ (84 + negE2) * num) (10 ^ exp10.toNat) (10 ^ (-t).toNat),
                  Nat.mul_comm (2 ^ (84 + negE2)) num,
                  Nat.mul_assoc num (2 ^ (84 + negE2)),
                  Nat.mul_comm (2 ^ (84 + negE2)) (10 ^ exp10.toNat * 10 ^ (-t).toNat),
                  ← Nat.mul_assoc num (10 ^ exp10.toNat * 10 ^ (-t).toNat) (2 ^ (84 + negE2)),
                  Nat.mul_assoc (num * (10 ^ exp10.toNat * 10 ^ (-t).toNat)) (2 ^ (84 + negE2)) 2,
                  Nat.mul_comm (2 ^ (84 + negE2)) 2,
                  ← Nat.mul_assoc (num * (10 ^ exp10.toNat * 10 ^ (-t).toNat)) 2 (2 ^ (84 + negE2)),
                  Nat.mul_comm (num * (10 ^ exp10.toNat * 10 ^ (-t).toNat)) 2,
                  ← Nat.mul_assoc 2 num (10 ^ exp10.toNat * 10 ^ (-t).toNat)]
          _ = (2 * num * 10 ^ (prec - 1)) * 2 ^ (84 + negE2) := by rw [← Nat.pow_add, hadd]
          _ = M * 2 ^ (84 + negE2) * den := by
              rw [hnum_M, Nat.mul_assoc M den (2 ^ (84 + negE2)),
                  Nat.mul_comm den (2 ^ (84 + negE2)),
                  ← Nat.mul_assoc M (2 ^ (84 + negE2)) den]
      exact Nat.eq_of_mul_eq_mul_right hden_pos h1
    · have hexp_lt : exp10 < 0 := by omega
      simp only [hexp_nn, hexp_lt, ↓reduceIte, Nat.mul_one] at hdyad
      have hsub : (-t).toNat = (prec - 1) + (-exp10).toNat := by
        dsimp only [t] at ht ⊢; simp only [Int.ofNat_eq_natCast] at ht ⊢; omega
      have h1 : (m_norm * 5 ^ (-t).toNat * 2 ^ ((-t).toNat + 1)) * den = (M * 2 ^ (84 + negE2)) * den := by
        rw [hsub, Nat.pow_add 5, show prec - 1 + (-exp10).toNat + 1 = (prec - 1) + (-exp10).toNat + 1 by omega,
            Nat.pow_succ 2, Nat.pow_add 2]
        calc m_norm * (5 ^ (prec - 1) * 5 ^ (-exp10).toNat) * (2 ^ (prec - 1) * 2 ^ (-exp10).toNat * 2) * den
            = (m_norm * den * (2 ^ (-exp10).toNat * 5 ^ (-exp10).toNat)) * (2 ^ (prec - 1) * 5 ^ (prec - 1)) * 2 := by
                rw [← Nat.mul_assoc (m_norm * (5 ^ (prec - 1) * 5 ^ (-exp10).toNat)) (2 ^ (prec - 1) * 2 ^ (-exp10).toNat) 2,
                    Nat.mul_assoc (m_norm * (5 ^ (prec - 1) * 5 ^ (-exp10).toNat) * (2 ^ (prec - 1) * 2 ^ (-exp10).toNat)) 2 den,
                    Nat.mul_comm 2 den,
                    ← Nat.mul_assoc (m_norm * (5 ^ (prec - 1) * 5 ^ (-exp10).toNat) * (2 ^ (prec - 1) * 2 ^ (-exp10).toNat)) den 2,
                    Nat.mul_assoc m_norm (5 ^ (prec - 1) * 5 ^ (-exp10).toNat) (2 ^ (prec - 1) * 2 ^ (-exp10).toNat),
                    Nat.mul_assoc m_norm ((5 ^ (prec - 1) * 5 ^ (-exp10).toNat) * (2 ^ (prec - 1) * 2 ^ (-exp10).toNat)) den,
                    Nat.mul_comm ((5 ^ (prec - 1) * 5 ^ (-exp10).toNat) * (2 ^ (prec - 1) * 2 ^ (-exp10).toNat)) den,
                    ← Nat.mul_assoc m_norm den,
                    show (5 ^ (prec - 1) * 5 ^ (-exp10).toNat) * (2 ^ (prec - 1) * 2 ^ (-exp10).toNat) =
                      (2 ^ (-exp10).toNat * 5 ^ (-exp10).toNat) * (2 ^ (prec - 1) * 5 ^ (prec - 1)) by
                      rw [Nat.mul_comm (5 ^ (prec - 1)) (5 ^ (-exp10).toNat),
                          Nat.mul_comm (2 ^ (prec - 1)) (2 ^ (-exp10).toNat),
                          Nat.mul_assoc (5 ^ (-exp10).toNat) (5 ^ (prec - 1)),
                          ← Nat.mul_assoc (5 ^ (prec - 1)) (2 ^ (-exp10).toNat) (2 ^ (prec - 1)),
                          Nat.mul_comm (5 ^ (prec - 1)) (2 ^ (-exp10).toNat),
                          Nat.mul_assoc (2 ^ (-exp10).toNat) (5 ^ (prec - 1)) (2 ^ (prec - 1)),
                          ← Nat.mul_assoc (5 ^ (-exp10).toNat) (2 ^ (-exp10).toNat),
                          Nat.mul_comm (5 ^ (-exp10).toNat) (2 ^ (-exp10).toNat),
                          Nat.mul_comm (5 ^ (prec - 1)) (2 ^ (prec - 1))],
                    ← Nat.mul_assoc (m_norm * den)]
          _ = (m_norm * den * 10 ^ (-exp10).toNat) * 10 ^ (prec - 1) * 2 := by rw [← Nat.mul_pow, ← Nat.mul_pow]
          _ = (2 ^ (84 + negE2) * num) * 10 ^ (prec - 1) * 2 := by rw [hdyad]
          _ = (2 * num * 10 ^ (prec - 1)) * 2 ^ (84 + negE2) := by
              rw [Nat.mul_comm (2 ^ (84 + negE2)) num,
                  Nat.mul_assoc num (2 ^ (84 + negE2)) (10 ^ (prec - 1)),
                  Nat.mul_comm (2 ^ (84 + negE2)) (10 ^ (prec - 1)),
                  ← Nat.mul_assoc num (10 ^ (prec - 1)) (2 ^ (84 + negE2)),
                  Nat.mul_assoc (num * 10 ^ (prec - 1)) (2 ^ (84 + negE2)) 2,
                  Nat.mul_comm (2 ^ (84 + negE2)) 2,
                  ← Nat.mul_assoc (num * 10 ^ (prec - 1)) 2 (2 ^ (84 + negE2)),
                  Nat.mul_comm (num * 10 ^ (prec - 1)) 2,
                  ← Nat.mul_assoc 2 num (10 ^ (prec - 1))]
          _ = M * 2 ^ (84 + negE2) * den := by
              rw [hnum_M, Nat.mul_assoc M den (2 ^ (84 + negE2)),
                  Nat.mul_comm den (2 ^ (84 + negE2)),
                  ← Nat.mul_assoc M (2 ^ (84 + negE2)) den]
      exact Nat.eq_of_mul_eq_mul_right hden_pos h1

end

end VerifiedLibraries.Musl.Pure.FmtFp
