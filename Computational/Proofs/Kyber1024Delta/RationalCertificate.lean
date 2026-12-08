/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Kyber1024Delta.Common -- proof-setup: allow-public-import
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact-Rational W2 Chernoff Certificate (`Kyber1024Delta.RationalCertificate`)

Exact rational MGF definitions (`λ = 5/4`), residue-wise upper bounds across all `3329` elements of
`ZMod 3329`, and the headline W2 Chernoff numerical certificate `< 2^-112` for Kyber-1024.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Kyber1024Delta.RationalCertificate

open CryptoGames.MLKEM (
  compressCoeff
  decompressCoeff
  mlkemQ
)
open Computational.Proofs.Kyber1024Delta.Common (
  cbd2Support
  cbd2WeightQ
  centeredZMod
  centeredZMod_cast_eq
  centeredZMod_of_int_bounds
  compressErrZMod
)

/-- Rational Chernoff base `λ = 5 / 4` for the W2 Kyber-1024 certificate. -/
@[expose] def lamW2 : Rat := 5 / 4

/-- Rational MGF `E_{x ← CBD_2}[λ^{t x}]` of `CBD_2` at base `lamW2 = 5 / 4`. -/
@[expose] def cbd2Mgf (t : Int) : Rat :=
  (cbd2Support.map fun x => cbd2WeightQ x * lamW2 ^ (t * x)).sum

/-- Exact expected product `E_{x, y ← CBD_2}[λ^{x y}]`. -/
@[expose] def termA : Rat :=
  (cbd2Support.map fun x => cbd2WeightQ x * cbd2Mgf x).sum

/-- Residue-conditioned `d = 11` ciphertext term `E_{e ← CBD_2}[cbd2Mgf(e + compressErr_11(w + e))]`. -/
@[expose] def termGAt (w : ZMod mlkemQ) : Rat :=
  (cbd2Support.map fun e =>
    cbd2WeightQ e * cbd2Mgf (e + compressErrZMod 11 (w + (e : ZMod mlkemQ)))).sum

/-- Residue-conditioned `d = 5` ciphertext term `E_{e ← CBD_2}[λ^{σ · centered(Decompress_5(Compress_5(v0 + e)) - v0)}]`. -/
@[expose] def termHAt (v0 : ZMod mlkemQ) (σ : Int) : Rat :=
  (cbd2Support.map fun e =>
    cbd2WeightQ e *
      lamW2 ^ (σ * centeredZMod
        ((decompressCoeff 5 (compressCoeff 5 (v0 + (e : ZMod mlkemQ)).val) : ZMod mlkemQ) - v0))).sum

/-- Exact closed-form constant for `termA`. -/
@[expose] def constA : Rat := 21003361 / 20480000

/-- Exact uniform upper bound across `ZMod 3329` for `termGAt`. -/
@[expose] def constG : Rat := 4361761 / 4096000

/-- Clean rational upper bound (`⌈H⌉ = 82108`, vs. `H ≈ 82107.331894`) across `ZMod 3329` for `termHAt`. -/
@[expose] def constH : Rat := 82108

theorem lamW2_pos : (0 : Rat) < lamW2 := by
  unfold lamW2
  norm_num

theorem cbd2WeightQ_nonneg (k : Int) : 0 ≤ cbd2WeightQ k := by
  unfold cbd2WeightQ
  split_ifs <;> norm_num

private theorem cbd2_sum_nonneg (f : Int → Rat) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (cbd2Support.map fun x => cbd2WeightQ x * f x).sum :=
  List.sum_nonneg fun _ h =>
    by rcases List.mem_map.mp h with ⟨x, _, rfl⟩; exact mul_nonneg (cbd2WeightQ_nonneg x) (hf x)

theorem cbd2Mgf_nonneg (t : Int) : 0 ≤ cbd2Mgf t :=
  cbd2_sum_nonneg _ fun _ => zpow_nonneg lamW2_pos.le _

theorem termA_eq : termA = constA := by
  simp only [termA, cbd2Mgf, cbd2Support, cbd2WeightQ, lamW2, constA,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num

theorem termGAt_nonneg (w : ZMod mlkemQ) : 0 ≤ termGAt w :=
  cbd2_sum_nonneg _ fun _ => cbd2Mgf_nonneg _

theorem termHAt_nonneg (v0 : ZMod mlkemQ) (σ : Int) : 0 ≤ termHAt v0 σ :=
  cbd2_sum_nonneg _ fun _ => zpow_nonneg lamW2_pos.le _

/-! ### Step-by-`1` Residue Helper in `ZMod 3329` -/

private theorem val_add_one (x : ZMod mlkemQ) :
    (x.val = 3328 ∧ (x + 1).val = 0) ∨ (x.val < 3328 ∧ (x + 1).val = x.val + 1) := by
  have hx : x.val < 3329 := ZMod.val_lt x
  by_cases h3328 : x.val = 3328
  · left
    refine ⟨h3328, ?_⟩
    rw [show x = (3328 : ZMod mlkemQ) by rw [← ZMod.natCast_zmod_val x, h3328]; rfl]
    decide
  · right
    refine ⟨by omega, ?_⟩
    rw [show x + 1 = ((x.val + 1 : Nat) : ZMod mlkemQ) by push_cast; rw [ZMod.natCast_zmod_val]]
    exact ZMod.val_cast_of_lt (by dsimp [mlkemQ]; omega)

/-! ### Uniform Bound `termGAt w ≤ constG` -/

private def err11Int (u : Nat) : Int :=
  (((((u * 2048 + 1664) / 3329) * 3329 + 1024) / 2048 : Nat) : Int) - (u : Int)

private theorem err11Int_bounds (u : Nat) : -1 ≤ err11Int u ∧ err11Int u ≤ 1 := by
  unfold err11Int
  set q0 := (u * 2048 + 1664) / 3329
  set r0 := (u * 2048 + 1664) % 3329
  have hdiv0 : 3329 * q0 + r0 = u * 2048 + 1664 := Nat.div_add_mod _ 3329
  have hr0 : r0 < 3329 := Nat.mod_lt _ (by omega)
  set d0 := (q0 * 3329 + 1024) / 2048
  set r1 := (q0 * 3329 + 1024) % 2048
  have hdiv1 : 2048 * d0 + r1 = q0 * 3329 + 1024 := Nat.div_add_mod _ 2048
  have hr1 : r1 < 2048 := Nat.mod_lt _ (by omega)
  clear_value q0 r0 d0 r1; omega

private theorem compressErrZMod_11_eq (x : ZMod mlkemQ) :
    compressErrZMod 11 x = err11Int x.val := by
  have hu : x.val < 3329 := ZMod.val_lt x
  have hdec : decompressCoeff 11 (compressCoeff 11 x.val) =
      (((x.val * 2048 + 1664) / 3329) * 3329 + 1024) / 2048 := by
    unfold decompressCoeff compressCoeff mlkemQ
    simp only [show (11 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hu,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul,
      show (2 : Nat) ^ 11 = 2048 from rfl, show (2 : Nat) ^ (11 - 1) = 1024 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : (x.val * 2048 + 1664) / 3329 < 2048)]
  unfold compressErrZMod
  rw [hdec]
  have hb := err11Int_bounds x.val
  rw [show ((((((x.val * 2048 + 1664) / 3329) * 3329 + 1024) / 2048 : Nat) : ZMod mlkemQ) - x) =
      (err11Int x.val : ZMod mlkemQ) by
    unfold err11Int; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]]
  exact centeredZMod_of_int_bounds (by omega) (by omega)

private theorem nat_div_eq {a b k : Nat} (hb : 0 < b) (hlo : k * b ≤ a) (hhi : a < (k + 1) * b) :
    a / b = k :=
  le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr hhi)) ((Nat.le_div_iff_mul_le hb).mpr hlo)

private theorem err11Int_adj (u : Nat) : err11Int u = 0 ∨ err11Int (u + 1) = 0 := by
  unfold err11Int
  set q0 := (u * 2048 + 1664) / 3329
  set rem := (u * 2048 + 1664) % 3329
  have hdiv : 3329 * q0 + rem = u * 2048 + 1664 := Nat.div_add_mod _ 3329
  have hrem : rem < 3329 := Nat.mod_lt _ (by omega)
  clear_value q0 rem
  rw [show ((u + 1) * 2048 + 1664) / 3329 = q0 + (rem + 2048) / 3329 by
    rw [show (u + 1) * 2048 + 1664 = (rem + 2048) + q0 * 3329 by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]]
  by_cases hwrap : rem + 2048 < 3329
  · simp only [Nat.div_eq_of_lt hwrap, Nat.add_zero]
    by_cases h640 : rem ≤ 640
    · right
      have hd : (q0 * 3329 + 1024) / 2048 = u + 1 := nat_div_eq (by omega) (by omega) (by omega)
      rw [hd]
      exact sub_self _
    · left
      have hd : (q0 * 3329 + 1024) / 2048 = u := nat_div_eq (by omega) (by omega) (by omega)
      rw [hd]
      exact sub_self _
  · have hwrap1 : (rem + 2048) / 3329 = 1 := nat_div_eq (by omega) (by omega) (by omega)
    rw [hwrap1]
    by_cases h2688 : rem ≤ 2688
    · left
      have hd : (q0 * 3329 + 1024) / 2048 = u := nat_div_eq (by omega) (by omega) (by omega)
      rw [hd]
      exact sub_self _
    · right
      have hd : ((q0 + 1) * 3329 + 1024) / 2048 = u + 1 := nat_div_eq (by omega) (by omega) (by omega)
      rw [hd]
      exact sub_self _

private theorem compressErrZMod_11_adj (x : ZMod mlkemQ) :
    compressErrZMod 11 x = 0 ∨ compressErrZMod 11 (x + 1) = 0 := by
  rw [compressErrZMod_11_eq x, compressErrZMod_11_eq (x + 1)]
  rcases val_add_one x with ⟨_, h0⟩ | ⟨_, hsucc⟩
  · right
    rw [h0]
    unfold err11Int
    omega
  · rw [hsucc]
    exact err11Int_adj x.val

private def mgfScaled (t : Int) : Int :=
  if t = 0 then 1024000000
  else if t = 1 ∨ t = -1 then 1049760000
  else if t = 2 ∨ t = -2 then 1130304400
  else 1275989841

private theorem mgfScaled_neg (t : Int) : mgfScaled (-t) = mgfScaled t := by
  unfold mgfScaled; split_ifs <;> first | rfl | omega

private theorem cbd2Mgf_eq_scaled {t : Int} (hlo : -3 ≤ t) (hhi : t ≤ 3) :
    cbd2Mgf t = (mgfScaled t : Rat) / 1024000000 := by
  have ht : t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [cbd2Mgf, cbd2Support, cbd2WeightQ, lamW2, mgfScaled,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num)

private theorem mgfScaled_le_max {t : Int} (hlo : -3 ≤ t) (hhi : t ≤ 3) :
    mgfScaled t ≤ 1275989841 := by
  have ht : t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold mgfScaled; decide)

private theorem g_pair_left_le {a0 a1 : Int}
    (hb0 : -1 ≤ a0 ∧ a0 ≤ 1) (hb1 : -1 ≤ a1 ∧ a1 ≤ 1) (h01 : a0 = 0 ∨ a1 = 0) :
    1 * mgfScaled (-2 + a0) + 4 * mgfScaled (-1 + a1) ≤ 5651522000 := by
  rcases h01 with rfl | rfl
  · have : a1 = -1 ∨ a1 = 0 ∨ a1 = 1 := by omega
    rcases this with rfl | rfl | rfl <;> (unfold mgfScaled; decide)
  · have : a0 = -1 ∨ a0 = 0 ∨ a0 = 1 := by omega
    rcases this with rfl | rfl | rfl <;> (unfold mgfScaled; decide)

private theorem g_scaled_le_of_adj {a0 a1 a2 a3 a4 : Int}
    (hb0 : -1 ≤ a0 ∧ a0 ≤ 1) (hb1 : -1 ≤ a1 ∧ a1 ≤ 1) (hb2 : -1 ≤ a2 ∧ a2 ≤ 1)
    (hb3 : -1 ≤ a3 ∧ a3 ≤ 1) (hb4 : -1 ≤ a4 ∧ a4 ≤ 1)
    (h01 : a0 = 0 ∨ a1 = 0) (h12 : a1 = 0 ∨ a2 = 0)
    (h23 : a2 = 0 ∨ a3 = 0) (h34 : a3 = 0 ∨ a4 = 0) :
    1 * mgfScaled (-2 + a0) + 4 * mgfScaled (-1 + a1) + 6 * mgfScaled (0 + a2) +
      4 * mgfScaled (1 + a3) + 1 * mgfScaled (2 + a4) ≤ 17447044000 := by
  have ha2 : a2 = 0 ∨ a2 = -1 ∨ a2 = 1 := by omega
  rcases ha2 with rfl | rfl | rfl
  · have hl := g_pair_left_le hb0 hb1 h01
    have hr := g_pair_left_le (a0 := -a4) (a1 := -a3) (by omega) (by omega) (by omega)
    rw [show -2 + -a4 = -(2 + a4) by ring, show -1 + -a3 = -(1 + a3) by ring,
      mgfScaled_neg, mgfScaled_neg] at hr
    have hc2 : mgfScaled (0 + 0) = 1024000000 := by
      unfold mgfScaled
      decide
    omega
  all_goals
    obtain ⟨rfl, rfl⟩ : a1 = 0 ∧ a3 = 0 := by omega
    have hm0 := mgfScaled_le_max (t := -2 + a0) (by omega) (by omega)
    have hm4 := mgfScaled_le_max (t := 2 + a4) (by omega) (by omega)
    have hc1 : mgfScaled (-1 + 0) = 1049760000 := by
      unfold mgfScaled
      decide
    have hc3 : mgfScaled (1 + 0) = 1049760000 := by
      unfold mgfScaled
      decide
    have hc2 : mgfScaled (0 + (-1)) = 1049760000 := by
      unfold mgfScaled
      decide
    have hc2' : mgfScaled (0 + 1) = 1049760000 := by
      unfold mgfScaled
      decide
    omega

theorem termGAt_le_constG (w : ZMod mlkemQ) : termGAt w ≤ constG := by
  have hb : ∀ k : Int, -1 ≤ compressErrZMod 11 (w + (k : ZMod mlkemQ)) ∧
      compressErrZMod 11 (w + (k : ZMod mlkemQ)) ≤ 1 := fun _ => by
    rw [compressErrZMod_11_eq]
    exact err11Int_bounds _
  have hadj : ∀ k : Int, compressErrZMod 11 (w + (k : ZMod mlkemQ)) = 0 ∨
      compressErrZMod 11 (w + ((k + 1 : Int) : ZMod mlkemQ)) = 0 := fun k => by
    rw [show w + ((k + 1 : Int) : ZMod mlkemQ) = (w + (k : ZMod mlkemQ)) + 1 by push_cast; ring]
    exact compressErrZMod_11_adj _
  have hsum_int := g_scaled_le_of_adj (hb (-2)) (hb (-1)) (hb 0) (hb 1) (hb 2)
    (hadj (-2)) (hadj (-1)) (hadj 0) (hadj 1)
  have hsum_rat : (1 * mgfScaled (-2 + compressErrZMod 11 (w + (-2 : Int))) +
      4 * mgfScaled (-1 + compressErrZMod 11 (w + (-1 : Int))) +
      6 * mgfScaled (0 + compressErrZMod 11 (w + (0 : Int))) +
      4 * mgfScaled (1 + compressErrZMod 11 (w + (1 : Int))) +
      1 * mgfScaled (2 + compressErrZMod 11 (w + (2 : Int))) : Rat) ≤ 17447044000 := by
    exact_mod_cast hsum_int
  simp only [termGAt, cbd2Support, cbd2WeightQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [cbd2Mgf_eq_scaled (by have := hb (-2); omega) (by have := hb (-2); omega),
    cbd2Mgf_eq_scaled (by have := hb (-1); omega) (by have := hb (-1); omega),
    cbd2Mgf_eq_scaled (by have := hb 0; omega) (by have := hb 0; omega),
    cbd2Mgf_eq_scaled (by have := hb 1; omega) (by have := hb 1; omega),
    cbd2Mgf_eq_scaled (by have := hb 2; omega) (by have := hb 2; omega)]
  unfold constG
  norm_num at *
  linarith

/-! ### Uniform Bound `termHAt v0 (±1) ≤ constH` -/

private def err5Int (u : Nat) : Int :=
  (((((u * 32 + 1664) / 3329) * 3329 + 16) / 32 : Nat) : Int) - (u : Int)

private theorem err5Int_bounds (u : Nat) : -52 ≤ err5Int u ∧ err5Int u ≤ 52 := by
  unfold err5Int
  set q0 := (u * 32 + 1664) / 3329
  set r0 := (u * 32 + 1664) % 3329
  have hdiv0 : 3329 * q0 + r0 = u * 32 + 1664 := Nat.div_add_mod _ 3329
  have hr0 : r0 < 3329 := Nat.mod_lt _ (by omega)
  set d0 := (q0 * 3329 + 16) / 32
  set r1 := (q0 * 3329 + 16) % 32
  have hdiv1 : 32 * d0 + r1 = q0 * 3329 + 16 := Nat.div_add_mod _ 32
  have hr1 : r1 < 32 := Nat.mod_lt _ (by omega)
  clear_value q0 r0 d0 r1; omega

private theorem compressErrZMod_5_eq (x : ZMod mlkemQ) :
    compressErrZMod 5 x = err5Int x.val := by
  have hu : x.val < 3329 := ZMod.val_lt x
  set q5 : Nat := (x.val * 32 + 1664) / 3329
  have hq_le : q5 ≤ 32 := by
    dsimp [q5]
    omega
  have hdec_mod : (decompressCoeff 5 (compressCoeff 5 x.val) : ZMod mlkemQ) =
      (((q5 * 3329 + 16) / 32 : Nat) : ZMod mlkemQ) := by
    unfold decompressCoeff compressCoeff mlkemQ
    simp only [show (5 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hu,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul,
      show (2 : Nat) ^ 5 = 32 from rfl, show (2 : Nat) ^ (5 - 1) = 16 from rfl]
    change (((q5 % 32 * 3329 + 16) / 32 : Nat) : ZMod 3329) = _
    by_cases hlt32 : q5 < 32
    · rw [Nat.mod_eq_of_lt hlt32]
    · rw [show q5 = 32 by omega]
      decide
  unfold compressErrZMod
  rw [hdec_mod]
  have hb := err5Int_bounds x.val
  rw [show ((((q5 * 3329 + 16) / 32 : Nat) : ZMod mlkemQ) - x) = (err5Int x.val : ZMod mlkemQ) by
    unfold err5Int; rw [show q5 = (x.val * 32 + 1664) / 3329 from rfl,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]]
  exact centeredZMod_of_int_bounds (by omega) (by omega)

private theorem err5Int_step (u : Nat) :
    err5Int (u + 1) = err5Int u - 1 ∨ (err5Int u ≤ -51 ∧ 51 ≤ err5Int (u + 1)) := by
  unfold err5Int
  set q0 := (u * 32 + 1664) / 3329
  set rem := (u * 32 + 1664) % 3329
  have hdiv : 3329 * q0 + rem = u * 32 + 1664 := Nat.div_add_mod _ 3329
  have hrem : rem < 3329 := Nat.mod_lt _ (by omega)
  clear_value q0 rem
  rw [show ((u + 1) * 32 + 1664) / 3329 = q0 + (rem + 32) / 3329 by
    rw [show (u + 1) * 32 + 1664 = (rem + 32) + q0 * 3329 by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]]
  by_cases hwrap : rem + 32 < 3329
  · left
    rw [Nat.div_eq_of_lt hwrap, Nat.add_zero]
    omega
  · right
    have hwrap1 : (rem + 32) / 3329 = 1 := nat_div_eq (by omega) (by omega) (by omega)
    rw [hwrap1]
    set d0 := (q0 * 3329 + 16) / 32
    set r0 := (q0 * 3329 + 16) % 32
    have hd0 : 32 * d0 + r0 = q0 * 3329 + 16 := Nat.div_add_mod _ 32
    have hr0 : r0 < 32 := Nat.mod_lt _ (by omega)
    set d1 := ((q0 + 1) * 3329 + 16) / 32
    set r1 := ((q0 + 1) * 3329 + 16) % 32
    have hd1 : 32 * d1 + r1 = (q0 + 1) * 3329 + 16 := Nat.div_add_mod _ 32
    have hr1 : r1 < 32 := Nat.mod_lt _ (by omega)
    clear_value d0 r0 d1 r1; omega

private theorem compressErrZMod_5_step (x : ZMod mlkemQ) :
    compressErrZMod 5 (x + 1) = compressErrZMod 5 x - 1 ∨
      (compressErrZMod 5 x ≤ -51 ∧ 51 ≤ compressErrZMod 5 (x + 1)) := by
  rw [compressErrZMod_5_eq x, compressErrZMod_5_eq (x + 1)]
  rcases val_add_one x with ⟨h3328, h0⟩ | ⟨_, hsucc⟩
  · left
    rw [h3328, h0]
    unfold err5Int
    omega
  · rw [hsucc]
    exact err5Int_step x.val

private theorem centered_decomp5_sub_eq (v0 : ZMod mlkemQ) {e : Int} (hlo : -2 ≤ e) (hhi : e ≤ 2) :
    centeredZMod ((decompressCoeff 5 (compressCoeff 5 (v0 + (e : ZMod mlkemQ)).val) : ZMod mlkemQ) - v0) =
      compressErrZMod 5 (v0 + (e : ZMod mlkemQ)) + e := by
  set x : ZMod mlkemQ := v0 + (e : ZMod mlkemQ)
  have hb : -52 ≤ compressErrZMod 5 x ∧ compressErrZMod 5 x ≤ 52 := by
    rw [compressErrZMod_5_eq]
    exact err5Int_bounds _
  rw [show ((decompressCoeff 5 (compressCoeff 5 x.val) : ZMod mlkemQ) - v0) =
      ((compressErrZMod 5 x + e : Int) : ZMod mlkemQ) by
    push_cast; unfold compressErrZMod; rw [centeredZMod_cast_eq]; dsimp [x]; ring]
  exact centeredZMod_of_int_bounds (by omega) (by omega)

private theorem weighted_sum_le_constH {e0 e1 e2 e3 e4 : Int}
    (h : (e0 ≤ 50 ∧ e1 ≤ 50 ∧ e2 ≤ 50 ∧ e3 ≤ 50 ∧ e4 ≤ 50) ∨
         (e0 ≤ 0 ∧ e1 ≤ 51 ∧ e2 ≤ 51 ∧ e3 ≤ 51 ∧ e4 ≤ 51) ∨
         (e0 ≤ 0 ∧ e1 ≤ 0 ∧ e2 ≤ 52 ∧ e3 ≤ 52 ∧ e4 ≤ 52) ∨
         (e0 ≤ 0 ∧ e1 ≤ 0 ∧ e2 ≤ 0 ∧ e3 ≤ 53 ∧ e4 ≤ 53) ∨
         (e0 ≤ 0 ∧ e1 ≤ 0 ∧ e2 ≤ 0 ∧ e3 ≤ 0 ∧ e4 ≤ 54)) :
    (1 / 16 : Rat) * lamW2 ^ e0 +
    ((4 / 16 : Rat) * lamW2 ^ e1 +
    ((6 / 16 : Rat) * lamW2 ^ e2 +
    ((4 / 16 : Rat) * lamW2 ^ e3 +
    ((1 / 16 : Rat) * lamW2 ^ e4 + 0)))) ≤ constH := by
  have h1 : (1 : Rat) ≤ lamW2 := by
    unfold lamW2
    norm_num
  have hstep : ∀ {b0 b1 b2 b3 b4 : Int}, e0 ≤ b0 → e1 ≤ b1 → e2 ≤ b2 → e3 ≤ b3 → e4 ≤ b4 →
      (1 / 16 : Rat) * lamW2 ^ b0 + ((4 / 16 : Rat) * lamW2 ^ b1 + ((6 / 16 : Rat) * lamW2 ^ b2 +
        ((4 / 16 : Rat) * lamW2 ^ b3 + ((1 / 16 : Rat) * lamW2 ^ b4 + 0)))) ≤ constH →
      (1 / 16 : Rat) * lamW2 ^ e0 + ((4 / 16 : Rat) * lamW2 ^ e1 + ((6 / 16 : Rat) * lamW2 ^ e2 +
        ((4 / 16 : Rat) * lamW2 ^ e3 + ((1 / 16 : Rat) * lamW2 ^ e4 + 0)))) ≤ constH := by
    intro b0 b1 b2 b3 b4 h0 h1' h2 h3 h4 hB
    have p0 := zpow_le_zpow_right₀ h1 h0
    have p1 := zpow_le_zpow_right₀ h1 h1'
    have p2 := zpow_le_zpow_right₀ h1 h2
    have p3 := zpow_le_zpow_right₀ h1 h3
    have p4 := zpow_le_zpow_right₀ h1 h4
    linarith
  rcases h with ⟨h0, h1', h2, h3, h4⟩ | ⟨h0, h1', h2, h3, h4⟩ |
    ⟨h0, h1', h2, h3, h4⟩ | ⟨h0, h1', h2, h3, h4⟩ | ⟨h0, h1', h2, h3, h4⟩ <;>
    exact hstep h0 h1' h2 h3 h4 (by unfold lamW2 constH; norm_num)

private theorem step5_pos_cases {c0 c1 c2 c3 c4 : Int}
    (hb0 : -52 ≤ c0 ∧ c0 ≤ 52) (hb1 : -52 ≤ c1 ∧ c1 ≤ 52) (hb2 : -52 ≤ c2 ∧ c2 ≤ 52)
    (hb3 : -52 ≤ c3 ∧ c3 ≤ 52) (hb4 : -52 ≤ c4 ∧ c4 ≤ 52)
    (hs01 : c1 = c0 - 1 ∨ (c0 ≤ -51 ∧ 51 ≤ c1))
    (hs12 : c2 = c1 - 1 ∨ (c1 ≤ -51 ∧ 51 ≤ c2))
    (hs23 : c3 = c2 - 1 ∨ (c2 ≤ -51 ∧ 51 ≤ c3))
    (hs34 : c4 = c3 - 1 ∨ (c3 ≤ -51 ∧ 51 ≤ c4)) :
    (c0 + -2 ≤ 50 ∧ c1 + -1 ≤ 50 ∧ c2 + 0 ≤ 50 ∧ c3 + 1 ≤ 50 ∧ c4 + 2 ≤ 50) ∨
    (c0 + -2 ≤ 0 ∧ c1 + -1 ≤ 51 ∧ c2 + 0 ≤ 51 ∧ c3 + 1 ≤ 51 ∧ c4 + 2 ≤ 51) ∨
    (c0 + -2 ≤ 0 ∧ c1 + -1 ≤ 0 ∧ c2 + 0 ≤ 52 ∧ c3 + 1 ≤ 52 ∧ c4 + 2 ≤ 52) ∨
    (c0 + -2 ≤ 0 ∧ c1 + -1 ≤ 0 ∧ c2 + 0 ≤ 0 ∧ c3 + 1 ≤ 53 ∧ c4 + 2 ≤ 53) ∨
    (c0 + -2 ≤ 0 ∧ c1 + -1 ≤ 0 ∧ c2 + 0 ≤ 0 ∧ c3 + 1 ≤ 0 ∧ c4 + 2 ≤ 54) := by
  rcases hs01 with h01 | h01 <;> rcases hs12 with h12 | h12 <;>
    rcases hs23 with h23 | h23 <;> rcases hs34 with h34 | h34
  · left
    omega
  · right
    right
    right
    right
    omega
  · right
    right
    right
    left
    omega
  · omega
  · right
    right
    left
    omega
  · omega
  · omega
  · omega
  · right
    left
    omega
  all_goals omega

theorem termHAt_le_constH (v0 : ZMod mlkemQ) :
    termHAt v0 1 ≤ constH ∧ termHAt v0 (-1) ≤ constH := by
  have hb : ∀ k : Int, -52 ≤ compressErrZMod 5 (v0 + (k : ZMod mlkemQ)) ∧
      compressErrZMod 5 (v0 + (k : ZMod mlkemQ)) ≤ 52 := fun _ => by
    rw [compressErrZMod_5_eq]
    exact err5Int_bounds _
  have hs : ∀ k : Int, compressErrZMod 5 (v0 + ((k + 1 : Int) : ZMod mlkemQ)) =
      compressErrZMod 5 (v0 + (k : ZMod mlkemQ)) - 1 ∨
      (compressErrZMod 5 (v0 + (k : ZMod mlkemQ)) ≤ -51 ∧
        51 ≤ compressErrZMod 5 (v0 + ((k + 1 : Int) : ZMod mlkemQ))) := fun k => by
    rw [show v0 + ((k + 1 : Int) : ZMod mlkemQ) = (v0 + (k : ZMod mlkemQ)) + 1 by push_cast; ring]
    exact compressErrZMod_5_step _
  have hs_m2 := hs (-2)
  rw [show (-2 + 1 : Int) = -1 from rfl] at hs_m2
  have hs_m1 := hs (-1)
  rw [show (-1 + 1 : Int) = 0 from rfl] at hs_m1
  have hs_0 := hs 0
  rw [show (0 + 1 : Int) = 1 from rfl] at hs_0
  have hs_1 := hs 1
  rw [show (1 + 1 : Int) = 2 from rfl] at hs_1
  have hz : ∀ e : Int, -2 ≤ e → e ≤ 2 →
      centeredZMod ((decompressCoeff 5 (compressCoeff 5 (v0 + (e : ZMod mlkemQ)).val) : ZMod mlkemQ) - v0) =
        compressErrZMod 5 (v0 + (e : ZMod mlkemQ)) + e := fun _ h1 h2 => centered_decomp5_sub_eq v0 h1 h2
  have hpos := step5_pos_cases (hb (-2)) (hb (-1)) (hb 0) (hb 1) (hb 2) hs_m2 hs_m1 hs_0 hs_1
  have hneg := step5_pos_cases
    (c0 := -compressErrZMod 5 (v0 + (2 : Int))) (c1 := -compressErrZMod 5 (v0 + (1 : Int)))
    (c2 := -compressErrZMod 5 (v0 + (0 : Int))) (c3 := -compressErrZMod 5 (v0 + (-1 : Int)))
    (c4 := -compressErrZMod 5 (v0 + (-2 : Int)))
    (by have := hb 2; omega) (by have := hb 1; omega) (by have := hb 0; omega)
    (by have := hb (-1); omega) (by have := hb (-2); omega)
    (by omega) (by omega) (by omega) (by omega)
  have hcbd : cbd2WeightQ (-2) = 1 / 16 ∧ cbd2WeightQ (-1) = 4 / 16 ∧
      cbd2WeightQ 0 = 6 / 16 ∧ cbd2WeightQ 1 = 4 / 16 ∧ cbd2WeightQ 2 = 1 / 16 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  constructor
  · simp only [termHAt, cbd2Support, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hcbd.1, hcbd.2.1, hcbd.2.2.1, hcbd.2.2.2.1, hcbd.2.2.2.2,
      hz (-2) (by omega) (by omega), hz (-1) (by omega) (by omega), hz 0 (by omega) (by omega),
      hz 1 (by omega) (by omega), hz 2 (by omega) (by omega), one_mul]
    exact weighted_sum_le_constH hpos
  · simp only [termHAt, cbd2Support, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hcbd.1, hcbd.2.1, hcbd.2.2.1, hcbd.2.2.2.1, hcbd.2.2.2.2,
      hz (-2) (by omega) (by omega), hz (-1) (by omega) (by omega), hz 0 (by omega) (by omega),
      hz 1 (by omega) (by omega), hz 2 (by omega) (by omega),
      show ∀ a b : Int, (-1) * (a + b) = -a + -b by intros; ring]
    have hsym :
        (1 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (-2 : Int)) + -(-2)) +
        ((4 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (-1 : Int)) + -(-1)) +
        ((6 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (0 : Int)) + -(0)) +
        ((4 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (1 : Int)) + -1) +
        ((1 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (2 : Int)) + -2) + 0)))) =
        (1 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (2 : Int)) + -2) +
        ((4 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (1 : Int)) + -1) +
        ((6 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (0 : Int)) + 0) +
        ((4 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (-1 : Int)) + 1) +
        ((1 / 16 : Rat) * lamW2 ^ (-compressErrZMod 5 (v0 + (-2 : Int)) + 2) + 0)))) := by
      simp only [neg_neg, neg_zero]
      ring
    rw [hsym]
    exact weighted_sum_le_constH hneg

/-! ### Dyadic Squaring Chain for `w2_certificate_lt_two_pow_neg_112` -/

private theorem pow_double_dyadic_le {x : Rat} {k m m' e e' : Nat} (s : Nat)
    (hx0 : 0 ≤ x) (hx : x ^ k ≤ (m : Rat) / (2 : Rat) ^ e)
    (he : e' + s = 2 * e) (hm : m * m ≤ m' * 2 ^ s) :
    x ^ (2 * k) ≤ (m' : Rat) / (2 : Rat) ^ e' := by
  rw [mul_comm, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg hx0 k) hx 2).trans ?_
  have hm_rat : (m : Rat) ^ 2 ≤ (m' : Rat) * (2 : Rat) ^ s := by
    have : ((m * m : Nat) : Rat) ≤ ((m' * 2 ^ s : Nat) : Rat) := by exact_mod_cast hm
    simpa [sq] using this
  rw [div_pow, ← pow_mul, mul_comm e 2, ← he, pow_add]
  exact (div_le_div_of_nonneg_right hm_rat (by positivity)).trans_eq
    (mul_div_mul_right (m' : Rat) ((2 : Rat) ^ e') (by positivity))

theorem w2_certificate_lt_two_pow_neg_112 :
    512 * lamW2 ^ (-832 : Int) * constA ^ 1024 * constG ^ 1024 * constH < 1 / (2 : Rat) ^ 112 := by
  have hag0 : 0 ≤ constA * constG := by
    unfold constA constG
    norm_num
  have hag1 : (constA * constG) ^ 1 ≤ (2345258007 : Rat) / (2 : Rat) ^ 31 := by
    unfold constA constG
    norm_num
  have hag2 := pow_double_dyadic_le (m' := 2561246567) (e' := 31) 31 hag0 hag1 (by norm_num) (by norm_num)
  have hag4 := pow_double_dyadic_le (m' := 3054730584) (e' := 31) 31 hag0 hag2 (by norm_num) (by norm_num)
  have hag8 := pow_double_dyadic_le (m' := 2172630965) (e' := 30) 32 hag0 hag4 (by norm_num) (by norm_num)
  have hag16 := pow_double_dyadic_le (m' := 2198072761) (e' := 29) 31 hag0 hag8 (by norm_num) (by norm_num)
  rw [show 2 * (2 * (2 * (2 * 1))) = 16 from rfl] at hag16
  set X : Rat := (constA * constG) ^ 16 * (4 / 5 : Rat) ^ 13
  have hX0 : 0 ≤ X := mul_nonneg (pow_nonneg hag0 _) (by norm_num)
  have hX1 : X ^ 1 ≤ (3866890496 : Rat) / (2 : Rat) ^ 34 := by
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_right hag16 (by norm_num)).trans (by norm_num)
  have hX2 := pow_double_dyadic_le (m' := 3481479853) (e' := 36) 32 hX0 hX1 (by norm_num) (by norm_num)
  have hX4 := pow_double_dyadic_le (m' := 2822070841) (e' := 40) 32 hX0 hX2 (by norm_num) (by norm_num)
  have hX8 := pow_double_dyadic_le (m' := 3708565530) (e' := 49) 31 hX0 hX4 (by norm_num) (by norm_num)
  have hX16 := pow_double_dyadic_le (m' := 3202226547) (e' := 66) 32 hX0 hX8 (by norm_num) (by norm_num)
  have hX32 := pow_double_dyadic_le (m' := 2387504759) (e' := 100) 32 hX0 hX16 (by norm_num) (by norm_num)
  have hX64 := pow_double_dyadic_le (m' := 2654352680) (e' := 169) 31 hX0 hX32 (by norm_num) (by norm_num)
  rw [show 2 * (2 * (2 * (2 * (2 * (2 * 1))))) = 64 from rfl] at hX64
  have hlam : lamW2 ^ (-832 : Int) = (4 / 5 : Rat) ^ 832 := by
    rw [show (-832 : Int) = -(832 : Nat) by decide, zpow_neg, zpow_natCast, ← inv_pow]
    congr 1
    unfold lamW2
    norm_num
  have hX64_eq : X ^ 64 = lamW2 ^ (-832 : Int) * constA ^ 1024 * constG ^ 1024 := by
    rw [hlam]
    dsimp [X]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, show 16 * 64 = 1024 by decide, show 13 * 64 = 832 by decide]
    rw [mul_comm _ ((4 / 5 : Rat) ^ 832), mul_assoc]
  rw [show 512 * lamW2 ^ (-832 : Int) * constA ^ 1024 * constG ^ 1024 * constH = 512 * X ^ 64 * 82108 by
    rw [show 512 * lamW2 ^ (-832 : Int) * constA ^ 1024 * constG ^ 1024 =
      512 * (lamW2 ^ (-832 : Int) * constA ^ 1024 * constG ^ 1024) by ac_rfl,
      ← hX64_eq, show constH = 82108 from rfl]]
  exact lt_of_le_of_lt
    (by linarith : 512 * X ^ 64 * 82108 ≤ 512 * ((2654352680 : Rat) / (2 : Rat) ^ 169) * 82108) (by norm_num)

end Computational.Proofs.Kyber1024Delta.RationalCertificate
