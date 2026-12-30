/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.Interval
public import CaseStudies.Ryu.Proofs.Math.DeclarativeCore

/-!
# Declarative adequacy and uniqueness of `render64` / `render32` (`CaseStudies.Ryu.Proofs.Declarative`)

- **Role**: untrusted proof. Pure mathematics, no machine code.
- **Key exports**:
  - `RyuMath.chooseFin_spec`: the integer part of `chooseDecimal` (shrink, round, strip)
    establishes `CoreHyps` for any convex acceptance set described by an integer interval.
  - `RyuMath.chooseDecimal_spec`: format-generic `IsRyuDecimal` + uniqueness for
    `chooseDecimal`, given a fuel bound and a proximity bound on the float parameters.
  - `RyuMath.renderFloat_spec`: `RyuOutputSpec` for `renderFloat` from the finite case.
  - `ryuRender64Declarative_ok`, `ryuRender32Declarative_ok`: the headline statements.
- **Proof idea**: write `2^(e-2) = S · 10^k0` with `S ∈ ℕ`, so the rounding interval becomes the
  integer interval `[wl, wh]` at scale `10^k0`. `shrinkInterval10` keeps the least / greatest
  admissible multipliers of `10^s` (`ShrinkInv`), stops when no multiple of `10^(s+1)` is
  admissible, and the final rounding picks the admissible multiplier nearest to the centre. The
  abstract core (`CoreHyps`) turns this into shortest / closest / unique.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.RyuMath

open AsmCore

/-! ## 1. Rational helpers -/

theorem rat_le_of_mul_le_mul {a b f : Rat} (hf : 0 < f) (h : a * f ≤ b * f) : a ≤ b :=
  Classical.byContradiction fun hn =>
    absurd h (Rat.not_le.mpr ((Rat.mul_lt_mul_right hf).mpr (Rat.not_le.mp hn)))

theorem abs_mul_pos {x f : Rat} (hf : 0 < f) : (x * f).abs = x.abs * f := by
  have h1 : 0 ≤ x → 0 ≤ x * f := fun h => Rat.mul_nonneg h (Rat.le_of_lt hf)
  have h2 : x < 0 → x * f < 0 := fun h => by
    have := (Rat.mul_lt_mul_right hf).mpr h; grind
  rw [Rat.abs, Rat.abs]; split <;> split <;> grind

theorem abs_decimalVal_sub (a b : Nat) (k : Int) :
    (decimalVal a k - decimalVal b k).abs = (distN a b : Rat) * (10 : Rat) ^ k := by
  rw [← abs_natCast_sub]
  unfold decimalVal
  rw [show (a : Rat) * 10 ^ k - (b : Rat) * 10 ^ k = ((a : Rat) - b) * 10 ^ k by grind]
  exact abs_mul_pos (ten_zpow_pos k)

theorem decimalVal_le_iff {a b : Nat} (k : Int) : decimalVal a k ≤ decimalVal b k ↔ a ≤ b :=
  ⟨fun h => Nat.not_lt.mp fun hlt => absurd h (Rat.not_le.mpr (decimalVal_strictMono k hlt)),
    decimalVal_mono k⟩

theorem decimalVal_lt_iff {a b : Nat} (k : Int) : decimalVal a k < decimalVal b k ↔ a < b :=
  ⟨fun h => Nat.not_le.mp fun hle => absurd (decimalVal_mono k hle) (Rat.not_le.mpr h),
    decimalVal_strictMono k⟩

theorem two_zpow_nat (t : Nat) : (2 : Rat) ^ (t : Int) = ((2 ^ t : Nat) : Rat) := by
  rw [Rat.zpow_natCast]; push_cast; rfl

theorem two_zpow_neg_eq (T : Nat) :
    (2 : Rat) ^ (-(T : Int)) = ((5 ^ T : Nat) : Rat) * (10 : Rat) ^ (-(T : Int)) := by
  rw [Rat.zpow_neg, Rat.zpow_neg, two_zpow_nat, ten_zpow_nat]
  have h10 : 10 ^ T = 2 ^ T * 5 ^ T := by rw [← Nat.mul_pow]
  rw [h10]
  have hA : (0 : Rat) < ((2 ^ T : Nat) : Rat) := by exact_mod_cast Nat.pow_pos (by decide)
  have hB : (0 : Rat) < ((5 ^ T : Nat) : Rat) := by exact_mod_cast Nat.pow_pos (by decide)
  have hmul : ((2 ^ T * 5 ^ T : Nat) : Rat) = ((2 ^ T : Nat) : Rat) * ((5 ^ T : Nat) : Rat) := by
    push_cast; rfl
  rw [hmul]
  generalize ((2 ^ T : Nat) : Rat) = A at *
  generalize ((5 ^ T : Nat) : Rat) = B at *
  have h1 := Rat.inv_mul_cancel A (by grind)
  have h2 := Rat.inv_mul_cancel (A * B) (by have := Rat.mul_pos hA hB; grind)
  calc A⁻¹ = A⁻¹ * ((A * B)⁻¹ * (A * B)) := by rw [h2]; grind
    _ = (A⁻¹ * A) * (B * (A * B)⁻¹) := by grind
    _ = B * (A * B)⁻¹ := by rw [h1]; grind

/-! ## 2. Integer scaling of `2^(e-2)` -/

/-- Integer factor `S` with `2^e2 = S · 10^(scaleExp e2)`. -/
@[expose] def scaleNat (e2 : Int) : Nat := if e2 ≥ 0 then 2 ^ e2.toNat else 5 ^ (-e2).toNat

/-- Decimal exponent `k0 = min(e2, 0)` of the scaled interval. -/
@[expose] def scaleExp (e2 : Int) : Int := if e2 ≥ 0 then 0 else e2

theorem scaleNat_pos (e2 : Int) : 1 ≤ scaleNat e2 := by
  unfold scaleNat; split <;> exact Nat.one_le_pow _ _ (by decide)

theorem two_zpow_eq_scale (e2 : Int) :
    (2 : Rat) ^ e2 = (scaleNat e2 : Rat) * (10 : Rat) ^ (scaleExp e2) := by
  unfold scaleNat scaleExp
  by_cases he : 0 ≤ e2
  · simp only [ge_iff_le, he, ↓reduceIte]
    obtain ⟨t, rfl⟩ : ∃ t : Nat, e2 = t := ⟨e2.toNat, by omega⟩
    rw [two_zpow_nat, Int.toNat_natCast, Rat.zpow_zero, Rat.mul_one]
  · simp only [ge_iff_le, he, ↓reduceIte]
    obtain ⟨t, rfl⟩ : ∃ t : Nat, e2 = -(t : Int) := ⟨(-e2).toNat, by omega⟩
    rw [show (-(-(t : Int))).toNat = t by omega]
    exact two_zpow_neg_eq t

/-! ## 3. The integer part of `chooseDecimal` -/

/-- The rounding decision of `chooseDecimal`. -/
@[expose] def roundUpOf (dl qc dh ld : Nat) (tz : Bool) : Bool :=
  if qc < dl then true
  else if qc ≥ dh then false
  else if ld > 5 then true
  else if ld < 5 then false
  else if !tz then true
  else qc % 2 == 1

/-- `chooseDecimal` after scaling to the integer interval `[wl, wh]` with centre `vc`. -/
@[expose] def chooseFin (wl vc wh : Nat) (k0 : Int) : Nat × Int :=
  let (dLow, qc, dHigh, k1, lastDigit, tz) := shrinkInterval10 1200 wl vc wh k0 0 true
  let d0 := if roundUpOf dLow qc dHigh lastDigit tz then qc + 1 else qc
  stripTrailingZeros10 32 d0 k1

theorem strip_id {d : Nat} (h : d % 10 ≠ 0) (k : Int) : stripTrailingZeros10 32 d k = (d, k) := by
  show stripTrailingZeros10 (31 + 1) d k = (d, k)
  simp only [stripTrailingZeros10]
  simp [h]

theorem CoreHyps.normalized {R : Nat → Int → Prop} {I : Rat → Prop} {v : Rat} {d0 : Nat}
    {k1 : Int} (H : CoreHyps R I v d0 k1) : IsNormalizedDecimal d0 := by
  refine ⟨H.hd0, fun h10 => H.hgap (d0 / 10) ?_⟩
  rw [← decimalVal_ten_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h10)]
  exact H.hin

/-- The integer part of `chooseDecimal` establishes the abstract core hypotheses. -/
theorem chooseFin_spec {R : Nat → Int → Prop} {I : Rat → Prop} {v : Rat} {wl vc wh : Nat}
    {k0 : Int}
    (hR : ∀ d k, R d k ↔ (0 < d ∧ I (decimalVal d k)))
    (hconv : ∀ a b q, I a → I b → a ≤ q → q ≤ b → I q)
    (hI : ∀ c s : Nat, I (decimalVal c (k0 + s)) ↔ (wl ≤ c * 10 ^ s ∧ c * 10 ^ s ≤ wh))
    (hv : v = decimalVal vc k0)
    (hwl : 1 ≤ wl) (hwlV : wl ≤ vc + 1) (hVwh : vc ≤ wh) (hwlwh : wl ≤ wh)
    (hwh : wh < 10 ^ 1200)
    (hprox : ∀ k, I (decimalVal 1 k) → 19 * decimalVal 1 k < 20 * v) :
    CoreHyps R I v (chooseFin wl vc wh k0).1 (chooseFin wl vc wh k0).2 := by
  unfold chooseFin
  generalize hsh : shrinkInterval10 1200 wl vc wh k0 0 true = res
  obtain ⟨dl, qc, dh, k1, ld, tz⟩ := res
  obtain ⟨s, H, hstop⟩ :=
    shrink_spec 1200 (ShrinkInv.init k0 hwlwh) hwl (by rw [Nat.zero_add]; exact hwh) hsh
  dsimp only
  generalize hd0 : (if roundUpOf dl qc dh ld tz then qc + 1 else qc) = d0
  obtain ⟨⟨h1, h2, h3, h4⟩, hnear⟩ :=
    round_spec H hstop hwlV hVwh (roundUp := roundUpOf dl qc dh ld tz) rfl hd0.symm
  rw [strip_id h4]
  have hIk : ∀ c, I (decimalVal c k1) ↔ dl ≤ c ∧ c ≤ dh := by
    intro c; rw [H.hk, hI, H.hdl, H.hdh]
  have key : ∀ a, (decimalVal a k1 - v).abs = (distN (a * 10 ^ s) vc : Rat) * (10 : Rat) ^ k0 := by
    intro a; rw [hv, H.hk, decimalVal_shift, abs_decimalVal_sub]
  have hf := ten_zpow_pos k0
  refine { hR := hR, hconv := hconv, hd0 := h3, hin := (hIk d0).mpr ⟨h1, h2⟩,
           hgap := ?_, hnear := ?_, hprox := hprox k1 }
  · intro c h
    rw [← decimalVal_ten_mul, hIk] at h
    omega
  · intro c hc
    obtain ⟨hc1, hc2⟩ := (hIk c).mp hc
    obtain ⟨n1, n2⟩ := hnear c hc1 hc2
    rw [key, key]
    refine ⟨Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr n1) (Rat.le_of_lt hf),
      fun hle => n2 ?_⟩
    exact Rat.natCast_le_natCast.mp (rat_le_of_mul_le_mul hf hle)

/-! ## 4. The Ryu acceptance interval in integer form -/

/-- Ryu's acceptance set around `m · 2^(e2 + 2)` (lower endpoint shifted by `sh`; endpoints
    included iff `m` is even). -/
@[expose] def ryuI (m sh : Nat) (e2 : Int) (q : Rat) : Prop :=
  if m % 2 = 0 then
    ((4 * m - 1 - sh : Nat) : Rat) * 2 ^ e2 ≤ q ∧ q ≤ ((4 * m + 2 : Nat) : Rat) * 2 ^ e2
  else
    ((4 * m - 1 - sh : Nat) : Rat) * 2 ^ e2 < q ∧ q < ((4 * m + 2 : Nat) : Rat) * 2 ^ e2

/-- Least admissible multiplier of `10^(scaleExp e2)`. -/
@[expose] def wlOf (m sh : Nat) (e2 : Int) : Nat :=
  if m % 2 = 0 then (4 * m - 1 - sh) * scaleNat e2 else (4 * m - 1 - sh) * scaleNat e2 + 1

/-- Greatest admissible multiplier of `10^(scaleExp e2)`. -/
@[expose] def whOf (m : Nat) (e2 : Int) : Nat :=
  if m % 2 = 0 then (4 * m + 2) * scaleNat e2 else (4 * m + 2) * scaleNat e2 - 1

theorem ryuI_conv (m sh : Nat) (e2 : Int) (a b q : Rat) (ha : ryuI m sh e2 a)
    (hb : ryuI m sh e2 b) (h1 : a ≤ q) (h2 : q ≤ b) : ryuI m sh e2 q := by
  unfold ryuI at *
  by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte] at * <;> grind

theorem natCast_mul_two_zpow (n : Nat) (e2 : Int) :
    (n : Rat) * 2 ^ e2 = decimalVal (n * scaleNat e2) (scaleExp e2) := by
  rw [two_zpow_eq_scale]; unfold decimalVal; push_cast; grind

theorem natCast_mul_decimalVal (n a : Nat) (k : Int) :
    (n : Rat) * decimalVal a k = decimalVal (n * a) k := by
  unfold decimalVal; push_cast; grind

theorem ryuI_iff (m sh : Nat) (e2 : Int) (c s : Nat) :
    ryuI m sh e2 (decimalVal c (scaleExp e2 + s)) ↔
      (wlOf m sh e2 ≤ c * 10 ^ s ∧ c * 10 ^ s ≤ whOf m e2) := by
  have hB : 1 ≤ (4 * m + 2) * scaleNat e2 := by
    have := Nat.mul_le_mul (show 1 ≤ 4 * m + 2 by omega) (scaleNat_pos e2)
    omega
  unfold ryuI wlOf whOf
  rw [natCast_mul_two_zpow, natCast_mul_two_zpow, decimalVal_shift]
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte, decimalVal_le_iff]
  · simp only [hm, ↓reduceIte, decimalVal_lt_iff]
    generalize c * 10 ^ s = X
    generalize (4 * m + 2) * scaleNat e2 = B at *
    omega

theorem val_eq (m : Nat) (e : Int) :
    (m : Rat) * 2 ^ e = decimalVal (4 * m * scaleNat (e - 2)) (scaleExp (e - 2)) := by
  rw [two_zpow_eq_four_mul, ← natCast_mul_two_zpow]; push_cast; grind

/-- `CoreHyps` for the Ryu interval of `m · 2^e`, given the fuel bound and (for `m < 10`) the
    absence of a power of ten in `[80m·S/19, (4m+2)·S]`. -/
theorem core_of_params {R : Nat → Int → Prop} {v : Rat} {m sh : Nat} {e : Int}
    (hR : ∀ d k, R d k ↔ (0 < d ∧ ryuI m sh (e - 2) (decimalVal d k)))
    (hv : v = (m : Rat) * 2 ^ e) (hm : 1 ≤ m) (hsh : sh ≤ 1)
    (hfuel : (4 * m + 2) * scaleNat (e - 2) < 10 ^ 1200)
    (hsmall : m < 10 → ∀ s : Nat,
      ¬ (80 * m * scaleNat (e - 2) ≤ 19 * 10 ^ s ∧ 10 ^ s ≤ (4 * m + 2) * scaleNat (e - 2))) :
    CoreHyps R (ryuI m sh (e - 2)) v
      (chooseFin (wlOf m sh (e - 2)) (4 * m * scaleNat (e - 2)) (whOf m (e - 2))
        (scaleExp (e - 2))).1
      (chooseFin (wlOf m sh (e - 2)) (4 * m * scaleNat (e - 2)) (whOf m (e - 2))
        (scaleExp (e - 2))).2 := by
  have hS := scaleNat_pos (e - 2)
  have hA : (4 * m - 1 - sh) * scaleNat (e - 2) + scaleNat (e - 2) ≤
      4 * (m * scaleNat (e - 2)) := by
    have := Nat.mul_le_mul_right (scaleNat (e - 2)) (show 4 * m - 1 - sh + 1 ≤ 4 * m by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this; exact this
  have hB : (4 * m + 2) * scaleNat (e - 2) = 4 * (m * scaleNat (e - 2)) + 2 * scaleNat (e - 2) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hC : 2 * scaleNat (e - 2) ≤ (4 * m - 1 - sh) * scaleNat (e - 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hV : 4 * m * scaleNat (e - 2) = 4 * (m * scaleNat (e - 2)) := Nat.mul_assoc _ _ _
  have hwh : whOf m (e - 2) ≤ (4 * m + 2) * scaleNat (e - 2) := by
    unfold whOf; split <;> omega
  refine chooseFin_spec hR (ryuI_conv m sh (e - 2)) (ryuI_iff m sh (e - 2))
    (hv.trans (val_eq m e)) ?_ ?_ ?_ ?_ (Nat.lt_of_le_of_lt hwh hfuel) ?_
  · unfold wlOf; split <;> omega
  · unfold wlOf; split <;> omega
  · unfold whOf; split <;> omega
  · unfold wlOf whOf; split <;> omega
  · intro k hk
    rw [hv, val_eq]
    by_cases hk0 : scaleExp (e - 2) ≤ k
    · obtain ⟨s, rfl⟩ : ∃ s : Nat, k = scaleExp (e - 2) + s :=
        ⟨(k - scaleExp (e - 2)).toNat, by omega⟩
      obtain ⟨_, h2⟩ := (ryuI_iff m sh (e - 2) 1 s).mp hk
      rw [Nat.one_mul] at h2
      have h19 : (19 : Rat) * decimalVal (10 ^ s) (scaleExp (e - 2)) =
          decimalVal (19 * 10 ^ s) (scaleExp (e - 2)) := by
        unfold decimalVal; push_cast; grind
      have h20 : (20 : Rat) * decimalVal (4 * m * scaleNat (e - 2)) (scaleExp (e - 2)) =
          decimalVal (20 * (4 * m * scaleNat (e - 2))) (scaleExp (e - 2)) := by
        unfold decimalVal; push_cast; grind
      rw [decimalVal_shift, Nat.one_mul, h19, h20, decimalVal_lt_iff]
      refine Nat.not_le.mp fun hge => ?_
      by_cases hm10 : m < 10
      · refine hsmall hm10 s ⟨?_, by omega⟩
        rw [Nat.mul_assoc]; omega
      · have := Nat.mul_le_mul_right (scaleNat (e - 2)) (show 10 ≤ m by omega)
        omega
    · exfalso
      have hlow : decimalVal ((4 * m - 1 - sh) * scaleNat (e - 2)) (scaleExp (e - 2)) ≤
          decimalVal 1 k := by
        have h := hk
        unfold ryuI at h
        rw [natCast_mul_two_zpow] at h
        split at h
        · exact h.1
        · exact Rat.le_of_lt h.1
      obtain ⟨t, ht⟩ : ∃ t : Nat, scaleExp (e - 2) = k + t :=
        ⟨(scaleExp (e - 2) - k).toNat, by omega⟩
      rw [ht, decimalVal_shift, decimalVal_le_iff] at hlow
      have h10 : 10 ≤ 10 ^ t := by
        obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
        rw [Nat.pow_succ]; have := Nat.one_le_pow j 10 (by decide); omega
      have := Nat.mul_le_mul hC h10
      have : 2 * scaleNat (e - 2) * 10 ≥ 20 := by omega
      omega

/-! ## 5. Bridge from the float bit pattern -/

/-- Significand `m` of the finite float `raw`. -/
@[expose] def mOf (fmt : FpFormat) (raw : Nat) : Nat := gridSig (2 ^ fmt.fracBits) (absRaw fmt raw)

/-- Binary exponent `e` of the finite float `raw`. -/
@[expose] def eOf (fmt : FpFormat) (raw : Nat) : Int :=
  gridExp (2 ^ fmt.fracBits) fmt.minExp2 (absRaw fmt raw)

/-- `mmShift` of the finite float `raw`. -/
@[expose] def shOf (fmt : FpFormat) (raw : Nat) : Nat :=
  if absRaw fmt raw % 2 ^ fmt.fracBits = 0 ∧ absRaw fmt raw / 2 ^ fmt.fracBits > 1 then 0 else 1

theorem chooseDecimal_eq (fmt : FpFormat) (raw : Nat) :
    chooseDecimal fmt raw =
      chooseFin (wlOf (mOf fmt raw) (shOf fmt raw) (eOf fmt raw - 2))
        (4 * mOf fmt raw * scaleNat (eOf fmt raw - 2)) (whOf (mOf fmt raw) (eOf fmt raw - 2))
        (scaleExp (eOf fmt raw - 2)) := by
  have hxlt := absRaw_lt fmt raw
  unfold chooseDecimal mOf eOf shOf
  dsimp only
  rw [unpackRaw_eq_of_lt fmt hxlt, unpackFinite_eq_of_lt fmt hxlt]
  generalize absRaw fmt raw = x at *
  unfold chooseFin wlOf whOf scaleNat scaleExp roundUpOf
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  by_cases he : gridExp (2 ^ fmt.fracBits) fmt.minExp2 x - 2 ≥ 0 <;>
    by_cases hm : gridSig (2 ^ fmt.fracBits) x % 2 = 0 <;>
    simp only [he, hm, ↓reduceIte]

theorem floatVal_eq_m (fmt : FpFormat) (raw : Nat) :
    floatVal fmt raw = (mOf fmt raw : Rat) * 2 ^ eOf fmt raw := by
  unfold floatVal mOf eOf
  rw [unpackFinite_eq_of_lt fmt (absRaw_lt fmt raw)]

theorem roundsTo_iff_ryuI (fmt : FpFormat) {raw : Nat}
    (hnan : !fmt.isNaNRaw raw) (hinf : !fmt.isInfRaw raw) (hzero : !fmt.isZeroRaw raw)
    (d : Nat) (k : Int) :
    RoundsTo fmt raw d k ↔
      (0 < d ∧ ryuI (mOf fmt raw) (shOf fmt raw) (eOf fmt raw - 2) (decimalVal d k)) := by
  rw [roundsTo_iff_inRyuInterval fmt raw d k hnan hinf hzero]
  have hxlt := absRaw_lt fmt raw
  unfold InRyuInterval ryuI mOf eOf shOf
  dsimp only
  rw [unpackRaw_eq_of_lt fmt hxlt, unpackFinite_eq_of_lt fmt hxlt]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]

/-- Format-generic adequacy and uniqueness of `chooseDecimal`, given the fuel bound and the
    small-significand side condition. -/
theorem chooseDecimal_spec (fmt : FpFormat) {raw : Nat}
    (hnan : !fmt.isNaNRaw raw) (hinf : !fmt.isInfRaw raw) (hzero : !fmt.isZeroRaw raw)
    (hfuel : (4 * mOf fmt raw + 2) * scaleNat (eOf fmt raw - 2) < 10 ^ 1200)
    (hsmall : mOf fmt raw < 10 → ∀ s : Nat,
      ¬ (80 * mOf fmt raw * scaleNat (eOf fmt raw - 2) ≤ 19 * 10 ^ s ∧
        10 ^ s ≤ (4 * mOf fmt raw + 2) * scaleNat (eOf fmt raw - 2))) :
    IsRyuDecimal fmt raw (chooseDecimal fmt raw).1 (chooseDecimal fmt raw).2 ∧
      ∀ (d' : Nat) (k' : Int), IsRyuDecimal fmt raw d' k' →
        d' = (chooseDecimal fmt raw).1 ∧ k' = (chooseDecimal fmt raw).2 := by
  have hm : 1 ≤ mOf fmt raw :=
    gridSig_pos (Nat.two_pow_pos _) (finiteNonzero_facts fmt hnan hinf hzero).1
  have hsh : shOf fmt raw ≤ 1 := by unfold shOf; split <;> omega
  have H := core_of_params (R := RoundsTo fmt raw) (v := floatVal fmt raw)
    (roundsTo_iff_ryuI fmt hnan hinf hzero) (floatVal_eq_m fmt raw) hm hsh hfuel hsmall
  rw [chooseDecimal_eq]
  exact ⟨⟨H.closest, H.normalized⟩, fun d' k' h => H.unique h.1⟩

/-- `RyuOutputSpec` for `renderFloat`, from adequacy of `chooseDecimal` on finite inputs. -/
theorem renderFloat_spec (rfmt : RyuFormat) (raw : Nat)
    (h : !rfmt.fp.isNaNRaw raw → !rfmt.fp.isInfRaw raw → !rfmt.fp.isZeroRaw raw →
      IsRyuDecimal rfmt.fp raw (chooseDecimal rfmt.fp raw).1 (chooseDecimal rfmt.fp raw).2) :
    RyuOutputSpec rfmt raw (renderFloat rfmt raw) := by
  unfold RyuOutputSpec renderFloat
  generalize hp : chooseDecimal rfmt.fp raw = p at h
  obtain ⟨d, k⟩ := p
  generalize rfmt.fp.unpackRaw raw = u
  obtain ⟨sign, _, _⟩ := u
  dsimp only
  by_cases h1 : rfmt.fp.isNaNRaw raw
  · simp only [h1, ↓reduceIte]
  by_cases h2 : rfmt.fp.isInfRaw raw
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : rfmt.fp.isZeroRaw raw
  · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
  simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
  exact ⟨d, k, h (by simp [h1]) (by simp [h2]) (by simp [h3]), rfl⟩

/-- Range of the float parameters `m`, `e`. -/
theorem params_bounds (fmt : FpFormat) {raw : Nat}
    (hnan : !fmt.isNaNRaw raw) (hinf : !fmt.isInfRaw raw) (hzero : !fmt.isZeroRaw raw) :
    mOf fmt raw < 2 * 2 ^ fmt.fracBits ∧ fmt.minExp2 ≤ eOf fmt raw ∧
      eOf fmt raw ≤ fmt.minExp2 + ((2 ^ fmt.expBits - 3 : Nat) : Int) ∧
      (mOf fmt raw < 2 ^ fmt.fracBits → eOf fmt raw = fmt.minExp2) := by
  obtain ⟨_, hxN⟩ := finiteNonzero_facts fmt hnan hinf hzero
  rw [packInf_eq] at hxN
  have hP : 0 < 2 ^ fmt.fracBits := Nat.two_pow_pos _
  have hq : absRaw fmt raw / 2 ^ fmt.fracBits < 2 ^ fmt.expBits - 1 :=
    (Nat.div_lt_iff_lt_mul hP).mpr hxN
  have hr := Nat.mod_lt (absRaw fmt raw) hP
  unfold mOf eOf gridSig gridExp
  generalize absRaw fmt raw / 2 ^ fmt.fracBits = q at *
  generalize absRaw fmt raw % 2 ^ fmt.fracBits = r at *
  generalize 2 ^ fmt.fracBits = P at *
  generalize 2 ^ fmt.expBits = Q at *
  split <;> omega

/-- No power of ten `10^s` with `L ≤ 19 · 10^s` and `10^s ≤ U` when `[L/19, U]` sits strictly
    between `10^t` and `10^(t+1)`. -/
theorem no_pow_between {L U : Nat} (t : Nat) (hL : 19 * 10 ^ t < L) (hU : U < 10 ^ (t + 1))
    (s : Nat) : ¬ (L ≤ 19 * 10 ^ s ∧ 10 ^ s ≤ U) := by
  rintro ⟨h1, h2⟩
  by_cases hs : s ≤ t
  · have := Nat.pow_le_pow_right (show 0 < 10 by decide) hs; omega
  · have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show t + 1 ≤ s by omega); omega

theorem small_of {m A : Nat} (t lo hi : Nat) (hlo : lo ≤ m) (hhi : m ≤ hi)
    (hL : 19 * 10 ^ t < 80 * lo * A) (hU : (4 * hi + 2) * A < 10 ^ (t + 1)) (s : Nat) :
    ¬ (80 * m * A ≤ 19 * 10 ^ s ∧ 10 ^ s ≤ (4 * m + 2) * A) :=
  no_pow_between t (Nat.lt_of_lt_of_le hL (Nat.mul_le_mul_right A (Nat.mul_le_mul_left 80 hlo)))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right A (by omega)) hU) s

theorem scaleNat_neg (T : Nat) : scaleNat (-(T : Int)) = 5 ^ T := by
  unfold scaleNat
  split
  · have hT : T = 0 := by omega
    subst hT; rfl
  · congr 1; omega

theorem scaleNat_le {e2 : Int} (a b : Nat) (ha : e2 ≤ a) (hb : -(b : Int) ≤ e2) (hab : a ≤ b) :
    scaleNat e2 ≤ 5 ^ b := by
  unfold scaleNat
  split
  · exact Nat.le_trans (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fuel_of {m F b : Nat} {e2 : Int} (hm : m < 2 * 2 ^ F) (hS : scaleNat e2 ≤ 5 ^ b)
    (h : 8 * 2 ^ F * 5 ^ b < 10 ^ 1200) : (4 * m + 2) * scaleNat e2 < 10 ^ 1200 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) hS) h

/-! ## 6. Per-format side conditions -/

theorem chooseDecimal64_spec (x : BitVec 64) (hnan : !fpFormat64.isNaNRaw x.toNat)
    (hinf : !fpFormat64.isInfRaw x.toNat) (hzero : !fpFormat64.isZeroRaw x.toNat) :
    IsRyuDecimal64 x (chooseDecimal64 x).1 (chooseDecimal64 x).2 ∧
      ∀ (d' : Nat) (k' : Int), IsRyuDecimal64 x d' k' →
        d' = (chooseDecimal64 x).1 ∧ k' = (chooseDecimal64 x).2 := by
  obtain ⟨hm, he1, he2, hsub⟩ := params_bounds fpFormat64 hnan hinf hzero
  have hF : fpFormat64.fracBits = 52 := rfl
  have hE : fpFormat64.expBits = 11 := rfl
  have hμ : fpFormat64.minExp2 = -1074 := by decide
  have hQ : ((2 ^ 11 - 3 : Nat) : Int) = 2045 := by decide
  rw [hF] at hm hsub
  rw [hE, hμ, hQ] at he2
  rw [hμ] at he1 hsub
  have h10 : (10 : Nat) ≤ 2 ^ 52 := by decide
  refine chooseDecimal_spec fpFormat64 hnan hinf hzero
    (fuel_of hm (scaleNat_le 969 1076 (by omega) (by omega) (by decide)) (by decide +kernel)) ?_
  intro hm10 s
  have he : eOf fpFormat64 x.toNat - 2 = -((1076 : Nat) : Int) := by
    have := hsub (by omega); omega
  have hm1 := gridSig_pos (Nat.two_pow_pos 52) (finiteNonzero_facts fpFormat64 hnan hinf hzero).1
  rw [he, scaleNat_neg]
  by_cases h1 : mOf fpFormat64 x.toNat ≤ 1
  · exact small_of 752 1 1 hm1 h1 (by decide +kernel) (by decide +kernel) s
  · exact small_of 753 2 9 (by omega) (by omega) (by decide +kernel) (by decide +kernel) s

theorem chooseDecimal32_spec (x : BitVec 32) (hnan : !fpFormat32.isNaNRaw x.toNat)
    (hinf : !fpFormat32.isInfRaw x.toNat) (hzero : !fpFormat32.isZeroRaw x.toNat) :
    IsRyuDecimal32 x (chooseDecimal32 x).1 (chooseDecimal32 x).2 ∧
      ∀ (d' : Nat) (k' : Int), IsRyuDecimal32 x d' k' →
        d' = (chooseDecimal32 x).1 ∧ k' = (chooseDecimal32 x).2 := by
  obtain ⟨hm, he1, he2, hsub⟩ := params_bounds fpFormat32 hnan hinf hzero
  have hF : fpFormat32.fracBits = 23 := rfl
  have hE : fpFormat32.expBits = 8 := rfl
  have hμ : fpFormat32.minExp2 = -149 := by decide
  have hQ : ((2 ^ 8 - 3 : Nat) : Int) = 253 := by decide
  rw [hF] at hm hsub
  rw [hE, hμ, hQ] at he2
  rw [hμ] at he1 hsub
  have h10 : (10 : Nat) ≤ 2 ^ 23 := by decide
  refine chooseDecimal_spec fpFormat32 hnan hinf hzero
    (fuel_of hm (scaleNat_le 102 151 (by omega) (by omega) (by decide)) (by decide +kernel)) ?_
  intro hm10 s
  have he : eOf fpFormat32 x.toNat - 2 = -((151 : Nat) : Int) := by
    have := hsub (by omega); omega
  have hm1 := gridSig_pos (Nat.two_pow_pos 23) (finiteNonzero_facts fpFormat32 hnan hinf hzero).1
  rw [he, scaleNat_neg]
  by_cases h1 : mOf fpFormat32 x.toNat ≤ 6
  · exact small_of 106 1 6 hm1 h1 (by decide +kernel) (by decide +kernel) s
  · exact small_of 107 7 9 (by omega) (by omega) (by decide +kernel) (by decide +kernel) s

end CaseStudies.Ryu.RyuMath

namespace CaseStudies.Ryu

open AsmCore

/-- **Declarative adequacy and uniqueness of `render64`**. -/
theorem ryuRender64Declarative_ok : RyuRender64DeclarativeStmt := by
  refine ⟨fun x => RyuMath.renderFloat_spec ryuFormat64 x.toNat
    (fun h1 h2 h3 => (RyuMath.chooseDecimal64_spec x h1 h2 h3).1), fun x h1 h2 h3 => ?_⟩
  have h := RyuMath.chooseDecimal64_spec x h1 h2 h3
  generalize chooseDecimal64 x = p at h
  obtain ⟨d, k⟩ := p
  exact h

/-- **Declarative adequacy and uniqueness of `render32`**. -/
theorem ryuRender32Declarative_ok : RyuRender32DeclarativeStmt := by
  refine ⟨fun x => RyuMath.renderFloat_spec ryuFormat32 x.toNat
    (fun h1 h2 h3 => (RyuMath.chooseDecimal32_spec x h1 h2 h3).1), fun x h1 h2 h3 => ?_⟩
  have h := RyuMath.chooseDecimal32_spec x h1 h2 h3
  generalize chooseDecimal32 x = p at h
  obtain ⟨d, k⟩ := p
  exact h

end CaseStudies.Ryu
