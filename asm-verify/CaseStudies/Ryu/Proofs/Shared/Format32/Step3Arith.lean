/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.F2DTable

/-!
# `ryu::pretty::format32` Step 3: arithmetic facts (`CaseStudies.Ryu.Proofs.Format32.Step3Arith`)

- **Role**: `Role::Proof` (untrusted). Pure `BitVec` / `Nat` facts used by the Step 3 machine
  segments of `ryu::pretty::format32` (both `e2 ≥ 0` and `e2 < 0`).
- **Key Exports**: `f32_lane_eq`, `f32_lane_eq64`, `f32_umull_div5`, `f32_umull_div10`,
  `f32_inv5_ule`, `f32PosCert_spec`, `f32NegCert_spec`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## 1. The `mul_shift_32` lane -/

/-- `toNat` of the `umull`/`lsr #32`/`umaddl`/`lsr` lane on a 64-bit factor `F` and a 32-bit
    multiplicand `m`. -/
theorem f32_lane_toNat (F : BitVec 64) (m sh : Nat) (hm : m < 2 ^ 32) :
    (((BitVec.zeroExtend 64 (BitVec.truncate 32 F) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m))) >>> 32 +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (F >>> 32)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m))) >>> sh).toNat =
      (m * (F.toNat % 2 ^ 32) / 2 ^ 32 + m * (F.toNat / 2 ^ 32)) / 2 ^ sh := by
  have hF := F.isLt
  have hA : F.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hB : F.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hm64 : m < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  generalize F.toNat % 2 ^ 32 = A at *
  generalize F.toNat / 2 ^ 32 = B at *
  have hAm := Nat.mul_le_mul (show A ≤ 4294967295 by omega) (show m ≤ 4294967295 by omega)
  have hBm := Nat.mul_le_mul (show B ≤ 4294967295 by omega) (show m ≤ 4294967295 by omega)
  have hAd : A * m / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm64,
    Nat.mod_eq_of_lt (show A < 2 ^ 64 by omega), Nat.mod_eq_of_lt hB,
    Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show A * m < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show B * m < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show A * m / 2 ^ 32 + B * m < 2 ^ 64 by omega),
    Nat.mul_comm A, Nat.mul_comm B]

/-- The 32-bit view of the lane is `mulShift32 m f (sh + 32)`. -/
theorem f32_lane_eq (F : BitVec 64) (f m sh : Nat) (hF : F.toNat = f) (hm : m < 2 ^ 32) :
    BitVec.truncate 32 ((((BitVec.zeroExtend 64 (BitVec.truncate 32 F) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m))) >>> 32 +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (F >>> 32)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m))) >>> sh)) =
      BitVec.ofNat 32 (mulShift32 m f (sh + 32)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, f32_lane_toNat F m sh hm,
    BitVec.toNat_ofNat, hF]
  unfold mulShift32
  rw [Nat.add_sub_cancel, Nat.mod_mod]

/-- `mov wD, wS` of the lane: `zeroExtend 64 (truncate 32 lane) = ofNat 64 (mulShift32 …)`. -/
theorem f32_lane_eq64 (F : BitVec 64) (f m sh : Nat) (hF : F.toNat = f) (hm : m < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 ((((BitVec.zeroExtend 64 (BitVec.truncate 32 F) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m))) >>> 32 +
        BitVec.zeroExtend 64 (BitVec.truncate 32 (F >>> 32)) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m))) >>> sh))) =
      BitVec.ofNat 64 (mulShift32 m f (sh + 32)) := by
  rw [f32_lane_eq F f m sh hF hm]
  apply BitVec.eq_of_toNat_eq
  have : mulShift32 m f (sh + 32) < 2 ^ 32 := by unfold mulShift32; exact Nat.mod_lt _ (by decide)
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt this]

/-! ## 2. Magic-multiplier division and the modular inverse of 5 -/

private theorem magic_div_eq {x M D K R B : Nat}
    (hK : 0 < K) (hD : 0 < D) (hR : 0 < R) (hKM : K * M = D + R) (hBR : B * R ≤ D) (hx : x < B) :
    (x * M) / D = x / K := by
  have hxR_le : (x + 1) * R ≤ D := Nat.le_trans (Nat.mul_le_mul_right R hx) hBR
  have h1 : x / K ≤ (x * M) / D := by
    have hq : K * (x / K) ≤ x := Nat.mul_div_le x K
    have hqM : (x / K) * D ≤ x * M := calc (x / K) * D
      _ ≤ (x / K) * (D + R) := Nat.mul_le_mul_left (x / K) (Nat.le_add_right D R)
      _ = (K * (x / K)) * M := by rw [← hKM, ← Nat.mul_assoc, Nat.mul_comm (x / K) K]
      _ ≤ x * M := Nat.mul_le_mul_right M hq
    have hdiv := Nat.div_le_div_right (c := D) hqM
    rwa [Nat.mul_div_cancel _ hD] at hdiv
  have h2 : (x * M) / D ≤ x / K := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD).mpr ?_)
    have hle_KD : x + 1 ≤ K * (x / K + 1) := by
      have hlt : x < x / K * K + K := Nat.lt_div_mul_add hK
      rwa [Nat.mul_add, Nat.mul_one, Nat.mul_comm K (x / K)]
    have hmul_KD : (x + 1) * D ≤ K * ((x / K + 1) * D) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right D hle_KD
    have hK_lt : K * (x * M) < K * ((x / K + 1) * D) := by
      have hKM_x : K * (x * M) = x * D + x * R := by
        rw [← Nat.mul_assoc, Nat.mul_comm K x, Nat.mul_assoc, hKM, Nat.left_distrib]
      rw [hKM_x]
      have hxR : x * R < D := by rw [Nat.succ_mul] at hxR_le; omega
      have hxd : x * D + x * R < (x + 1) * D := by
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left hxR _
      exact Nat.lt_of_lt_of_le hxd hmul_KD
    exact Nat.lt_of_mul_lt_mul_left hK_lt
  exact Nat.le_antisymm h2 h1

theorem f32_div5_magic (x : Nat) (hx : x < 2 ^ 32) : (x * 3435973837) / 2 ^ 34 = x / 5 :=
  magic_div_eq (K := 5) (R := 1) (B := 2 ^ 32) (by decide) (by decide) (by decide)
    (by decide) (by decide) hx

theorem f32_div10_magic (x : Nat) (hx : x < 2 ^ 32) : (x * 3435973837) / 2 ^ 35 = x / 10 :=
  magic_div_eq (K := 10) (R := 2) (B := 2 ^ 32) (by decide) (by decide) (by decide)
    (by decide) (by decide) hx

/-- `zeroExtend 64 (truncate 32 (ofNat 64 v)) = ofNat 64 v` for `v < 2 ^ 32`. -/
theorem f32_ze_tr (v : Nat) (hv : v < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

private theorem umull_shift (v sh : Nat) (hv : v < 2 ^ 32) :
    (BitVec.ofNat 64 v * 3435973837#64) >>> sh = BitVec.ofNat 64 (v * 3435973837 / 2 ^ sh) := by
  have hlt : v * 3435973837 < 2 ^ 64 := by omega
  have hc : (3435973837 : Nat) < 2 ^ 64 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]

/-- `umull xD, wV, wC; lsr xD, xD, #sh` with `wC = 0xcccccccd`: division by `5` (`sh = 34`). -/
theorem f32_umull_div5 (v : Nat) (hv : v < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 v)) * 3435973837#64) >>> 34 =
      BitVec.ofNat 64 (v / 5) := by
  rw [f32_ze_tr v hv, umull_shift v 34 hv, f32_div5_magic v hv]

/-- Division by `10` (`sh = 35`). -/
theorem f32_umull_div10 (v : Nat) (hv : v < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 v)) * 3435973837#64) >>> 35 =
      BitVec.ofNat 64 (v / 10) := by
  rw [f32_ze_tr v hv, umull_shift v 35 hv, f32_div10_magic v hv]

private theorem mul_inv_mod_eq {v M Q B : Nat}
    (h5inv : 5 * M = 4 * B + 1) (h5max : 5 * Q + 1 = B) (hv : v < B) :
    ((v * M) % B ≤ Q ↔ v % 5 = 0) := by
  constructor
  · intro hw
    have h5w_lt : 5 * ((v * M) % B) < B := by omega
    have h1 : (5 * ((v * M) % B)) % B = (5 * (v * M)) % B := Nat.mul_mod_mod 5 (v * M) B
    have h2 : 5 * (v * M) = v + (v * 4) * B := calc 5 * (v * M)
      _ = v * (5 * M) := by rw [← Nat.mul_assoc, Nat.mul_comm 5 v, Nat.mul_assoc]
      _ = v * (4 * B + 1) := by rw [h5inv]
      _ = v * (4 * B) + v * 1 := Nat.mul_add v (4 * B) 1
      _ = v + (v * 4) * B := by rw [Nat.mul_one, Nat.add_comm, ← Nat.mul_assoc]
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt h5w_lt] at h1
    omega
  · intro hm
    have hv_eq : (v / 5) * 5 = v := by omega
    have hmul : v * M = v / 5 + (v / 5 * 4) * B := calc v * M
      _ = ((v / 5) * 5) * M := by rw [hv_eq]
      _ = (v / 5) * (5 * M) := Nat.mul_assoc (v / 5) 5 M
      _ = (v / 5) * (4 * B + 1) := by rw [h5inv]
      _ = (v / 5) * (4 * B) + (v / 5) * 1 := Nat.mul_add (v / 5) (4 * B) 1
      _ = v / 5 + (v / 5 * 4) * B := by rw [Nat.mul_one, Nat.add_comm, ← Nat.mul_assoc]
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show v / 5 < B by omega)]
    omega

/-- The `mul wT, wV, w(0xcccccccd); cmp wT, #0x33333333; b.ls` divisibility-by-5 test. -/
theorem f32_inv5_ule (v : Nat) (hv : v < 2 ^ 32) :
    (BitVec.ofNat 32 v * 3435973837#32).ule 858993459#32 = decide (v % 5 = 0) := by
  have h := mul_inv_mod_eq (v := v) (M := 3435973837) (Q := 858993459) (B := 2 ^ 32)
    (by decide) (by decide) hv
  rw [BitVec.ule, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  exact decide_eq_decide.mpr h

/-! ## 3. Per-exponent certificate for `e2 ≥ 0` (`e2 ≤ 102`) -/

/-- The `e2 ≥ 0` head shift `i = k + q - e2` with `k = 61 + pow5bits q - 1`. -/
@[expose] def f32PosI (e2 : Nat) : Nat := 61 + pow5bits (log10Pow2 e2) - 1 + log10Pow2 e2 - e2

/-- The `lrd` shift `61 + pow5bits (q - 1) - 1 + q - 1 - e2`. -/
@[expose] def f32PosI1 (e2 : Nat) : Nat :=
  61 + pow5bits (log10Pow2 e2 - 1) - 1 + log10Pow2 e2 - 1 - e2

/-- Machine-form facts for one exponent `e2 ≥ 0`. -/
@[expose] def f32PosCert (e2 : Nat) : Bool :=
  let q := log10Pow2 e2
  let i := f32PosI e2
  let i1 := f32PosI1 e2
  let w18 := BitVec.truncate 32 (BitVec.ofNat 64 e2)
  decide (
    q ≤ 31 ∧ 32 ≤ i ∧ i < 64 ∧ (pow5InvSplit q).2 + 1 < 2 ^ 64 ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 + w18 * 78913#32) >>> 18) = BitVec.ofNat 32 q ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.ofNat 32 q - w18 + (0#32 + BitVec.ofNat 32 q * 1217359#32) >>> 19 + 61#32) &&&
          63#64 ^^^ 137438953504#64)) = BitVec.ofNat 64 (i - 32) ∧
    (e2 < 34 ↔ q ≤ 9) ∧
    (q ≠ 0 → 32 ≤ i1 ∧ i1 < 64 ∧ (pow5InvSplit (q - 1)).2 + 1 < 2 ^ 64))

theorem f32PosCert_all : allBelow f32PosCert 103 = true := by decide +kernel

theorem f32PosCert_spec {e2 : Nat} (he2 : e2 ≤ 102) :
    let q := log10Pow2 e2
    let i := f32PosI e2
    let i1 := f32PosI1 e2
    let w18 := BitVec.truncate 32 (BitVec.ofNat 64 e2)
    q ≤ 31 ∧ 32 ≤ i ∧ i < 64 ∧ (pow5InvSplit q).2 + 1 < 2 ^ 64 ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (0#32 + w18 * 78913#32) >>> 18) = BitVec.ofNat 32 q ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.ofNat 32 q - w18 + (0#32 + BitVec.ofNat 32 q * 1217359#32) >>> 19 + 61#32) &&&
          63#64 ^^^ 137438953504#64)) = BitVec.ofNat 64 (i - 32) ∧
    (e2 < 34 ↔ q ≤ 9) ∧
    (q ≠ 0 → 32 ≤ i1 ∧ i1 < 64 ∧ (pow5InvSplit (q - 1)).2 + 1 < 2 ^ 64) := by
  have h := allBelow_spec f32PosCert_all (show e2 < 103 by omega)
  unfold f32PosCert at h
  exact of_decide_eq_true h

/-! ## 4. Per-exponent certificate for `e2 < 0` (`me2 = -e2 ∈ [1, 151]`) -/

/-- Machine-form facts for one exponent `me2 = -e2` (vacuous for `me2 = 0`). -/
@[expose] def f32NegCert (me2 : Nat) : Bool :=
  let q := log10Pow5 me2
  let i := me2 - q
  let w18 := BitVec.truncate 32 (BitVec.ofNat 64 (4294967296 - me2))
  let e := BitVec.ofInt 32 ((q : Int) - (me2 : Int))
  decide (me2 = 0 ∨ (
    0#32 + w18 * 4294234373#32 = BitVec.ofNat 32 (me2 * 732923) ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (me2 * 732923)) >>> 20) =
      BitVec.ofNat 32 q ∧
    BitVec.ofNat 32 q + w18 = e ∧
    BitVec.zeroExtend 64 (0#32 - e) <<< 4 = BitVec.ofNat 64 (16 * i) ∧
    i < 325 ∧ 32 ≤ q + 61 - pow5bits i ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.ofNat 32 q - (0#32 + e * 32337073#32) >>> 19 + 60#32) &&& 63#64 ^^^
        137438953504#64))).toNat % 64 = q + 61 - pow5bits i - 32 ∧
    (pow5Split i).2 < 2 ^ 64 ∧
    1#32 - e = BitVec.ofNat 32 (i + 1) ∧
    (q ≠ 0 → (BitVec.zeroExtend 64 (BitVec.ofNat 32 q -
        (0#32 + BitVec.ofNat 32 (i + 1) * 1217359#32) >>> 19 + 27#32)).toNat % 64 =
      q + 60 - pow5bits (i + 1) - 32 ∧ 32 ≤ q + 60 - pow5bits (i + 1) ∧
      (pow5Split (i + 1)).2 < 2 ^ 64)))

theorem f32NegCert_all : allBelow f32NegCert 152 = true := by decide +kernel

theorem f32NegCert_spec {me2 : Nat} (h1 : 1 ≤ me2) (h2 : me2 ≤ 151) :
    let q := log10Pow5 me2
    let i := me2 - q
    let w18 := BitVec.truncate 32 (BitVec.ofNat 64 (4294967296 - me2))
    let e := BitVec.ofInt 32 ((q : Int) - (me2 : Int))
    0#32 + w18 * 4294234373#32 = BitVec.ofNat 32 (me2 * 732923) ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (me2 * 732923)) >>> 20) =
      BitVec.ofNat 32 q ∧
    BitVec.ofNat 32 q + w18 = e ∧
    BitVec.zeroExtend 64 (0#32 - e) <<< 4 = BitVec.ofNat 64 (16 * i) ∧
    i < 325 ∧ 32 ≤ q + 61 - pow5bits i ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.ofNat 32 q - (0#32 + e * 32337073#32) >>> 19 + 60#32) &&& 63#64 ^^^
        137438953504#64))).toNat % 64 = q + 61 - pow5bits i - 32 ∧
    (pow5Split i).2 < 2 ^ 64 ∧
    1#32 - e = BitVec.ofNat 32 (i + 1) ∧
    (q ≠ 0 → (BitVec.zeroExtend 64 (BitVec.ofNat 32 q -
        (0#32 + BitVec.ofNat 32 (i + 1) * 1217359#32) >>> 19 + 27#32)).toNat % 64 =
      q + 60 - pow5bits (i + 1) - 32 ∧ 32 ≤ q + 60 - pow5bits (i + 1) ∧
      (pow5Split (i + 1)).2 < 2 ^ 64) := by
  have h := allBelow_spec f32NegCert_all (show me2 < 152 by omega)
  unfold f32NegCert at h
  have h' := of_decide_eq_true h
  exact h'.resolve_left (by omega)

end CaseStudies.Ryu
