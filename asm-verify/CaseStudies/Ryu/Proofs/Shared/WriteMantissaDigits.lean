/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure.Bytes
public import CaseStudies.Ryu.Spec.Model

/-!
# Digit and Byte-Slice Facts for `write_mantissa_long` (`CaseStudies.Ryu.Proofs.WriteMantissaDigits`)

- **Role:** `Role::Proof` (untrusted). Pure arithmetic, `AtomSep.Pure.writeSlice`, and `BitVec`
  magic-division lemmas used by the machine proof of `ryu::pretty::mantissa::write_mantissa_long`.
- **Key Exports** (namespace `CaseStudies.Ryu.Wml`):
  - `magic_div`: multiply-and-shift division (`x * M / D = x / K` when `K * M = D + R`,
    `B * R ≤ D`, `x < B`), with the instances `div1e8`, `div1e4`, `div1e4b`, `div25`, `div100`.
  - `asc n` (`digitsToAscii (natToDigits10 n)`), `pr i` (the two ASCII digits of `i < 100`), and
    the decompositions `asc_lt10`, `asc_2`, `asc_ge100`, `asc_ge1e4`, `asc_ge1e8`, with matching
    `decimalLength` lemmas `dl_*`.
  - `writeSlice_append`, `writeSlice_append_rev`, `writeSlice_comm`, `writeSlice_two_pairs`,
    `writeSlice_four_pairs`, `leBytes16_word16OfBytesLE_pair`.
  - Pure `BitVec` reduction lemmas for the stepper expressions of `write_mantissa_long`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Wml

open AsmCore Arm64 AtomSep.Pure

/-! ## 1. Multiply-and-Shift Division -/

theorem magic_div {x M D K R B : Nat} (hK : 0 < K) (hR : 0 < R) (hKM : K * M = D + R)
    (hBR : B * R ≤ D) (hx : x < B) : x * M / D = x / K := by
  have hD : 0 < D := by
    have : 1 * R ≤ B * R := Nat.mul_le_mul_right R (by omega)
    omega
  apply Nat.div_eq_of_lt_le
  · have h1 : x / K * D ≤ x / K * (K * M) := Nat.mul_le_mul_left _ (by omega)
    have h2 : x / K * (K * M) = (K * (x / K)) * M := by
      rw [← Nat.mul_assoc, Nat.mul_comm (x / K) K]
    have h3 : K * (x / K) ≤ x := Nat.mul_div_le x K
    have h4 : (K * (x / K)) * M ≤ x * M := Nat.mul_le_mul_right M h3
    omega
  · have hxR : x * R < D := by
      have : (x + 1) * R ≤ B * R := Nat.mul_le_mul_right R hx
      rw [Nat.succ_mul] at this
      omega
    have hKxM : K * (x * M) = x * D + x * R := by
      rw [← Nat.mul_assoc, Nat.mul_comm K x, Nat.mul_assoc, hKM, Nat.mul_add]
    have hq : x + 1 ≤ K * (x / K + 1) := by
      have := Nat.div_add_mod x K
      have := Nat.mod_lt x hK
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hqD : (x + 1) * D ≤ K * ((x / K + 1) * D) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right D hq
    have hlt : K * (x * M) < K * ((x / K + 1) * D) := by
      rw [hKxM]; rw [Nat.succ_mul] at hqD; omega
    exact Nat.lt_of_mul_lt_mul_left hlt

theorem div1e8 {x : Nat} (hx : x < 10 ^ 17) : x * 0xabcc77118461cefd / 2 ^ 90 = x / 100000000 :=
  magic_div (R := 875776) (B := 10 ^ 17) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hx

theorem div1e4 {x : Nat} (hx : x < 2 ^ 32) : x * 0xd1b71759 / 2 ^ 45 = x / 10000 :=
  magic_div (R := 1168) (B := 2 ^ 32) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hx

theorem div1e4b {x : Nat} (hx : x < 1000000) : x * 429497 / 2 ^ 32 = x / 10000 :=
  magic_div (R := 2704) (B := 1000000) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hx

theorem div25 {x : Nat} (hx : x < 2500) : x * 5243 / 2 ^ 17 = x / 25 :=
  magic_div (R := 3) (B := 2500) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hx

theorem div100 {x : Nat} (hx : x < 2 ^ 32) : x * 0x51eb851f / 2 ^ 37 = x / 100 :=
  magic_div (R := 28) (B := 2 ^ 32) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hx

/-! ## 2. Decimal Digits & Lengths -/

theorem aux_acc (f n : Nat) (acc : List Nat) :
    natToDigits10Aux f n acc = natToDigits10Aux f n [] ++ acc := by
  induction f generalizing n acc with
  | zero => rfl
  | succ f ih =>
    simp only [natToDigits10Aux]
    split
    · rfl
    · rw [ih (n / 10) (n % 10 :: acc), ih (n / 10) [n % 10]]
      simp

theorem aux_fuel (f g n : Nat) (acc : List Nat) (hf : n < f) (hg : n < g) :
    natToDigits10Aux f n acc = natToDigits10Aux g n acc := by
  induction f generalizing g n acc with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [natToDigits10Aux]
      split
      · rfl
      · exact ih g (n / 10) _ (by omega) (by omega)

theorem digits_lt10 {n : Nat} (h : n < 10) : natToDigits10 n = [n] := by
  unfold natToDigits10
  simp only [natToDigits10Aux, h, ite_true, Nat.mod_eq_of_lt h]

theorem digits_ge10 {n : Nat} (h : 10 ≤ n) :
    natToDigits10 n = natToDigits10 (n / 10) ++ [n % 10] := by
  unfold natToDigits10
  rw [show natToDigits10Aux (n + 1) n [] = natToDigits10Aux n (n / 10) [n % 10] by
    simp only [natToDigits10Aux, show ¬n < 10 by omega, ite_false]]
  rw [aux_acc, aux_fuel n (n / 10 + 1) (n / 10) [] (by omega) (by omega)]

/-- The ASCII decimal digits of `n`. -/
abbrev asc (n : Nat) : List (BitVec 8) := digitsToAscii (natToDigits10 n)

/-- The two ASCII digits of `i < 100`. -/
abbrev pr (i : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (48 + i / 10), BitVec.ofNat 8 (48 + i % 10)]

theorem asc_lt10 {n : Nat} (h : n < 10) : asc n = [BitVec.ofNat 8 (48 + n)] := by
  simp only [asc, digits_lt10 h, digitsToAscii, List.map_cons, List.map_nil]

theorem asc_ge10 {n : Nat} (h : 10 ≤ n) :
    asc n = asc (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)] := by
  simp only [asc, digits_ge10 h, digitsToAscii, List.map_append, List.map_cons, List.map_nil]

theorem asc_2 {n : Nat} (h1 : 10 ≤ n) (h2 : n < 100) : asc n = pr n := by
  rw [asc_ge10 h1, asc_lt10 (by omega)]
  rfl

theorem asc_ge100 {n : Nat} (h : 100 ≤ n) : asc n = asc (n / 100) ++ pr (n % 100) := by
  rw [asc_ge10 (by omega), asc_ge10 (show 10 ≤ n / 10 by omega), List.append_assoc]
  have e1 : n / 10 / 10 = n / 100 := by omega
  have e2 : n / 10 % 10 = n % 100 / 10 := by omega
  have e3 : n % 10 = n % 100 % 10 := by omega
  rw [e1, e2, e3]
  rfl

theorem asc_ge1e4 {n : Nat} (h : 10000 ≤ n) :
    asc n = asc (n / 10000) ++ (pr (n % 10000 / 100) ++ pr (n % 10000 % 100)) := by
  rw [asc_ge100 (by omega), asc_ge100 (show 100 ≤ n / 100 by omega), List.append_assoc]
  have e1 : n / 100 / 100 = n / 10000 := by omega
  have e2 : n / 100 % 100 = n % 10000 / 100 := by omega
  have e3 : n % 100 = n % 10000 % 100 := by omega
  rw [e1, e2, e3]

theorem asc_ge1e8 {n : Nat} (h : 100000000 ≤ n) :
    asc n = asc (n / 100000000) ++
      (pr (n % 100000000 / 10000 / 100) ++ pr (n % 100000000 / 10000 % 100) ++
        pr (n % 100000000 % 10000 / 100) ++ pr (n % 100000000 % 10000 % 100)) := by
  rw [asc_ge1e4 (by omega), asc_ge1e4 (show 10000 ≤ n / 10000 by omega)]
  simp only [List.append_assoc]
  have e1 : n / 10000 / 10000 = n / 100000000 := by omega
  have e2 : n / 10000 % 10000 = n % 100000000 / 10000 := by omega
  have e3 : n % 10000 = n % 100000000 % 10000 := by omega
  rw [e1, e2, e3]

theorem dl_eq (n : Nat) : decimalLength n = (asc n).length := by
  simp [decimalLength, asc, digitsToAscii]

theorem dl_lt10 {n : Nat} (h : n < 10) : decimalLength n = 1 := by
  rw [dl_eq, asc_lt10 h]; rfl

theorem dl_2 {n : Nat} (h1 : 10 ≤ n) (h2 : n < 100) : decimalLength n = 2 := by
  rw [dl_eq, asc_2 h1 h2]; rfl

theorem dl_ge100 {n : Nat} (h : 100 ≤ n) : decimalLength n = decimalLength (n / 100) + 2 := by
  rw [dl_eq, dl_eq, asc_ge100 h, List.length_append]; rfl

theorem dl_ge1e4 {n : Nat} (h : 10000 ≤ n) : decimalLength n = decimalLength (n / 10000) + 4 := by
  rw [dl_eq, dl_eq, asc_ge1e4 h]; simp

theorem dl_ge1e8 {n : Nat} (h : 100000000 ≤ n) :
    decimalLength n = decimalLength (n / 100000000) + 8 := by
  rw [dl_eq, dl_eq, asc_ge1e8 h]; simp

theorem dl_pos (n : Nat) : 1 ≤ decimalLength n := by
  by_cases h : n < 10
  · rw [dl_lt10 h]; exact Nat.le_refl 1
  · rw [dl_eq, asc_ge10 (by omega)]; simp

/-! ## 3. `AtomSep.Pure.writeSlice` Algebra -/

private theorem getElem_writeSlice {bs patch : List (BitVec 8)} {o i : Nat}
    (ho : o + patch.length ≤ bs.length) (hi : i < (writeSlice bs o patch).length) :
    (writeSlice bs o patch)[i] =
      if h1 : i < o then bs[i]'(by rw [writeSlice_length ho] at hi; omega)
      else if h2 : i < o + patch.length then patch[i - o]'(by omega)
      else bs[i]'(by rw [writeSlice_length ho] at hi; omega) := by
  have htlen : (bs.take o).length = o := by simp; omega
  have hplen : (bs.take o ++ patch).length = o + patch.length := by simp; omega
  unfold writeSlice at hi ⊢
  by_cases h1 : i < o
  · rw [List.getElem_append_left (by simp [htlen]; omega),
        List.getElem_append_left (by rw [htlen]; omega),
        List.getElem_take]
    simp [h1]
  · by_cases h2 : i < o + patch.length
    · rw [List.getElem_append_left (by rw [hplen]; omega),
          List.getElem_append_right (by rw [htlen]; omega)]
      simp [h1, h2, htlen]
    · rw [List.getElem_append_right (by rw [hplen]; omega), List.getElem_drop]
      simp only [h1, h2, dite_false, hplen]
      congr 1; omega

/-- Two adjacent `writeSlice` calls (higher offset first, lower offset second) merge into one. -/
theorem writeSlice_append (bs X Y : List (BitVec 8)) (o : Nat)
    (h : o + X.length + Y.length ≤ bs.length) :
    writeSlice (writeSlice bs (o + X.length) Y) o X = writeSlice bs o (X ++ Y) := by
  have hlY : (writeSlice bs (o + X.length) Y).length = bs.length :=
    writeSlice_length (by omega)
  have hlL : (writeSlice (writeSlice bs (o + X.length) Y) o X).length = bs.length := by
    rw [writeSlice_length (by rw [hlY]; omega), hlY]
  have hlR : (writeSlice bs o (X ++ Y)).length = bs.length :=
    writeSlice_length (by simp; omega)
  apply List.ext_getElem (by rw [hlL, hlR])
  intro i hiL hiR
  rw [getElem_writeSlice (by rw [hlY]; omega) hiL,
      getElem_writeSlice (by simp; omega) hiR]
  by_cases h1 : i < o
  · simp only [h1, dite_true]
    rw [getElem_writeSlice (by omega) (by rw [hlY]; omega)]
    have : i < o + X.length := by omega
    simp [this]
  · by_cases h2 : i < o + X.length
    · simp only [h1, h2, dite_false, dite_true, List.length_append]
      have h2' : i < o + (X.length + Y.length) := by omega
      simp only [h2', dite_true]
      rw [List.getElem_append_left (by omega)]
    · by_cases h3 : i < o + X.length + Y.length
      · simp only [h1, h2, dite_false, List.length_append]
        have h3' : i < o + (X.length + Y.length) := by omega
        simp only [h3', dite_true]
        rw [getElem_writeSlice (by omega) (by rw [hlY]; omega)]
        simp only [h2, h3, dite_false, dite_true]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      · simp only [h1, h2, dite_false, List.length_append]
        have h3' : ¬(i < o + (X.length + Y.length)) := by omega
        simp only [h3', dite_false]
        rw [getElem_writeSlice (by omega) (by rw [hlY]; omega)]
        simp [h2, h3]

/-- Two disjoint `writeSlice` calls commute. -/
theorem writeSlice_comm (bs X Y : List (BitVec 8)) (p q : Nat)
    (hd : p + X.length ≤ q ∨ q + Y.length ≤ p)
    (hp : p + X.length ≤ bs.length) (hq : q + Y.length ≤ bs.length) :
    writeSlice (writeSlice bs q Y) p X = writeSlice (writeSlice bs p X) q Y := by
  have hlq : (writeSlice bs q Y).length = bs.length := writeSlice_length hq
  have hlp : (writeSlice bs p X).length = bs.length := writeSlice_length hp
  have hlL : (writeSlice (writeSlice bs q Y) p X).length = bs.length := by
    rw [writeSlice_length (by rw [hlq]; omega), hlq]
  have hlR : (writeSlice (writeSlice bs p X) q Y).length = bs.length := by
    rw [writeSlice_length (by rw [hlp]; omega), hlp]
  apply List.ext_getElem (by rw [hlL, hlR])
  intro i hiL hiR
  rw [getElem_writeSlice (by rw [hlq]; omega) hiL,
      getElem_writeSlice (by rw [hlp]; omega) hiR]
  by_cases hp1 : i < p
  · simp only [hp1, dite_true]
    rw [getElem_writeSlice hq (by rw [hlq]; omega)]
    by_cases hq1 : i < q
    · simp only [hq1, dite_true]
      rw [getElem_writeSlice hp (by rw [hlp]; omega)]
      simp [hp1]
    · by_cases hq2 : i < q + Y.length
      · simp [hq1, hq2]
      · simp only [hq1, hq2, dite_false]
        rw [getElem_writeSlice hp (by rw [hlp]; omega)]
        simp [hp1]
  · by_cases hp2 : i < p + X.length
    · simp only [hp1, hp2, dite_false, dite_true]
      rcases hd with hle | hge
      · have hq1 : i < q := by omega
        simp only [hq1, dite_true]
        rw [getElem_writeSlice hp (by rw [hlp]; omega)]
        simp [hp1, hp2]
      · have hq1 : ¬(i < q) := by omega
        have hq2 : ¬(i < q + Y.length) := by omega
        simp only [hq1, hq2, dite_false]
        rw [getElem_writeSlice hp (by rw [hlp]; omega)]
        simp [hp1, hp2]
    · simp only [hp1, hp2, dite_false]
      rw [getElem_writeSlice hq (by rw [hlq]; omega)]
      by_cases hq1 : i < q
      · simp only [hq1, dite_true]
        rw [getElem_writeSlice hp (by rw [hlp]; omega)]
        simp [hp1, hp2]
      · by_cases hq2 : i < q + Y.length
        · simp [hq1, hq2]
        · simp only [hq1, hq2, dite_false]
          rw [getElem_writeSlice hp (by rw [hlp]; omega)]
          simp [hp1, hp2]

/-- Two adjacent `writeSlice` calls (lower offset first, higher offset second) merge into one. -/
theorem writeSlice_append_rev (bs X Y : List (BitVec 8)) (o : Nat)
    (h : o + X.length + Y.length ≤ bs.length) :
    writeSlice (writeSlice bs o X) (o + X.length) Y = writeSlice bs o (X ++ Y) := by
  rw [writeSlice_comm bs Y X (o + X.length) o (Or.inr (Nat.le_refl _)) (by omega) (by omega),
      writeSlice_append bs X Y o h]

/-- Merging the two 2-byte stores `(o, o+2)` emitted by the 4-digit loop body. -/
theorem writeSlice_two_pairs (bs p0 p1 : List (BitVec 8)) (o : Nat)
    (h0 : p0.length = 2) (h1 : p1.length = 2) (hb : o + 4 ≤ bs.length) :
    writeSlice (writeSlice bs o p0) (o + 2) p1 = writeSlice bs o (p0 ++ p1) := by
  have h2 : o + 2 = o + p0.length := by omega
  rw [h2]
  exact writeSlice_append_rev bs p0 p1 o (by omega)

/-- Merging the four out-of-order 2-byte stores `(o, o+6, o+4, o+2)` emitted by the 8-digit block. -/
theorem writeSlice_four_pairs (bs p0 p1 p2 p3 : List (BitVec 8)) (o : Nat)
    (h0 : p0.length = 2) (h1 : p1.length = 2) (h2 : p2.length = 2) (h3 : p3.length = 2)
    (hb : o + 8 ≤ bs.length) :
    writeSlice (writeSlice (writeSlice (writeSlice bs o p0) (o + 6) p3) (o + 4) p2) (o + 2) p1 =
      writeSlice bs o (p0 ++ p1 ++ p2 ++ p3) := by
  have hlen0 : (writeSlice bs o p0).length = bs.length := writeSlice_length (by omega)
  have hm1 : writeSlice (writeSlice (writeSlice bs o p0) (o + 6) p3) (o + 4) p2 =
      writeSlice (writeSlice bs o p0) (o + 4) (p2 ++ p3) := by
    have h4 : o + 6 = (o + 4) + p2.length := by omega
    rw [h4]
    exact writeSlice_append (writeSlice bs o p0) p2 p3 (o + 4) (by rw [hlen0]; omega)
  rw [hm1]
  have hm2 : writeSlice (writeSlice (writeSlice bs o p0) (o + 4) (p2 ++ p3)) (o + 2) p1 =
      writeSlice (writeSlice bs o p0) (o + 2) (p1 ++ (p2 ++ p3)) := by
    have h4 : o + 4 = (o + 2) + p1.length := by omega
    rw [h4]
    exact writeSlice_append (writeSlice bs o p0) p1 (p2 ++ p3) (o + 2)
      (by rw [hlen0]; simp [h1, h2, h3]; omega)
  rw [hm2]
  have h2' : o + 2 = o + p0.length := by omega
  rw [h2', writeSlice_append_rev bs p0 (p1 ++ (p2 ++ p3)) o (by simp [h0, h1, h2, h3]; omega)]
  simp only [List.append_assoc]

/-- Round-trip of `leBytes16 (word16OfBytesLE [b0, b1] 0) = [b0, b1]`. -/
theorem leBytes16_word16OfBytesLE_pair (b0 b1 : BitVec 8) :
    Arm64.leBytes16 (Arm64.word16OfBytesLE [b0, b1] 0) = [b0, b1] :=
  leBytes16_word16OfBytesLE (xs := [b0, b1]) (off := 0) (by simp)

/-! ## 4. Pure `BitVec` Reduction Lemmas for `write_mantissa_long` Stepper Terms -/

theorem ofNat64_add_split (a k : Nat) :
    BitVec.ofNat 64 (a + k) = BitVec.ofNat 64 a + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod]

theorem setWidth32_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide +kernel : 2 ^ 32 ∣ 2 ^ 64)

theorem toNat_ofNat64_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem idx_lsl1_toNat {i : Nat} (hi : i < 100) :
    (BitVec.ofNat 64 i <<< 1).toNat = 2 * i := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem idx_uxtw1_toNat {i : Nat} (hi : i < 100) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) <<< 1).toNat = 2 * i := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem trunc16_zext64 (w : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem zext64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem zext64_trunc32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem orr_zero_inner {v : BitVec 64} :
    BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| v = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or]
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)).toNat = 0 := by decide
  rw [hz, Nat.zero_or]

theorem orr_0x30_trunc8 {d : Nat} (hd : d < 10) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) ||| 206158430256#64))) =
      BitVec.ofNat 8 (48 + d) := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem div100_ubfx32_inner {n : Nat} (hn : n < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 0#64 +
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) >>> 2 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) *
          BitVec.truncate 32 5243#64) >>> 17 =
      BitVec.ofNat 64 (n / 100) := by
  have h1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 n) >>> 2 &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1) = BitVec.ofNat 64 (n / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have hmask : (Nat.shiftLeft 1 14 - 1) % 2 ^ 64 = 2 ^ 14 - 1 := by decide +kernel
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have h0 : 0 % 2 ^ 64 % 2 ^ 32 = 0 := by decide +kernel
  have h5243 : 5243 % 2 ^ 64 % 2 ^ 32 = 5243 := by decide +kernel
  rw [h0, h5243]
  have hm : (0 + n / 4 % 2 ^ 64 % 2 ^ 32 * 5243 % 2 ^ 32) % 2 ^ 32 = (n / 4) * 5243 := by omega
  rw [hm]
  have hd25 := div25 (x := n / 4) (by omega)
  have hdiv : n / 4 / 25 = n / 100 := by omega
  omega

theorem div100_ubfx_inner {n : Nat} (hn : n < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 0#64 +
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) >>> 2 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 14 - 1)) *
          BitVec.truncate 32 5243#64) >>> 17 =
      BitVec.ofNat 64 (n / 100) := by
  rw [show BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n from setWidth32_ofNat64 n]
  exact div100_ubfx32_inner hn

theorem msub_100_ofNat32_and_ffff {n : Nat} (_hn : n < 10000) :
    BitVec.zeroExtend 64
      (BitVec.ofNat 32 n -
        BitVec.truncate 32 (BitVec.ofNat 64 (n / 100)) * BitVec.truncate 32 100#64) &&&
      65535#64 = BitVec.ofNat 64 (n % 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_and,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_sub, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h100 : 100 % 2 ^ 64 % 2 ^ 32 = 100 := by decide +kernel
  have hm : 65535 % 2 ^ 64 = 2 ^ 16 - 1 := by decide +kernel
  rw [h100, hm, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem msub_100_and_ffff {n : Nat} (hn : n < 10000) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 n) -
        BitVec.truncate 32 (BitVec.ofNat 64 (n / 100)) * BitVec.truncate 32 100#64) &&&
      65535#64 = BitVec.ofNat 64 (n % 100) := by
  rw [show BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n from setWidth32_ofNat64 n]
  exact msub_100_ofNat32_and_ffff hn

theorem div1e4_umull32_bv {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 3518437209#64)) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
  have hc : BitVec.zeroExtend 64 (BitVec.truncate 32 3518437209#64) = BitVec.ofNat 64 0xd1b71759 := by
    decide +kernel
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hn]
  have h1 : 0xd1b71759 % 2 ^ 64 = 0xd1b71759 := by decide +kernel
  rw [h1]
  have hprod : n * 0xd1b71759 < 2 ^ 64 := by
    calc n * 0xd1b71759 < 2 ^ 32 * 0xd1b71759 := Nat.mul_lt_mul_of_pos_right hn (by decide)
      _ < 2 ^ 64 := by decide +kernel
  rw [Nat.mod_eq_of_lt hprod, div1e4 hn, Nat.mod_eq_of_lt (by omega)]

theorem div1e4_umull_bv {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 3518437209#64)) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
  rw [show BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n from setWidth32_ofNat64 n]
  exact div1e4_umull32_bv hn

theorem mod1e4_madd_bv {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) +
      BitVec.truncate 32 (BitVec.ofNat 64 (n / 10000)) * BitVec.truncate 32 4294957296#64 =
      BitVec.ofNat 32 (n % 10000) := by
  have hc : BitVec.truncate 32 4294957296#64 = BitVec.ofNat 32 (2 ^ 32 - 10000) := by decide +kernel
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hm1 : n % 2 ^ 64 % 2 ^ 32 = n := by omega
  have hm2 : (n / 10000) % 2 ^ 64 % 2 ^ 32 = n / 10000 := by omega
  have hmc : (2 ^ 32 - 10000) % 2 ^ 32 = 2 ^ 32 - 10000 := by decide +kernel
  rw [hm1, hm2, hmc]
  have hmod : (n + (n / 10000) * (2 ^ 32 - 10000)) % 2 ^ 32 = n % 10000 := by
    have hmul : (n / 10000) * (2 ^ 32 - 10000) + (n / 10000) * 10000 = (n / 10000) * 2 ^ 32 := by
      rw [← Nat.mul_add]
    have hdm : 10000 * (n / 10000) + n % 10000 = n := Nat.div_add_mod n 10000
    have h1 : n + (n / 10000) * (2 ^ 32 - 10000) = n % 10000 + (n / 10000) * 2 ^ 32 := by
      have hcomm : 10000 * (n / 10000) = (n / 10000) * 10000 := Nat.mul_comm _ _
      omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : n % 10000 < 2 ^ 32)]
  rw [Nat.add_mod_mod, hmod, Nat.mod_eq_of_lt (by omega : n % 10000 < 2 ^ 32)]

theorem div100_umull_bv {m : Nat} (hm : m < 10000) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 m) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 1374389535#64)) >>> 37 =
      BitVec.ofNat 64 (m / 100) := by
  have hc : BitVec.zeroExtend 64 (BitVec.truncate 32 1374389535#64) = BitVec.ofNat 64 0x51eb851f := by
    decide +kernel
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]
  have h1 : 0x51eb851f % 2 ^ 64 = 0x51eb851f := by decide +kernel
  rw [h1]
  have hprod : m * 0x51eb851f < 2 ^ 64 := by
    calc m * 0x51eb851f < 10000 * 0x51eb851f := Nat.mul_lt_mul_of_pos_right hm (by decide)
      _ < 2 ^ 64 := by decide +kernel
  rw [Nat.mod_eq_of_lt hprod, div100 (by omega), Nat.mod_eq_of_lt (by omega)]

theorem mod100_msub_bv {m : Nat} (_hm : m < 10000) :
    BitVec.zeroExtend 64
      (BitVec.ofNat 32 m -
        BitVec.truncate 32 (BitVec.ofNat 64 (m / 100)) * BitVec.truncate 32 100#64) =
      BitVec.ofNat 64 (m % 100) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
      BitVec.toNat_sub, BitVec.toNat_mul, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h100 : 100 % 2 ^ 64 % 2 ^ 32 = 100 := by decide +kernel
  rw [h100]
  omega

theorem div1e8_umulh_bv {d : Nat} (hd : d < 10 ^ 17) :
    BitVec.truncate 64
      ((BitVec.zeroExtend 128 (BitVec.ofNat 64 d) * 12379400392853802749#128) >>> 64) >>> 26 =
      BitVec.ofNat 64 (d / 100000000) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hc : 12379400392853802749 % 2 ^ 128 = 0xabcc77118461cefd := by decide +kernel
  rw [hc, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  have hprod : d * 0xabcc77118461cefd < 2 ^ 128 := by
    calc d * 0xabcc77118461cefd < 10 ^ 17 * 0xabcc77118461cefd :=
          Nat.mul_lt_mul_of_pos_right hd (by decide +kernel)
      _ < 2 ^ 128 := by decide +kernel
  have hhi : d * 0xabcc77118461cefd / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by
      have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide +kernel
      rw [this]; exact hprod)
  rw [Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hhi, Nat.div_div_eq_div_mul]
  have hpow : 2 ^ 64 * 2 ^ 26 = 2 ^ 90 := by decide +kernel
  rw [hpow, div1e8 hd, Nat.mod_eq_of_lt (by omega)]

theorem mod1e8_madd_bv {d : Nat} (hd : d < 10 ^ 17) :
    BitVec.truncate 32 (BitVec.ofNat 64 d) +
      BitVec.truncate 32 (BitVec.ofNat 64 (d / 100000000)) *
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 7936#64) &&& 18446744069414649855#64 |||
            4194959360#64) =
      BitVec.ofNat 32 (d % 100000000) := by
  have hc : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 7936#64) &&& 18446744069414649855#64 |||
        4194959360#64) = BitVec.ofNat 32 (2 ^ 32 - 100000000) := by decide +kernel
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hval : (2 ^ 32 - 100000000) % 2 ^ 32 = 2 ^ 32 - 100000000 := by decide +kernel
  have hq_mod : (d / 100000000) % 2 ^ 64 % 2 ^ 32 = d / 100000000 := by omega
  have hd_mod : d % 2 ^ 64 % 2 ^ 32 = d % 2 ^ 32 :=
    Nat.mod_mod_of_dvd d (by decide +kernel : 2 ^ 32 ∣ 2 ^ 64)
  rw [hval, hq_mod, hd_mod]
  have hmod : (d + (d / 100000000) * (2 ^ 32 - 100000000)) % 2 ^ 32 = d % 100000000 := by
    have hmul : (d / 100000000) * (2 ^ 32 - 100000000) + (d / 100000000) * 100000000 =
        (d / 100000000) * 2 ^ 32 := by
      rw [← Nat.mul_add]
    have hdm : 100000000 * (d / 100000000) + d % 100000000 = d := Nat.div_add_mod d 100000000
    have h1 : d + (d / 100000000) * (2 ^ 32 - 100000000) =
        d % 100000000 + (d / 100000000) * 2 ^ 32 := by
      have hcomm : 100000000 * (d / 100000000) = (d / 100000000) * 100000000 := Nat.mul_comm _ _
      omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : d % 100000000 < 2 ^ 32)]
  have hstep : (d % 2 ^ 32 + (d / 100000000) * (2 ^ 32 - 100000000) % 2 ^ 32) % 2 ^ 32 =
      (d + (d / 100000000) * (2 ^ 32 - 100000000)) % 2 ^ 32 := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
  rw [hstep, hmod, Nat.mod_eq_of_lt (by omega : d % 100000000 < 2 ^ 32)]

theorem div1e4b_zero_bv {k : Nat} (hk : k < 10000) :
    (BitVec.ofNat 64 k *
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 36281#64) &&& 18446744069414649855#64 |||
            393216#64))) >>> 32 = 0#64 := by
  have hc : BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 36281#64) &&& 18446744069414649855#64 |||
          393216#64)) = 429497#64 := by decide +kernel
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : 429497 % 2 ^ 64 = 429497 := by decide +kernel
  have h0 : 0 % 2 ^ 64 = 0 := rfl
  rw [h1, h0, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have hlt : k * 429497 < 2 ^ 32 := by
    calc k * 429497 ≤ 9999 * 429497 := Nat.mul_le_mul_right 429497 (by omega)
      _ < 2 ^ 32 := by decide +kernel
  have hlt64 : k * 429497 < 2 ^ 64 := Nat.lt_trans hlt (by decide +kernel)
  rw [Nat.mod_eq_of_lt hlt64, Nat.div_eq_of_lt hlt]

theorem msub_10000_ofNat32 {c : Nat} (_hc : c < 100000000) :
    BitVec.ofNat 32 c -
      BitVec.truncate 32 (BitVec.ofNat 64 (c / 10000)) * BitVec.truncate 32 10000#64 =
      BitVec.ofNat 32 (c % 10000) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_sub, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h10k : 10000 % 2 ^ 64 % 2 ^ 32 = 10000 := by decide +kernel
  rw [h10k]
  omega

theorem msub_zero_10000 {k : Nat} (_hk : k < 10000) :
    BitVec.truncate 32 (BitVec.ofNat 64 k) -
      BitVec.truncate 32 0#64 * BitVec.truncate 32 10000#64 = BitVec.ofNat 32 k := by
  have hz : BitVec.truncate 32 0#64 * BitVec.truncate 32 10000#64 = 0#32 := by decide +kernel
  rw [hz, BitVec.sub_zero, BitVec.truncate_eq_setWidth, setWidth32_ofNat64]

theorem loop_const_x9 :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 5977#64) &&& 18446744069414649855#64 |||
          3518431232#64)) = 0xd1b71759#64 := by decide +kernel

theorem const_d1b71759_32 :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 5977#64) &&& 18446744069414649855#64 |||
        3518431232#64) = BitVec.truncate 32 3518437209#64 := by decide +kernel

theorem loop_const_x10 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709541616#64) = 0xffffd8f0#64 := by
  decide +kernel

theorem loop_const_x11 :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 34079#64) &&& 18446744069414649855#64 |||
          1374355456#64)) = 0x51eb851f#64 := by decide +kernel

theorem loop_const_x12 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 100#64) = 100#64 := by decide +kernel

theorem loop_const_x13 :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 57599#64) &&& 18446744069414649855#64 |||
          99942400#64)) = 0x05f5e0ff#64 := by decide +kernel

end CaseStudies.Ryu.Wml

end
