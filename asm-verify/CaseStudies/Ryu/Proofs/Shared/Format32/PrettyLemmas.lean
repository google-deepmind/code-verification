/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Model
public import ProofLib.Core.Pure.Bytes

/-!
# Pure lemmas for the output stage of `ryu::pretty::format32` (`CaseStudies.Ryu.Proofs.Format32.PrettyLemmas`)

- **Role**: `Role::Proof` (untrusted). Machine-independent facts used by the segment proof of
  `format32` from J2 (after the decimal-length cascade) to the return.
- **Key Exports** (namespace `CaseStudies.Ryu.Format32Pretty`):
  1. `asc`, `pr`, `asc_lt10`, `asc_2`, `asc_ge100`, `asc_ge1e4`, `dl_*`: base-10 ASCII digits and
     their decompositions as written by the inlined digit loops.
  2. `magic_div`, `div1e4`, `div100`, `div25`: the multiply-and-shift divisions.
  3. `write_append`, `write_append'`, `write_comm`, `leBytes16_append_bytes`, `write_leBytes16`,
     `take_write`: composing `AtomSep.Pure.writeSlice` writes.
  4. `signBytes`, `expBytes`, `layout_case1` .. `layout_case4b`: `ryuLayout32` in each layout.
  5. `or48_eq`: ASCII digit tag bit-or.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.Format32Pretty

open AsmCore AtomSep AtomSep.Pure

/-! ## 1. Decimal digits -/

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

/-- The ASCII digits of `n`. -/
abbrev asc (n : Nat) : List (BitVec 8) := digitsToAscii (natToDigits10 n)

/-- The two ASCII digits of `i < 100` (one `DIGIT_TABLE` entry). -/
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

theorem dl_eq (n : Nat) : decimalLength n = (asc n).length := by
  simp [decimalLength, asc, digitsToAscii]

theorem dl_lt10 {n : Nat} (h : n < 10) : decimalLength n = 1 := by
  rw [dl_eq, asc_lt10 h]; rfl

theorem dl_2 {n : Nat} (h1 : 10 ≤ n) (h2 : n < 100) : decimalLength n = 2 := by
  rw [dl_eq, asc_2 h1 h2]; rfl

theorem dl_ge10 {n : Nat} (h : 10 ≤ n) : decimalLength n = decimalLength (n / 10) + 1 := by
  rw [dl_eq, dl_eq, asc_ge10 h, List.length_append]; rfl

theorem dl_ge100 {n : Nat} (h : 100 ≤ n) : decimalLength n = decimalLength (n / 100) + 2 := by
  rw [dl_eq, dl_eq, asc_ge100 h, List.length_append]; rfl

theorem dl_ge1e4 {n : Nat} (h : 10000 ≤ n) :
    decimalLength n = decimalLength (n / 10000) + 4 := by
  rw [dl_eq, dl_eq, asc_ge1e4 h]; simp

theorem dl_pos (n : Nat) : 1 ≤ decimalLength n := by
  by_cases h : n < 10
  · rw [dl_lt10 h]; exact Nat.le_refl 1
  · rw [dl_eq, asc_ge10 (by omega)]; simp

theorem asc_length (n : Nat) : (asc n).length = decimalLength n := (dl_eq n).symm

theorem dl_bounds (n : Nat) (hn : 1 ≤ n) :
    10 ^ (decimalLength n - 1) ≤ n ∧ n < 10 ^ decimalLength n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [dl_lt10 h]; simp; omega
    · rw [dl_ge10 (by omega)]
      obtain ⟨h1, h2⟩ := ih (n / 10) (by omega) (by omega)
      obtain ⟨L, hL⟩ : ∃ L, decimalLength (n / 10) = L + 1 :=
        ⟨decimalLength (n / 10) - 1, by have := dl_pos (n / 10); omega⟩
      rw [hL] at h1 h2 ⊢
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [Nat.pow_succ] at h2 ⊢
      rw [Nat.pow_succ]
      omega

theorem dl_le_of_lt_pow {n m : Nat} (hm : 1 ≤ m) (h : n < 10 ^ m) : decimalLength n ≤ m := by
  by_cases hn : n < 10
  · rw [dl_lt10 hn]; exact hm
  · obtain ⟨b1, _⟩ := dl_bounds n (by omega)
    apply Classical.byContradiction
    intro hc
    have : 10 ^ m ≤ 10 ^ (decimalLength n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem dl_le9 {n : Nat} (h : n < 10 ^ 9) : decimalLength n ≤ 9 :=
  dl_le_of_lt_pow (by omega) h

/-! ## 2. Multiply-and-shift division -/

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

theorem div1e4 {x : Nat} (hx : x < 2 ^ 32) : x * 0xd1b71759 / 2 ^ 45 = x / 10000 :=
  magic_div (R := 1168) (B := 2 ^ 32) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hx

theorem div100 {x : Nat} (hx : x < 2 ^ 32) : x * 0x51eb851f / 2 ^ 37 = x / 100 :=
  magic_div (R := 28) (B := 2 ^ 32) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hx

theorem div25 {x : Nat} (hx : x < 2500) : x * 5243 / 2 ^ 17 = x / 25 :=
  magic_div (R := 3) (B := 2500) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hx

/-- `ubfx #2,#14` then `* 5243 >> 17`: division by `100` for `x < 10000`. -/
theorem div100_small {x : Nat} (hx : x < 10000) : x / 4 * 5243 / 2 ^ 17 = x / 100 := by
  rw [div25 (by omega)]; omega

/-! ## 3. Byte-slice writes (`AtomSep.Pure.writeSlice`) -/

theorem getD_append' (X Y : List (BitVec 8)) (i : Nat) (d : BitVec 8) :
    (X ++ Y).getD i d = if i < X.length then X.getD i d else Y.getD (i - X.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem getD_writeSlice (bs src : List (BitVec 8)) (off i : Nat) (d : BitVec 8)
    (h : off + src.length ≤ bs.length) :
    (writeSlice bs off src).getD i d =
      if off ≤ i ∧ i < off + src.length then src.getD (i - off) d else bs.getD i d := by
  unfold writeSlice
  have htake : (bs.take off).length = off := by simp; omega
  simp only [List.getD_eq_getElem?_getD]
  by_cases ha : i < off
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt ha]
    simp [show ¬ (off ≤ i) by omega]
  · by_cases hb : i < off + src.length
    · rw [List.getElem?_append_left (by simp [htake]; omega),
        List.getElem?_append_right (by omega), htake]
      simp [show off ≤ i by omega, hb]
    · rw [List.getElem?_append_right (by simp [htake]; omega),
        List.length_append, htake, List.getElem?_drop]
      have hidx : off + src.length + (i - (off + src.length)) = i := by omega
      rw [hidx]
      simp [show ¬ (i < off + src.length) by omega]

private theorem list_ext_getD {xs ys : List (BitVec 8)}
    (hlen : xs.length = ys.length)
    (hget : ∀ i < xs.length, xs.getD i 0#8 = ys.getD i 0#8) : xs = ys := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have h := hget i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using h

/-- Two adjacent writes merge into one (the later write is the lower one). -/
theorem write_append (bs X Y : List (BitVec 8)) (o : Nat)
    (h : o + X.length + Y.length ≤ bs.length) :
    writeSlice (writeSlice bs (o + X.length) Y) o X = writeSlice bs o (X ++ Y) := by
  have hl1 : (writeSlice bs (o + X.length) Y).length = bs.length :=
    writeSlice_length (by omega)
  have hl2 : (writeSlice bs o (X ++ Y)).length = bs.length :=
    writeSlice_length (by rw [List.length_append]; omega)
  apply list_ext_getD
  · rw [writeSlice_length (by rw [hl1]; omega), hl1, hl2]
  · intro i _
    rw [getD_writeSlice _ _ _ _ _ (by rw [hl1]; omega),
      getD_writeSlice _ _ _ _ _ (by omega),
      getD_writeSlice _ _ _ _ _ (by rw [List.length_append]; omega),
      getD_append', List.length_append]
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)

/-- Two adjacent writes merge into one (the later write is the upper one). -/
theorem write_append' (bs X Y : List (BitVec 8)) (o : Nat)
    (h : o + X.length + Y.length ≤ bs.length) :
    writeSlice (writeSlice bs o X) (o + X.length) Y = writeSlice bs o (X ++ Y) := by
  have hl1 : (writeSlice bs o X).length = bs.length :=
    writeSlice_length (by omega)
  have hl2 : (writeSlice bs o (X ++ Y)).length = bs.length :=
    writeSlice_length (by rw [List.length_append]; omega)
  apply list_ext_getD
  · rw [writeSlice_length (by rw [hl1]; omega), hl1, hl2]
  · intro i _
    rw [getD_writeSlice _ _ _ _ _ (by rw [hl1]; omega),
      getD_writeSlice _ _ _ _ _ (by omega),
      getD_writeSlice _ _ _ _ _ (by rw [List.length_append]; omega),
      getD_append', List.length_append]
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)

/-- Two disjoint writes commute. -/
theorem write_comm (bs X Y : List (BitVec 8)) (p q : Nat)
    (hd : p + X.length ≤ q ∨ q + Y.length ≤ p)
    (hp : p + X.length ≤ bs.length) (hq : q + Y.length ≤ bs.length) :
    writeSlice (writeSlice bs q Y) p X = writeSlice (writeSlice bs p X) q Y := by
  have hl1 : (writeSlice bs q Y).length = bs.length := writeSlice_length hq
  have hl2 : (writeSlice bs p X).length = bs.length := writeSlice_length hp
  apply list_ext_getD
  · rw [writeSlice_length (by rw [hl1]; omega), hl1,
      writeSlice_length (by rw [hl2]; omega), hl2]
  · intro i _
    rw [getD_writeSlice _ _ _ _ _ (by rw [hl1]; omega),
      getD_writeSlice _ _ _ _ _ (by omega),
      getD_writeSlice _ _ _ _ _ (by rw [hl2]; omega),
      getD_writeSlice _ _ _ _ _ (by omega)]
    repeat' split
    all_goals first | rfl | omega

theorem leBytes16_append_bytes (b0 b1 : BitVec 8) :
    AsmCore.leBytes16 (b1 ++ b0) = [b0, b1] := by
  unfold AsmCore.leBytes16
  congr 1
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
    simp only [hi, decide_true, Bool.true_and, ite_true]
  · congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp only [hi, decide_true, Bool.true_and, show ¬ (8 + i < 8) by omega, ite_false,
      show 8 + i - 8 = i by omega]

theorem write_leBytes16 (bs : List (BitVec 8)) (o : Nat) (b0 b1 : BitVec 8) :
    writeSlice bs o (AsmCore.leBytes16 (b1 ++ b0)) = writeSlice bs o [b0, b1] := by
  rw [leBytes16_append_bytes]

theorem take_write (bs src : List (BitVec 8)) (off : Nat) (h : off + src.length ≤ bs.length) :
    (writeSlice bs off src).take (off + src.length) = bs.take off ++ src := by
  unfold writeSlice
  have : (bs.take off ++ src).length = off + src.length := by simp; omega
  rw [← this, List.take_left']
  rfl

/-! ## 4. `ryuLayout32` in each of its layouts (`n = decimalLength d`, `kk = n + k`) -/

/-- The sign prefix of `ryuLayout`. -/
@[expose] def signBytes (sign : Bool) : List (BitVec 8) := if sign then ascii!"-" else []

/-- The exponent text of the `e` notation: optional `'-'` and the digits of `|e|`. -/
@[expose] def expBytes (e : Int) : List (BitVec 8) :=
  (if e < 0 then ascii!"-" else []) ++ digitsToAscii (natToDigits10 e.natAbs)

theorem signBytes_length (sign : Bool) : (signBytes sign).length = sign.toNat := by
  cases sign <;> rfl

theorem ryuLayout32_eq (sign : Bool) (d : Nat) (k : Int) :
    ryuLayout32 sign d k =
      if (0 ≤ k ∧ (decimalLength d : Int) + k ≤ 13) then
        signBytes sign ++ (asc d ++ List.replicate k.toNat (asciic!"0") ++ ascii!".0")
      else if (0 < (decimalLength d : Int) + k ∧ (decimalLength d : Int) + k ≤ 13) then
        signBytes sign ++ ((asc d).take ((decimalLength d : Int) + k).toNat ++ ascii!"." ++
          (asc d).drop ((decimalLength d : Int) + k).toNat)
      else if (-5 ≤ (decimalLength d : Int) + k ∧ (decimalLength d : Int) + k ≤ 0) then
        signBytes sign ++ (ascii!"0." ++
          List.replicate (-((decimalLength d : Int) + k)).toNat (asciic!"0") ++ asc d)
      else
        signBytes sign ++ ((match asc d with
          | [] => []
          | [d0] => [d0]
          | d0 :: rest => d0 :: asciic!"." :: rest) ++ ascii!"e" ++
          expBytes ((decimalLength d : Int) + k - 1)) := by
  have hl := asc_length d
  simp only [asc] at hl
  unfold ryuLayout32 ryuLayout
  simp only [hl, ryuFormat32, Bool.and_eq_true, decide_eq_true_eq, signBytes, asc,
    expBytes, List.append_assoc]
  congr

theorem layout_case1 (sign : Bool) (d : Nat) (k : Int) (hk : 0 ≤ k)
    (hkk : (decimalLength d : Int) + k ≤ 13) :
    ryuLayout32 sign d k =
      signBytes sign ++ (asc d ++ List.replicate k.toNat (asciic!"0") ++ ascii!".0") := by
  rw [ryuLayout32_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, hkk⟩)]

theorem layout_case2 (sign : Bool) (d : Nat) (k : Int) (hk : k < 0)
    (h1 : 0 < (decimalLength d : Int) + k) (h2 : (decimalLength d : Int) + k ≤ 13) :
    ryuLayout32 sign d k =
      signBytes sign ++ ((asc d).take ((decimalLength d : Int) + k).toNat ++ ascii!"." ++
        (asc d).drop ((decimalLength d : Int) + k).toNat) := by
  rw [ryuLayout32_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]

theorem layout_case3 (sign : Bool) (d : Nat) (k : Int)
    (h1 : -5 ≤ (decimalLength d : Int) + k) (h2 : (decimalLength d : Int) + k ≤ 0) :
    ryuLayout32 sign d k =
      signBytes sign ++ (ascii!"0." ++
        List.replicate (-((decimalLength d : Int) + k)).toNat (asciic!"0") ++ asc d) := by
  have hp := dl_pos d
  rw [ryuLayout32_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]

theorem layout_case4a (sign : Bool) (d : Nat) (k : Int) (hn : decimalLength d = 1)
    (h : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k) :
    ryuLayout32 sign d k = signBytes sign ++ (asc d ++ ascii!"e" ++ expBytes k) := by
  have hl := asc_length d
  rw [hn] at hl
  obtain ⟨a, ha⟩ : ∃ a, asc d = [a] := by
    match hd : asc d, hl with
    | [a], _ => exact ⟨a, rfl⟩
  rw [ryuLayout32_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ha, hn]
  rw [show ((1 : Nat) : Int) + k - 1 = k by omega]

theorem layout_case4b (sign : Bool) (d : Nat) (k : Int) (a : BitVec 8) (rest : List (BitVec 8))
    (hd : asc d = a :: rest) (hr : rest ≠ [])
    (h : (decimalLength d : Int) + k < -5 ∨ 13 < (decimalLength d : Int) + k) :
    ryuLayout32 sign d k =
      signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e" ++
        expBytes ((decimalLength d : Int) + k - 1)) := by
  obtain ⟨b, rest', rfl⟩ : ∃ b rest', rest = b :: rest' := by
    cases rest with
    | nil => exact absurd rfl hr
    | cons b rest' => exact ⟨b, rest', rfl⟩
  rw [ryuLayout32_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hd]

/-! ## 5. Exponent digits -/

theorem or48_eq {e : Nat} (he : e < 10) :
    BitVec.ofNat 32 e ||| 48#32 = BitVec.ofNat 32 (48 + e) := by
  have : ∀ i : Fin 10, BitVec.ofNat 32 i.val ||| 48#32 = BitVec.ofNat 32 (48 + i.val) := by
    decide
  exact this ⟨e, he⟩

end CaseStudies.Ryu.Format32Pretty
