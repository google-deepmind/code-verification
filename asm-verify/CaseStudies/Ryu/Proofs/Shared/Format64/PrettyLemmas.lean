/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Model
public import CaseStudies.Ryu.Proofs.Shared.ListMove

/-!
# Pure lemmas for the output stage of `ryu::pretty::format64` (`CaseStudies.Ryu.Proofs.Format64.PrettyLemmas`)

- **Role**: `Role::Proof` (untrusted). Machine-independent facts used by the segment proof of
  `format64` from the decimal-length cascade to the return.
- **Key Exports** (namespace `CaseStudies.Ryu.Format64Pretty`):
  1. `natToDigits10_lt`, `natToDigits10_ge`, `decimalLength_lt`, `decimalLength_ge`,
     `decimalLength_bounds`, `decimalLength_eq_of`, `decimalLength_le_17`: base-10 digit lists and
     their length (the comparison cascade picks `decimalLength d`).
  2. `signBytes`, `digitsOf`, `expBytes`, `layout_case1` .. `layout_case4b`: `ryuLayout64` in each
     of its four layouts, as `signBytes sign ++ body`.
  3. `digits_lt10`, `digits_lt100`, `digits_lt1000`, `magic100`, `or48_eq`: exponent digits.
  4. `write_append`, `take_write`, `leBytes16_append_bytes`, `write_leBytes16`, `getD_writeSlice`,
     `getD_listMove`: composition of `AtomSep.Pure.writeSlice` and `listMove` operations.
  5. `t_zext`, `t_sext`, `t_bmod32`, `t_bmod64`, `t_bit31`, `t_sle`, `t_slt`, `t_step`: bit-vector
     branch conditions and `'0'`-padding loop step.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.Format64Pretty

open AsmCore AtomSep AtomSep.Pure

/-! ## 1. Base-10 digits and `decimalLength` -/

theorem natToDigits10Aux_acc (fuel n : Nat) (acc : List Nat) :
    natToDigits10Aux fuel n acc = natToDigits10Aux fuel n [] ++ acc := by
  induction fuel generalizing n acc with
  | zero => simp [natToDigits10Aux]
  | succ fuel ih =>
    unfold natToDigits10Aux
    split
    · simp
    · rw [ih (n / 10) ((n % 10) :: acc), ih (n / 10) [n % 10], List.append_assoc,
        List.singleton_append]

theorem natToDigits10Aux_fuel (f1 f2 n : Nat) (acc : List Nat) (h1 : n < f1) (h2 : n < f2) :
    natToDigits10Aux f1 n acc = natToDigits10Aux f2 n acc := by
  induction f1 generalizing f2 n acc with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold natToDigits10Aux
      split
      · rfl
      · exact ih f2 (n / 10) _ (by omega) (by omega)

theorem natToDigits10_lt {n : Nat} (hn : n < 10) : natToDigits10 n = [n] := by
  unfold natToDigits10 natToDigits10Aux
  simp [hn, Nat.mod_eq_of_lt hn]

theorem natToDigits10_ge {n : Nat} (hn : 10 ≤ n) :
    natToDigits10 n = natToDigits10 (n / 10) ++ [n % 10] := by
  unfold natToDigits10
  conv => lhs; unfold natToDigits10Aux
  simp only [show ¬ n < 10 by omega, ↓reduceIte]
  rw [natToDigits10Aux_fuel n (n / 10 + 1) (n / 10) _ (by omega) (by omega),
    natToDigits10Aux_acc]

theorem decimalLength_lt {n : Nat} (hn : n < 10) : decimalLength n = 1 := by
  simp [decimalLength, natToDigits10_lt hn]

theorem decimalLength_ge {n : Nat} (hn : 10 ≤ n) :
    decimalLength n = decimalLength (n / 10) + 1 := by
  simp [decimalLength, natToDigits10_ge hn]

theorem decimalLength_pos (n : Nat) : 1 ≤ decimalLength n := by
  by_cases h : n < 10
  · rw [decimalLength_lt h]; exact Nat.le_refl 1
  · rw [decimalLength_ge (by omega)]; omega

theorem decimalLength_bounds (n : Nat) (hn : 1 ≤ n) :
    10 ^ (decimalLength n - 1) ≤ n ∧ n < 10 ^ decimalLength n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [decimalLength_lt h]; simp; omega
    · rw [decimalLength_ge (by omega)]
      obtain ⟨h1, h2⟩ := ih (n / 10) (by omega) (by omega)
      obtain ⟨L, hL⟩ : ∃ L, decimalLength (n / 10) = L + 1 :=
        ⟨decimalLength (n / 10) - 1, by have := decimalLength_pos (n / 10); omega⟩
      rw [hL] at h1 h2 ⊢
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [Nat.pow_succ] at h2 ⊢
      rw [Nat.pow_succ]
      omega

theorem decimalLength_eq_of {n j : Nat} (hlo : 10 ^ j ≤ n) (hhi : n < 10 ^ (j + 1)) :
    decimalLength n = j + 1 := by
  have hn : 1 ≤ n := Nat.le_trans (Nat.pow_pos (by omega : 0 < 10)) hlo
  obtain ⟨b1, b2⟩ := decimalLength_bounds n hn
  have hp := decimalLength_pos n
  rcases Nat.lt_or_ge (decimalLength n) (j + 1) with hlt | hge
  · have : 10 ^ decimalLength n ≤ 10 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rcases Nat.lt_or_ge (j + 1) (decimalLength n) with hlt2 | hge2
    · have : 10 ^ (j + 1) ≤ 10 ^ (decimalLength n - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega

theorem decimalLength_le_of_lt_pow {n m : Nat} (hm : 1 ≤ m) (h : n < 10 ^ m) :
    decimalLength n ≤ m := by
  by_cases hn : n < 10
  · rw [decimalLength_lt hn]; exact hm
  · obtain ⟨b1, _⟩ := decimalLength_bounds n (by omega)
    apply Classical.byContradiction
    intro hc
    have : 10 ^ m ≤ 10 ^ (decimalLength n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem decimalLength_le_17 {n : Nat} (h : n < 10 ^ 17) : decimalLength n ≤ 17 :=
  decimalLength_le_of_lt_pow (by omega) h

/-! ## 2. Byte lists of the layout -/

/-- The sign prefix of `ryuLayout`. -/
@[expose] def signBytes (sign : Bool) : List (BitVec 8) := if sign then ascii!"-" else []

/-- The ASCII digits of `d`. -/
@[expose] def digitsOf (d : Nat) : List (BitVec 8) := digitsToAscii (natToDigits10 d)

/-- The exponent text of the `e` notation: optional `'-'` and the digits of `|e|`. -/
@[expose] def expBytes (e : Int) : List (BitVec 8) :=
  (if e < 0 then ascii!"-" else []) ++ digitsToAscii (natToDigits10 e.natAbs)

theorem signBytes_length (sign : Bool) : (signBytes sign).length = sign.toNat := by
  cases sign <;> rfl

theorem digitsOf_length (d : Nat) : (digitsOf d).length = decimalLength d := by
  simp [digitsOf, digitsToAscii, decimalLength]

theorem digitsOf_ne_nil (d : Nat) : digitsOf d ≠ [] := by
  intro h
  have := digitsOf_length d
  rw [h] at this
  have := decimalLength_pos d
  simp at *; omega

/-! ### `ryuLayout64` in each of its layouts (`n = decimalLength d`, `kk = n + k`) -/

/-- Unfold `ryuLayout64` with `digits.length` already rewritten to `decimalLength d`. -/
theorem ryuLayout64_eq (sign : Bool) (d : Nat) (k : Int) :
    ryuLayout64 sign d k =
      if (0 ≤ k ∧ (decimalLength d : Int) + k ≤ 16) then
        signBytes sign ++ (digitsOf d ++ List.replicate k.toNat (asciic!"0") ++ ascii!".0")
      else if (0 < (decimalLength d : Int) + k ∧ (decimalLength d : Int) + k ≤ 16) then
        signBytes sign ++ ((digitsOf d).take ((decimalLength d : Int) + k).toNat ++ ascii!"." ++
          (digitsOf d).drop ((decimalLength d : Int) + k).toNat)
      else if (-4 ≤ (decimalLength d : Int) + k ∧ (decimalLength d : Int) + k ≤ 0) then
        signBytes sign ++ (ascii!"0." ++
          List.replicate (-((decimalLength d : Int) + k)).toNat (asciic!"0") ++ digitsOf d)
      else
        signBytes sign ++ ((match digitsOf d with
          | [] => []
          | [d0] => [d0]
          | d0 :: rest => d0 :: asciic!"." :: rest) ++ ascii!"e" ++
          expBytes ((decimalLength d : Int) + k - 1)) := by
  have hl := digitsOf_length d
  simp only [digitsOf] at hl
  unfold ryuLayout64 ryuLayout
  simp only [hl, ryuFormat64, Bool.and_eq_true, decide_eq_true_eq, signBytes, digitsOf,
    expBytes, List.append_assoc]
  congr

theorem layout_case1 (sign : Bool) (d : Nat) (k : Int) (hk : 0 ≤ k)
    (hkk : (decimalLength d : Int) + k ≤ 16) :
    ryuLayout64 sign d k =
      signBytes sign ++ (digitsOf d ++ List.replicate k.toNat (asciic!"0") ++ ascii!".0") := by
  rw [ryuLayout64_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, hkk⟩)]

theorem layout_case2 (sign : Bool) (d : Nat) (k : Int) (hk : k < 0)
    (h1 : 0 < (decimalLength d : Int) + k) (h2 : (decimalLength d : Int) + k ≤ 16) :
    ryuLayout64 sign d k =
      signBytes sign ++ ((digitsOf d).take ((decimalLength d : Int) + k).toNat ++ ascii!"." ++
        (digitsOf d).drop ((decimalLength d : Int) + k).toNat) := by
  rw [ryuLayout64_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]

theorem layout_case3 (sign : Bool) (d : Nat) (k : Int)
    (h1 : -4 ≤ (decimalLength d : Int) + k) (h2 : (decimalLength d : Int) + k ≤ 0) :
    ryuLayout64 sign d k =
      signBytes sign ++ (ascii!"0." ++
        List.replicate (-((decimalLength d : Int) + k)).toNat (asciic!"0") ++ digitsOf d) := by
  have hp := decimalLength_pos d
  rw [ryuLayout64_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]

theorem layout_case4a (sign : Bool) (d : Nat) (k : Int) (hn : decimalLength d = 1)
    (h : (decimalLength d : Int) + k < -4 ∨ 16 < (decimalLength d : Int) + k) :
    ryuLayout64 sign d k = signBytes sign ++ (digitsOf d ++ ascii!"e" ++ expBytes k) := by
  have hl := digitsOf_length d
  rw [hn] at hl
  obtain ⟨a, ha⟩ : ∃ a, digitsOf d = [a] := by
    match hd : digitsOf d, hl with
    | [a], _ => exact ⟨a, rfl⟩
  rw [ryuLayout64_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ha, hn]
  rw [show ((1 : Nat) : Int) + k - 1 = k by omega]

theorem layout_case4b (sign : Bool) (d : Nat) (k : Int) (a : BitVec 8) (rest : List (BitVec 8))
    (hd : digitsOf d = a :: rest) (hr : rest ≠ [])
    (h : (decimalLength d : Int) + k < -4 ∨ 16 < (decimalLength d : Int) + k) :
    ryuLayout64 sign d k =
      signBytes sign ++ (a :: asciic!"." :: rest ++ ascii!"e" ++
        expBytes ((decimalLength d : Int) + k - 1)) := by
  obtain ⟨b, rest', rfl⟩ : ∃ b rest', rest = b :: rest' := by
    cases rest with
    | nil => exact absurd rfl hr
    | cons b rest' => exact ⟨b, rest', rfl⟩
  rw [ryuLayout64_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hd]

/-! ## 3. Exponent digits -/

theorem digits_lt10 {e : Nat} (he : e < 10) :
    digitsToAscii (natToDigits10 e) = [BitVec.ofNat 8 (48 + e)] := by
  simp [digitsToAscii, natToDigits10_lt he]

theorem digits_lt100 {e : Nat} (h1 : 10 ≤ e) (h2 : e < 100) :
    digitsToAscii (natToDigits10 e) =
      [BitVec.ofNat 8 (48 + e / 10), BitVec.ofNat 8 (48 + e % 10)] := by
  rw [natToDigits10_ge h1, natToDigits10_lt (by omega)]
  simp [digitsToAscii]

theorem digits_lt1000 {e : Nat} (h1 : 100 ≤ e) (h2 : e < 1000) :
    digitsToAscii (natToDigits10 e) =
      [BitVec.ofNat 8 (48 + e / 100), BitVec.ofNat 8 (48 + e % 100 / 10),
        BitVec.ofNat 8 (48 + e % 100 % 10)] := by
  rw [natToDigits10_ge (by omega : 10 ≤ e), natToDigits10_ge (by omega : 10 ≤ e / 10),
    natToDigits10_lt (by omega)]
  simp only [digitsToAscii, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  refine ⟨by congr 2; omega, by congr 2; omega, by congr 2; omega⟩

/-- The `umull`/`lsr #37` division by `100` of `format64`'s exponent printing. -/
theorem magic100 {e : Nat} (he : e < 1000) : e * 1374389535 / 2 ^ 37 = e / 100 := by
  omega

theorem or48_eq {e : Nat} (he : e < 10) :
    BitVec.ofNat 32 e ||| 48#32 = BitVec.ofNat 32 (48 + e) := by
  have : ∀ i : Fin 10, BitVec.ofNat 32 i.val ||| 48#32 = BitVec.ofNat 32 (48 + i.val) := by
    decide
  exact this ⟨e, he⟩

/-! ## 4. Composing `AtomSep.Pure.writeSlice` and `listMove` -/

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

theorem write_leBytes16 (bs : List (BitVec 8)) (off : Nat) (b0 b1 : BitVec 8) :
    writeSlice bs off (AsmCore.leBytes16 (b1 ++ b0)) = writeSlice bs off [b0, b1] := by
  rw [leBytes16_append_bytes]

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

theorem getD_readSlice (bs : List (BitVec 8)) (off len i : Nat) (d : BitVec 8)
    (hi : i < len) :
    (readSlice bs off len).getD i d = bs.getD (off + i) d := by
  unfold readSlice
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem getD_listMove (bs : List (BitVec 8)) (dstOff srcOff len i : Nat) (d : BitVec 8)
    (hdst : dstOff + len ≤ bs.length) (hsrc : srcOff + len ≤ bs.length) :
    (listMove bs dstOff srcOff len).getD i d =
      if dstOff ≤ i ∧ i < dstOff + len then bs.getD (srcOff + (i - dstOff)) d else bs.getD i d := by
  unfold listMove
  have hrl : (readSlice bs srcOff len).length = len := readSlice_length hsrc
  rw [getD_writeSlice _ _ _ _ _ (by omega), hrl]
  by_cases h : dstOff ≤ i ∧ i < dstOff + len
  · simp only [h, and_self, ↓reduceIte]
    exact getD_readSlice bs srcOff len (i - dstOff) d (by omega)
  · simp only [h, ↓reduceIte]

private theorem list_ext_getD {xs ys : List (BitVec 8)}
    (hlen : xs.length = ys.length)
    (hget : ∀ i < xs.length, xs.getD i 0#8 = ys.getD i 0#8) : xs = ys := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have h := hget i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using h

theorem write_append (bs s1 s2 : List (BitVec 8)) (off : Nat)
    (h : off + s1.length + s2.length ≤ bs.length) :
    writeSlice (writeSlice bs off s1) (off + s1.length) s2 = writeSlice bs off (s1 ++ s2) := by
  have hl1 : (writeSlice bs off s1).length = bs.length := writeSlice_length (by omega)
  apply list_ext_getD
  · rw [writeSlice_length (by omega), hl1, writeSlice_length (by simp; omega)]
  · intro i _
    rw [getD_writeSlice _ _ _ _ _ (by omega), getD_writeSlice _ _ _ _ _ (by omega),
      getD_writeSlice _ _ _ _ _ (by simp; omega)]
    simp only [List.length_append]
    by_cases ha : i < off
    · simp [show ¬ (off ≤ i) by omega, show ¬ (off + s1.length ≤ i) by omega]
    · by_cases hb : i < off + s1.length
      · simp only [show ¬ (off + s1.length ≤ i) by omega, false_and, ↓reduceIte,
          show off ≤ i by omega, hb, and_self, show i < off + (s1.length + s2.length) by omega]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      · by_cases hc : i < off + s1.length + s2.length
        · simp only [show off + s1.length ≤ i by omega, hc, and_self, ↓reduceIte,
            show off ≤ i by omega, show i < off + (s1.length + s2.length) by omega]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega)]
          congr 2; omega
        · simp only [show ¬ (i < off + s1.length + s2.length) by omega, and_false,
            ↓reduceIte, show ¬ (i < off + s1.length) by omega,
            show ¬ (i < off + (s1.length + s2.length)) by omega]

theorem take_write (bs src : List (BitVec 8)) (off : Nat) (h : off + src.length ≤ bs.length) :
    (writeSlice bs off src).take (off + src.length) = bs.take off ++ src := by
  unfold writeSlice
  have : (bs.take off ++ src).length = off + src.length := by simp; omega
  rw [← this, List.take_left']
  rfl

/-! ## 5. Bit-vector branch conditions and `'0'`-padding step -/

theorem t_zext (n : Nat) (h : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]
  omega

theorem t_bmod32 (x : Int) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : x.bmod (2 ^ 32) = x := by
  have e : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
  exact Int.bmod_eq_of_le_mul_two (by rw [e]; omega) (by rw [e]; omega)

theorem t_bmod64 (x : Int) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : x.bmod (2 ^ 64) = x := by
  have e : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := rfl
  exact Int.bmod_eq_of_le_mul_two (by rw [e]; omega) (by rw [e]; omega)

theorem t_sext (k : Int) (h1 : -2 ^ 31 ≤ k) (h2 : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 k) = BitVec.ofInt 64 k := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  rw [t_bmod32 k h1 h2, t_bmod64 k h1 h2]

theorem t_bit31 (k : Int) (h1 : -2 ^ 31 ≤ k) (h2 : k < 2 ^ 31) :
    ((BitVec.setWidth 64 (BitVec.ofInt 32 k)).getLsbD 31 == true) = decide (k < 0) := by
  have hm : (BitVec.ofInt 32 k).getLsbD 31 = (BitVec.ofInt 32 k).msb := rfl
  simp only [BitVec.getLsbD_setWidth, hm, BitVec.msb_eq_decide, BitVec.toNat_ofInt]
  by_cases hk : k < 0
  · simp [hk]; omega
  · simp [hk]; omega

theorem t_sle (a : Nat) (k : Int) (c : Nat) (hc : c < 2 ^ 30) (ha : a < 2 ^ 30)
    (h1 : -2 ^ 30 ≤ k) (h2 : k < 2 ^ 30) :
    (BitVec.ofNat 64 c).sle (BitVec.ofNat 64 a + BitVec.ofInt 64 k) = decide ((c : Int) ≤ a + k) := by
  have e : BitVec.ofNat 64 a + BitVec.ofInt 64 k = BitVec.ofInt 64 ((a : Int) + k) := by
    rw [BitVec.ofInt_add]; congr 1
  rw [e, BitVec.sle, BitVec.toInt_ofInt, BitVec.toInt_ofNat', t_bmod64 _ (by omega) (by omega),
    t_bmod64 _ (by omega) (by omega)]

theorem t_slt (a c : Nat) (ha : a < 2 ^ 30) (hc : c < 2 ^ 30) :
    (BitVec.ofNat 64 a + 1#64).slt (BitVec.ofNat 64 c) = decide (a + 1 < c) := by
  have e : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, BitVec.slt, BitVec.toInt_ofNat', BitVec.toInt_ofNat',
    t_bmod64 _ (by omega) (by omega), t_bmod64 _ (by omega) (by omega)]
  simp only [decide_eq_decide]; omega

theorem t_step (bs pre : List (BitVec 8)) (o z : Nat) (h : o + pre.length + z + 1 ≤ bs.length) :
    writeSlice (writeSlice bs o (pre ++ List.replicate z 48#8)) (o + (pre.length + z)) [48#8] =
      writeSlice bs o (pre ++ List.replicate (z + 1) 48#8) := by
  rw [show o + (pre.length + z) = o + (pre ++ List.replicate z 48#8).length by simp,
    write_append _ _ _ _ (by simp; omega), List.replicate_succ', List.append_assoc]

end CaseStudies.Ryu.Format64Pretty
