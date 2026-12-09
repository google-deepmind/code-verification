/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Kyber1024Delta.Common -- proof-setup: allow-public-import

/-!
# Serialization, Compression & Matrix Transpose (`Kyber1024Delta.CodecAndCompress`)

Bit/byte serialization roundtrips, compression/decompression error decomposition, the sharp `831`
decoding threshold for `Compress_1`, `sampleMatrixWith` transpose symmetry, and `sampleNtt`
canonicality for the Kyber-1024 `δ_kem` correctness proof.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Kyber1024Delta.CodecAndCompress

open CryptoGames.MLKEM (
  Poly
  Shake128SeedTerminates
  bitsToBytes
  byteDecodeMod
  byteDecodeRaw
  byteEncode
  compressAndEncode
  compressCoeff
  decodeAndDecompress
  decompressCoeff
  bytesToBits
  mlkemQ
  parseRej12Candidates
  sampleMatrixWith
  sampleNtt
  shake128FirstBlocks
  zeroPoly
)
open Computational.Proofs.Kyber1024Delta.Common (
  IsCanonicalPoly
  centeredZMod
  centeredZMod_cast_eq
  compressErrZMod
  getD_ofFn_nat
  toZPoly
)

/-! ## 1. Internal Bit/List/Array Helpers -/

private theorem toArray_getD_eq {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.toArray.getD i d = xs.getD i d := by
  unfold Array.getD
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h
    change xs.toArray[i]'h = xs[i]?.getD d
    rw [List.getElem_toArray, List.getElem?_eq_getElem (by simpa using h)]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by simpa using h)]
    rfl

private theorem list_getD_map_range {α : Type} (n : Nat) (f : Nat → α) (k : Nat) (d : α)
    (hk : k < n) : ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem and_one_lt_two (x : Nat) : (x &&& 1) < 2 := by
  rw [Nat.and_one_is_mod]
  omega

private theorem testBit_and_one (x r : Nat) :
    Nat.testBit (x &&& 1) r = (decide (r = 0) && Nat.testBit x 0) := by
  rw [Nat.testBit_and]; cases r with
  | zero => simp
  | succ r' =>
    have h1 : Nat.testBit 1 (r' + 1) = false := by rw [Nat.testBit_succ]; simp
    rw [h1, Bool.and_false]
    rfl

private theorem testBit_lt_two_shift (x s b : Nat) (hx : x < 2) :
    Nat.testBit (x <<< s) b = (decide (b = s) && Nat.testBit x 0) := by
  rw [show x = x &&& 1 by rw [Nat.and_one_is_mod]; omega, Nat.testBit_shiftLeft, testBit_and_one]
  by_cases hbs : s ≤ b
  · by_cases heq : b = s
    · subst heq
      simp
    · simp [hbs, heq, show b - s ≠ 0 by omega]
  · simp [hbs, show b ≠ s by omega]

private theorem testBit_foldl_bits (m : Nat) (bitFn : Nat → Nat) (b : Nat) :
    Nat.testBit ((List.range m).foldl (fun acc k => acc ||| ((bitFn k &&& 1) <<< k)) 0) b =
      if b < m then Nat.testBit (bitFn b) 0 else false := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.testBit_or, ih, Nat.testBit_shiftLeft, testBit_and_one]
    by_cases hbm : b < m
    · simp [hbm, show ¬(m ≤ b) by omega, show b < m + 1 by omega]
    · by_cases heq : b = m
      · subst heq
        simp
      · simp [hbm, show ¬(b < m + 1) by omega, show ¬(b - m = 0) by omega]

/-! ## 2. Byte / Bit Codec Roundtrips & Lengths -/

theorem bitsToBytes_length (bits : Array Nat) : (bitsToBytes bits).length = bits.size / 8 := by
  simp [bitsToBytes]

theorem byteEncode_length (d : Nat) (f : Poly) : (byteEncode d f).length = 32 * d := by
  unfold byteEncode
  rw [bitsToBytes_length, Array.size_ofFn]
  omega

theorem compressAndEncode_length (d : Nat) (f : Poly) : (compressAndEncode d f).length = 32 * d :=
  byteEncode_length d (f.map (compressCoeff d))

private theorem getLsbD_bitsToBytes {bits : Array Nat}
    (h01 : ∀ i < bits.size, bits.getD i 0 < 2)
    (k r : Nat) (hk : k < bits.size / 8) (hr : r < 8) :
    ((bitsToBytes bits).getD k 0#8).getLsbD r = Nat.testBit (bits.getD (8 * k + r) 0) 0 := by
  unfold bitsToBytes
  rw [list_getD_map_range _ _ k 0#8 hk]
  dsimp only
  rw [BitVec.getLsbD_ofNat]; simp only [hr, decide_true, Bool.true_and]
  have hlt : ∀ j < 8, bits.getD (8 * k + j) 0 < 2 := fun j hj => h01 (8 * k + j) (by omega)
  simp only [Nat.testBit_or, testBit_lt_two_shift _ 0 r (hlt 0 (by omega)),
    testBit_lt_two_shift _ 1 r (hlt 1 (by omega)), testBit_lt_two_shift _ 2 r (hlt 2 (by omega)),
    testBit_lt_two_shift _ 3 r (hlt 3 (by omega)), testBit_lt_two_shift _ 4 r (hlt 4 (by omega)),
    testBit_lt_two_shift _ 5 r (hlt 5 (by omega)), testBit_lt_two_shift _ 6 r (hlt 6 (by omega)),
    testBit_lt_two_shift _ 7 r (hlt 7 (by omega))]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> try simp
  omega

theorem bytesToBits_bitsToBytes {bits : Array Nat} (hdiv : 8 ∣ bits.size)
    (h01 : ∀ i < bits.size, bits.getD i 0 < 2) :
    bytesToBits (bitsToBytes bits) = bits := by
  have hsize : 8 * (bits.size / 8) = bits.size := Nat.mul_div_cancel' hdiv
  apply Array.ext
  · simp [bytesToBits, bitsToBytes_length, hsize]
  · intro idx hi1 hi2
    rw [show (bytesToBits (bitsToBytes bits))[idx] =
      (bytesToBits (bitsToBytes bits)).getD idx 0 by simp [Array.getD, hi1],
      show bits[idx] = bits.getD idx 0 by simp [Array.getD, hi2]]
    unfold bytesToBits
    dsimp only
    rw [getD_ofFn_nat _ idx 0 (by rw [bitsToBytes_length, hsize]; exact hi2), toArray_getD_eq]
    have hbit : Nat.testBit (((bitsToBytes bits).getD (idx / 8) 0#8).toNat >>> (idx % 8) &&& 1) 0 =
        Nat.testBit (bits.getD idx 0) 0 := by
      simp only [testBit_and_one, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.add_zero]
      rw [BitVec.testBit_toNat, getLsbD_bitsToBytes h01 (idx / 8) (idx % 8) (by omega) (by omega),
        Nat.div_add_mod]
    have ha := and_one_lt_two (((bitsToBytes bits).getD (idx / 8) 0#8).toNat >>> (idx % 8))
    have hb := h01 idx hi2
    generalize ((bitsToBytes bits).getD (idx / 8) 0#8).toNat >>> (idx % 8) &&& 1 = a at ha hbit ⊢
    generalize bits.getD idx 0 = b at hb hbit ⊢
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp_all

theorem bitsToBytes_bytesToBits (bs : List (BitVec 8)) :
    bitsToBytes (bytesToBits bs) = bs := by
  have hbits_sz : (bytesToBits bs).size = 8 * bs.length := by simp [bytesToBits]
  have hbits_01 : ∀ i < (bytesToBits bs).size, (bytesToBits bs).getD i 0 < 2 := fun i hi => by
    rw [hbits_sz] at hi
    unfold bytesToBits
    rw [getD_ofFn_nat _ i 0 hi]
    exact and_one_lt_two _
  apply List.ext_getElem
  · rw [bitsToBytes_length, hbits_sz]
    omega
  · intro k hk1 hk2
    rw [show (bitsToBytes (bytesToBits bs))[k] = (bitsToBytes (bytesToBits bs)).getD k 0#8 by
      simp [List.getD_eq_getElem?_getD, hk1]]
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    rw [getLsbD_bitsToBytes hbits_01 k r (by rw [hbits_sz]; omega) hr]
    unfold bytesToBits
    dsimp only
    rw [getD_ofFn_nat _ (8 * k + r) 0 (by omega), toArray_getD_eq]
    simp only [show (8 * k + r) / 8 = k by omega, show (8 * k + r) % 8 = r by omega,
      show bs.getD k 0#8 = bs[k] by simp [List.getD_eq_getElem?_getD, hk2],
      testBit_and_one, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.add_zero]
    exact BitVec.testBit_toNat _

theorem byteDecodeRaw_byteEncode {d : Nat} (hd : 0 < d) (f : Poly)
    (hf : ∀ i < 256, f.getD i 0 < 1 <<< d) :
    byteDecodeRaw d (byteEncode d f) = Array.ofFn (n := 256) fun ⟨i, _⟩ => f.getD i 0 := by
  let encBits : Array Nat := Array.ofFn (n := 256 * d) fun ⟨idx, _⟩ =>
    (f.getD (idx / d) 0 >>> (idx % d)) &&& 1
  have hrt : bytesToBits (byteEncode d f) = encBits :=
    bytesToBits_bitsToBytes (by rw [Array.size_ofFn]; exact ⟨32 * d, by omega⟩) fun idx hidx => by
      rw [Array.size_ofFn] at hidx
      rw [getD_ofFn_nat _ idx 0 hidx]
      exact and_one_lt_two _
  unfold byteDecodeRaw
  dsimp only
  rw [hrt]
  apply Array.ext
  · simp
  · intro i hi1 _; have hi : i < 256 := by simpa using hi1
    rw [Array.getElem_ofFn, Array.getElem_ofFn]
    have hfold_eq : ∀ (xs : List Nat) (init : Nat), (∀ k ∈ xs, k < d) →
        xs.foldl (fun acc k => acc ||| (encBits.getD (i * d + k) 0 <<< k)) init =
        xs.foldl (fun acc k => acc ||| (((f.getD i 0 >>> k) &&& 1) <<< k)) init := fun xs => by
      induction xs with
      | nil =>
        intros
        rfl
      | cons x xs ih =>
        intro init hmem; have hx : x < d := hmem x List.mem_cons_self
        have hidx : i * d + x < 256 * d := by
          have : i * d + x < (i + 1) * d := by
            rw [Nat.succ_mul]
            omega
          have : (i + 1) * d ≤ 256 * d := Nat.mul_le_mul_right d (by omega)
          omega
        simp only [List.foldl_cons, show encBits.getD (i * d + x) 0 = (f.getD i 0 >>> x) &&& 1 by
          dsimp only [encBits]
          rw [getD_ofFn_nat _ (i * d + x) 0 hidx,
            show (i * d + x) / d = i by rw [Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hx, Nat.add_zero],
            show (i * d + x) % d = x by rw [Nat.mul_comm i d, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]]]
        exact ih _ fun k hk => hmem k (List.mem_cons_of_mem x hk)
    rw [hfold_eq (List.range d) 0 fun _ hk => List.mem_range.mp hk]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [testBit_foldl_bits d (fun k => f.getD i 0 >>> k) b]
    by_cases hbd : b < d
    · simp [hbd]
    · simp only [hbd, ↓reduceIte]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by rw [← Nat.one_shiftLeft]; exact hf i hi)
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem byteDecodeMod_12_byteEncode_12 {f : Poly} (hf : IsCanonicalPoly f) :
    byteDecodeMod 12 (byteEncode 12 f) = f := by
  rcases hf with ⟨hsz, hlt⟩
  unfold byteDecodeMod
  rw [byteDecodeRaw_byteEncode (by decide) f fun i hi => by have := hlt i hi; dsimp only [mlkemQ] at this; omega]
  apply Array.ext
  · simp [hsz]
  · intro i _ hi2; have hi : i < 256 := by simpa [hsz] using hi2
    have hget : f.getD i 0 = f[i] := by simp [Array.getD, hi2]
    simp only [Array.getElem_map, Array.getElem_ofFn, hget]
    exact Nat.mod_eq_of_lt (hget ▸ hlt i hi)

theorem toZPoly_byteDecodeMod_12_byteEncode_12 {f : Poly}
    (hf : ∀ i < 256, f.getD i 0 < mlkemQ) :
    toZPoly (byteDecodeMod 12 (byteEncode 12 f)) = toZPoly f := by
  unfold byteDecodeMod
  rw [byteDecodeRaw_byteEncode (by decide) f fun i hi => by have := hf i hi; dsimp only [mlkemQ] at this; omega]
  funext j
  simp [toZPoly, Array.getD, j.isLt]

private theorem byteDecodeRaw_1_getD {m : List (BitVec 8)} (i : Nat) (hi : i < 256) :
    (byteDecodeRaw 1 m).getD i 0 = (bytesToBits m).getD i 0 := by
  unfold byteDecodeRaw
  rw [getD_ofFn_nat _ i 0 hi]
  simp [List.range_one]

theorem byteEncode_1_byteDecodeRaw_1 {m : List (BitVec 8)} (hm : m.length = 32) :
    byteEncode 1 (byteDecodeRaw 1 m) = m := by
  unfold byteEncode
  rw [show (Array.ofFn (n := 256 * 1) fun ⟨idx, _⟩ => ((byteDecodeRaw 1 m).getD (idx / 1) 0 >>> (idx % 1)) &&& 1) =
      bytesToBits m by
    apply Array.ext
    · simp [bytesToBits, hm]
    · intro idx hi1 hi2
      have hidx : idx < 256 := by simpa using hi1
      rw [Array.getElem_ofFn]; simp only [Nat.div_one, Nat.mod_one, Nat.shiftRight_zero,
        byteDecodeRaw_1_getD idx hidx,
        show (bytesToBits m)[idx] = (bytesToBits m).getD idx 0 by simp [Array.getD, hi2]]
      unfold bytesToBits
      dsimp only
      rw [getD_ofFn_nat _ idx 0 (by omega), Nat.and_assoc]; rfl]
  exact bitsToBytes_bytesToBits m

theorem byteDecodeRaw_1_lt_two {m : List (BitVec 8)} (hm : m.length = 32)
    (i : Nat) (hi : i < 256) : (byteDecodeRaw 1 m).getD i 0 < 2 := by
  rw [byteDecodeRaw_1_getD i hi]
  unfold bytesToBits
  rw [getD_ofFn_nat _ i 0 (by omega)]
  exact and_one_lt_two _

/-! ## 3. Compression / Decompression Roundtrip & `Compress_1` Decoding Threshold (`831`) -/

theorem compressCoeff_lt (d x : Nat) (hd : 0 < d) : compressCoeff d x < 1 <<< d := by
  let _ := hd
  unfold compressCoeff
  exact Nat.mod_lt _ (by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos d)

theorem decompressCoeff_lt_mlkemQ {d y : Nat} (hd : 0 < d) (hd12 : d ≤ 12) (hy : y < 1 <<< d) :
    decompressCoeff d y < mlkemQ := by
  unfold decompressCoeff
  rw [beq_false_of_ne (by omega : d ≠ 0)]
  dsimp only [Bool.false_eq_true, ↓reduceIte, mlkemQ]
  let P : Nat := 2 ^ (d - 1)
  have hP_pos : 0 < P := Nat.two_pow_pos (d - 1)
  have hP_le : P ≤ 2048 := by
    rw [show (2048 : Nat) = 2 ^ 11 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2d : 2 ^ d = 2 * P := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.pow_succ]
    dsimp only [P]
    omega
  rw [Nat.one_shiftLeft, h2d] at hy
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, h2d]
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)

private theorem map_compressCoeff_getD (d : Nat) (f : Poly) (i : Nat) :
    (f.map (compressCoeff d)).getD i 0 = compressCoeff d (f.getD i 0) := by
  by_cases hi : i < f.size <;> simp [Array.getD, hi, compressCoeff, mlkemQ]

theorem decodeAndDecompress_compressAndEncode {d : Nat} (hd : 0 < d) (hd12 : d ≤ 12) (f : Poly) :
    decodeAndDecompress d (compressAndEncode d f) =
      Array.ofFn (n := 256) fun ⟨i, _⟩ => decompressCoeff d (compressCoeff d (f.getD i 0)) := by
  let _ := hd12
  unfold decodeAndDecompress compressAndEncode
  rw [byteDecodeRaw_byteEncode hd _ fun i _ => by rw [map_compressCoeff_getD]; exact compressCoeff_lt d _ hd]
  exact Array.ext (by simp) fun i _ _ => by
    rw [Array.getElem_map, Array.getElem_ofFn, Array.getElem_ofFn]
    dsimp only
    rw [map_compressCoeff_getD]

theorem toZPoly_decodeAndDecompress_compressAndEncode {d : Nat} (hd : 0 < d) (hd12 : d ≤ 12)
    (f : Poly) (j : Fin 256) :
    toZPoly (decodeAndDecompress d (compressAndEncode d f)) j =
      toZPoly f j + (compressErrZMod d (toZPoly f j) : ZMod mlkemQ) := by
  rw [decodeAndDecompress_compressAndEncode hd hd12 f, compressErrZMod, centeredZMod_cast_eq, add_sub_cancel,
    show (toZPoly f j).val = f.getD j.val 0 % mlkemQ from ZMod.val_natCast mlkemQ _,
    show compressCoeff d (f.getD j.val 0 % mlkemQ) = compressCoeff d (f.getD j.val 0) by
      unfold compressCoeff; rw [Nat.mod_mod]]
  simp [toZPoly, getD_ofFn_nat _ j.val 0 j.isLt]

theorem compressCoeff_1_of_centered_err {b : Nat} (hb : b < 2) (w : ZMod mlkemQ)
    (herr : |centeredZMod (w - (decompressCoeff 1 b : ZMod mlkemQ))| ≤ 831) :
    compressCoeff 1 w.val = b := by
  have hw : w.val < 3329 := ZMod.val_lt w
  have hsh : ∀ x : Nat, (x <<< 1) = 2 * x := fun x => by rw [Nat.shiftLeft_eq]; omega
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · rw [show decompressCoeff 1 0 = 0 by decide, Nat.cast_zero, sub_zero, abs_le] at herr
    unfold centeredZMod at herr
    dsimp only at herr
    unfold compressCoeff mlkemQ
    rw [Nat.mod_eq_of_lt hw, hsh, show (1 <<< 1) = 2 from rfl]
    split_ifs at herr <;> omega
  · let dNat : Nat := if 1665 ≤ w.val then w.val - 1665 else w.val + 1664
    have hd_cast : ((dNat : Nat) : ZMod mlkemQ) = w - (1665 : ZMod mlkemQ) := by
      dsimp only [dNat]; split_ifs with hge
      · rw [Nat.cast_sub hge, ZMod.natCast_zmod_val]
        rfl
      · apply eq_sub_of_add_eq
        calc ((w.val + 1664 : Nat) : ZMod mlkemQ) + 1665
            = ((w.val + 3329 : Nat) : ZMod mlkemQ) := by norm_cast
          _ = (w.val : ZMod mlkemQ) + (3329 : ZMod mlkemQ) := by
            push_cast
            rfl
          _ = w := by rw [show (3329 : ZMod mlkemQ) = 0 by decide, add_zero, ZMod.natCast_zmod_val]
    have hd_val : (w - (decompressCoeff 1 1 : ZMod mlkemQ)).val = dNat := by
      rw [show decompressCoeff 1 1 = 1665 by decide,
        show ((1665 : Nat) : ZMod mlkemQ) = (1665 : ZMod mlkemQ) from rfl, ← hd_cast]
      exact ZMod.val_cast_of_lt (by dsimp only [dNat, mlkemQ]; split_ifs <;> omega)
    rw [abs_le] at herr
    unfold centeredZMod at herr
    dsimp only at herr
    rw [hd_val] at herr
    dsimp only [dNat] at herr
    unfold compressCoeff mlkemQ
    rw [Nat.mod_eq_of_lt hw, hsh, show (1 <<< 1) = 2 from rfl]
    split_ifs at herr <;> omega

private theorem byteEncode_congr_256 {d : Nat} (hd : 0 < d) {f g : Poly}
    (hfg : ∀ i < 256, f.getD i 0 = g.getD i 0) : byteEncode d f = byteEncode d g := by
  unfold byteEncode
  dsimp only
  congr 1
  exact Array.ext (by simp) fun idx hi1 _ => by
    have hidx : idx < 256 * d := by simpa using hi1
    rw [Array.getElem_ofFn, Array.getElem_ofFn, hfg (idx / d) ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))]

theorem compressAndEncode_1_eq_of_noise_le_831 {m : List (BitVec 8)} (hm : m.length = 32)
    (wPoly : Poly)
    (hnoise :
      ∀ j : Fin 256,
        |centeredZMod (toZPoly wPoly j - toZPoly (decodeAndDecompress 1 (m.take 32)) j)| ≤ 831) :
    compressAndEncode 1 wPoly = m := by
  unfold compressAndEncode
  rw [byteEncode_congr_256 (by decide : 0 < 1) (g := byteDecodeRaw 1 m)]
  · exact byteEncode_1_byteDecodeRaw_1 hm
  · intro i hi
    rw [map_compressCoeff_getD]
    have hj_noise := hnoise ⟨i, hi⟩
    rw [List.take_of_length_le (by omega : m.length ≤ 32),
      show toZPoly (decodeAndDecompress 1 m) ⟨i, hi⟩ =
        (decompressCoeff 1 ((byteDecodeRaw 1 m).getD i 0) : ZMod mlkemQ) by
        unfold toZPoly decodeAndDecompress; simp [Array.getD, byteDecodeRaw, hi]] at hj_noise
    have hcomp := compressCoeff_1_of_centered_err (byteDecodeRaw_1_lt_two hm i hi) (toZPoly wPoly ⟨i, hi⟩) hj_noise
    rw [show (toZPoly wPoly ⟨i, hi⟩).val = wPoly.getD i 0 % mlkemQ from ZMod.val_natCast mlkemQ _,
      show compressCoeff 1 (wPoly.getD i 0 % mlkemQ) = compressCoeff 1 (wPoly.getD i 0) by
        unfold compressCoeff; rw [Nat.mod_mod]] at hcomp
    exact hcomp

/-! ## 4. `sampleMatrixWith` Transpose & `sampleNtt` Canonicality -/

theorem sampleMatrixWith_transpose (sampler : List (BitVec 8) → Poly) (k : Nat)
    (rho : List (BitVec 8)) (i j : Nat) (hi : i < k) (hj : j < k) :
    ((sampleMatrixWith sampler k rho false).getD i #[]).getD j zeroPoly =
      ((sampleMatrixWith sampler k rho true).getD j #[]).getD i zeroPoly := by
  unfold sampleMatrixWith
  rw [getD_ofFn_nat _ i #[] hi, getD_ofFn_nat _ j zeroPoly hj,
    getD_ofFn_nat _ j #[] hj, getD_ofFn_nat _ i zeroPoly hi]; rfl

theorem parseRej12Candidates_lt_mlkemQ (bs : List (BitVec 8)) :
    ∀ c ∈ parseRej12Candidates bs, c < mlkemQ := by
  intro c hc
  unfold parseRej12Candidates at hc
  simp only [List.mem_flatten, List.mem_map] at hc
  rcases hc with ⟨_, ⟨_, _, rfl⟩, hc⟩
  rcases List.mem_append.mp hc with hc | hc <;> split_ifs at hc <;> simp_all

theorem sampleNtt_isCanonical (seed34 : List (BitVec 8)) :
    IsCanonicalPoly (sampleNtt seed34) := by
  unfold IsCanonicalPoly sampleNtt
  split_ifs with h
  · have hlen := Classical.choose_spec h
    set cands := parseRej12Candidates (shake128FirstBlocks seed34 (Classical.choose h + 3))
    have htake_len : (cands.take 256).length = 256 := by
      rw [List.length_take]
      omega
    refine ⟨by rw [List.size_toArray, htake_len], fun i hi => ?_⟩
    rw [toArray_getD_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < (cands.take 256).length), Option.getD_some]
    exact parseRej12Candidates_lt_mlkemQ _ _ (List.mem_of_mem_take (List.getElem_mem _))
  · exact ⟨by simp [zeroPoly], fun i hi => by simp [zeroPoly, Array.getD, hi, mlkemQ]⟩

end Computational.Proofs.Kyber1024Delta.CodecAndCompress
