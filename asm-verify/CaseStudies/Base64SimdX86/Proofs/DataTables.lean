/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Generated.Base64X86Atoms
public import CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
public import ProofLib.X86.Object.ObjUnit

import ProofLib.Core.ABI.RodataRelocCore

/-!
# Verified `.rodata` Table & SIMD Constant Bridges (`CaseStudies.Base64SimdX86.Proofs.DataTables`)

Connects every `.rodata` `ObjDataAtom` in `CaseStudies.Base64SimdX86.X86` (`Base64X86Atoms`) to the
pure lookup tables and SIMD constants in `CaseStudies.Base64SimdX86.Proofs.Base64SimdPure` and
`CaseStudies.Base64SimdX86.Base64`:

1. **Scalar lookup tables** (`tables.o`): `base64_table_enc_6bitAtom`, `base64_table_dec_8bitAtom`,
   `base64_table_enc_12bitAtom`, and `base64_table_dec_32bit_d0..d3Atom`.
2. **SSSE3 `.rodata.cst16` constants** (`ssse3.o`): `cst16_off0Atom` .. `cst16_off100Atom`.
3. **AVX2 `.rodata.cst32` constants** (`avx2.o`): `cst32_off0Atom` .. `cst32_off220Atom`
   (split into `(lo128, hi128)` matching `X86`'s split `(xmm, ymmHi)` representation).
4. **AVX2 `.rodata.cst4` & `.rodata` broadcast constants** (`avx2.o`): `cst4_off0..off10Atom` and
   `avx2_rodata_s3Atom`.
5. **Decoder jump tables** (`generic.o`, `ssse3.o`, `avx2.o`): relocated `abs64` dispatch tables.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.DataTables

open CaseStudies.Base64SimdX86.Base64
open CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
open CaseStudies.Base64SimdX86.X86
open AtomSep.ObjLink
open X86.ObjLink
open scoped X86.SepNotation

/-! ## 0. Single-Pass Table & Little-Endian Helpers -/

private theorem bv_extract_append {m n : Nat} (v : BitVec (m + n)) :
    v.extractLsb' n m ++ v.extractLsb' 0 n = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < n
  · simp [h]
  · simp [h, show i - n < m by omega, show n + (i - n) = i by omega]

private def checkTable1 (f : Nat → BitVec 8) : Nat → List (BitVec 8) → Bool
  | _, [] => true
  | i, b :: rest => (b == f i) && checkTable1 f (i + 1) rest

private theorem checkTable1_getElem (f : Nat → BitVec 8) :
    ∀ (start : Nat) (bs : List (BitVec 8)), checkTable1 f start bs = true →
      ∀ (k : Nat) (hk : k < bs.length), bs[k]'hk = f (start + k)
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, _ :: _, hchk, 0, _ => by simp only [checkTable1, Bool.and_eq_true, beq_iff_eq] at hchk; simpa using hchk.1
  | start, _ :: rest, hchk, k + 1, hk => by
      simp only [checkTable1, Bool.and_eq_true, beq_iff_eq] at hchk
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using
        checkTable1_getElem f (start + 1) rest hchk.2 k (Nat.lt_of_succ_lt_succ hk)

private theorem checkTable1_getD (f : Nat → BitVec 8) {start : Nat} {bs : List (BitVec 8)}
    (hchk : checkTable1 f start bs = true) {k : Nat} (hk : k < bs.length) :
    bs.getD k 0#8 = f (start + k) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact checkTable1_getElem f start bs hchk k hk

private def checkTable2 (f : Nat → BitVec 16) : Nat → List (BitVec 8) → Bool
  | _, [] => true
  | _, [_] => false
  | i, b0 :: b1 :: rest =>
      let w := f i
      (b0 == w.extractLsb' 0 8) && (b1 == w.extractLsb' 8 8) && checkTable2 f (i + 1) rest

private theorem word16OfBytesLE_pair (w : BitVec 16) (rest : List (BitVec 8)) :
    AsmCore.word16OfBytesLE (w.extractLsb' 0 8 :: w.extractLsb' 8 8 :: rest) 0 = w := by
  unfold AsmCore.word16OfBytesLE
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact bv_extract_append (m := 8) (n := 8) w

private theorem checkTable2_slice (f : Nat → BitVec 16) :
    ∀ (start : Nat) (bs : List (BitVec 8)), checkTable2 f start bs = true →
      ∀ (k : Nat), 2 * k + 2 ≤ bs.length → (bs.drop (2 * k)).take 2 = AsmCore.leBytes16 (f (start + k))
  | _, [], _, _, hk => by simp at hk
  | _, [_], hchk, _, _ => by simp [checkTable2] at hchk
  | _, _ :: _ :: _, hchk, 0, _ => by
      simp only [checkTable2, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨h0, h1⟩, _⟩; simp [AsmCore.leBytes16, h0, h1]
  | start, _ :: _ :: rest, hchk, k + 1, hk => by
      simp only [checkTable2, Bool.and_eq_true, beq_iff_eq] at hchk
      have ih := checkTable2_slice f (start + 1) rest hchk.2 k (by simp at hk; omega)
      have hdrop : ∀ a b : BitVec 8, (a :: b :: rest).drop (2 * (k + 1)) = rest.drop (2 * k) := by
        intro a b; rw [show 2 * (k + 1) = 2 * k + 2 by omega]; rfl
      rw [hdrop, ih]; congr 2; omega

private theorem checkTable2_word16 (f : Nat → BitVec 16) :
    ∀ (start : Nat) (bs : List (BitVec 8)), checkTable2 f start bs = true →
      ∀ (k : Nat), 2 * k + 2 ≤ bs.length → AsmCore.word16OfBytesLE bs (2 * k) = f (start + k)
  | _, [], _, _, hk => by simp at hk
  | _, [_], hchk, _, _ => by simp [checkTable2] at hchk
  | start, _ :: _ :: rest, hchk, 0, _ => by
      simp only [checkTable2, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨h0, h1⟩, _⟩; simpa [h0, h1] using word16OfBytesLE_pair (f start) rest
  | start, b0 :: b1 :: rest, hchk, k + 1, hk => by
      simp only [checkTable2, Bool.and_eq_true, beq_iff_eq] at hchk
      have ih := checkTable2_word16 f (start + 1) rest hchk.2 k (by simp at hk; omega)
      have hshift : AsmCore.word16OfBytesLE (b0 :: b1 :: rest) (2 * (k + 1)) = AsmCore.word16OfBytesLE rest (2 * k) := by
        unfold AsmCore.word16OfBytesLE
        simp [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      rw [hshift, ih]; congr 1; omega

private def checkTable4 (f : Nat → BitVec 32) : Nat → List (BitVec 8) → Bool
  | _, [] => true
  | i, b0 :: b1 :: b2 :: b3 :: rest =>
      let w := f i
      (b0 == w.extractLsb' 0 8) && (b1 == w.extractLsb' 8 8) &&
      (b2 == w.extractLsb' 16 8) && (b3 == w.extractLsb' 24 8) && checkTable4 f (i + 1) rest
  | _, _ => false

private theorem word32OfBytesLE_quad (w : BitVec 32) (rest : List (BitVec 8)) :
    AsmCore.word32OfBytesLE
      (w.extractLsb' 0 8 :: w.extractLsb' 8 8 :: w.extractLsb' 16 8 :: w.extractLsb' 24 8 :: rest) 0 = w := by
  unfold AsmCore.word32OfBytesLE
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp [h1]
  by_cases h2 : i < 16
  · simp [h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases h3 : i < 24
  · simp [h1, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  simp [h1, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
    show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem checkTable4_slice (f : Nat → BitVec 32) :
    ∀ (start : Nat) (bs : List (BitVec 8)), checkTable4 f start bs = true →
      ∀ (k : Nat), 4 * k + 4 ≤ bs.length → (bs.drop (4 * k)).take 4 = AsmCore.leBytes32 (f (start + k))
  | _, [], _, _, hk => by simp at hk
  | _, [_], hchk, _, _ => by simp [checkTable4] at hchk
  | _, [_, _], hchk, _, _ => by simp [checkTable4] at hchk
  | _, [_, _, _], hchk, _, _ => by simp [checkTable4] at hchk
  | _, _ :: _ :: _ :: _ :: _, hchk, 0, _ => by
      simp only [checkTable4, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩; simp [AsmCore.leBytes32, h0, h1, h2, h3]
  | start, _ :: _ :: _ :: _ :: rest, hchk, k + 1, hk => by
      simp only [checkTable4, Bool.and_eq_true, beq_iff_eq] at hchk
      have ih := checkTable4_slice f (start + 1) rest hchk.2 k (by simp at hk; omega)
      have hdrop : ∀ a b c d : BitVec 8, (a :: b :: c :: d :: rest).drop (4 * (k + 1)) = rest.drop (4 * k) := by
        intro a b c d; rw [show 4 * (k + 1) = 4 * k + 4 by omega]; rfl
      rw [hdrop, ih]; congr 2; omega

private theorem checkTable4_word32 (f : Nat → BitVec 32) :
    ∀ (start : Nat) (bs : List (BitVec 8)), checkTable4 f start bs = true →
      ∀ (k : Nat), 4 * k + 4 ≤ bs.length → AsmCore.word32OfBytesLE bs (4 * k) = f (start + k)
  | _, [], _, _, hk => by simp at hk
  | _, [_], hchk, _, _ => by simp [checkTable4] at hchk
  | _, [_, _], hchk, _, _ => by simp [checkTable4] at hchk
  | _, [_, _, _], hchk, _, _ => by simp [checkTable4] at hchk
  | start, _ :: _ :: _ :: _ :: rest, hchk, 0, _ => by
      simp only [checkTable4, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩
      simpa [h0, h1, h2, h3] using word32OfBytesLE_quad (f start) rest
  | start, b0 :: b1 :: b2 :: b3 :: rest, hchk, k + 1, hk => by
      simp only [checkTable4, Bool.and_eq_true, beq_iff_eq] at hchk
      have ih := checkTable4_word32 f (start + 1) rest hchk.2 k (by simp at hk; omega)
      have hshift : AsmCore.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) (4 * (k + 1)) =
          AsmCore.word32OfBytesLE rest (4 * k) := by
        unfold AsmCore.word32OfBytesLE
        simp [show 4 * (k + 1) = (4 * k + 3) + 1 by omega]
      rw [hshift, ih]; congr 1; omega

private theorem word32OfBytesLE_append_right (a b : List (BitVec 8)) (k : Nat) :
    AsmCore.word32OfBytesLE (a ++ b) (a.length + k) = AsmCore.word32OfBytesLE b k := by
  have hg : ∀ j, (a ++ b).getD (a.length + k + j) 0#8 = b.getD (k + j) 0#8 := fun j => by
    simp only [List.getD_eq_getElem?_getD, Nat.add_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hg0 : (a ++ b).getD (a.length + k) 0#8 = b.getD k 0#8 := by simpa using hg 0
  unfold AsmCore.word32OfBytesLE; rw [hg 3, hg 2, hg 1, hg0]

private theorem word64OfBytesLE_append_right (a b : List (BitVec 8)) (k : Nat) :
    AsmCore.word64OfBytesLE (a ++ b) (a.length + k) = AsmCore.word64OfBytesLE b k := by
  unfold AsmCore.word64OfBytesLE
  rw [Nat.add_assoc, word32OfBytesLE_append_right, word32OfBytesLE_append_right]

private theorem word128OfBytesLE_append_right (a b : List (BitVec 8)) (k : Nat) :
    AsmCore.word128OfBytesLE (a ++ b) (a.length + k) = AsmCore.word128OfBytesLE b k := by
  unfold AsmCore.word128OfBytesLE
  rw [Nat.add_assoc, word64OfBytesLE_append_right, word64OfBytesLE_append_right]

private theorem extractLsb'_nested {w : Nat} (v : BitVec w) {s1 l1 s2 l2 : Nat}
    (h : s2 + l2 ≤ l1) : (v.extractLsb' s1 l1).extractLsb' s2 l2 = v.extractLsb' (s1 + s2) l2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', show s2 + i < l1 by omega, Nat.add_assoc]

private theorem leBytes64_eq_append32 (v : BitVec 64) :
    AsmCore.leBytes64 v = AsmCore.leBytes32 (v.extractLsb' 0 32) ++ AsmCore.leBytes32 (v.extractLsb' 32 32) := by
  simp [AsmCore.leBytes64, AsmCore.leBytes32, extractLsb'_nested]

private theorem word64_leBytes64_append (v : BitVec 64) (rest : List (BitVec 8)) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes64 v ++ rest) 0 = v := by
  rw [leBytes64_eq_append32, List.append_assoc]
  unfold AsmCore.word64OfBytesLE
  have hhi := word32OfBytesLE_append_right (AsmCore.leBytes32 (v.extractLsb' 0 32))
    (AsmCore.leBytes32 (v.extractLsb' 32 32) ++ rest) 0
  have h4 : (AsmCore.leBytes32 (v.extractLsb' 0 32)).length + 0 = 4 := rfl
  rw [h4] at hhi
  rw [hhi, AsmCore.leBytes32, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
    List.nil_append, word32OfBytesLE_quad, AsmCore.leBytes32, List.cons_append, List.cons_append,
    List.cons_append, List.cons_append, List.nil_append, word32OfBytesLE_quad]
  exact bv_extract_append (m := 32) (n := 32) v

private theorem word128_leBytes128_append (v : BitVec 128) (rest : List (BitVec 8)) :
    AsmCore.word128OfBytesLE (AsmCore.leBytes128 v ++ rest) 0 = v := by
  unfold AsmCore.word128OfBytesLE AsmCore.leBytes128
  rw [List.append_assoc]
  have hhi := word64OfBytesLE_append_right (AsmCore.leBytes64 (v.extractLsb' 0 64))
    (AsmCore.leBytes64 (v.extractLsb' 64 64) ++ rest) 0
  have h8 : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length + 0 = 8 := rfl
  rw [h8] at hhi
  rw [hhi, word64_leBytes64_append, word64_leBytes64_append]
  exact bv_extract_append (m := 64) (n := 64) v

private theorem word128_leBytes128 (v : BitVec 128) :
    AsmCore.word128OfBytesLE (AsmCore.leBytes128 v) 0 = v := by
  have h := word128_leBytes128_append v []
  rwa [List.append_nil] at h

private theorem word128_leBytes128_pair (lo hi : BitVec 128) :
    (AsmCore.word128OfBytesLE (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi) 0,
     AsmCore.word128OfBytesLE (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi) 16) = (lo, hi) := by
  refine Prod.ext (word128_leBytes128_append lo _) ?_
  have hhi := word128OfBytesLE_append_right (AsmCore.leBytes128 lo) (AsmCore.leBytes128 hi) 0
  have h16 : (AsmCore.leBytes128 lo).length + 0 = 16 := rfl
  rw [h16] at hhi
  rw [hhi, word128_leBytes128]

private theorem rodata_ptsTo_of_eq (atom : ObjDataAtom) (pl : LinkPlacement) (bs : List (BitVec 8))
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) (hbytes : atom.bytes = bs) :
    RODataAtomLoaded atom pl ⊢ X86.ptsTo (pl.atomAddr atom.id) .discarded bs := by
  rw [← hbytes]; exact roDataAtomLoaded_noRelocs hnorel hlen

private theorem rodata_read_byte_noRelocs (atom : ObjDataAtom) (pl : LinkPlacement)
    {off : Nat} (hoff : off < atom.size) (hnorel : atom.relocs = []) :
    RODataAtomLoaded atom pl ⊢
      X86.ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded [atom.bytes.getD off 0#8] :=
  roDataAtomLoaded_read_byte hoff (by rw [hnorel]; rfl)
    (by simp [isInsideDataReloc, AtomSep.ObjLink.isInsideDataRelocFor, hnorel])

private theorem rodata32_ptsTo_split (atom : ObjDataAtom) (pl : LinkPlacement)
    (lo hi : BitVec 128) (hnorel : atom.relocs = []) (hsize : atom.size = 32)
    (hbytes : atom.bytes = AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi) :
    RODataAtomLoaded atom pl ⊢
      X86.ptsTo (pl.atomAddr atom.id) .discarded (AsmCore.leBytes128 lo) ∗
      X86.ptsTo (pl.atomAddr atom.id + 16#64) .discarded (AsmCore.leBytes128 hi) := by
  have hloLen : (AsmCore.leBytes128 lo).length = 16 := by simp [AsmCore.leBytes128, AsmCore.leBytes64]
  have hhiLen : (AsmCore.leBytes128 hi).length = 16 := by simp [AsmCore.leBytes128, AsmCore.leBytes64]
  have hlen : atom.bytes.length = atom.size := by rw [hbytes, List.length_append, hloLen, hhiLen, hsize]
  exact X86.Entails.trans (rodata_ptsTo_of_eq atom pl _ hnorel hlen hbytes) (by
    rw [X86.ptsTo_append (by rw [hloLen, hhiLen]; omega), hloLen]; exact X86.Entails.rfl)

/-! ## 1. Scalar Lookup Tables (`tables.o`) -/

private theorem enc6_check : checkTable1 (fun i => if i < 64 then Base64.encode6Bit (BitVec.ofNat 6 i) else 0#8) 0 base64_table_enc_6bitAtom.bytes = true := by decide +kernel
private theorem dec8_check : checkTable1 (fun i => dec8BitTable (BitVec.ofNat 8 i)) 0 base64_table_dec_8bitAtom.bytes = true := by decide +kernel
private theorem enc12_check : checkTable2 (fun i => enc12BitTable (BitVec.ofNat 12 i)) 0 base64_table_enc_12bitAtom.bytes = true := by decide +kernel
private theorem dec32_d0_check : checkTable4 (fun i => dec32BitD0 (BitVec.ofNat 8 i)) 0 base64_table_dec_32bit_d0Atom.bytes = true := by decide +kernel
private theorem dec32_d1_check : checkTable4 (fun i => dec32BitD1 (BitVec.ofNat 8 i)) 0 base64_table_dec_32bit_d1Atom.bytes = true := by decide +kernel
private theorem dec32_d2_check : checkTable4 (fun i => dec32BitD2 (BitVec.ofNat 8 i)) 0 base64_table_dec_32bit_d2Atom.bytes = true := by decide +kernel
private theorem dec32_d3_check : checkTable4 (fun i => dec32BitD3 (BitVec.ofNat 8 i)) 0 base64_table_dec_32bit_d3Atom.bytes = true := by decide +kernel

public theorem base64_table_enc_6bitAtom_bytes_length : base64_table_enc_6bitAtom.bytes.length = 65 := by decide +kernel
public theorem base64_table_dec_8bitAtom_bytes_length : base64_table_dec_8bitAtom.bytes.length = 256 := by decide +kernel
public theorem base64_table_enc_12bitAtom_bytes_length : base64_table_enc_12bitAtom.bytes.length = 8192 := by decide +kernel
public theorem base64_table_dec_32bit_d0Atom_bytes_length : base64_table_dec_32bit_d0Atom.bytes.length = 1024 := by decide +kernel
public theorem base64_table_dec_32bit_d1Atom_bytes_length : base64_table_dec_32bit_d1Atom.bytes.length = 1024 := by decide +kernel
public theorem base64_table_dec_32bit_d2Atom_bytes_length : base64_table_dec_32bit_d2Atom.bytes.length = 1024 := by decide +kernel
public theorem base64_table_dec_32bit_d3Atom_bytes_length : base64_table_dec_32bit_d3Atom.bytes.length = 1024 := by decide +kernel

public theorem base64_table_enc_6bit_byte_nat {i : Nat} (hi : i < 64) :
    base64_table_enc_6bitAtom.bytes[i]'(by rw [base64_table_enc_6bitAtom_bytes_length]; omega) = Base64.encode6Bit (BitVec.ofNat 6 i) := by
  simpa [hi] using checkTable1_getElem _ 0 base64_table_enc_6bitAtom.bytes enc6_check i (by rw [base64_table_enc_6bitAtom_bytes_length]; omega)
public theorem base64_table_enc_6bit_byte (v : BitVec 6) :
    base64_table_enc_6bitAtom.bytes[v.toNat]'(by rw [base64_table_enc_6bitAtom_bytes_length]; omega) = Base64.encode6Bit v := by
  simpa using base64_table_enc_6bit_byte_nat (i := v.toNat) v.isLt
public theorem base64_table_enc_6bit_eq_enc6BitTable (v : BitVec 6) :
    base64_table_enc_6bitAtom.bytes[v.toNat]'(by rw [base64_table_enc_6bitAtom_bytes_length]; omega) = enc6BitTable v := by
  rw [base64_table_enc_6bit_byte, enc6BitTable_eq_encode6Bit]
public theorem base64_table_enc_6bit_getD (v : BitVec 6) :
    base64_table_enc_6bitAtom.bytes.getD v.toNat 0#8 = Base64.encode6Bit v := by
  simpa [v.isLt] using checkTable1_getD _ enc6_check (k := v.toNat) (by rw [base64_table_enc_6bitAtom_bytes_length]; omega)
public theorem base64_table_enc_6bit_nul :
    base64_table_enc_6bitAtom.bytes[64]'(by rw [base64_table_enc_6bitAtom_bytes_length]; omega) = 0#8 := by decide +kernel
public theorem base64_table_enc_6bit_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded base64_table_enc_6bitAtom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_enc_6bitAtom.id) .discarded base64_table_enc_6bitAtom.bytes :=
  roDataAtomLoaded_noRelocs rfl base64_table_enc_6bitAtom_bytes_length
public theorem base64_table_enc_6bit_read_ptsTo (pl : LinkPlacement) (v : BitVec 6) :
    RODataAtomLoaded base64_table_enc_6bitAtom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_enc_6bitAtom.id + BitVec.ofNat 64 v.toNat) .discarded [Base64.encode6Bit v] := by
  rw [← base64_table_enc_6bit_getD v]; exact rodata_read_byte_noRelocs base64_table_enc_6bitAtom pl (by change v.toNat < 65; omega) rfl

public theorem base64_table_dec_8bit_byte (b : BitVec 8) :
    base64_table_dec_8bitAtom.bytes[b.toNat]'(by rw [base64_table_dec_8bitAtom_bytes_length]; exact b.isLt) = dec8BitTable b := by
  simpa using checkTable1_getElem _ 0 base64_table_dec_8bitAtom.bytes dec8_check b.toNat (by rw [base64_table_dec_8bitAtom_bytes_length]; exact b.isLt)
public theorem base64_table_dec_8bit_getD (b : BitVec 8) :
    base64_table_dec_8bitAtom.bytes.getD b.toNat 0#8 = dec8BitTable b := by
  simpa using checkTable1_getD _ dec8_check (k := b.toNat) (by rw [base64_table_dec_8bitAtom_bytes_length]; exact b.isLt)
public theorem base64_table_dec_8bit_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded base64_table_dec_8bitAtom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_8bitAtom.id) .discarded base64_table_dec_8bitAtom.bytes :=
  roDataAtomLoaded_noRelocs rfl base64_table_dec_8bitAtom_bytes_length
public theorem base64_table_dec_8bit_read_ptsTo (pl : LinkPlacement) (b : BitVec 8) :
    RODataAtomLoaded base64_table_dec_8bitAtom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_8bitAtom.id + BitVec.ofNat 64 b.toNat) .discarded [dec8BitTable b] := by
  rw [← base64_table_dec_8bit_getD b]; exact rodata_read_byte_noRelocs base64_table_dec_8bitAtom pl (by change b.toNat < 256; exact b.isLt) rfl

public theorem base64_table_enc_12bit_slice (idx : BitVec 12) :
    (base64_table_enc_12bitAtom.bytes.drop (2 * idx.toNat)).take 2 = AsmCore.leBytes16 (enc12BitTable idx) := by
  simpa using checkTable2_slice _ 0 base64_table_enc_12bitAtom.bytes enc12_check idx.toNat (by rw [base64_table_enc_12bitAtom_bytes_length]; omega)
public theorem base64_table_enc_12bit_word16 (idx : BitVec 12) :
    AsmCore.word16OfBytesLE base64_table_enc_12bitAtom.bytes (2 * idx.toNat) = enc12BitTable idx := by
  simpa using checkTable2_word16 _ 0 base64_table_enc_12bitAtom.bytes enc12_check idx.toNat (by rw [base64_table_enc_12bitAtom_bytes_length]; omega)
public theorem base64_table_enc_12bit_word16_nat {i : Nat} (hi : i < 4096) :
    AsmCore.word16OfBytesLE base64_table_enc_12bitAtom.bytes (2 * i) = enc12BitTable (BitVec.ofNat 12 i) := by
  simpa using checkTable2_word16 _ 0 base64_table_enc_12bitAtom.bytes enc12_check i (by rw [base64_table_enc_12bitAtom_bytes_length]; omega)
public theorem base64_table_enc_12bit_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded base64_table_enc_12bitAtom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_enc_12bitAtom.id) .discarded base64_table_enc_12bitAtom.bytes :=
  roDataAtomLoaded_noRelocs rfl base64_table_enc_12bitAtom_bytes_length
public theorem base64_table_enc_12bit_read_ptsTo (pl : LinkPlacement) (idx : BitVec 12) :
    RODataAtomLoaded base64_table_enc_12bitAtom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_enc_12bitAtom.id + BitVec.ofNat 64 (2 * idx.toNat)) .discarded (AsmCore.leBytes16 (enc12BitTable idx)) := by
  rw [← base64_table_enc_12bit_slice idx]; exact roDataAtomLoaded_extract_slice (by change 2 * idx.toNat + 2 ≤ 8192; omega) rfl base64_table_enc_12bitAtom_bytes_length

public theorem base64_table_dec_32bit_d0_slice (b : BitVec 8) : (base64_table_dec_32bit_d0Atom.bytes.drop (4 * b.toNat)).take 4 = AsmCore.leBytes32 (dec32BitD0 b) := by
  simpa using checkTable4_slice _ 0 base64_table_dec_32bit_d0Atom.bytes dec32_d0_check b.toNat (by rw [base64_table_dec_32bit_d0Atom_bytes_length]; omega)
public theorem base64_table_dec_32bit_d1_slice (b : BitVec 8) : (base64_table_dec_32bit_d1Atom.bytes.drop (4 * b.toNat)).take 4 = AsmCore.leBytes32 (dec32BitD1 b) := by
  simpa using checkTable4_slice _ 0 base64_table_dec_32bit_d1Atom.bytes dec32_d1_check b.toNat (by rw [base64_table_dec_32bit_d1Atom_bytes_length]; omega)
public theorem base64_table_dec_32bit_d2_slice (b : BitVec 8) : (base64_table_dec_32bit_d2Atom.bytes.drop (4 * b.toNat)).take 4 = AsmCore.leBytes32 (dec32BitD2 b) := by
  simpa using checkTable4_slice _ 0 base64_table_dec_32bit_d2Atom.bytes dec32_d2_check b.toNat (by rw [base64_table_dec_32bit_d2Atom_bytes_length]; omega)
public theorem base64_table_dec_32bit_d3_slice (b : BitVec 8) : (base64_table_dec_32bit_d3Atom.bytes.drop (4 * b.toNat)).take 4 = AsmCore.leBytes32 (dec32BitD3 b) := by
  simpa using checkTable4_slice _ 0 base64_table_dec_32bit_d3Atom.bytes dec32_d3_check b.toNat (by rw [base64_table_dec_32bit_d3Atom_bytes_length]; omega)

public theorem base64_table_dec_32bit_d0_word32 (b : BitVec 8) : AsmCore.word32OfBytesLE base64_table_dec_32bit_d0Atom.bytes (4 * b.toNat) = dec32BitD0 b := by
  simpa using checkTable4_word32 _ 0 base64_table_dec_32bit_d0Atom.bytes dec32_d0_check b.toNat (by rw [base64_table_dec_32bit_d0Atom_bytes_length]; omega)
public theorem base64_table_dec_32bit_d1_word32 (b : BitVec 8) : AsmCore.word32OfBytesLE base64_table_dec_32bit_d1Atom.bytes (4 * b.toNat) = dec32BitD1 b := by
  simpa using checkTable4_word32 _ 0 base64_table_dec_32bit_d1Atom.bytes dec32_d1_check b.toNat (by rw [base64_table_dec_32bit_d1Atom_bytes_length]; omega)
public theorem base64_table_dec_32bit_d2_word32 (b : BitVec 8) : AsmCore.word32OfBytesLE base64_table_dec_32bit_d2Atom.bytes (4 * b.toNat) = dec32BitD2 b := by
  simpa using checkTable4_word32 _ 0 base64_table_dec_32bit_d2Atom.bytes dec32_d2_check b.toNat (by rw [base64_table_dec_32bit_d2Atom_bytes_length]; omega)
public theorem base64_table_dec_32bit_d3_word32 (b : BitVec 8) : AsmCore.word32OfBytesLE base64_table_dec_32bit_d3Atom.bytes (4 * b.toNat) = dec32BitD3 b := by
  simpa using checkTable4_word32 _ 0 base64_table_dec_32bit_d3Atom.bytes dec32_d3_check b.toNat (by rw [base64_table_dec_32bit_d3Atom_bytes_length]; omega)

public theorem base64_table_dec_32bit_d0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded base64_table_dec_32bit_d0Atom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes := roDataAtomLoaded_noRelocs rfl base64_table_dec_32bit_d0Atom_bytes_length
public theorem base64_table_dec_32bit_d1_ptsTo (pl : LinkPlacement) : RODataAtomLoaded base64_table_dec_32bit_d1Atom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes := roDataAtomLoaded_noRelocs rfl base64_table_dec_32bit_d1Atom_bytes_length
public theorem base64_table_dec_32bit_d2_ptsTo (pl : LinkPlacement) : RODataAtomLoaded base64_table_dec_32bit_d2Atom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes := roDataAtomLoaded_noRelocs rfl base64_table_dec_32bit_d2Atom_bytes_length
public theorem base64_table_dec_32bit_d3_ptsTo (pl : LinkPlacement) : RODataAtomLoaded base64_table_dec_32bit_d3Atom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes := roDataAtomLoaded_noRelocs rfl base64_table_dec_32bit_d3Atom_bytes_length

public theorem base64_table_dec_32bit_d0_read_ptsTo (pl : LinkPlacement) (b : BitVec 8) : RODataAtomLoaded base64_table_dec_32bit_d0Atom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d0Atom.id + BitVec.ofNat 64 (4 * b.toNat)) .discarded (AsmCore.leBytes32 (dec32BitD0 b)) := by
  rw [← base64_table_dec_32bit_d0_slice b]; exact roDataAtomLoaded_extract_slice (by change 4 * b.toNat + 4 ≤ 1024; omega) rfl base64_table_dec_32bit_d0Atom_bytes_length
public theorem base64_table_dec_32bit_d1_read_ptsTo (pl : LinkPlacement) (b : BitVec 8) : RODataAtomLoaded base64_table_dec_32bit_d1Atom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d1Atom.id + BitVec.ofNat 64 (4 * b.toNat)) .discarded (AsmCore.leBytes32 (dec32BitD1 b)) := by
  rw [← base64_table_dec_32bit_d1_slice b]; exact roDataAtomLoaded_extract_slice (by change 4 * b.toNat + 4 ≤ 1024; omega) rfl base64_table_dec_32bit_d1Atom_bytes_length
public theorem base64_table_dec_32bit_d2_read_ptsTo (pl : LinkPlacement) (b : BitVec 8) : RODataAtomLoaded base64_table_dec_32bit_d2Atom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d2Atom.id + BitVec.ofNat 64 (4 * b.toNat)) .discarded (AsmCore.leBytes32 (dec32BitD2 b)) := by
  rw [← base64_table_dec_32bit_d2_slice b]; exact roDataAtomLoaded_extract_slice (by change 4 * b.toNat + 4 ≤ 1024; omega) rfl base64_table_dec_32bit_d2Atom_bytes_length
public theorem base64_table_dec_32bit_d3_read_ptsTo (pl : LinkPlacement) (b : BitVec 8) : RODataAtomLoaded base64_table_dec_32bit_d3Atom pl ⊢ X86.ptsTo (pl.atomAddr base64_table_dec_32bit_d3Atom.id + BitVec.ofNat 64 (4 * b.toNat)) .discarded (AsmCore.leBytes32 (dec32BitD3 b)) := by
  rw [← base64_table_dec_32bit_d3_slice b]; exact roDataAtomLoaded_extract_slice (by change 4 * b.toNat + 4 ≤ 1024; omega) rfl base64_table_dec_32bit_d3Atom_bytes_length

/-! ## 2. SSSE3 `.rodata.cst16` Constants (`ssse3.o`) -/

public theorem cst16_off0_bytes : cst16_off0Atom.bytes = AsmCore.leBytes128 decLutHi := by decide +kernel
public theorem cst16_off10_bytes : cst16_off10Atom.bytes = AsmCore.leBytes128 decMask0F := by decide +kernel
public theorem cst16_off20_bytes : cst16_off20Atom.bytes = AsmCore.leBytes128 encMaskT2 := by decide +kernel
public theorem cst16_off30_bytes : cst16_off30Atom.bytes = AsmCore.leBytes128 encShufMaskLo0 := by decide +kernel
public theorem cst16_off40_bytes : cst16_off40Atom.bytes = AsmCore.leBytes128 decMask2F := by decide +kernel
public theorem cst16_off50_bytes : cst16_off50Atom.bytes = AsmCore.leBytes128 encCmp25 := by decide +kernel
public theorem cst16_off60_bytes : cst16_off60Atom.bytes = AsmCore.leBytes128 decLutRoll := by decide +kernel
public theorem cst16_off70_bytes : cst16_off70Atom.bytes = AsmCore.leBytes128 encSub51 := by decide +kernel
public theorem cst16_off80_bytes : cst16_off80Atom.bytes = AsmCore.leBytes128 decMul2 := by decide +kernel
public theorem cst16_off90_bytes : cst16_off90Atom.bytes = AsmCore.leBytes128 decLutLo := by decide +kernel
public theorem cst16_offa0_bytes : cst16_offa0Atom.bytes = AsmCore.leBytes128 encTranslateLut := by decide +kernel
public theorem cst16_offb0_bytes : cst16_offb0Atom.bytes = AsmCore.leBytes128 encMulHiMask := by decide +kernel
public theorem cst16_offc0_bytes : cst16_offc0Atom.bytes = AsmCore.leBytes128 encMaskT0 := by decide +kernel
public theorem cst16_offd0_bytes : cst16_offd0Atom.bytes = AsmCore.leBytes128 decShufMask := by decide +kernel
public theorem cst16_offe0_bytes : cst16_offe0Atom.bytes = AsmCore.leBytes128 decMaskHiElf := by decide +kernel
public theorem cst16_offf0_bytes : cst16_offf0Atom.bytes = AsmCore.leBytes128 decMul1 := by decide +kernel
public theorem cst16_off100_bytes : cst16_off100Atom.bytes = AsmCore.leBytes128 encMulLoMask := by decide +kernel

public theorem cst16_off0_word128 : AsmCore.word128OfBytesLE cst16_off0Atom.bytes 0 = decLutHi := by rw [cst16_off0_bytes]; exact word128_leBytes128 _
public theorem cst16_off10_word128 : AsmCore.word128OfBytesLE cst16_off10Atom.bytes 0 = decMask0F := by rw [cst16_off10_bytes]; exact word128_leBytes128 _
public theorem cst16_off20_word128 : AsmCore.word128OfBytesLE cst16_off20Atom.bytes 0 = encMaskT2 := by rw [cst16_off20_bytes]; exact word128_leBytes128 _
public theorem cst16_off30_word128 : AsmCore.word128OfBytesLE cst16_off30Atom.bytes 0 = encShufMaskLo0 := by rw [cst16_off30_bytes]; exact word128_leBytes128 _
public theorem cst16_off40_word128 : AsmCore.word128OfBytesLE cst16_off40Atom.bytes 0 = decMask2F := by rw [cst16_off40_bytes]; exact word128_leBytes128 _
public theorem cst16_off50_word128 : AsmCore.word128OfBytesLE cst16_off50Atom.bytes 0 = encCmp25 := by rw [cst16_off50_bytes]; exact word128_leBytes128 _
public theorem cst16_off60_word128 : AsmCore.word128OfBytesLE cst16_off60Atom.bytes 0 = decLutRoll := by rw [cst16_off60_bytes]; exact word128_leBytes128 _
public theorem cst16_off70_word128 : AsmCore.word128OfBytesLE cst16_off70Atom.bytes 0 = encSub51 := by rw [cst16_off70_bytes]; exact word128_leBytes128 _
public theorem cst16_off80_word128 : AsmCore.word128OfBytesLE cst16_off80Atom.bytes 0 = decMul2 := by rw [cst16_off80_bytes]; exact word128_leBytes128 _
public theorem cst16_off90_word128 : AsmCore.word128OfBytesLE cst16_off90Atom.bytes 0 = decLutLo := by rw [cst16_off90_bytes]; exact word128_leBytes128 _
public theorem cst16_offa0_word128 : AsmCore.word128OfBytesLE cst16_offa0Atom.bytes 0 = encTranslateLut := by rw [cst16_offa0_bytes]; exact word128_leBytes128 _
public theorem cst16_offb0_word128 : AsmCore.word128OfBytesLE cst16_offb0Atom.bytes 0 = encMulHiMask := by rw [cst16_offb0_bytes]; exact word128_leBytes128 _
public theorem cst16_offc0_word128 : AsmCore.word128OfBytesLE cst16_offc0Atom.bytes 0 = encMaskT0 := by rw [cst16_offc0_bytes]; exact word128_leBytes128 _
public theorem cst16_offd0_word128 : AsmCore.word128OfBytesLE cst16_offd0Atom.bytes 0 = decShufMask := by rw [cst16_offd0_bytes]; exact word128_leBytes128 _
public theorem cst16_offe0_word128 : AsmCore.word128OfBytesLE cst16_offe0Atom.bytes 0 = decMaskHiElf := by rw [cst16_offe0_bytes]; exact word128_leBytes128 _
public theorem cst16_offf0_word128 : AsmCore.word128OfBytesLE cst16_offf0Atom.bytes 0 = decMul1 := by rw [cst16_offf0_bytes]; exact word128_leBytes128 _
public theorem cst16_off100_word128 : AsmCore.word128OfBytesLE cst16_off100Atom.bytes 0 = encMulLoMask := by rw [cst16_off100_bytes]; exact word128_leBytes128 _

public theorem cst16_off0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded (AsmCore.leBytes128 decLutHi) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off0_bytes
public theorem cst16_off10_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off10Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded (AsmCore.leBytes128 decMask0F) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off10_bytes
public theorem cst16_off20_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off20Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded (AsmCore.leBytes128 encMaskT2) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off20_bytes
public theorem cst16_off30_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off30Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (AsmCore.leBytes128 encShufMaskLo0) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off30_bytes
public theorem cst16_off40_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off40Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off40Atom.id) .discarded (AsmCore.leBytes128 decMask2F) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off40_bytes
public theorem cst16_off50_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off50Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (AsmCore.leBytes128 encCmp25) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off50_bytes
public theorem cst16_off60_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off60Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off60Atom.id) .discarded (AsmCore.leBytes128 decLutRoll) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off60_bytes
public theorem cst16_off70_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off70Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (AsmCore.leBytes128 encSub51) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off70_bytes
public theorem cst16_off80_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off80Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (AsmCore.leBytes128 decMul2) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off80_bytes
public theorem cst16_off90_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off90Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (AsmCore.leBytes128 decLutLo) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off90_bytes
public theorem cst16_offa0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_offa0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded (AsmCore.leBytes128 encTranslateLut) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_offa0_bytes
public theorem cst16_offb0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_offb0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_offb0Atom.id) .discarded (AsmCore.leBytes128 encMulHiMask) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_offb0_bytes
public theorem cst16_offc0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_offc0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_offc0Atom.id) .discarded (AsmCore.leBytes128 encMaskT0) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_offc0_bytes
public theorem cst16_offd0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_offd0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_offd0Atom.id) .discarded (AsmCore.leBytes128 decShufMask) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_offd0_bytes
public theorem cst16_offe0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_offe0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_offe0Atom.id) .discarded (AsmCore.leBytes128 decMaskHiElf) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_offe0_bytes
public theorem cst16_offf0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_offf0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_offf0Atom.id) .discarded (AsmCore.leBytes128 decMul1) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_offf0_bytes
public theorem cst16_off100_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst16_off100Atom pl ⊢ X86.ptsTo (pl.atomAddr cst16_off100Atom.id) .discarded (AsmCore.leBytes128 encMulLoMask) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst16_off100_bytes

/-! ## 3. AVX2 `.rodata.cst32` Constants (`avx2.o`) -/

public theorem cst32_off0_bytes : cst32_off0Atom.bytes = AsmCore.leBytes128 decLutHi ++ AsmCore.leBytes128 decLutHi := by decide +kernel
public theorem cst32_off20_bytes : cst32_off20Atom.bytes = AsmCore.leBytes128 decMask0F ++ AsmCore.leBytes128 decMask0F := by decide +kernel
public theorem cst32_off40_bytes : cst32_off40Atom.bytes = AsmCore.leBytes128 encMaskT0 ++ AsmCore.leBytes128 encMaskT0 := by decide +kernel
public theorem cst32_off60_bytes : cst32_off60Atom.bytes = AsmCore.leBytes128 decMaskHiElf ++ AsmCore.leBytes128 decMaskHiElf := by decide +kernel
public theorem cst32_off80_bytes : cst32_off80Atom.bytes = AsmCore.leBytes128 decLutLo ++ AsmCore.leBytes128 decLutLo := by decide +kernel
public theorem cst32_offa0_bytes : cst32_offa0Atom.bytes = AsmCore.leBytes128 decLutRoll ++ AsmCore.leBytes128 decLutRoll := by decide +kernel
public theorem cst32_offc0_bytes : cst32_offc0Atom.bytes = AsmCore.leBytes128 decMask2F ++ AsmCore.leBytes128 decMask2F := by decide +kernel
public theorem cst32_offe0_bytes : cst32_offe0Atom.bytes = AsmCore.leBytes128 decMul2 ++ AsmCore.leBytes128 decMul2 := by decide +kernel
public theorem cst32_off100_bytes : cst32_off100Atom.bytes = AsmCore.leBytes128 (avx2DecPackPermIdxElf.extractLsb' 0 128) ++ AsmCore.leBytes128 (avx2DecPackPermIdxElf.extractLsb' 128 128) := by decide +kernel
public theorem cst32_off120_bytes : cst32_off120Atom.bytes = AsmCore.leBytes128 encSub51 ++ AsmCore.leBytes128 encSub51 := by decide +kernel
public theorem cst32_off140_bytes : cst32_off140Atom.bytes = AsmCore.leBytes128 encMaskT2 ++ AsmCore.leBytes128 encMaskT2 := by decide +kernel
public theorem cst32_off160_bytes : cst32_off160Atom.bytes = AsmCore.leBytes128 encShufMaskLo0 ++ AsmCore.leBytes128 encShufMaskLo4 := by decide +kernel
public theorem cst32_off180_bytes : cst32_off180Atom.bytes = AsmCore.leBytes128 encCmp25 ++ AsmCore.leBytes128 encCmp25 := by decide +kernel
public theorem cst32_off1a0_bytes : cst32_off1a0Atom.bytes = AsmCore.leBytes128 decShufMaskAvx2Elf ++ AsmCore.leBytes128 decShufMaskAvx2Elf := by decide +kernel
public theorem cst32_off1c0_bytes : cst32_off1c0Atom.bytes = AsmCore.leBytes128 encShufMaskLo4 ++ AsmCore.leBytes128 encShufMaskLo0 := by decide +kernel
public theorem cst32_off1e0_bytes : cst32_off1e0Atom.bytes = AsmCore.leBytes128 decMul1 ++ AsmCore.leBytes128 decMul1 := by decide +kernel
public theorem cst32_off200_bytes : cst32_off200Atom.bytes = AsmCore.leBytes128 encMulHiMask ++ AsmCore.leBytes128 encMulHiMask := by decide +kernel
public theorem cst32_off220_bytes : cst32_off220Atom.bytes = AsmCore.leBytes128 encTranslateLut ++ AsmCore.leBytes128 encTranslateLut := by decide +kernel

public theorem cst32_off0_split : (AsmCore.word128OfBytesLE cst32_off0Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off0Atom.bytes 16) = (decLutHi, decLutHi) := by rw [cst32_off0_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off20_split : (AsmCore.word128OfBytesLE cst32_off20Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off20Atom.bytes 16) = (decMask0F, decMask0F) := by rw [cst32_off20_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off40_split : (AsmCore.word128OfBytesLE cst32_off40Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off40Atom.bytes 16) = (encMaskT0, encMaskT0) := by rw [cst32_off40_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off60_split : (AsmCore.word128OfBytesLE cst32_off60Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off60Atom.bytes 16) = (decMaskHiElf, decMaskHiElf) := by rw [cst32_off60_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off80_split : (AsmCore.word128OfBytesLE cst32_off80Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off80Atom.bytes 16) = (decLutLo, decLutLo) := by rw [cst32_off80_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_offa0_split : (AsmCore.word128OfBytesLE cst32_offa0Atom.bytes 0, AsmCore.word128OfBytesLE cst32_offa0Atom.bytes 16) = (decLutRoll, decLutRoll) := by rw [cst32_offa0_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_offc0_split : (AsmCore.word128OfBytesLE cst32_offc0Atom.bytes 0, AsmCore.word128OfBytesLE cst32_offc0Atom.bytes 16) = (decMask2F, decMask2F) := by rw [cst32_offc0_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_offe0_split : (AsmCore.word128OfBytesLE cst32_offe0Atom.bytes 0, AsmCore.word128OfBytesLE cst32_offe0Atom.bytes 16) = (decMul2, decMul2) := by rw [cst32_offe0_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off100_split : (AsmCore.word128OfBytesLE cst32_off100Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off100Atom.bytes 16) = (avx2DecPackPermIdxElf.extractLsb' 0 128, avx2DecPackPermIdxElf.extractLsb' 128 128) := by rw [cst32_off100_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off120_split : (AsmCore.word128OfBytesLE cst32_off120Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off120Atom.bytes 16) = (encSub51, encSub51) := by rw [cst32_off120_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off140_split : (AsmCore.word128OfBytesLE cst32_off140Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off140Atom.bytes 16) = (encMaskT2, encMaskT2) := by rw [cst32_off140_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off160_split : (AsmCore.word128OfBytesLE cst32_off160Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off160Atom.bytes 16) = (encShufMaskLo0, encShufMaskLo4) := by rw [cst32_off160_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off180_split : (AsmCore.word128OfBytesLE cst32_off180Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off180Atom.bytes 16) = (encCmp25, encCmp25) := by rw [cst32_off180_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off1a0_split : (AsmCore.word128OfBytesLE cst32_off1a0Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off1a0Atom.bytes 16) = (decShufMaskAvx2Elf, decShufMaskAvx2Elf) := by rw [cst32_off1a0_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off1c0_split : (AsmCore.word128OfBytesLE cst32_off1c0Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off1c0Atom.bytes 16) = (encShufMaskLo4, encShufMaskLo0) := by rw [cst32_off1c0_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off1e0_split : (AsmCore.word128OfBytesLE cst32_off1e0Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off1e0Atom.bytes 16) = (decMul1, decMul1) := by rw [cst32_off1e0_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off200_split : (AsmCore.word128OfBytesLE cst32_off200Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off200Atom.bytes 16) = (encMulHiMask, encMulHiMask) := by rw [cst32_off200_bytes]; exact word128_leBytes128_pair _ _
public theorem cst32_off220_split : (AsmCore.word128OfBytesLE cst32_off220Atom.bytes 0, AsmCore.word128OfBytesLE cst32_off220Atom.bytes 16) = (encTranslateLut, encTranslateLut) := by rw [cst32_off220_bytes]; exact word128_leBytes128_pair _ _

public theorem cst32_off100_ymm256 : AsmCore.word128OfBytesLE cst32_off100Atom.bytes 16 ++ AsmCore.word128OfBytesLE cst32_off100Atom.bytes 0 = avx2DecPackPermIdxElf := by decide +kernel

public theorem cst32_off0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off0Atom.id) .discarded (AsmCore.leBytes128 decLutHi) ∗ X86.ptsTo (pl.atomAddr cst32_off0Atom.id + 16#64) .discarded (AsmCore.leBytes128 decLutHi) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off0_bytes
public theorem cst32_off20_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off20Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off20Atom.id) .discarded (AsmCore.leBytes128 decMask0F) ∗ X86.ptsTo (pl.atomAddr cst32_off20Atom.id + 16#64) .discarded (AsmCore.leBytes128 decMask0F) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off20_bytes
public theorem cst32_off40_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off40Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off40Atom.id) .discarded (AsmCore.leBytes128 encMaskT0) ∗ X86.ptsTo (pl.atomAddr cst32_off40Atom.id + 16#64) .discarded (AsmCore.leBytes128 encMaskT0) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off40_bytes
public theorem cst32_off60_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off60Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off60Atom.id) .discarded (AsmCore.leBytes128 decMaskHiElf) ∗ X86.ptsTo (pl.atomAddr cst32_off60Atom.id + 16#64) .discarded (AsmCore.leBytes128 decMaskHiElf) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off60_bytes
public theorem cst32_off80_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off80Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off80Atom.id) .discarded (AsmCore.leBytes128 decLutLo) ∗ X86.ptsTo (pl.atomAddr cst32_off80Atom.id + 16#64) .discarded (AsmCore.leBytes128 decLutLo) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off80_bytes
public theorem cst32_offa0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_offa0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_offa0Atom.id) .discarded (AsmCore.leBytes128 decLutRoll) ∗ X86.ptsTo (pl.atomAddr cst32_offa0Atom.id + 16#64) .discarded (AsmCore.leBytes128 decLutRoll) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_offa0_bytes
public theorem cst32_offc0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_offc0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_offc0Atom.id) .discarded (AsmCore.leBytes128 decMask2F) ∗ X86.ptsTo (pl.atomAddr cst32_offc0Atom.id + 16#64) .discarded (AsmCore.leBytes128 decMask2F) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_offc0_bytes
public theorem cst32_offe0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_offe0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_offe0Atom.id) .discarded (AsmCore.leBytes128 decMul2) ∗ X86.ptsTo (pl.atomAddr cst32_offe0Atom.id + 16#64) .discarded (AsmCore.leBytes128 decMul2) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_offe0_bytes
public theorem cst32_off100_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off100Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off100Atom.id) .discarded (AsmCore.leBytes128 (avx2DecPackPermIdxElf.extractLsb' 0 128)) ∗ X86.ptsTo (pl.atomAddr cst32_off100Atom.id + 16#64) .discarded (AsmCore.leBytes128 (avx2DecPackPermIdxElf.extractLsb' 128 128)) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off100_bytes
public theorem cst32_off120_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off120Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off120Atom.id) .discarded (AsmCore.leBytes128 encSub51) ∗ X86.ptsTo (pl.atomAddr cst32_off120Atom.id + 16#64) .discarded (AsmCore.leBytes128 encSub51) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off120_bytes
public theorem cst32_off140_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off140Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off140Atom.id) .discarded (AsmCore.leBytes128 encMaskT2) ∗ X86.ptsTo (pl.atomAddr cst32_off140Atom.id + 16#64) .discarded (AsmCore.leBytes128 encMaskT2) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off140_bytes
public theorem cst32_off160_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off160Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off160Atom.id) .discarded (AsmCore.leBytes128 encShufMaskLo0) ∗ X86.ptsTo (pl.atomAddr cst32_off160Atom.id + 16#64) .discarded (AsmCore.leBytes128 encShufMaskLo4) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off160_bytes
public theorem cst32_off180_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off180Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off180Atom.id) .discarded (AsmCore.leBytes128 encCmp25) ∗ X86.ptsTo (pl.atomAddr cst32_off180Atom.id + 16#64) .discarded (AsmCore.leBytes128 encCmp25) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off180_bytes
public theorem cst32_off1a0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off1a0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off1a0Atom.id) .discarded (AsmCore.leBytes128 decShufMaskAvx2Elf) ∗ X86.ptsTo (pl.atomAddr cst32_off1a0Atom.id + 16#64) .discarded (AsmCore.leBytes128 decShufMaskAvx2Elf) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off1a0_bytes
public theorem cst32_off1c0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off1c0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off1c0Atom.id) .discarded (AsmCore.leBytes128 encShufMaskLo4) ∗ X86.ptsTo (pl.atomAddr cst32_off1c0Atom.id + 16#64) .discarded (AsmCore.leBytes128 encShufMaskLo0) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off1c0_bytes
public theorem cst32_off1e0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off1e0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off1e0Atom.id) .discarded (AsmCore.leBytes128 decMul1) ∗ X86.ptsTo (pl.atomAddr cst32_off1e0Atom.id + 16#64) .discarded (AsmCore.leBytes128 decMul1) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off1e0_bytes
public theorem cst32_off200_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off200Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off200Atom.id) .discarded (AsmCore.leBytes128 encMulHiMask) ∗ X86.ptsTo (pl.atomAddr cst32_off200Atom.id + 16#64) .discarded (AsmCore.leBytes128 encMulHiMask) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off200_bytes
public theorem cst32_off220_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst32_off220Atom pl ⊢ X86.ptsTo (pl.atomAddr cst32_off220Atom.id) .discarded (AsmCore.leBytes128 encTranslateLut) ∗ X86.ptsTo (pl.atomAddr cst32_off220Atom.id + 16#64) .discarded (AsmCore.leBytes128 encTranslateLut) := rodata32_ptsTo_split _ pl _ _ rfl rfl cst32_off220_bytes

/-! ## 4. AVX2 `.rodata.cst4` & `.rodata` Broadcast Constants (`avx2.o`) -/

public theorem cst4_off0_bytes : cst4_off0Atom.bytes = AsmCore.leBytes32 0x04000040#32 := by decide +kernel
public theorem cst4_off4_bytes : cst4_off4Atom.bytes = AsmCore.leBytes32 0x003f03f0#32 := by decide +kernel
public theorem cst4_off8_bytes : cst4_off8Atom.bytes = AsmCore.leBytes32 0x0fc0fc00#32 := by decide +kernel
public theorem cst4_offc_bytes : cst4_offcAtom.bytes = AsmCore.leBytes32 0x0f2f2f2f#32 := by decide +kernel
public theorem cst4_off10_bytes : cst4_off10Atom.bytes = AsmCore.leBytes32 0x00011000#32 := by decide +kernel

public theorem cst4_off0_broadcast : X86.packLanes 32 (fun _ => AsmCore.word32OfBytesLE cst4_off0Atom.bytes 0) 4 0#128 = encMulHiMask := by decide +kernel
public theorem cst4_off4_broadcast : X86.packLanes 32 (fun _ => AsmCore.word32OfBytesLE cst4_off4Atom.bytes 0) 4 0#128 = encMaskT2 := by decide +kernel
public theorem cst4_off8_broadcast : X86.packLanes 32 (fun _ => AsmCore.word32OfBytesLE cst4_off8Atom.bytes 0) 4 0#128 = encMaskT0 := by decide +kernel
public theorem cst4_offc_broadcast : X86.packLanes 32 (fun _ => AsmCore.word32OfBytesLE cst4_offcAtom.bytes 0) 4 0#128 = decMaskHiElf := by decide +kernel
public theorem cst4_off10_broadcast : X86.packLanes 32 (fun _ => AsmCore.word32OfBytesLE cst4_off10Atom.bytes 0) 4 0#128 = decMul2 := by decide +kernel

public theorem cst4_off0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst4_off0Atom pl ⊢ X86.ptsTo (pl.atomAddr cst4_off0Atom.id) .discarded (AsmCore.leBytes32 0x04000040#32) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst4_off0_bytes
public theorem cst4_off4_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst4_off4Atom pl ⊢ X86.ptsTo (pl.atomAddr cst4_off4Atom.id) .discarded (AsmCore.leBytes32 0x003f03f0#32) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst4_off4_bytes
public theorem cst4_off8_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst4_off8Atom pl ⊢ X86.ptsTo (pl.atomAddr cst4_off8Atom.id) .discarded (AsmCore.leBytes32 0x0fc0fc00#32) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst4_off8_bytes
public theorem cst4_offc_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst4_offcAtom pl ⊢ X86.ptsTo (pl.atomAddr cst4_offcAtom.id) .discarded (AsmCore.leBytes32 0x0f2f2f2f#32) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst4_offc_bytes
public theorem cst4_off10_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cst4_off10Atom pl ⊢ X86.ptsTo (pl.atomAddr cst4_off10Atom.id) .discarded (AsmCore.leBytes32 0x00011000#32) := rodata_ptsTo_of_eq _ pl _ rfl rfl cst4_off10_bytes

public theorem avx2_rodata_s3_bytes : avx2_rodata_s3Atom.bytes = [0x33#8, 0x19#8, 0x0f#8, 0x2f#8, 0x40#8, 0x01#8] := rfl
public theorem avx2_rodata_s3_off0_broadcast : X86.packLanes 8 (fun _ => avx2_rodata_s3Atom.bytes.getD 0 0#8) 16 0#128 = encSub51 := by decide +kernel
public theorem avx2_rodata_s3_off1_broadcast : X86.packLanes 8 (fun _ => avx2_rodata_s3Atom.bytes.getD 1 0#8) 16 0#128 = encCmp25 := by decide +kernel
public theorem avx2_rodata_s3_off2_broadcast : X86.packLanes 8 (fun _ => avx2_rodata_s3Atom.bytes.getD 2 0#8) 16 0#128 = decMask0F := by decide +kernel
public theorem avx2_rodata_s3_off3_broadcast : X86.packLanes 8 (fun _ => avx2_rodata_s3Atom.bytes.getD 3 0#8) 16 0#128 = decMask2F := by decide +kernel
public theorem avx2_rodata_s3_off4_broadcast : X86.packLanes 16 (fun _ => AsmCore.word16OfBytesLE avx2_rodata_s3Atom.bytes 4) 8 0#128 = decMul1 := by decide +kernel

public theorem avx2_rodata_s3_ptsTo (pl : LinkPlacement) : RODataAtomLoaded avx2_rodata_s3Atom pl ⊢ X86.ptsTo (pl.atomAddr avx2_rodata_s3Atom.id) .discarded [0x33#8, 0x19#8, 0x0f#8, 0x2f#8, 0x40#8, 0x01#8] := rodata_ptsTo_of_eq _ pl _ rfl rfl avx2_rodata_s3_bytes
public theorem avx2_rodata_s3_off0_ptsTo (pl : LinkPlacement) : RODataAtomLoaded avx2_rodata_s3Atom pl ⊢ X86.ptsTo (pl.atomAddr avx2_rodata_s3Atom.id + 0#64) .discarded [0x33#8] := roDataAtomLoaded_extract_slice (off := 0) (len := 1) (by decide) rfl rfl
public theorem avx2_rodata_s3_off1_ptsTo (pl : LinkPlacement) : RODataAtomLoaded avx2_rodata_s3Atom pl ⊢ X86.ptsTo (pl.atomAddr avx2_rodata_s3Atom.id + 1#64) .discarded [0x19#8] := roDataAtomLoaded_extract_slice (off := 1) (len := 1) (by decide) rfl rfl
public theorem avx2_rodata_s3_off2_ptsTo (pl : LinkPlacement) : RODataAtomLoaded avx2_rodata_s3Atom pl ⊢ X86.ptsTo (pl.atomAddr avx2_rodata_s3Atom.id + 2#64) .discarded [0x0f#8] := roDataAtomLoaded_extract_slice (off := 2) (len := 1) (by decide) rfl rfl
public theorem avx2_rodata_s3_off3_ptsTo (pl : LinkPlacement) : RODataAtomLoaded avx2_rodata_s3Atom pl ⊢ X86.ptsTo (pl.atomAddr avx2_rodata_s3Atom.id + 3#64) .discarded [0x2f#8] := roDataAtomLoaded_extract_slice (off := 3) (len := 1) (by decide) rfl rfl
public theorem avx2_rodata_s3_off4_ptsTo (pl : LinkPlacement) : RODataAtomLoaded avx2_rodata_s3Atom pl ⊢ X86.ptsTo (pl.atomAddr avx2_rodata_s3Atom.id + 4#64) .discarded (AsmCore.leBytes16 0x0140#16) := roDataAtomLoaded_extract_slice (off := 4) (len := 2) (by decide) rfl rfl

/-! ## 5. Decoder Switch Jump Tables (`generic.o`, `ssse3.o`, `avx2.o`) -/

private theorem absDataRelocWidth_x86_abs64 :
    absDataRelocWidthFor x86RelocArch X86.Obj.RelocKind.abs64 = some 8 := rfl

private theorem realizeDataRelocChunk_x86_abs64 (pl : LinkPlacement) (off : Nat)
    (fnId : AtomId) (addend : Int) :
    realizeDataRelocChunkFor x86RelocArch pl
      { offset := off, kind := X86.Obj.RelocKind.abs64, target := .atom fnId 0, addend := addend } =
      AsmCore.leBytes64 (pl.atomAddr fnId + BitVec.ofInt 64 addend) := by
  simp only [realizeDataRelocChunkFor, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  simp [AsmCore.leBytes64]

public theorem jumpTable4_word64 (a0 a1 a2 a3 : BitVec 64) (i : Nat) (hi : i < 4) :
    AsmCore.word64OfBytesLE
      (AsmCore.leBytes64 a0 ++ AsmCore.leBytes64 a1 ++ AsmCore.leBytes64 a2 ++ AsmCore.leBytes64 a3)
      (8 * i) = match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3 := by
  have h8 : ∀ (v : BitVec 64) (bs : List (BitVec 8)) (k : Nat),
      AsmCore.word64OfBytesLE (AsmCore.leBytes64 v ++ bs) (8 + k) = AsmCore.word64OfBytesLE bs k := by
    intro v bs k
    have h := word64OfBytesLE_append_right (AsmCore.leBytes64 v) bs k
    simpa [AsmCore.leBytes64] using h
  match i with
  | 0 => simp [List.append_assoc, word64_leBytes64_append]
  | 1 =>
      rw [List.append_assoc, List.append_assoc]
      exact Eq.trans (h8 a0 _ 0) (word64_leBytes64_append a1 _)
  | 2 =>
      rw [List.append_assoc, List.append_assoc]
      exact Eq.trans (h8 a0 _ 8) (Eq.trans (h8 a1 _ 0) (word64_leBytes64_append a2 _))
  | 3 =>
      rw [List.append_assoc, List.append_assoc]
      have h3 := word64_leBytes64_append a3 []
      rw [List.append_nil] at h3
      exact Eq.trans (h8 a0 _ 16) (Eq.trans (h8 a1 _ 8) (Eq.trans (h8 a2 _ 0) h3))
  | _ + 4 => omega

private theorem jumpTable4_ptsTo (atom : ObjDataAtom) (pl : LinkPlacement) (bs : List (BitVec 8))
    (hok : checkRODataRelocsFor x86RelocArch atom = true)
    (hreal : realizeRODataBytesFor x86RelocArch atom pl = bs) :
    RODataAtomLoaded atom pl ⊢ X86.ptsTo (pl.atomAddr atom.id) .discarded bs := by
  have h := roDataAtomLoadedG_realizes_bytes (L := instIpmLogicX86) x86RelocArch atom pl hok
  rw [hreal] at h; exact h

public theorem generic_decode_plain_jumpTable_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded generic_base64_stream_decode_plainAtom pl ⊢
      X86.ptsTo (pl.atomAddr generic_base64_stream_decode_plainAtom.id) .discarded
        (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 95#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 137#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 121#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_plainAtomId + 129#64)) :=
  jumpTable4_ptsTo _ pl _ (by decide) (by
    simp only [realizeRODataBytesFor, generic_base64_stream_decode_plainAtom, roDataChunksFor,
      absDataRelocWidth_x86_abs64, realizeDataRelocChunk_x86_abs64, Option.getD_some, List.append_assoc]; rfl)

public theorem ssse3_decode_ssse3_jumpTable_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded ssse3_base64_stream_decode_ssse3Atom pl ⊢
      X86.ptsTo (pl.atomAddr ssse3_base64_stream_decode_ssse3Atom.id) .discarded
        (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_ssse3AtomId + 95#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_ssse3AtomId + 156#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_ssse3AtomId + 140#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_ssse3AtomId + 148#64)) :=
  jumpTable4_ptsTo _ pl _ (by decide) (by
    simp only [realizeRODataBytesFor, ssse3_base64_stream_decode_ssse3Atom, roDataChunksFor,
      absDataRelocWidth_x86_abs64, realizeDataRelocChunk_x86_abs64, Option.getD_some, List.append_assoc]; rfl)

public theorem avx2_decode_avx2_jumpTable_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded avx2_base64_stream_decode_avx2Atom pl ⊢
      X86.ptsTo (pl.atomAddr avx2_base64_stream_decode_avx2Atom.id) .discarded
        (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_avx2AtomId + 95#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_avx2AtomId + 156#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_avx2AtomId + 140#64) ++
         AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_avx2AtomId + 148#64)) :=
  jumpTable4_ptsTo _ pl _ (by decide) (by
    simp only [realizeRODataBytesFor, avx2_base64_stream_decode_avx2Atom, roDataChunksFor,
      absDataRelocWidth_x86_abs64, realizeDataRelocChunk_x86_abs64, Option.getD_some, List.append_assoc]; rfl)

end CaseStudies.Base64SimdX86.Proofs.DataTables
