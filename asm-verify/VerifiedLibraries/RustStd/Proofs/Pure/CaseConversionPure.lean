/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure Models for `core::unicode::unicode_data::conversions` & Case Iterators

ISA-free mathematical specification of Rust `libcore` Unicode case conversions
(`conversions::{lookup, to_upper, to_lower}`) and the shared 3-scalar case iterator
(`core::char::{ToUppercase, ToLowercase, ToTitlecase}::next`):

1. `asciiUpperBv32` / `asciiLowerBv32` — machine `u32` ASCII case folds.
2. `RangeEntry`, `SpecialEntry`, `PlaneTable` — byte-level encoding/decoding (`encodeRanges`,
   `decodeRangeBytes`, `encodeSpecials`, `decodeSpecialBytes`), well-formedness validators
   (`validRanges`, `validSpecials`, `validPlaneTable`), and declarative `List.find?` lookup
   semantics (`lookupPlane`, `lookupTables`, `toUpperMapped`, `toLowerMapped`).
3. Binary-search equivalence lemmas (`bsearch_inv_init`, `bsearch_inv_step`,
   `ranges_find?_of_bsearch`, `specials_find?_of_bsearch`) connecting Rust's branchless
   `slice::partition_point` loop directly to `List.find?`.
4. `CaseIterState` — pure 28-byte `[start, stop)` iterator state over `[char; 3]`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Pure

open AtomSep.Pure

public section

/-! ## 1. ASCII Case Folds -/

/-- Machine `u32` ASCII lowercase fold (`'A'..'Z'` → `'a'..'z'`). -/
@[expose] def asciiLowerBv32 (w : BitVec 32) : BitVec 32 :=
  if decide (w - 65#32 < 26#32) = true then w ||| 0x20#32 else w

/-- Machine `u32` ASCII uppercase fold (`'a'..'z'` → `'A'..'Z'`). -/
@[expose] def asciiUpperBv32 (w : BitVec 32) : BitVec 32 :=
  if decide (w - 97#32 < 26#32) = true then w &&& 0x5f#32 else w

theorem asciiLowerBv32_eq (w : BitVec 32) :
    asciiLowerBv32 w =
      if 65 ≤ w.toNat ∧ w.toNat ≤ 90 then BitVec.ofNat 32 (w.toNat + 32) else w := by
  unfold asciiLowerBv32
  have hiff : (w - 65#32 < 26#32) ↔ (65 ≤ w.toNat ∧ w.toNat ≤ 90) := by
    simp only [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hw := w.isLt
    omega
  by_cases h : 65 ≤ w.toNat ∧ w.toNat ≤ 90
  · have hlt : w - 65#32 < 26#32 := hiff.mpr h
    simp only [hlt, decide_true, ↓reduceIte, h, and_self]
    have hfin : ∀ k : Fin 26,
        (BitVec.ofNat 32 (65 + k.val) ||| 0x20#32) = BitVec.ofNat 32 (65 + k.val + 32) := by
      decide
    have hw : w = BitVec.ofNat 32 (65 + (w.toNat - 65)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    have hk := hfin ⟨w.toNat - 65, by omega⟩
    have hadd : 65 + (w.toNat - 65) + 32 = w.toNat + 32 := by omega
    conv => lhs; rw [hw]
    rw [hk, hadd]
  · have hnot : ¬(w - 65#32 < 26#32) := fun hc => h (hiff.mp hc)
    simp [hnot, h]

theorem asciiUpperBv32_eq (w : BitVec 32) :
    asciiUpperBv32 w =
      if 97 ≤ w.toNat ∧ w.toNat ≤ 122 then BitVec.ofNat 32 (w.toNat - 32) else w := by
  unfold asciiUpperBv32
  have hiff : (w - 97#32 < 26#32) ↔ (97 ≤ w.toNat ∧ w.toNat ≤ 122) := by
    simp only [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hw := w.isLt
    omega
  by_cases h : 97 ≤ w.toNat ∧ w.toNat ≤ 122
  · have hlt : w - 97#32 < 26#32 := hiff.mpr h
    simp only [hlt, decide_true, ↓reduceIte, h, and_self]
    have hfin : ∀ k : Fin 26,
        (BitVec.ofNat 32 (97 + k.val) &&& 0x5f#32) = BitVec.ofNat 32 (97 + k.val - 32) := by
      decide
    have hw : w = BitVec.ofNat 32 (97 + (w.toNat - 97)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    have hk := hfin ⟨w.toNat - 97, by omega⟩
    have hsub : 97 + (w.toNat - 97) - 32 = w.toNat - 32 := by omega
    conv => lhs; rw [hw]
    rw [hk, hsub]
  · have hnot : ¬(w - 97#32 < 26#32) := fun hc => h (hiff.mp hc)
    simp [hnot, h]

/-! ## 2. Plane-Table Structures & Byte Encoding/Decoding -/

/-- One 6-byte packed range entry in `core::unicode::unicode_data::conversions` (`align 2`). -/
structure RangeEntry where
  start : BitVec 16
  len : BitVec 8
  parityMask : BitVec 8
  delta : BitVec 16
  deriving DecidableEq, Repr

/-- One 8-byte packed special (multi-scalar or non-delta) entry (`align 2`). -/
structure SpecialEntry where
  key : BitVec 16
  mapped0 : BitVec 16
  mapped1 : BitVec 16
  mapped2 : BitVec 16
  deriving DecidableEq, Repr

/-- One Unicode plane's conversion tables (`(ranges, specials)`). -/
structure PlaneTable where
  ranges : List RangeEntry
  specials : List SpecialEntry
  deriving DecidableEq, Repr

/-- Encode a `RangeEntry` to its 6 little-endian bytes. -/
@[expose] def RangeEntry.encode (r : RangeEntry) : List (BitVec 8) :=
  AsmCore.leBytes16 r.start ++ [r.len, r.parityMask] ++ AsmCore.leBytes16 r.delta

/-- Encode a `SpecialEntry` to its 8 little-endian bytes. -/
@[expose] def SpecialEntry.encode (s : SpecialEntry) : List (BitVec 8) :=
  AsmCore.leBytes16 s.key ++ AsmCore.leBytes16 s.mapped0 ++
  AsmCore.leBytes16 s.mapped1 ++ AsmCore.leBytes16 s.mapped2

/-- Encode a list of `RangeEntry` records to contiguous bytes. -/
@[expose] def encodeRanges (rs : List RangeEntry) : List (BitVec 8) :=
  rs.flatMap RangeEntry.encode

/-- Encode a list of `SpecialEntry` records to contiguous bytes. -/
@[expose] def encodeSpecials (ss : List SpecialEntry) : List (BitVec 8) :=
  ss.flatMap SpecialEntry.encode

/-- Pack two little-endian bytes into a `BitVec 16`. -/
@[expose] def packU16LE (b0 b1 : BitVec 8) : BitVec 16 :=
  b1 ++ b0

/-- Decode a 6-byte-stride `.rodata` slice into `RangeEntry` records. -/
@[expose] def decodeRangeBytes : List (BitVec 8) → List RangeEntry
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
    { start := packU16LE b0 b1
      len := b2
      parityMask := b3
      delta := packU16LE b4 b5 } :: decodeRangeBytes rest
  | _ => []

/-- Decode an 8-byte-stride `.rodata` slice into `SpecialEntry` records. -/
@[expose] def decodeSpecialBytes : List (BitVec 8) → List SpecialEntry
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    { key := packU16LE b0 b1
      mapped0 := packU16LE b2 b3
      mapped1 := packU16LE b4 b5
      mapped2 := packU16LE b6 b7 } :: decodeSpecialBytes rest
  | _ => []

/-- Decode one Unicode plane's `(ranges, specials)` from raw `.rodata` slices. -/
@[expose] def decodePlaneTable (rangeBytes specialBytes : List (BitVec 8)) : PlaneTable :=
  { ranges := decodeRangeBytes rangeBytes
    specials := decodeSpecialBytes specialBytes }

theorem leBytes16_packU16LE (b0 b1 : BitVec 8) :
    AsmCore.leBytes16 (packU16LE b0 b1) = [b0, b1] := by
  simp only [AsmCore.leBytes16, packU16LE, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append]; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]; simp [show ¬(8 + i < 8) by omega]

theorem RangeEntry.encode_length (r : RangeEntry) : r.encode.length = 6 := by
  simp [RangeEntry.encode]

theorem SpecialEntry.encode_length (s : SpecialEntry) : s.encode.length = 8 := by
  simp [SpecialEntry.encode]

theorem encodeRanges_nil : encodeRanges [] = [] := rfl

theorem encodeRanges_cons (r : RangeEntry) (rs : List RangeEntry) :
    encodeRanges (r :: rs) = r.encode ++ encodeRanges rs := rfl

theorem encodeSpecials_nil : encodeSpecials [] = [] := rfl

theorem encodeSpecials_cons (s : SpecialEntry) (ss : List SpecialEntry) :
    encodeSpecials (s :: ss) = s.encode ++ encodeSpecials ss := rfl

theorem encodeRanges_length (rs : List RangeEntry) :
    (encodeRanges rs).length = 6 * rs.length := by
  induction rs with
  | nil => simp [encodeRanges]
  | cons r rs ih =>
    simp only [encodeRanges_cons, List.length_append, RangeEntry.encode_length, ih,
      List.length_cons]
    omega

theorem encodeSpecials_length (ss : List SpecialEntry) :
    (encodeSpecials ss).length = 8 * ss.length := by
  induction ss with
  | nil => simp [encodeSpecials]
  | cons s ss ih =>
    simp only [encodeSpecials_cons, List.length_append, SpecialEntry.encode_length, ih,
      List.length_cons]
    omega

theorem decodeRangeBytes_length (bs : List (BitVec 8)) :
    (decodeRangeBytes bs).length = bs.length / 6 := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
    simp only [decodeRangeBytes, List.length_cons, decodeRangeBytes_length rest]
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
    simp [decodeRangeBytes]

theorem decodeSpecialBytes_length (bs : List (BitVec 8)) :
    (decodeSpecialBytes bs).length = bs.length / 8 := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    simp only [decodeSpecialBytes, List.length_cons, decodeSpecialBytes_length rest]
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
    simp [decodeSpecialBytes]

theorem encodeRanges_decodeRangeBytes {bs : List (BitVec 8)} (h : bs.length % 6 = 0) :
    encodeRanges (decodeRangeBytes bs) = bs := by
  match bs with
  | [] => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
    have hrest : rest.length % 6 = 0 := by simp at h; omega
    simp only [decodeRangeBytes, encodeRanges_cons, RangeEntry.encode, leBytes16_packU16LE,
      List.cons_append, List.nil_append, encodeRanges_decodeRangeBytes hrest]
  | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
    simp at h

theorem encodeSpecials_decodeSpecialBytes {bs : List (BitVec 8)} (h : bs.length % 8 = 0) :
    encodeSpecials (decodeSpecialBytes bs) = bs := by
  match bs with
  | [] => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    have hrest : rest.length % 8 = 0 := by simp at h; omega
    simp only [decodeSpecialBytes, encodeSpecials_cons, SpecialEntry.encode, leBytes16_packU16LE,
      List.cons_append, List.nil_append, encodeSpecials_decodeSpecialBytes hrest]
  | [_] | [_, _] | [_, _, _] | [_, _, _, _]
  | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
    simp at h

/-! ### Indexed Field Reads from `encodeRanges` and `encodeSpecials` -/

theorem readSlice_encodeRanges_entry (rs : List RangeEntry) (i : Nat) (hi : i < rs.length) :
    readSlice (encodeRanges rs) (6 * i) 6 = rs[i].encode := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, encodeRanges_cons, List.getElem_cons_zero]
      rw [readSlice_append_left (by simp [RangeEntry.encode_length]),
        readSlice_zero_exact r.encode_length]
    | succ i' =>
      simp only [encodeRanges_cons, List.getElem_cons_succ]
      rw [readSlice_append_right (by simp [RangeEntry.encode_length]; omega)]
      have hsub : 6 * (i' + 1) - r.encode.length = 6 * i' := by
        rw [RangeEntry.encode_length]; omega
      rw [hsub]
      exact ih i' (by simpa using hi)

theorem readSlice_encodeSpecials_entry (ss : List SpecialEntry) (i : Nat) (hi : i < ss.length) :
    readSlice (encodeSpecials ss) (8 * i) 8 = ss[i].encode := by
  induction ss generalizing i with
  | nil => simp at hi
  | cons s ss ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, encodeSpecials_cons, List.getElem_cons_zero]
      rw [readSlice_append_left (by simp [SpecialEntry.encode_length]),
        readSlice_zero_exact s.encode_length]
    | succ i' =>
      simp only [encodeSpecials_cons, List.getElem_cons_succ]
      rw [readSlice_append_right (by simp [SpecialEntry.encode_length]; omega)]
      have hsub : 8 * (i' + 1) - s.encode.length = 8 * i' := by
        rw [SpecialEntry.encode_length]; omega
      rw [hsub]
      exact ih i' (by simpa using hi)

private theorem readSlice_sub_of_entry {bs entry : List (BitVec 8)} {base stride off len : Nat}
    (h : readSlice bs base stride = entry) (hb : off + len ≤ stride) :
    readSlice bs (base + off) len = readSlice entry off len := by
  rw [← h, readSlice_readSlice bs base stride off len hb]

theorem readSlice_encodeRanges_start (rs : List RangeEntry) (i : Nat) (hi : i < rs.length) :
    readSlice (encodeRanges rs) (6 * i) 2 = AsmCore.leBytes16 rs[i].start := by
  have h := readSlice_sub_of_entry (readSlice_encodeRanges_entry rs i hi) (off := 0) (len := 2) (by omega)
  rw [Nat.add_zero] at h
  rw [h, RangeEntry.encode, List.append_assoc,
    readSlice_append_left (by simp), readSlice_zero_exact (by simp)]

theorem readSlice_encodeRanges_len (rs : List RangeEntry) (i : Nat) (hi : i < rs.length) :
    readSlice (encodeRanges rs) (6 * i + 2) 1 = [rs[i].len] := by
  have h := readSlice_sub_of_entry (readSlice_encodeRanges_entry rs i hi) (off := 2) (len := 1) (by omega)
  rw [h, RangeEntry.encode, List.append_assoc,
    readSlice_append_right (by simp),
    show 2 - (AsmCore.leBytes16 rs[i].start).length = 0 by simp,
    readSlice_eq_drop_take]
  simp

theorem readSlice_encodeRanges_parityMask (rs : List RangeEntry) (i : Nat) (hi : i < rs.length) :
    readSlice (encodeRanges rs) (6 * i + 3) 1 = [rs[i].parityMask] := by
  have h := readSlice_sub_of_entry (readSlice_encodeRanges_entry rs i hi) (off := 3) (len := 1) (by omega)
  rw [h, RangeEntry.encode, List.append_assoc,
    readSlice_append_right (by simp),
    show 3 - (AsmCore.leBytes16 rs[i].start).length = 1 by simp,
    readSlice_eq_drop_take]
  simp

theorem readSlice_encodeRanges_delta (rs : List RangeEntry) (i : Nat) (hi : i < rs.length) :
    readSlice (encodeRanges rs) (6 * i + 4) 2 = AsmCore.leBytes16 rs[i].delta := by
  have h := readSlice_sub_of_entry (readSlice_encodeRanges_entry rs i hi) (off := 4) (len := 2) (by omega)
  rw [h, RangeEntry.encode,
    readSlice_append_right (by simp),
    show 4 - (AsmCore.leBytes16 rs[i].start ++ [rs[i].len, rs[i].parityMask]).length = 0 by simp,
    readSlice_zero_exact (by simp)]

theorem readSlice_encodeSpecials_key (ss : List SpecialEntry) (i : Nat) (hi : i < ss.length) :
    readSlice (encodeSpecials ss) (8 * i) 2 = AsmCore.leBytes16 ss[i].key := by
  have h := readSlice_sub_of_entry (readSlice_encodeSpecials_entry ss i hi) (off := 0) (len := 2) (by omega)
  rw [Nat.add_zero] at h
  rw [h, SpecialEntry.encode, List.append_assoc, List.append_assoc,
    readSlice_append_left (by simp), readSlice_zero_exact (by simp)]

theorem readSlice_encodeSpecials_m01 (ss : List SpecialEntry) (i : Nat) (hi : i < ss.length) :
    readSlice (encodeSpecials ss) (8 * i + 2) 4 =
      AsmCore.leBytes32 (ss[i].mapped1 ++ ss[i].mapped0) := by
  have h := readSlice_sub_of_entry (readSlice_encodeSpecials_entry ss i hi) (off := 2) (len := 4) (by omega)
  rw [h, SpecialEntry.encode, List.append_assoc, List.append_assoc,
    readSlice_append_right (by simp),
    show 2 - (AsmCore.leBytes16 ss[i].key).length = 0 by simp,
    ← List.append_assoc,
    readSlice_append_left (by simp),
    readSlice_zero_exact (by simp)]
  simp only [AsmCore.leBytes32, AsmCore.leBytes16, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append]; simp [show k < 16 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]; simp [show 8 + k < 16 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append]; simp [show ¬(16 + k < 16) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp [show ¬(24 + k < 16) by omega, show 24 + k - 16 = 8 + k by omega]

theorem readSlice_encodeSpecials_m2 (ss : List SpecialEntry) (i : Nat) (hi : i < ss.length) :
    readSlice (encodeSpecials ss) (8 * i + 6) 2 = AsmCore.leBytes16 ss[i].mapped2 := by
  have h := readSlice_sub_of_entry (readSlice_encodeSpecials_entry ss i hi) (off := 6) (len := 2) (by omega)
  rw [h, SpecialEntry.encode,
    readSlice_append_right (by simp),
    show 6 - (AsmCore.leBytes16 ss[i].key ++ AsmCore.leBytes16 ss[i].mapped0 ++
      AsmCore.leBytes16 ss[i].mapped1).length = 0 by simp,
    readSlice_zero_exact (by simp)]

/-! ## 3. Pure Unicode Case-Conversion Lookup Model -/

/-- Whether 16-bit plane offset `c16` matches range entry `r`. -/
@[expose] def RangeEntry.matches (r : RangeEntry) (c16 : BitVec 16) : Bool :=
  decide (r.start.toNat ≤ c16.toNat) &&
  decide (c16.toNat ≤ (r.start + BitVec.zeroExtend 16 r.len).toNat) &&
  decide (((r.start ^^^ c16) &&& BitVec.zeroExtend 16 r.parityMask).getLsbD 0 = false)

/-- Result triple produced when range entry `r` matches `c16` in plane `planeBit ∈ {0, 0x10000}`. -/
@[expose] def RangeEntry.apply (planeBit : BitVec 32) (r : RangeEntry) (c16 : BitVec 16) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  (planeBit ||| BitVec.zeroExtend 32 (r.delta + c16), 0#32, 0#32)

/-- Result triple produced when special entry `s` matches in plane `planeBit ∈ {0, 0x10000}`. -/
@[expose] def SpecialEntry.apply (planeBit : BitVec 32) (s : SpecialEntry) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  (planeBit ||| BitVec.zeroExtend 32 s.mapped0,
   planeBit ||| BitVec.zeroExtend 32 s.mapped1,
   planeBit ||| BitVec.zeroExtend 32 s.mapped2)

/-- Declarative lookup in a single Unicode plane table. -/
@[expose] def lookupPlane (planeBit : BitVec 32) (c : BitVec 32) (t : PlaneTable) :
    Option (BitVec 32 × BitVec 32 × BitVec 32) :=
  let c16 := c.truncate 16
  match t.ranges.find? (fun r => r.matches c16) with
  | some r => some (r.apply planeBit c16)
  | none =>
    match t.specials.find? (fun s => s.key == c16) with
    | some s => some (s.apply planeBit)
    | none => none

/-- Declarative 2-plane lookup matching `core::unicode::unicode_data::conversions::lookup`. -/
@[expose] def lookupTables (plane0 plane1 : PlaneTable) (c : BitVec 32) :
    Option (BitVec 32 × BitVec 32 × BitVec 32) :=
  if decide (c.toNat < 0x10000) then lookupPlane 0#32 c plane0
  else if decide (c.toNat < 0x20000) then lookupPlane 0x10000#32 c plane1
  else none

/-- Pure model of `core::unicode::unicode_data::conversions::to_upper`. -/
@[expose] def toUpperMapped (plane0 plane1 : PlaneTable) (c : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  if decide (c.toNat < 181) then (asciiUpperBv32 c, 0#32, 0#32)
  else (lookupTables plane0 plane1 c).getD (c, 0#32, 0#32)

/-- Pure model of `core::unicode::unicode_data::conversions::to_lower`. -/
@[expose] def toLowerMapped (plane0 plane1 : PlaneTable) (c : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  if decide (c.toNat < 192) then (asciiLowerBv32 c, 0#32, 0#32)
  else (lookupTables plane0 plane1 c).getD (c, 0#32, 0#32)

theorem toUpper_lt_181 (plane0 plane1 : PlaneTable) {c : BitVec 32} (hc : c.toNat < 181) :
    toUpperMapped plane0 plane1 c = (asciiUpperBv32 c, 0#32, 0#32) := by
  simp [toUpperMapped, hc]

theorem toLower_lt_192 (plane0 plane1 : PlaneTable) {c : BitVec 32} (hc : c.toNat < 192) :
    toLowerMapped plane0 plane1 c = (asciiLowerBv32 c, 0#32, 0#32) := by
  simp [toLowerMapped, hc]

theorem lookupTables_eq_plane (plane0 plane1 : PlaneTable) {c : BitVec 32}
    (hLt : c.toNat < 0x20000) :
    lookupTables plane0 plane1 c =
      lookupPlane (if c.toNat < 0x10000 then 0#32 else 0x10000#32) c
        (if c.toNat < 0x10000 then plane0 else plane1) := by
  unfold lookupTables
  by_cases h16 : c.toNat < 0x10000
  · simp only [h16, decide_true, ↓reduceIte]
  · simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte, hLt, decide_true]

theorem lookupPlane_fst_lt {planeBit c r0 r1 r2 : BitVec 32} {t : PlaneTable}
    (hp : planeBit = 0#32 ∨ planeBit = 0x10000#32)
    (h : lookupPlane planeBit c t = some (r0, r1, r2)) :
    r0.toNat < 0x20000 := by
  have hpor : ∀ v : BitVec 16, (planeBit ||| BitVec.zeroExtend 32 v).toNat < 0x20000 := by
    intro v
    have hv : v.toNat < 0x10000 := v.isLt
    rcases hp with rfl | rfl
    · simp only [BitVec.zero_or, BitVec.toNat_setWidth]
      omega
    · have h1 : (0x10000#32 ||| BitVec.zeroExtend 32 v).toNat = 0x10000 + v.toNat := by
        rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
        have := Nat.shiftLeft_add_eq_or_of_lt (show v.toNat < 2 ^ 16 from hv) 1
        simpa [Nat.shiftLeft_eq] using this.symm
      omega
  unfold lookupPlane at h
  cases hf : t.ranges.find? (fun r => r.matches (c.truncate 16)) with
  | some r =>
    simp only [hf, Option.some.injEq, Prod.mk.injEq, RangeEntry.apply] at h
    rcases h with ⟨rfl, _, _⟩
    exact hpor _
  | none =>
    simp only [hf] at h
    cases hs : t.specials.find? (fun s => s.key == c.truncate 16) with
    | some s =>
      simp only [hs, Option.some.injEq, Prod.mk.injEq, SpecialEntry.apply] at h
      rcases h with ⟨rfl, _, _⟩
      exact hpor _
    | none =>
      simp [hs] at h

theorem lookupTables_fst_ne_neg1 {p0 p1 : PlaneTable} {c r0 r1 r2 : BitVec 32}
    (h : lookupTables p0 p1 c = some (r0, r1, r2)) :
    r0 ≠ 0xffffffff#32 := by
  have hlt : r0.toNat < 0x20000 := by
    unfold lookupTables at h
    split at h
    · exact lookupPlane_fst_lt (Or.inl rfl) h
    · split at h
      · exact lookupPlane_fst_lt (Or.inr rfl) h
      · cases h
  intro heq
  subst heq
  simp at hlt

/-! ## 4. Plane-Table Well-Formedness & Binary-Search Equivalence -/

/-- Decidable linear check that `RangeEntry` entries are non-wrapping and strictly disjoint. -/
@[expose] def validRanges : List RangeEntry → Bool
  | [] => true
  | [r] => decide (r.start.toNat + r.len.toNat ≤ 0xffff)
  | r0 :: r1 :: rest =>
    decide (r0.start.toNat + r0.len.toNat ≤ 0xffff) &&
    decide (r0.start.toNat + r0.len.toNat < r1.start.toNat) &&
    validRanges (r1 :: rest)

/-- Decidable linear check that `SpecialEntry` keys are strictly increasing. -/
@[expose] def validSpecials : List SpecialEntry → Bool
  | [] => true
  | [_] => true
  | s0 :: s1 :: rest =>
    decide (s0.key.toNat < s1.key.toNat) && validSpecials (s1 :: rest)

/-- Decidable well-formedness check for a `PlaneTable`. -/
@[expose] def validPlaneTable (t : PlaneTable) : Bool :=
  validRanges t.ranges && validSpecials t.specials

/-- Propositional well-formedness for a sorted, disjoint, non-wrapping range table. -/
@[expose] def RangesWf (rs : List RangeEntry) : Prop :=
  (∀ i (hi : i < rs.length), rs[i].start.toNat + rs[i].len.toNat ≤ 0xffff) ∧
  (∀ i j (hi : i < rs.length) (hj : j < rs.length),
    i < j → rs[i].start.toNat + rs[i].len.toNat < rs[j].start.toNat)

/-- Propositional well-formedness for a strictly sorted special table. -/
@[expose] def SpecialsWf (ss : List SpecialEntry) : Prop :=
  ∀ i j (hi : i < ss.length) (hj : j < ss.length), i < j → ss[i].key.toNat < ss[j].key.toNat

/-- Propositional well-formedness for a `PlaneTable`. -/
@[expose] def PlaneTableWf (t : PlaneTable) : Prop :=
  RangesWf t.ranges ∧ SpecialsWf t.specials

private theorem validRanges_step :
    ∀ rs : List RangeEntry, validRanges rs = true →
      (∀ i (hi : i < rs.length), rs[i].start.toNat + rs[i].len.toNat ≤ 0xffff) ∧
      (∀ i (hi : i + 1 < rs.length),
        rs[i].start.toNat + rs[i].len.toNat < rs[i + 1].start.toNat)
  | [], _ => ⟨fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
  | [r], h => by
    simp only [validRanges, decide_eq_true_eq] at h
    refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact h
  | r0 :: r1 :: rest, h => by
    simp only [validRanges, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hbw, hlt⟩, hrec⟩
    have ⟨hall, hstep⟩ := validRanges_step (r1 :: rest) hrec
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact hbw
      | succ i' => exact hall i' (by simpa using hi)
    · cases i with
      | zero => exact hlt
      | succ i' => exact hstep i' (by simpa using hi)

theorem validRanges_sound {rs : List RangeEntry} (h : validRanges rs = true) : RangesWf rs := by
  have ⟨hall, hstep⟩ := validRanges_step rs h
  refine ⟨hall, fun i j hi hj hij => ?_⟩
  have hmono : ∀ d (hd : i + 1 + d < rs.length),
      rs[i].start.toNat + rs[i].len.toNat < rs[i + 1 + d].start.toNat := by
    intro d
    induction d with
    | zero => intro hlt; exact hstep i hlt
    | succ d' ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := hstep (i + 1 + d') (by omega)
      have heq : i + 1 + (d' + 1) = i + 1 + d' + 1 := by omega
      simp only [heq]
      omega
  have := hmono (j - (i + 1)) (by omega)
  have heq : i + 1 + (j - (i + 1)) = j := by omega
  simpa [heq] using this

private theorem validSpecials_step :
    ∀ ss : List SpecialEntry, validSpecials ss = true →
      ∀ i (hi : i + 1 < ss.length), ss[i].key.toNat < ss[i + 1].key.toNat
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | s0 :: s1 :: rest, h, i, hi => by
    simp only [validSpecials, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i' => exact validSpecials_step (s1 :: rest) h.2 i' (by simpa using hi)

theorem validSpecials_sound {ss : List SpecialEntry} (h : validSpecials ss = true) :
    SpecialsWf ss := by
  have hstep := validSpecials_step ss h
  intro i j hi hj hij
  have hmono : ∀ d (hd : i + 1 + d < ss.length), ss[i].key.toNat < ss[i + 1 + d].key.toNat := by
    intro d
    induction d with
    | zero => intro hlt; exact hstep i hlt
    | succ d' ih =>
      intro hlt
      exact Nat.lt_trans (ih (by omega)) (hstep (i + 1 + d') (by omega))
  have := hmono (j - (i + 1)) (by omega)
  have heq : i + 1 + (j - (i + 1)) = j := by omega
  simpa [heq] using this

theorem validPlaneTable_sound {t : PlaneTable} (h : validPlaneTable t = true) :
    PlaneTableWf t := by
  simp only [validPlaneTable, Bool.and_eq_true] at h
  exact ⟨validRanges_sound h.1, validSpecials_sound h.2⟩

/-- Invariant for Rust's branchless binary search (`size > 1; half = size / 2; ...`). -/
@[expose] def BSearchInv {α : Type} (xs : List α) (key : α → Nat) (target base size : Nat) : Prop :=
  1 ≤ size ∧
  base + size ≤ xs.length ∧
  (0 < base → ∀ h : base < xs.length, key xs[base] ≤ target) ∧
  (∀ j (hj : j < xs.length), base + size ≤ j → target < key xs[j])

theorem bsearch_inv_init {α : Type} {xs : List α} {key : α → Nat} {target : Nat}
    (hne : 0 < xs.length) :
    BSearchInv xs key target 0 xs.length :=
  ⟨hne, by omega, fun h => by omega, fun _ hj hge => by omega⟩

theorem bsearch_inv_step {α : Type} {xs : List α} {key : α → Nat} {target base size : Nat}
    (hmono : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → key xs[i] < key xs[j])
    (hinv : BSearchInv xs key target base size) (hgt : 1 < size) :
    let half := size / 2
    let mid := base + half
    let hmid : mid < xs.length := by
      rcases hinv with ⟨_, hbs, _, _⟩
      omega
    let base' := if target < key xs[mid] then base else mid
    BSearchInv xs key target base' (size - half) := by
  rcases hinv with ⟨hsz, hbs, hlo, hhi⟩
  dsimp only
  have hmid : base + size / 2 < xs.length := by omega
  split
  · rename_i hlt
    refine ⟨by omega, by omega, hlo, fun j hj hge => ?_⟩
    by_cases heq : j = base + size / 2
    · subst heq; exact hlt
    · have hgt_mid : base + size / 2 < j := by omega
      exact Nat.lt_trans hlt (hmono _ _ hmid hj hgt_mid)
  · rename_i hge
    refine ⟨by omega, by omega, fun _ _ => by omega, fun j hj hjge => hhi j hj (by omega)⟩

private theorem list_find?_of_unique_idx {α : Type} (xs : List α) (p : α → Bool)
    (base : Nat) (hbase : base < xs.length)
    (hother : ∀ j (hj : j < xs.length), j ≠ base → p xs[j] = false) :
    xs.find? p = if p xs[base] = true then some xs[base] else none := by
  induction xs generalizing base with
  | nil => simp at hbase
  | cons x xs ih =>
    cases base with
    | zero =>
      simp only [List.find?_cons, List.getElem_cons_zero]
      cases hpx : p x with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.find?_eq_none]
        intro y hy
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
        have hf := hother (k + 1) (by simpa using hk) (by omega)
        simp only [List.getElem_cons_succ] at hf
        simp [hf]
    | succ base' =>
      have hx : p x = false := hother 0 (by simp) (by omega)
      simp only [List.find?_cons, hx, List.getElem_cons_succ]
      exact ih base' (by simpa using hbase) (fun j hj hne => by
        have hf := hother (j + 1) (by simpa using hj) (by omega)
        simpa using hf)

theorem ranges_find?_of_bsearch {rs : List RangeEntry} {c16 : BitVec 16} {base : Nat}
    (hwf : RangesWf rs)
    (hinv : BSearchInv rs (fun r => r.start.toNat) c16.toNat base 1) :
    rs.find? (fun r => r.matches c16) =
      if rs[base]'(by rcases hinv with ⟨_, h, _, _⟩; omega) |>.matches c16
      then some (rs[base]'(by rcases hinv with ⟨_, h, _, _⟩; omega))
      else none := by
  rcases hwf with ⟨hbw, hdisj⟩
  rcases hinv with ⟨_, hbs, hlo, hhi⟩
  have hbase : base < rs.length := by omega
  apply list_find?_of_unique_idx rs (fun r => r.matches c16) base hbase
  intro j hj hne
  unfold RangeEntry.matches
  by_cases hlt : j < base
  · have hbase_pos : 0 < base := by omega
    have hle : rs[base].start.toNat ≤ c16.toNat := hlo hbase_pos hbase
    have hdj : rs[j].start.toNat + rs[j].len.toNat < rs[base].start.toNat := hdisj j base hj hbase hlt
    have hnw : rs[j].start.toNat + rs[j].len.toNat ≤ 0xffff := hbw j hj
    have hadd : (rs[j].start + BitVec.zeroExtend 16 rs[j].len).toNat =
        rs[j].start.toNat + rs[j].len.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := rs[j].len.isLt; omega : rs[j].len.toNat < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega)]
    have hnotle : ¬(c16.toNat ≤ (rs[j].start + BitVec.zeroExtend 16 rs[j].len).toNat) := by omega
    simp only [hnotle, decide_false, Bool.and_false, Bool.false_and]
  · have hgt : base + 1 ≤ j := by omega
    have hc : c16.toNat < rs[j].start.toNat := hhi j hj hgt
    have hnotle : ¬(rs[j].start.toNat ≤ c16.toNat) := by omega
    simp only [hnotle, decide_false, Bool.false_and]

theorem specials_find?_of_bsearch {ss : List SpecialEntry} {c16 : BitVec 16} {base : Nat}
    (hwf : SpecialsWf ss)
    (hinv : BSearchInv ss (fun s => s.key.toNat) c16.toNat base 1) :
    ss.find? (fun s => s.key == c16) =
      if (ss[base]'(by rcases hinv with ⟨_, h, _, _⟩; omega)).key == c16
      then some (ss[base]'(by rcases hinv with ⟨_, h, _, _⟩; omega))
      else none := by
  rcases hinv with ⟨_, hbs, hlo, hhi⟩
  have hbase : base < ss.length := by omega
  apply list_find?_of_unique_idx ss (fun s => s.key == c16) base hbase
  intro j hj hne
  by_cases hlt : j < base
  · have hle : ss[base].key.toNat ≤ c16.toNat := hlo (by omega) hbase
    have hlt' : ss[j].key.toNat < ss[base].key.toNat := hwf j base hj hbase hlt
    have hne' : ss[j].key ≠ c16 := fun h => by rw [h] at hlt'; omega
    simp [hne']
  · have hc : c16.toNat < ss[j].key.toNat := hhi j hj (by omega)
    have hne' : ss[j].key ≠ c16 := fun h => by rw [h] at hc; omega
    simp [hne']

/-! ## 5. Pure Case Iterator State (`ToUppercase` / `ToLowercase` / `ToTitlecase`) -/

/-- Pure state of Rust's 28-byte `core::char::To{Upper,Lower,Title}case` iterator
    (`start : usize`, `end : usize`, `buf : [char; 3]`). -/
structure CaseIterState where
  start : Nat
  stop : Nat
  buf0 : BitVec 32
  buf1 : BitVec 32
  buf2 : BitVec 32
  deriving DecidableEq, Repr

/-- Indexed buffer read matching `buf[i]` for `i < 3`. -/
@[expose] def CaseIterState.getBuf (st : CaseIterState) (i : Nat) : BitVec 32 :=
  if i == 0 then st.buf0
  else if i == 1 then st.buf1
  else st.buf2

/-- Pure step semantics of `Iterator::next` on `CaseIterState`. -/
@[expose] def CaseIterState.step (st : CaseIterState) : Option (BitVec 32) × CaseIterState :=
  if st.start == st.stop then (none, st)
  else (some (st.getBuf st.start), { st with start := st.start + 1 })

/-- Machine `u32` return encoding (`0xffffffff` for `None`, scalar `u32` for `Some c`). -/
@[expose] def CaseIterState.retWord (st : CaseIterState) : BitVec 32 :=
  if st.start == st.stop then 0xffffffff#32 else st.getBuf st.start

/-- 28-byte little-endian memory encoding of `CaseIterState`. -/
@[expose] def CaseIterState.encode (st : CaseIterState) : List (BitVec 8) :=
  AsmCore.leBytes64 (BitVec.ofNat 64 st.start) ++
  AsmCore.leBytes64 (BitVec.ofNat 64 st.stop) ++
  AsmCore.leBytes32 st.buf0 ++
  AsmCore.leBytes32 st.buf1 ++
  AsmCore.leBytes32 st.buf2

/-- Construct an iterator `[0, len)` from a 3-scalar case conversion result. -/
@[expose] def CaseIterState.ofTriple (r : BitVec 32 × BitVec 32 × BitVec 32) (len : Nat) :
    CaseIterState :=
  { start := 0, stop := len, buf0 := r.1, buf1 := r.2.1, buf2 := r.2.2 }

theorem CaseIterState.encode_length (st : CaseIterState) : st.encode.length = 28 := by
  simp [CaseIterState.encode]

theorem CaseIterState.step_empty {st : CaseIterState} (h : st.start = st.stop) :
    st.step = (none, st) := by
  simp [CaseIterState.step, h]

theorem CaseIterState.step_nonempty {st : CaseIterState} (h : st.start ≠ st.stop) :
    st.step = (some (st.getBuf st.start), { st with start := st.start + 1 }) := by
  simp [CaseIterState.step, h]

theorem CaseIterState.step_one (c0 : BitVec 32) :
    (CaseIterState.ofTriple (c0, 0#32, 0#32) 1).step =
      (some c0, { start := 1, stop := 1, buf0 := c0, buf1 := 0#32, buf2 := 0#32 }) := by
  rfl

end

end VerifiedLibraries.RustStd.Pure
