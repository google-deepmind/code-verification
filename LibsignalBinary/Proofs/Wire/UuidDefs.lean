/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import

/-!
# `uuid` Pure RFC 4122 Model & Shared Contracts (`LibsignalBinary.Proofs.Wire.UuidDefs`)

Pure RFC 4122 parsing/formatting model, spatial result predicates, and `UuidCodeCtx`
supporting `LibsignalBinary.Proofs.Wire.Uuid` and `LibsignalBinary.Proofs.Wire.UuidParse`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.UuidDefs

open Arm64 (leBytes32)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec ptsTo ptsToUninit CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Wire (
  rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom
  rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom
  rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom
  rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom
  rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  cst16_off30Atom
)

/-! ## 1. Symbol Constants & Loaded Context -/

@[expose] def uuidParserTryParseSym : String :=
  "_RNvNtCs5kWHGNG4FWL_4uuid6parser9try_parse"

@[expose] def uuidTryParseSym : String :=
  "_RNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parse"

@[expose] def uuidDisplayFmtSym : String :=
  "_RNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmt"

@[expose] def formatterWriteStrSym : String :=
  "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str"

/-- Persistent code and `.rodata` bundle for the `uuid` subsystem in `GeneratedLean.WireAtoms`. -/
@[expose] def UuidCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom pl ∗
  CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom pl ∗
  CodeAtomLoaded rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom pl ∗
  CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl ∗
  CodeAtomLoaded rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl ∗
  RODataAtomLoaded cst16_off30Atom pl

instance instSepPersistentUuidCodeCtx (pl : LinkPlacement) :
    SepPersistent (UuidCodeCtx pl) := by
  unfold UuidCodeCtx
  infer_instance

/-! ## 2. Pure RFC 4122 UUID Model -/

/-- ASCII hexadecimal character predicate (`'0'..'9'`, `'A'..'F'`, `'a'..'f'`). -/
@[expose] def isAsciiHexByte (c : BitVec 8) : Bool :=
  (decide (0x30#8 ≤ c) && decide (c ≤ 0x39#8)) ||
  (decide (0x41#8 ≤ c) && decide (c ≤ 0x46#8)) ||
  (decide (0x61#8 ≤ c) && decide (c ≤ 0x66#8))

/-- Maps an ASCII hex byte `c` to its 4-bit value `0..15`. -/
@[expose] def decodeHexNibble (c : BitVec 8) : BitVec 8 :=
  if decide (c ≤ 0x39#8) then c - 0x30#8
  else (c ||| 0x20#8) - 0x57#8

/-- Maps a 4-bit nibble `n &&& 0x0f#8` to lowercase (`upper = false`) or uppercase (`upper = true`)
ASCII hex. -/
@[expose] def encodeHexNibble (upper : Bool) (n : BitVec 8) : BitVec 8 :=
  let v := n &&& 0x0f#8
  if decide (v ≤ 9#8) then v + 0x30#8
  else v + (if upper then 0x37#8 else 0x57#8)

/-- Decodes 32 ASCII hex bytes into 16 raw UUID bytes (big-endian nibble order per byte). -/
@[expose] def decodeHex32Bytes (bs : List (BitVec 8)) : List (BitVec 8) :=
  (List.range 16).map fun i =>
    (decodeHexNibble (bs.getD (2 * i) 0#8) <<< 4) |||
    decodeHexNibble (bs.getD (2 * i + 1) 0#8)

@[simp] theorem decodeHex32Bytes_length (bs : List (BitVec 8)) :
    (decodeHex32Bytes bs).length = 16 := by
  simp [decodeHex32Bytes]

/-- Total 32-byte unhyphenated hex parser (`Simple` UUID format). -/
@[expose] def parseHex32 (bs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if bs.length == 32 && bs.all isAsciiHexByte then
    some (decodeHex32Bytes bs)
  else
    none

/-- Total 36-byte `8-4-4-4-12` hyphenated hex parser (RFC 4122 canonical format). -/
@[expose] def parseHyphenated36 (bs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if bs.length == 36 &&
      bs.getD 8 0#8 == 0x2d#8 &&
      bs.getD 13 0#8 == 0x2d#8 &&
      bs.getD 18 0#8 == 0x2d#8 &&
      bs.getD 23 0#8 == 0x2d#8 then
    parseHex32
      (bs.take 8 ++
       (bs.drop 9).take 4 ++
       (bs.drop 14).take 4 ++
       (bs.drop 19).take 4 ++
       (bs.drop 24).take 12)
  else
    none

/-- 9-byte `"urn:uuid:"` ASCII prefix accepted by `uuid::parser::try_parse`. -/
@[expose] def uuidUrnPrefix : List (BitVec 8) :=
  [0x75#8, 0x72#8, 0x6e#8, 0x3a#8, 0x75#8, 0x75#8, 0x69#8, 0x64#8, 0x3a#8]

/-- Pure RFC 4122 parser model matching `uuid::parser::try_parse` and `Uuid::try_parse`. -/
@[expose] def uuidTryParse (bs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if bs.length == 32 then
    parseHex32 bs
  else if bs.length == 36 then
    parseHyphenated36 bs
  else if bs.length == 38 then
    if bs.getD 0 0#8 == 0x7b#8 && bs.getD 37 0#8 == 0x7d#8 then
      parseHyphenated36 ((bs.drop 1).take 36)
    else
      none
  else if bs.length == 45 then
    if bs.take 9 == uuidUrnPrefix then
      parseHyphenated36 (bs.drop 9)
    else
      none
  else
    none

/-- Formats a 16-byte UUID into 32 ASCII hex bytes. -/
@[expose] def uuidFormatSimple (upper : Bool) (uuid : List (BitVec 8)) : List (BitVec 8) :=
  (List.range 32).map fun j =>
    let b := uuid.getD (j / 2) 0#8
    if j % 2 = 0 then encodeHexNibble upper (b >>> 4)
    else encodeHexNibble upper (b &&& 0x0f#8)

@[simp] theorem uuidFormatSimple_length (upper : Bool) (uuid : List (BitVec 8)) :
    (uuidFormatSimple upper uuid).length = 32 := by
  simp [uuidFormatSimple]

/-- Formats a 16-byte UUID into the canonical 36-byte lowercase RFC 4122 `8-4-4-4-12` string. -/
@[expose] def uuidFormatHyphenatedLower (uuid : List (BitVec 8)) : List (BitVec 8) :=
  let s := uuidFormatSimple false uuid
  s.take 8 ++ [0x2d#8] ++
  (s.drop 8).take 4 ++ [0x2d#8] ++
  (s.drop 12).take 4 ++ [0x2d#8] ++
  (s.drop 16).take 4 ++ [0x2d#8] ++
  s.drop 20

@[simp] theorem uuidFormatHyphenatedLower_length (uuid : List (BitVec 8)) :
    (uuidFormatHyphenatedLower uuid).length = 36 := by
  simp [uuidFormatHyphenatedLower]

/-! ## 3. Spatial Result Predicates & External Contracts -/

/-- 17-byte `Result<[u8; 16], ()>` output layout written by `uuid::parser::decode_hex32`. -/
@[expose] def UuidDecodeHex32ResultOwn (outPtr : BitVec 64)
    (res : Option (List (BitVec 8))) : SepProp :=
  match res with
  | some uuid =>
    ⌜uuid.length = 16⌝ ∗
    ptsTo outPtr .full (1#8 :: uuid)
  | none =>
    ptsTo outPtr .full [0#8] ∗
    ptsToUninit (outPtr + 1#64) 16

/-- 17-byte `Result<[u8; 16], InvalidUuid>` sret layout written by `uuid::parser::try_parse`. -/
@[expose] def UuidParserResultOwn (sretPtr : BitVec 64)
    (res : Option (List (BitVec 8))) : SepProp :=
  match res with
  | some uuid =>
    ⌜uuid.length = 16⌝ ∗
    ptsTo sretPtr .full (uuid ++ [0xff#8])
  | none =>
    ∃ₛ errPayload : List (BitVec 8), ∃ₛ tag : BitVec 8,
      ⌜errPayload.length = 16 ∧ tag ≠ 0xff#8⌝ ∗
      ptsTo sretPtr .full (errPayload ++ [tag])

/-- 20-byte `Result<Uuid, Error>` sret layout written by `Uuid::try_parse`. -/
@[expose] def UuidTryParseResultOwn (outPtr : BitVec 64)
    (res : Option (List (BitVec 8))) : SepProp :=
  match res with
  | some uuid =>
    ⌜uuid.length = 16⌝ ∗
    ptsTo outPtr .full (leBytes32 0xffffffff#32 ++ uuid)
  | none =>
    ptsTo outPtr .full (leBytes32 6#32) ∗
    ptsToUninit (outPtr + 4#64) 16

/-- AAPCS64 contract for `core::fmt::Formatter::write_str(fmtPtr, strPtr, len)`. -/
@[expose] def formatterWriteStrSpec {σ : Type} (stackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (fmtPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr dq bs ∗
    fmtRecv fmtPtr s false
  post := fun _ rb' =>
    ptsTo strPtr dq bs ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜onWrite s bs s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      fmtRecv fmtPtr s' failed

#derive_abi_frames formatterWriteStrSpec

/-! ## 4. Shared 8-Bit SIMD Lane Helpers -/

open AtomSep.Pure (lane8 getD_leBytes128)

private theorem mask8_getLsbD (n : Nat) : (0xff#128).getLsbD n = decide (n < 8) := by
  by_cases h : n < 8
  · rw [decide_eq_true h]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  · rw [decide_eq_false h, BitVec.getLsbD_ofNat]
    have hpow : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : 255 % 2 ^ 128 < 2 ^ n)]
    simp

theorem lane8_orr_and_shift (acc x : BitVec 128) (j : Nat) {i : Nat} (hi : i < 16) :
    lane8 (acc ||| ((x &&& 0xff#128) <<< (j * 8))) i =
      if i = j then lane8 acc i ||| x.setWidth 8 else lane8 acc i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [AtomSep.Pure.getLsbD_lane8 _ _ _ hk, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, mask8_getLsbD]
  by_cases hij : i = j
  · subst hij
    have hlt : i * 8 + k < 128 := by omega
    have hnotlt : ¬ (i * 8 + k < i * 8) := by omega
    have hsub : i * 8 + k - i * 8 = k := by omega
    simp only [↓reduceIte, hlt, hnotlt, hsub, hk, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      AtomSep.Pure.getLsbD_lane8 _ _ _ hk]
  · simp only [hij, ↓reduceIte, AtomSep.Pure.getLsbD_lane8 _ _ _ hk]
    by_cases hlt : i * 8 + k < j * 8
    · simp [hlt]
    · have h8 : ¬ (i * 8 + k - j * 8 < 8) := by omega
      simp [hlt, h8]

theorem lane8_foldl_range (n : Nat) (g : Nat → BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 ((List.range n).foldl (fun acc j => acc ||| (((g j) &&& 0xff#128) <<< (j * 8))) 0#128) i =
      if i < n then (g i).setWidth 8 else 0#8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      lane8_orr_and_shift _ _ _ hi, ih]
    by_cases h : i = n
    · subst h; simp
    · simp only [h, ↓reduceIte]; split <;> split <;> first | rfl | omega

theorem mask8_shift_eq_zeroExtend_lane8 (v : BitVec 128) (j : Nat) :
    (v >>> (j * 8)) &&& 0xff#128 = (lane8 v j).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, mask8_getLsbD]
  by_cases h8 : k < 8
  · rw [AtomSep.Pure.getLsbD_lane8 _ _ _ h8, Nat.add_comm]
    simp [hk, h8]
  · simp [h8, BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ k)]

private theorem mask8_idem (x : BitVec 128) : (x &&& 0xff#128) = (x &&& 0xff#128) &&& 0xff#128 := by
  rw [BitVec.and_assoc, BitVec.and_self]

private theorem setWidth8_zeroExtend128 (b : BitVec 8) : (b.zeroExtend 128).setWidth 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.zeroExtend, hk]

theorem lane8_mapSimdLanes_true8 (v : BitVec 128) (f : BitVec 128 → BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (Arm64.mapSimdLanes true 8 v f) i = (f ((lane8 v i).zeroExtend 128)).setWidth 8 := by
  rw [AtomSep.mapSimdLanes_true_8, lane8_foldl_range _ _ hi, ite_eq_left hi,
    mask8_shift_eq_zeroExtend_lane8]

theorem lane8_mapSimdLanes_false8 (v : BitVec 128) (f : BitVec 128 → BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (Arm64.mapSimdLanes false 8 v f) i =
      if i < 8 then (f ((lane8 v i).zeroExtend 128)).setWidth 8 else 0#8 := by
  rw [AtomSep.mapSimdLanes_false_8, lane8_foldl_range _ _ hi]
  split <;> simp [mask8_shift_eq_zeroExtend_lane8]

theorem lane8_zipSimdLanes_true8 (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128)
    {i : Nat} (hi : i < 16) :
    lane8 (Arm64.zipSimdLanes true 8 vn vm f) i =
      (f ((lane8 vn i).zeroExtend 128) ((lane8 vm i).zeroExtend 128)).setWidth 8 := by
  rw [AtomSep.zipSimdLanes_true_8, lane8_foldl_range _ _ hi, ite_eq_left hi,
    mask8_shift_eq_zeroExtend_lane8, mask8_shift_eq_zeroExtend_lane8]

private theorem lane8_foldl_pair (n : Nat) (p1 p2 : Nat → Nat) (g1 g2 : Nat → BitVec 128)
    (h1 : ∀ j, j < n → g1 j = g1 j &&& 0xff#128)
    (h2 : ∀ j, j < n → g2 j = g2 j &&& 0xff#128)
    (hp1 : ∀ j1 j2, j1 < n → j2 < n → p1 j1 = p1 j2 → j1 = j2)
    (hp2 : ∀ j1 j2, j1 < n → j2 < n → p2 j1 = p2 j2 → j1 = j2)
    (hdisj : ∀ j1 j2, j1 < n → j2 < n → p1 j1 ≠ p2 j2)
    {i : Nat} (hi : i < 16) :
    lane8 ((List.range n).foldl (fun acc j =>
      (acc ||| (g1 j <<< (p1 j * 8))) ||| (g2 j <<< (p2 j * 8))) 0#128) i =
      (match (List.range n).find? (fun j => p1 j == i) with
       | some j => (g1 j).setWidth 8
       | none =>
         match (List.range n).find? (fun j => p2 j == i) with
         | some j => (g2 j).setWidth 8
         | none => 0#8) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h2 n (Nat.lt_succ_self n), lane8_orr_and_shift _ _ _ hi]
    rw [h1 n (Nat.lt_succ_self n), lane8_orr_and_shift _ _ _ hi]
    rw [ih (fun j hj => h1 j (Nat.lt_succ_of_lt hj)) (fun j hj => h2 j (Nat.lt_succ_of_lt hj))
      (fun a b ha hb => hp1 a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
      (fun a b ha hb => hp2 a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
      (fun a b ha hb => hdisj a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))]
    have hnone1 : ∀ j < n, p1 j ≠ p1 n := fun j hj heq => Nat.ne_of_lt hj (hp1 j n (Nat.lt_succ_of_lt hj) (Nat.lt_succ_self n) heq)
    have hnone2 : ∀ j < n, p2 j ≠ p2 n := fun j hj heq => Nat.ne_of_lt hj (hp2 j n (Nat.lt_succ_of_lt hj) (Nat.lt_succ_self n) heq)
    by_cases hA : i = p2 n
    · subst hA
      have hne1 : ∀ j < n + 1, p1 j ≠ p2 n := fun j hj => hdisj j n hj (Nat.lt_succ_self n)
      have hf1 : (List.range n).find? (fun j => p1 j == p2 n) = none :=
        List.find?_eq_none.mpr fun j hj => by simp [List.mem_range] at hj; simp [hne1 j (Nat.lt_succ_of_lt hj)]
      have hf2 : (List.range n).find? (fun j => p2 j == p2 n) = none :=
        List.find?_eq_none.mpr fun j hj => by simp [List.mem_range] at hj; simp [hnone2 j hj]
      have hneA : p2 n ≠ p1 n := (hdisj n n (Nat.lt_succ_self n) (Nat.lt_succ_self n)).symm
      have hf1' : (List.range n ++ [n]).find? (fun j => p1 j == p2 n) = none := by
        rw [List.find?_append, hf1]; simp [hneA.symm]
      have hf2' : (List.range n ++ [n]).find? (fun j => p2 j == p2 n) = some n := by
        rw [List.find?_append, hf2]; simp
      simp [hneA, hf1, hf2, hf1', hf2']
    · by_cases hB : i = p1 n
      · subst hB
        have hf1 : (List.range n).find? (fun j => p1 j == p1 n) = none :=
          List.find?_eq_none.mpr fun j hj => by simp [List.mem_range] at hj; simp [hnone1 j hj]
        have hf2 : (List.range n).find? (fun j => p2 j == p1 n) = none :=
          List.find?_eq_none.mpr fun j hj => by simp [List.mem_range] at hj; simp [(hdisj n j (Nat.lt_succ_self n) (Nat.lt_succ_of_lt hj)).symm]
        have hf1' : (List.range n ++ [n]).find? (fun j => p1 j == p1 n) = some n := by
          rw [List.find?_append, hf1]; simp
        simp [hA, hf1, hf2, hf1']
      · simp only [hA, hB, ↓reduceIte, List.find?_append]
        cases hf1 : (List.range n).find? (fun j => p1 j == i) <;>
          cases hf2 : (List.range n).find? (fun j => p2 j == i) <;>
          simp [Ne.symm hA, Ne.symm hB]

theorem lane8_evalSimdPermute_zip1 (vn vm : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (AtomSep.evalSimdPermuteVal true 0#2 3#3 vn vm) i =
      if i % 2 = 0 then lane8 vn (i / 2) else lane8 vm (i / 2) := by
  have hdef : AtomSep.evalSimdPermuteVal true 0#2 3#3 vn vm =
      (List.range 8).foldl (fun acc j =>
        (acc ||| (((vn >>> (j * 8)) &&& 0xff#128) <<< ((2 * j) * 8))) |||
          (((vm >>> (j * 8)) &&& 0xff#128) <<< ((2 * j + 1) * 8))) 0#128 := rfl
  rw [hdef, lane8_foldl_pair 8 (fun j => 2 * j) (fun j => 2 * j + 1) _ _
    (fun _ _ => mask8_idem _) (fun _ _ => mask8_idem _)
    (fun _ _ _ _ h => by omega) (fun _ _ _ _ h => by omega) (fun _ _ _ _ h => by omega) hi]
  by_cases he : i % 2 = 0
  · have hmem : (List.range 8).find? (fun j => (2 * j == i)) = some (i / 2) := by
      match i with
      | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 => rfl
      | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | _ + 16 => omega
    rw [hmem, ite_eq_left he]; dsimp only
    rw [mask8_shift_eq_zeroExtend_lane8, setWidth8_zeroExtend128]
  · have hnone : (List.range 8).find? (fun j => (2 * j == i)) = none :=
      List.find?_eq_none.mpr fun j _ => by simp; omega
    have hmem : (List.range 8).find? (fun j => (2 * j + 1 == i)) = some (i / 2) := by
      match i with
      | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 => rfl
      | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | _ + 16 => omega
    rw [hnone, hmem, ite_eq_right he]; dsimp only
    rw [mask8_shift_eq_zeroExtend_lane8, setWidth8_zeroExtend128]

theorem lane8_evalSimdPermute_uzp1 (vn vm : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (AtomSep.evalSimdPermuteVal true 0#2 1#3 vn vm) i =
      if i < 8 then lane8 vn (2 * i) else lane8 vm (2 * (i - 8)) := by
  have hdef : AtomSep.evalSimdPermuteVal true 0#2 1#3 vn vm =
      (List.range 8).foldl (fun acc j =>
        (acc ||| (((vn >>> ((2 * j) * 8)) &&& 0xff#128) <<< (j * 8))) |||
          (((vm >>> ((2 * j) * 8)) &&& 0xff#128) <<< ((8 + j) * 8))) 0#128 := rfl
  rw [hdef, lane8_foldl_pair 8 (fun j => j) (fun j => 8 + j) _ _
    (fun _ _ => mask8_idem _) (fun _ _ => mask8_idem _)
    (fun _ _ _ _ h => by omega) (fun _ _ _ _ h => by omega) (fun _ _ _ _ h => by omega) hi]
  by_cases h8 : i < 8
  · have hmem : (List.range 8).find? (fun j => (j == i)) = some i := by
      match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [hmem, ite_eq_left h8]; dsimp only
    rw [mask8_shift_eq_zeroExtend_lane8, setWidth8_zeroExtend128]
  · have hnone : (List.range 8).find? (fun j => (j == i)) = none :=
      List.find?_eq_none.mpr fun j hj => by simp [List.mem_range] at hj; simp; omega
    have hmem : (List.range 8).find? (fun j => (8 + j == i)) = some (i - 8) := by
      match i with
      | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 16 => omega
    rw [hnone, hmem, ite_eq_right h8]; dsimp only
    rw [mask8_shift_eq_zeroExtend_lane8, setWidth8_zeroExtend128]

theorem lane8_evalSimdPermute_uzp2 (vn vm : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (AtomSep.evalSimdPermuteVal true 0#2 5#3 vn vm) i =
      if i < 8 then lane8 vn (2 * i + 1) else lane8 vm (2 * (i - 8) + 1) := by
  have hdef : AtomSep.evalSimdPermuteVal true 0#2 5#3 vn vm =
      (List.range 8).foldl (fun acc j =>
        (acc ||| (((vn >>> ((2 * j + 1) * 8)) &&& 0xff#128) <<< (j * 8))) |||
          (((vm >>> ((2 * j + 1) * 8)) &&& 0xff#128) <<< ((8 + j) * 8))) 0#128 := rfl
  rw [hdef, lane8_foldl_pair 8 (fun j => j) (fun j => 8 + j) _ _
    (fun _ _ => mask8_idem _) (fun _ _ => mask8_idem _)
    (fun _ _ _ _ h => by omega) (fun _ _ _ _ h => by omega) (fun _ _ _ _ h => by omega) hi]
  by_cases h8 : i < 8
  · have hmem : (List.range 8).find? (fun j => (j == i)) = some i := by
      match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    rw [hmem, ite_eq_left h8]; dsimp only
    rw [mask8_shift_eq_zeroExtend_lane8, setWidth8_zeroExtend128]
  · have hnone : (List.range 8).find? (fun j => (j == i)) = none :=
      List.find?_eq_none.mpr fun j hj => by simp [List.mem_range] at hj; simp; omega
    have hmem : (List.range 8).find? (fun j => (8 + j == i)) = some (i - 8) := by
      match i with
      | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 16 => omega
    rw [hnone, hmem, ite_eq_right h8]; dsimp only
    rw [mask8_shift_eq_zeroExtend_lane8, setWidth8_zeroExtend128]

theorem leBytes128_eq_of_lane8 {v : BitVec 128} {bs : List (BitVec 8)}
    (hlen : bs.length = 16) (h : ∀ i < 16, lane8 v i = bs.getD i 0#8) :
    Arm64.leBytes128 v = bs := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  have hi16 : i < 16 := by simpa using hi
  have h1 := getD_leBytes128 v i
  have h2 : (Arm64.leBytes128 v).getD i 0#8 = (Arm64.leBytes128 v)[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have h3 : bs.getD i 0#8 = bs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < bs.length)]; rfl
  exact h2.symm.trans (h1.trans ((h i hi16).trans h3))

end LibsignalBinary.Proofs.Wire.UuidDefs
