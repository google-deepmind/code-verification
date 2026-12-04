/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import

/-!
# `uuid` Pure RFC 4122 Model & SIMD Hex Decode Algebra (`LibsignalBinary.Proofs.Wire.UuidDefs`)

Pure RFC 4122 UUID parsing/formatting definitions, result layouts, and SIMD hex-decode lane lemmas
supporting `LibsignalBinary.Proofs.Wire.Uuid` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.UuidDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec SepProp SepPersistent Dfrac ptsTo ptsToUninit Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open Carbon.Pure (
  lane8 lanes8 leBytes128_eq_lanes8 leBytes128_word128OfBytesLE simdZip1_8 simdUzp1_8 simdUzp2_8
)
open LibsignalBinary.Generated.Wire (
  rNvMs1_NtCs5kWHGNG4FWL_4uuid6parserNtB7_4Uuid9try_parseAtom
  rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom
  rNvNtCs5kWHGNG4FWL_4uuid6parser12decode_hex32Atom
  rNvNtCs5kWHGNG4FWL_4uuid6parser9try_parseAtom
  rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  cst16_off30Atom
)

/-! ## 1. Symbol Constants, Loaded Context, & Pure RFC 4122 UUID Model -/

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

theorem formatterWriteStrSpec_frameX16 {σ : Type} (stackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (fmtPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ) :
    (formatterWriteStrSpec stackNeed fmtRecv onWrite fmtPtr strPtr dq bs s).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem formatterWriteStrSpec_frameX30 {σ : Type} (stackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (fmtPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ) :
    (formatterWriteStrSpec stackNeed fmtRecv onWrite fmtPtr strPtr dq bs s).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. SIMD Lane & Finite-Byte Bridge Lemmas -/

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem mask8_getLsbD (n : Nat) : (0xff#128).getLsbD n = decide (n < 8) := by
  by_cases hn : n < 128
  · revert hn; revert n; decide
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [show ¬ (n < 8) by omega]

theorem lane8_orr_and_shift (acc x : BitVec 128) (j : Nat) {i : Nat} (hi : i < 16) :
    lane8 (acc ||| ((x &&& 0xff#128) <<< (j * 8))) i =
      if i = j then lane8 acc i ||| x.setWidth 8 else lane8 acc i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [Carbon.Pure.getLsbD_lane8 _ i k hk]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, mask8_getLsbD]
  have hik : i * 8 + k < 128 := by omega
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, BitVec.getLsbD_or, Carbon.Pure.getLsbD_lane8 acc i k hk,
      BitVec.getLsbD_setWidth]
    simp [hik, show ¬ (i * 8 + k < i * 8) by omega, show i * 8 + k - i * 8 = k by omega, hk]
  · simp only [hij, ↓reduceIte, Carbon.Pure.getLsbD_lane8 acc i k hk]
    by_cases hlt : i * 8 + k < j * 8
    · simp [hik, hlt]
    · simp [hik, hlt, show ¬ (i * 8 + k - j * 8 < 8) by omega]

theorem lane8_foldl_range (n : Nat) (g : Nat → BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 ((List.range n).foldl (fun acc j => acc ||| (((g j) &&& 0xff#128) <<< (j * 8))) 0#128) i =
      if i < n then (g i).setWidth 8 else 0#8 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        lane8_orr_and_shift _ (g m) m hi, ih]
    by_cases him : i = m
    · subst him; simp
    · by_cases hlt : i < m
      · simp [him, hlt, show i < m + 1 by omega]
      · simp [him, hlt, show ¬ (i < m + 1) by omega]

private theorem mapSimdLanes_true8_eq_foldl (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    Arm64.mapSimdLanes true 8 v f =
      (List.range 16).foldl (fun acc j =>
        acc ||| (((f ((v >>> (j * 8)) &&& 0xff#128)) &&& 0xff#128) <<< (j * 8))) 0#128 := by
  dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl

private theorem mapSimdLanes_false8_eq_foldl (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    Arm64.mapSimdLanes false 8 v f =
      (List.range 8).foldl (fun acc j =>
        acc ||| (((f ((v >>> (j * 8)) &&& 0xff#128)) &&& 0xff#128) <<< (j * 8))) 0#128 := by
  dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl

private theorem zipSimdLanes_true8_eq_foldl (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    Arm64.zipSimdLanes true 8 vn vm f =
      (List.range 16).foldl (fun acc j =>
        acc ||| (((f ((vn >>> (j * 8)) &&& 0xff#128)
                     ((vm >>> (j * 8)) &&& 0xff#128)) &&& 0xff#128) <<< (j * 8))) 0#128 := by
  dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem mask8_shift_eq_zeroExtend_lane8 (v : BitVec 128) (j : Nat) :
    (v >>> (j * 8)) &&& 0xff#128 = (lane8 v j).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.zeroExtend_eq_setWidth]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hk,
    decide_true, Bool.true_and, lane8, BitVec.getLsbD_setWidth, mask8_getLsbD]
  by_cases hk8 : k < 8 <;> simp [hk8]

theorem lane8_mapSimdLanes_true8 (v : BitVec 128) (f : BitVec 128 → BitVec 128)
    {i : Nat} (hi : i < 16) :
    lane8 (Arm64.mapSimdLanes true 8 v f) i =
      (f ((lane8 v i).zeroExtend 128)).setWidth 8 := by
  rw [mapSimdLanes_true8_eq_foldl, lane8_foldl_range 16 _ hi]
  simp [hi, mask8_shift_eq_zeroExtend_lane8]

theorem lane8_mapSimdLanes_false8 (v : BitVec 128) (f : BitVec 128 → BitVec 128)
    {i : Nat} (hi : i < 16) :
    lane8 (Arm64.mapSimdLanes false 8 v f) i =
      if i < 8 then (f ((lane8 v i).zeroExtend 128)).setWidth 8 else 0#8 := by
  rw [mapSimdLanes_false8_eq_foldl, lane8_foldl_range 8 _ hi]
  by_cases hi8 : i < 8 <;> simp [hi8, mask8_shift_eq_zeroExtend_lane8]

theorem lane8_zipSimdLanes_true8 (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (Arm64.zipSimdLanes true 8 vn vm f) i =
      (f ((lane8 vn i).zeroExtend 128) ((lane8 vm i).zeroExtend 128)).setWidth 8 := by
  rw [zipSimdLanes_true8_eq_foldl, lane8_foldl_range 16 _ hi]
  simp [hi, mask8_shift_eq_zeroExtend_lane8]

theorem hex_invalid_mask_byte (c : BitVec 8) :
    let d := c + 0xd0#8
    let a := (c ||| 0x20#8) + 0x99#8
    let mDigit : BitVec 8 := if BitVec.ult 0x09#8 d then 0xff#8 else 0x00#8
    let mAlpha : BitVec 8 := if BitVec.ult a 0xfa#8 then 0xff#8 else 0x00#8
    (mDigit &&& mAlpha) = (if isAsciiHexByte c then 0x00#8 else 0xff#8) := by
  revert c; decide

theorem hex_decode_nibble_of_valid {c : BitVec 8} (hc : isAsciiHexByte c = true) :
    let d := c + 0xd0#8
    let mDigit : BitVec 8 := if BitVec.ult 0x09#8 d then 0xff#8 else 0x00#8
    let alphaVal := (c ||| 0x20#8) + 0xa9#8
    (alphaVal ^^^ ((alphaVal ^^^ d) &&& ~~~mDigit)) = decodeHexNibble c := by
  revert hc; revert c; decide

theorem hex_encode_hi_byte (upper : Bool) (b : BitVec 8) :
    let shiftAdd : BitVec 8 := if upper then 0x07#8 else 0x27#8
    let hiNib := b >>> 4
    let cmpMask : BitVec 8 := if BitVec.ult 0x9f#8 b then 0xff#8 else 0x00#8
    ((cmpMask &&& shiftAdd) + (hiNib + 0x30#8)) = encodeHexNibble upper (b >>> 4) := by
  cases upper <;> revert b <;> decide

theorem hex_encode_lo_byte (upper : Bool) (b : BitVec 8) :
    let shiftAdd : BitVec 8 := if upper then 0x07#8 else 0x27#8
    let loNib := b &&& 0x0f#8
    let cmpMask : BitVec 8 := if BitVec.ult 0x09#8 loNib then 0xff#8 else 0x00#8
    ((cmpMask &&& shiftAdd) + (loNib + 0x30#8)) = encodeHexNibble upper (b &&& 0x0f#8) := by
  cases upper <;> revert b <;> decide

theorem split_bytes32_as_q2 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have h1 : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have h2 : bs.drop 16 = (bs.drop 16).take 16 := by rw [List.take_of_length_le (by simp [hlen])]
  rw [h2] at h1; exact h1

theorem split_bytes16_as_d2 {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    bs = leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE bs 8) := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have h1 : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have h2 : bs.drop 8 = (bs.drop 8).take 8 := by rw [List.take_of_length_le (by simp [hlen])]
  rw [h2] at h1; exact h1

theorem ult_zeroExtend128_8 (a b : BitVec 8) :
    (b.zeroExtend 128).ult (a.zeroExtend 128) = b.ult a := by
  have ha : a.toNat < 2 ^ 128 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 128 := Nat.lt_trans b.isLt (by decide)
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem setWidth8_add_zeroExtend128 (a b : BitVec 8) :
    (a.zeroExtend 128 + b.zeroExtend 128).setWidth 8 = a + b := by
  apply BitVec.eq_of_toNat_eq; simp

theorem setWidth8_shl4_zeroExtend128 (a : BitVec 8) :
    ((a.zeroExtend 128) <<< 4).setWidth 8 = a <<< 4 := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]

theorem setWidth8_ushr4_zeroExtend128 (a : BitVec 8) :
    ((a.zeroExtend 128) >>> 4).setWidth 8 = a >>> 4 := by
  have ha : a.toNat < 2 ^ 128 := Nat.lt_trans a.isLt (by decide)
  have ha8 : a.toNat / 16 < 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha8]

theorem setWidth8_ite_255_0 (p : Bool) :
    (if p = true then 255#128 else 0#128).setWidth 8 = if p then 0xff#8 else 0x00#8 := by
  cases p <;> rfl

theorem lane8_const_eq (v : BitVec 128) (b : BitVec 8)
    (h : ∀ k : Fin 16, lane8 v k.val = b) {i : Nat} (hi : i < 16) :
    lane8 v i = b :=
  h ⟨i, hi⟩

theorem lane8_evalSimdPermute_uzp1 (vn vm : BitVec 128) {j : Nat} (hj : j < 16) :
    lane8 (Carbon.evalSimdPermuteVal true 0#2 1#3 vn vm) j =
      if j < 8 then lane8 vn (2 * j) else lane8 vm (2 * (j - 8)) := by
  rw [Carbon.evalSimdPermuteVal_uzp1_16b, Carbon.Pure.lane8_uzp1 vn vm hj]

theorem lane8_evalSimdPermute_uzp2 (vn vm : BitVec 128) {j : Nat} (hj : j < 16) :
    lane8 (Carbon.evalSimdPermuteVal true 0#2 5#3 vn vm) j =
      if j < 8 then lane8 vn (2 * j + 1) else lane8 vm (2 * (j - 8) + 1) := by
  rw [Carbon.evalSimdPermuteVal_uzp2_16b, Carbon.Pure.lane8_uzp2 vn vm hj]

theorem lane8_evalSimdPermute_zip1 (vn vm : BitVec 128) {j : Nat} (hj : j < 16) :
    lane8 (Carbon.evalSimdPermuteVal true 0#2 3#3 vn vm) j =
      if j % 2 = 0 then lane8 vn (j / 2) else lane8 vm (j / 2) := by
  rw [Carbon.evalSimdPermuteVal_zip1_16b, Carbon.Pure.lane8_zip1 vn vm hj]

@[expose] def hexInvalidHalf (v : BitVec 128) : BitVec 128 :=
  (Arm64.zipSimdLanes true 8
      (Arm64.zipSimdLanes true 8 v 277563656155118432942674189591403090128#128 (fun a b => a + b))
      12009965891327239886942633203474172169#128
      (fun a b => if b.ult a = true then 255#128 else 0#128)) &&&
    Arm64.zipSimdLanes true 8 333610163647978885748406477874282560250#128
      (Arm64.zipSimdLanes true 8 (v ||| 42702100946941297375796029167908167712#128)
        204169420152563078078024764459060926873#128 (fun a b => a + b))
      (fun a b => if b.ult a = true then 255#128 else 0#128)

private theorem lane8_hexInvalidHalf (v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (hexInvalidHalf v) i = if isAsciiHexByte (lane8 v i) then 0x00#8 else 0xff#8 := by
  have hc20 : lane8 42702100946941297375796029167908167712#128 i = 0x20#8 :=
    lane8_const_eq _ _ (by decide) hi
  have hcd0 : lane8 277563656155118432942674189591403090128#128 i = 0xd0#8 :=
    lane8_const_eq _ _ (by decide) hi
  have hc99 : lane8 204169420152563078078024764459060926873#128 i = 0x99#8 :=
    lane8_const_eq _ _ (by decide) hi
  have hc09 : lane8 12009965891327239886942633203474172169#128 i = 0x09#8 :=
    lane8_const_eq _ _ (by decide) hi
  have hcfa : lane8 333610163647978885748406477874282560250#128 i = 0xfa#8 :=
    lane8_const_eq _ _ (by decide) hi
  unfold hexInvalidHalf
  rw [Carbon.Pure.lane8_and, lane8_zipSimdLanes_true8 _ _ _ hi, lane8_zipSimdLanes_true8 _ _ _ hi,
      lane8_zipSimdLanes_true8 _ _ _ hi, lane8_zipSimdLanes_true8 _ _ _ hi, Carbon.Pure.lane8_orr,
      hc20, hcd0, hc99, hc09, hcfa, setWidth8_add_zeroExtend128, setWidth8_add_zeroExtend128,
      ult_zeroExtend128_8, ult_zeroExtend128_8, setWidth8_ite_255_0, setWidth8_ite_255_0]
  exact hex_invalid_mask_byte (lane8 v i)

@[expose] def hexDecodeHalf (v : BitVec 128) : BitVec 128 :=
  let a := Arm64.zipSimdLanes true 8 (v ||| 42702100946941297375796029167908167712#128)
    225520470626033726765922779043015010729#128 (fun x y => x + y)
  let d := Arm64.zipSimdLanes true 8 v 277563656155118432942674189591403090128#128 (fun x y => x + y)
  let m := Arm64.zipSimdLanes true 8 d 12009965891327239886942633203474172169#128
    (fun x y => if y.ult x = true then 255#128 else 0#128)
  XorOp.xor a (AndOp.and (XorOp.xor a d) m.not)

set_option maxHeartbeats 400000 in
private theorem lane8_hexDecodeHalf (v : BitVec 128) {i : Nat} (hi : i < 16)
    (hvalid : isAsciiHexByte (lane8 v i) = true) :
    lane8 (hexDecodeHalf v) i = decodeHexNibble (lane8 v i) := by
  have hc20 : lane8 42702100946941297375796029167908167712#128 i = 0x20#8 :=
    lane8_const_eq _ _ (by decide) hi
  have hcd0 : lane8 277563656155118432942674189591403090128#128 i = 0xd0#8 :=
    lane8_const_eq _ _ (by decide) hi
  have hca9 : lane8 225520470626033726765922779043015010729#128 i = 0xa9#8 :=
    lane8_const_eq _ _ (by decide) hi
  have hc09 : lane8 12009965891327239886942633203474172169#128 i = 0x09#8 :=
    lane8_const_eq _ _ (by decide) hi
  change lane8 (
    (Arm64.zipSimdLanes true 8 (v ||| 42702100946941297375796029167908167712#128)
      225520470626033726765922779043015010729#128 (fun x y => x + y)) ^^^
    (((Arm64.zipSimdLanes true 8 (v ||| 42702100946941297375796029167908167712#128)
        225520470626033726765922779043015010729#128 (fun x y => x + y)) ^^^
      (Arm64.zipSimdLanes true 8 v 277563656155118432942674189591403090128#128 (fun x y => x + y))) &&&
      ~~~(Arm64.zipSimdLanes true 8
        (Arm64.zipSimdLanes true 8 v 277563656155118432942674189591403090128#128 (fun x y => x + y))
        12009965891327239886942633203474172169#128
        (fun x y => if y.ult x = true then 255#128 else 0#128)))) i = _
  simp only [Carbon.Pure.lane8_eor, Carbon.Pure.lane8_and, Carbon.Pure.lane8_orr,
    Carbon.Pure.lane8_not _ hi, lane8_zipSimdLanes_true8 _ _ _ hi,
    hc20, hcd0, hca9, hc09, setWidth8_add_zeroExtend128, ult_zeroExtend128_8, setWidth8_ite_255_0]
  exact hex_decode_nibble_of_valid hvalid

private theorem umaxv_foldl_00_ff (vn : BitVec 128) (n : Nat) (hn : n ≤ 16)
    (h01 : ∀ i, i < n → lane8 vn i = 0x00#8 ∨ lane8 vn i = 0xff#8) :
    (List.range n).foldl (fun cur i =>
      let lane := (vn >>> (i * 8)) &&& 255#128
      if BitVec.ult cur lane then lane else cur) 0#128 =
      if (List.range n).all (fun i => lane8 vn i == 0x00#8) then 0#128 else 0xff#128 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        ih (by omega) (fun i hi => h01 i (by omega)), mask8_shift_eq_zeroExtend_lane8 vn m]
    rcases h01 m (by omega) with hm0 | hmff
    · cases hall : (List.range m).all (fun i => lane8 vn i == 0x00#8) <;> simp [hm0] <;> decide
    · cases hall : (List.range m).all (fun i => lane8 vn i == 0x00#8) <;> simp [hmff] <;> decide

private theorem simdUmaxvVal_00_ff_bit0 (vn : BitVec 128)
    (h01 : ∀ i, i < 16 → lane8 vn i = 0x00#8 ∨ lane8 vn i = 0xff#8) :
    (!(BitVec.truncate 32 (Carbon.simdUmaxvVal 16 8 255#128 vn)).getLsbD 0) =
      (List.range 16).all (fun i => lane8 vn i == 0x00#8) := by
  have heq : Carbon.simdUmaxvVal 16 8 255#128 vn =
      (List.range 16).foldl (fun cur i =>
        let lane := (vn >>> (i * 8)) &&& 255#128
        if BitVec.ult cur lane then lane else cur) 0#128 := by
    dsimp only [Carbon.simdUmaxvVal]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', show [:16].size = 16 from rfl,
      List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
      Id.run, Pure.pure, Bind.bind, ← apply_ite ForInStep.yield]; rfl
  rw [heq, umaxv_foldl_00_ff vn 16 (by decide) h01]
  cases (List.range 16).all (fun i => lane8 vn i == 0x00#8) <;> decide

private theorem list_all_and_swap {α : Type} (xs : List α) (f g : α → Bool) :
    xs.all (fun x => f x && g x) = (xs.all g && xs.all f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, ih]
    cases f x <;> cases g x <;> cases xs.all g <;> cases xs.all f <;> rfl

theorem hexInvalidOr_tbz_eq_all (qLo qHi : BitVec 128) :
    (!(BitVec.truncate 32
        (Carbon.simdUmaxvVal 16 8 255#128 (hexInvalidHalf qHi ||| hexInvalidHalf qLo))).getLsbD 0) =
      (leBytes128 qLo ++ leBytes128 qHi).all isAsciiHexByte := by
  have h01 : ∀ i, i < 16 →
      lane8 (hexInvalidHalf qHi ||| hexInvalidHalf qLo) i = 0x00#8 ∨
      lane8 (hexInvalidHalf qHi ||| hexInvalidHalf qLo) i = 0xff#8 := by
    intro i hi
    rw [Carbon.Pure.lane8_orr, lane8_hexInvalidHalf qHi hi, lane8_hexInvalidHalf qLo hi]
    cases isAsciiHexByte (lane8 qHi i) <;> cases isAsciiHexByte (lane8 qLo i) <;> simp
  rw [simdUmaxvVal_00_ff_bit0 _ h01, leBytes128_eq_lanes8, leBytes128_eq_lanes8, List.all_append]
  have hlane : ∀ i (hi : i < 16),
      (lane8 (hexInvalidHalf qHi ||| hexInvalidHalf qLo) i == 0x00#8) =
        (isAsciiHexByte (lane8 qHi i) && isAsciiHexByte (lane8 qLo i)) := by
    intro i hi
    rw [Carbon.Pure.lane8_orr, lane8_hexInvalidHalf qHi hi, lane8_hexInvalidHalf qLo hi]
    cases isAsciiHexByte (lane8 qHi i) <;> cases isAsciiHexByte (lane8 qLo i) <;> rfl
  have h1 :
      ((List.range 16).all fun i => lane8 (hexInvalidHalf qHi ||| hexInvalidHalf qLo) i == 0x00#8) =
        ((List.range 16).all fun i =>
          isAsciiHexByte (lane8 qHi i) && isAsciiHexByte (lane8 qLo i)) := by
    dsimp only [List.range, List.range.loop, List.all]
    simp only [hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide),
      hlane 4 (by decide), hlane 5 (by decide), hlane 6 (by decide), hlane 7 (by decide),
      hlane 8 (by decide), hlane 9 (by decide), hlane 10 (by decide), hlane 11 (by decide),
      hlane 12 (by decide), hlane 13 (by decide), hlane 14 (by decide), hlane 15 (by decide)]
  rw [h1, list_all_and_swap]
  dsimp only [lanes8, List.range, List.range.loop, List.map, List.all]

theorem leBytes128_decodeHex32_eq (qLo qHi : BitVec 128)
    (hall : (leBytes128 qLo ++ leBytes128 qHi).all isAsciiHexByte = true) :
    leBytes128
      ((Arm64.mapSimdLanes true 8
          (Carbon.evalSimdPermuteVal true 0#2 1#3 (hexDecodeHalf qLo) (hexDecodeHalf qHi))
          (fun lane => lane <<< 4)) |||
        Carbon.evalSimdPermuteVal true 0#2 5#3 (hexDecodeHalf qLo) (hexDecodeHalf qHi)) =
      decodeHex32Bytes (leBytes128 qLo ++ leBytes128 qHi) := by
  have hall' : ∀ k, k < 32 → isAsciiHexByte ((leBytes128 qLo ++ leBytes128 qHi).getD k 0#8) = true := by
    intro k hk
    have hlen : (leBytes128 qLo ++ leBytes128 qHi).length = 32 := by simp
    have hmem : (leBytes128 qLo ++ leBytes128 qHi)[k]'(by omega) ∈ leBytes128 qLo ++ leBytes128 qHi :=
      List.getElem_mem _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.all_eq_true.mp hall _ hmem
  have hget_lo : ∀ k, k < 16 → (leBytes128 qLo ++ leBytes128 qHi).getD k 0#8 = lane8 qLo k := by
    intro k hk
    have hlenLo : (leBytes128 qLo).length = 16 := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, Carbon.Pure.getD_leBytes128]
  have hget_hi : ∀ k, k < 16 → (leBytes128 qLo ++ leBytes128 qHi).getD (16 + k) 0#8 = lane8 qHi k := by
    intro k hk
    have hlenLo : (leBytes128 qLo).length = 16 := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show 16 + k - (leBytes128 qLo).length = k by omega,
        ← List.getD_eq_getElem?_getD, Carbon.Pure.getD_leBytes128]
  rw [leBytes128_eq_lanes8]
  apply List.ext_getElem
  · simp [decodeHex32Bytes]
  · intro i hi1 _hi2
    have hi : i < 16 := by simpa using hi1
    rw [Carbon.Pure.getElem_lanes8]
    simp only [decodeHex32Bytes, List.getElem_map, List.getElem_range]
    rw [Carbon.Pure.lane8_orr, lane8_mapSimdLanes_true8 _ _ hi,
        setWidth8_shl4_zeroExtend128, lane8_evalSimdPermute_uzp1 _ _ hi, lane8_evalSimdPermute_uzp2 _ _ hi]
    by_cases hi8 : i < 8
    · have h2i : 2 * i < 16 := by omega
      have h2i1 : 2 * i + 1 < 16 := by omega
      have hv0 : isAsciiHexByte (lane8 qLo (2 * i)) = true := by
        rw [← hget_lo (2 * i) h2i]; exact hall' (2 * i) (by omega)
      have hv1 : isAsciiHexByte (lane8 qLo (2 * i + 1)) = true := by
        rw [← hget_lo (2 * i + 1) h2i1]; exact hall' (2 * i + 1) (by omega)
      simp only [hi8, ↓reduceIte,
        lane8_hexDecodeHalf qLo h2i hv0, lane8_hexDecodeHalf qLo h2i1 hv1,
        hget_lo (2 * i) h2i, hget_lo (2 * i + 1) h2i1]
    · have hsub0 : 2 * (i - 8) < 16 := by omega
      have hsub1 : 2 * (i - 8) + 1 < 16 := by omega
      have hv0 : isAsciiHexByte (lane8 qHi (2 * (i - 8))) = true := by
        rw [← hget_hi (2 * (i - 8)) hsub0]; exact hall' (16 + 2 * (i - 8)) (by omega)
      have hv1 : isAsciiHexByte (lane8 qHi (2 * (i - 8) + 1)) = true := by
        rw [← hget_hi (2 * (i - 8) + 1) hsub1]; exact hall' (16 + (2 * (i - 8) + 1)) (by omega)
      have he0 : 2 * i = 16 + 2 * (i - 8) := by omega
      have he1 : 2 * i + 1 = 16 + (2 * (i - 8) + 1) := by omega
      simp only [hi8, ↓reduceIte]
      rw [lane8_hexDecodeHalf qHi hsub0 hv0, lane8_hexDecodeHalf qHi hsub1 hv1,
          he1, he0, hget_hi (2 * (i - 8)) hsub0, hget_hi (2 * (i - 8) + 1) hsub1]

end LibsignalBinary.Proofs.Wire.UuidDefs
