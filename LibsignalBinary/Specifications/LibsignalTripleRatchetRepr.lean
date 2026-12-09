/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.Wire.ByteUtils
import Init.Data.String.Lemmas.Basic
import Init.Data.ByteArray.Lemmas

/-!
# Pure address parsers and byte encodings of libsignal protocol addresses

**Trusted: definitions used by the statement.** Every definition in this file (`ServiceIdParser`,
`UuidParser`, `addrBytes`, `hyphenatedLength`, `kindByte`, `pniPrefix`, `serviceIdParse`,
`tryParseHyphenated`, `utf8`, `uuidTryParse`, `hexNibble`, `decodeHex`, `decodeHex32`,
`parseSimple`, `hyphen`, `parseHyphenated`, and `urnPrefix`) is in the transitive definition cone of
`Computational/Theorems/`. See `Computational/docs/TRUSTED_BASE.md`.

The trusted part is the pure address-parsing model: `uuidTryParse` (uuid 1.26.1's
`Uuid::try_parse`), `serviceIdParse` (libsignal's `ServiceId::parse_from_service_id_string`), and
the per-address bytes `addrBytes`, from which `serializedPartyAddresses` builds the sender /
recipient address bytes.
-/

@[expose] public section

namespace CryptoVerification.LibsignalTripleRatchetRepr

export CryptoVerification.Wire (utf8)

/-! ## `ProtocolAddress` and `ServiceId` parsing -/

/-- A `ServiceId` parser on name bytes: the `ServiceId` of a name, or `none`. The `Bool` is the kind
(`false` = `Aci`, tag 0; `true` = `Pni`, tag 1), the vector the UUID. -/
abbrev ServiceIdParser := List (BitVec 8) → Option (Bool × List.Vector (BitVec 8) 16)

/-- A `uuid::Uuid::try_parse` on the input bytes: the 16 UUID bytes (`Ok`), or `none` (`Err`). -/
abbrev UuidParser := List (BitVec 8) → Option (List.Vector (BitVec 8) 16)

/-! ### `uuid::Uuid::try_parse` (uuid 1.26.1) -/

/-- `decode_hex32`'s per-byte map (`src/parser.rs:289–305`): `digit = c - '0'` if `< 10`, else
`alpha = (c | 0x20) - 'a'` if `< 6`, as `alpha + 10`; any other byte is bad (`none`). -/
def hexNibble (c : BitVec 8) : Option (BitVec 8) :=
  if c - 0x30#8 < 10#8 then some (c - 0x30#8)
  else if (c ||| 0x20#8) - 0x61#8 < 6#8 then some ((c ||| 0x20#8) - 0x61#8 + 10#8)
  else none

/-- `decode_hex32`'s byte assembly (`src/parser.rs:310–321`) on a list of hex digits: each pair
`(hi, lo)` gives `(hi << 4) | lo`; `none` if any digit is bad. -/
def decodeHex : List (BitVec 8) → Option (List (BitVec 8))
  | hi :: lo :: rest => do
    let h ← hexNibble hi
    let l ← hexNibble lo
    let r ← decodeHex rest
    return ((h <<< 4) ||| l) :: r
  | _ => some []

/-- `decode_hex32(hex: &[u8; 32])` (`src/parser.rs:283–322`): the 16 bytes, or `none`. -/
def decodeHex32 (hex : List (BitVec 8)) : Option (List.Vector (BitVec 8) 16) :=
  (decodeHex hex).bind fun bs => if h : bs.length = 16 then some ⟨bs, h⟩ else none

/-- `parse_simple(s, _)` (`src/parser.rs:188–225`): 32 hex digits. -/
def parseSimple (s : List (BitVec 8)) : Option (List.Vector (BitVec 8) 16) :=
  if s.length = 32 then decodeHex32 s else none

/-- The byte `'-'`. -/
def hyphen : BitVec 8 := 0x2d#8

/-- `parse_hyphenated(s)` (`src/parser.rs:228–278`): 36 bytes, `'-'` at positions 8, 13, 18 and 23,
the other 32 bytes hex digits, gathered in order. -/
def parseHyphenated (s : List (BitVec 8)) : Option (List.Vector (BitVec 8) 16) :=
  if s.length = 36 ∧ s[8]? = some hyphen ∧ s[13]? = some hyphen ∧ s[18]? = some hyphen ∧
      s[23]? = some hyphen then
    decodeHex32 (s.take 8 ++ (s.drop 9).take 4 ++ (s.drop 14).take 4 ++ (s.drop 19).take 4 ++
      s.drop 24)
  else none

/-- The prefix `urn:uuid:` (`src/parser.rs:157`). -/
def urnPrefix : List (BitVec 8) := utf8 "urn:uuid:"

/-- **`uuid::Uuid::try_parse`** (uuid 1.26.1, `src/parser.rs:110–112, 136–163`):
`some u` = `Ok(Uuid::from_bytes(u))`, `none` = `Err(ParseOther)`. -/
def uuidTryParse : UuidParser := fun input =>
  if input.length = 32 then parseSimple input
  else if input.length = 36 then parseHyphenated input
  else if input.length = 38 ∧ input.head? = some 0x7b#8 ∧ input.getLast? = some 0x7d#8 then
    parseHyphenated ((input.drop 1).take 36)
  else if input.length = 45 ∧ urnPrefix.isPrefixOf input then
    parseHyphenated (input.drop urnPrefix.length)
  else none

/-- The prefix `"PNI:"` of a PNI's string form (`core/src/address.rs:273`). -/
def pniPrefix : List (BitVec 8) := utf8 "PNI:"

/-- Guard (kernel-checked): `pniPrefix` is `[0x50, 0x4e, 0x49, 0x3a]`. -/
theorem pniPrefix_word : pniPrefix = [0x50#8, 0x4e#8, 0x49#8, 0x3a#8] := by
  unfold pniPrefix utf8
  have h1 : "PNI:" = String.ofList (['P'] ++ ['N'] ++ ['I'] ++ [':']) := by decide
  rw [h1, String.toUTF8_eq_toByteArray, String.toByteArray_ofList,
    List.utf8Encode_append, List.utf8Encode_append, List.utf8Encode_append,
    List.utf8Encode_singleton, List.utf8Encode_singleton,
    List.utf8Encode_singleton, List.utf8Encode_singleton]
  have hP : String.utf8EncodeChar 'P' = [('P' : Char).val.toUInt8] :=
    String.utf8EncodeChar_eq_singleton (by decide)
  have hN : String.utf8EncodeChar 'N' = [('N' : Char).val.toUInt8] :=
    String.utf8EncodeChar_eq_singleton (by decide)
  have hI : String.utf8EncodeChar 'I' = [('I' : Char).val.toUInt8] :=
    String.utf8EncodeChar_eq_singleton (by decide)
  have hC : String.utf8EncodeChar ':' = [(':' : Char).val.toUInt8] :=
    String.utf8EncodeChar_eq_singleton (by decide)
  rw [hP, hN, hI, hC]
  simp only [← List.toByteArray_append, List.cons_append, List.nil_append]
  have hba : (['P'.val.toUInt8, 'N'.val.toUInt8, 'I'.val.toUInt8, ':'.val.toUInt8].toByteArray) =
      ByteArray.mk #['P'.val.toUInt8, 'N'.val.toUInt8, 'I'.val.toUInt8, ':'.val.toUInt8] := by
    apply ByteArray.ext
    exact List.data_toByteArray
  rw [hba]
  simp [ByteArray.toList, ByteArray.toList.loop, ByteArray.size]
  decide

/-- `uuid::fmt::Hyphenated::LENGTH` (uuid 1.26.1, `src/fmt.rs:366`). -/
def hyphenatedLength : Nat := 36

/-- `try_parse_hyphenated` (`core/src/address.rs:264–271`): `Uuid::try_parse(input).ok()` if the
input has exactly `hyphenatedLength` bytes, else `None` without calling it. -/
def tryParseHyphenated (uuidParse : UuidParser) (input : List (BitVec 8)) :
    Option (List.Vector (BitVec 8) 16) :=
  if input.length = hyphenatedLength then uuidParse input else none

/-- **`ServiceId::parse_from_service_id_string` (`core/src/address.rs:263–280`)** over a
`Uuid::try_parse`. -/
def serviceIdParse (uuidParse : UuidParser) : ServiceIdParser := fun input =>
  if pniPrefix.isPrefixOf input then
    (tryParseHyphenated uuidParse (input.drop pniPrefix.length)).map fun u => (true, u)
  else
    (tryParseHyphenated uuidParse input).map fun u => (false, u)

/-- `ServiceIdKind`'s byte: `Aci` = 0, `Pni` = 1. -/
def kindByte (pni : Bool) : BitVec 8 := if pni then 1#8 else 0#8

/-- The 18 bytes `kind ‖ uuid ‖ device` of one address
(`ServiceId::service_id_fixed_width_binary`, `core/src/address.rs:212–216`, then the device). -/
def addrBytes (sid : Bool × List.Vector (BitVec 8) 16) (device : BitVec 8) : List (BitVec 8) :=
  kindByte sid.1 :: (sid.2.toList ++ [device])

end CryptoVerification.LibsignalTripleRatchetRepr
