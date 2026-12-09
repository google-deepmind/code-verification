/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto.Types

/-!
# SPQR V1: `prost` 0.14.4 Wire Format and Field Codecs

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 2 of `LibsignalSpqrV1/Proto.lean`: `Proto.WireType`, `Proto.DecodeErr`, varint/tag/key decoders and encoders, and `skipField`/`mergeFieldsLoop`.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

/-! ## 2. `prost` 0.14.4 wire format, varint, tag/wire-type, and field codecs (`namespace Proto`) -/

namespace Proto

/-- `prost::encoding::WireType`. -/
inductive WireType where
  | varint | SixtyFourBit | lengthDelimited | startGroup | endGroup | ThirtyTwoBit
  deriving DecidableEq, Repr, Inhabited

namespace WireType
def ofU64? (v : BitVec 64) : Option WireType :=
  if v == 0#64 then some .varint else if v == 1#64 then some .SixtyFourBit
  else if v == 2#64 then some .lengthDelimited else if v == 3#64 then some .startGroup
  else if v == 4#64 then some .endGroup else if v == 5#64 then some .ThirtyTwoBit else none
def toU32 : WireType → BitVec 32
  | .varint => 0#32 | .SixtyFourBit => 1#32 | .lengthDelimited => 2#32
  | .startGroup => 3#32 | .endGroup => 4#32 | .ThirtyTwoBit => 5#32
end WireType

/-- `prost::DecodeError` kinds. -/
inductive DecodeErr where
  | invalidVarint | bufferUnderflow | invalidWireType (v : BitVec 64)
  | invalidKey (key : BitVec 64) | invalidTag (tag : BitVec 32)
  | unexpectedWireType (expected actual : WireType) | unexpectedEndGroupTag | recursionLimitExceeded
  deriving DecidableEq, Repr, Inhabited

def RECURSION_LIMIT : Nat := 100
def MIN_TAG : BitVec 32 := 1#32

/-- LEB128 varint decoder (`prost::encoding::varint::decode_varint_slow`): 1 to 10 bytes, with the
10th byte required to be `< 0x02`. -/
def decodeVarintAux : Nat → Nat → BitVec 64 → Bytes → Except DecodeErr (BitVec 64 × Bytes)
  | 0, _, _, _ => .error .invalidVarint
  | fuel + 1, idx, acc, bs =>
    match bs with
    | [] => .error .bufferUnderflow
    | b :: rest =>
      if idx == 9 then
        if b ≥ 0x02#8 then .error .invalidVarint
        else .ok (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 63), rest)
      else
        let acc' := acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7))
        if b < 0x80#8 then .ok (acc', rest)
        else decodeVarintAux fuel (idx + 1) acc' rest

def decodeVarint (bs : Bytes) : Except DecodeErr (BitVec 64 × Bytes) := decodeVarintAux 10 0 0#64 bs

def encodeVarintAux : Nat → BitVec 64 → Bytes
  | 0, v => [v.truncate 8]
  | fuel + 1, v =>
    if v < 0x80#64 then [v.truncate 8]
    else ((v.truncate 8 ||| 0x80#8)) :: encodeVarintAux fuel (v >>> 7)

/-- `prost::encoding::varint::encode_varint`. -/
def encodeVarint (v : BitVec 64) : Bytes := encodeVarintAux 10 v
def encodedLenVarint (v : BitVec 64) : Nat := (encodeVarint v).length

/-- `prost::encoding::decode_key`: validates `key ≤ u32::MAX`, 3-bit `WireType`, and `tag ≥ 1`. -/
def decodeKey (bs : Bytes) : Except DecodeErr ((BitVec 32 × WireType) × Bytes) := do
  let (key, rest) ← decodeVarint bs
  if key > 0xffffffff#64 then .error (.invalidKey key)
  else
    let wt ← match WireType.ofU64? (key &&& 0x7#64) with
      | some w => .ok w
      | none => .error (.invalidWireType (key &&& 0x7#64))
    let tag : BitVec 32 := (key >>> 3).truncate 32
    if tag < MIN_TAG then .error (.invalidTag tag) else .ok ((tag, wt), rest)

def encodeKey (tag : BitVec 32) (wt : WireType) : Bytes :=
  encodeVarint (((tag <<< 3) ||| wt.toU32).zeroExtend 64)
def keyLen (tag : BitVec 32) : Nat := encodedLenVarint ((tag <<< 3).zeroExtend 64)

def checkWireType (expected actual : WireType) : Except DecodeErr Unit :=
  if expected != actual then .error (.unexpectedWireType expected actual) else .ok ()

def takeExact : Nat → Bytes → Except DecodeErr (Bytes × Bytes)
  | 0, bs => .ok ([], bs)
  | _ + 1, [] => .error .bufferUnderflow
  | n + 1, b :: rest => do let (hd, tl) ← takeExact n rest; .ok (b :: hd, tl)

def dropExact : Nat → Bytes → Except DecodeErr Bytes
  | 0, bs => .ok bs
  | _ + 1, [] => .error .bufferUnderflow
  | n + 1, _ :: rest => dropExact n rest

def skipGroupLoop (skipInner : WireType → BitVec 32 → Bytes → Except DecodeErr Bytes) :
    Nat → BitVec 32 → Bytes → Except DecodeErr Bytes
  | 0, _, _ => .error .bufferUnderflow
  | fuel + 1, groupTag, bs => do
    let ((innerTag, innerWt), rest) ← decodeKey bs
    if innerWt == .endGroup then
      if innerTag != groupTag then .error .unexpectedEndGroupTag else .ok rest
    else do
      let rest' ← skipInner innerWt innerTag rest
      skipGroupLoop skipInner fuel groupTag rest'

def skipFieldNonGroup (wt : WireType) (bs : Bytes) : Except DecodeErr Bytes :=
  match wt with
  | .varint => do let (_, rest) ← decodeVarint bs; .ok rest
  | .ThirtyTwoBit => dropExact 4 bs
  | .SixtyFourBit => dropExact 8 bs
  | .lengthDelimited => do let (len, rest) ← decodeVarint bs; dropExact len.toNat rest
  | _ => .error .unexpectedEndGroupTag

/-- `prost::encoding::skip_field`, checking `depth > 0` before dispatching on `wt`. -/
def skipFieldAux : Nat → WireType → BitVec 32 → Bytes → Except DecodeErr Bytes
  | 0, _, _, _ => .error .recursionLimitExceeded
  | depth' + 1, wt, tag, bs =>
    if wt == .startGroup then skipGroupLoop (skipFieldAux depth') bs.length tag bs
    else skipFieldNonGroup wt bs

def skipField (wt : WireType) (tag : BitVec 32) (bs : Bytes) (depth : Nat) : Except DecodeErr Bytes :=
  skipFieldAux depth wt tag bs

def mergeUint32 (wt : WireType) (bs : Bytes) : Except DecodeErr (BitVec 32 × Bytes) := do
  checkWireType .varint wt; let (v, rest) ← decodeVarint bs; .ok (v.truncate 32, rest)
def mergeUint64 (wt : WireType) (bs : Bytes) : Except DecodeErr (BitVec 64 × Bytes) := do
  checkWireType .varint wt; decodeVarint bs
def mergeInt32 (wt : WireType) (bs : Bytes) : Except DecodeErr (BitVec 32 × Bytes) := do
  checkWireType .varint wt; let (v, rest) ← decodeVarint bs; .ok (v.truncate 32, rest)
def mergeBool (wt : WireType) (bs : Bytes) : Except DecodeErr (Bool × Bytes) := do
  checkWireType .varint wt; let (v, rest) ← decodeVarint bs; .ok (v != 0#64, rest)
def mergeBytes (wt : WireType) (bs : Bytes) : Except DecodeErr (Bytes × Bytes) := do
  checkWireType .lengthDelimited wt; let (len, rest) ← decodeVarint bs; takeExact len.toNat rest
def mergeRepeatedBytes (wt : WireType) (vals : List Bytes) (bs : Bytes) :
    Except DecodeErr (List Bytes × Bytes) := do
  let (b, rest) ← mergeBytes wt bs; .ok (vals ++ [b], rest)

def encodeUint32Field (tag : BitVec 32) (v : BitVec 32) : Bytes :=
  if v == 0#32 then [] else encodeKey tag .varint ++ encodeVarint (v.zeroExtend 64)
def encodeUint64Field (tag : BitVec 32) (v : BitVec 64) : Bytes :=
  if v == 0#64 then [] else encodeKey tag .varint ++ encodeVarint v
def encodeInt32Field (tag : BitVec 32) (v : BitVec 32) : Bytes :=
  if v == 0#32 then [] else encodeKey tag .varint ++ encodeVarint (v.signExtend 64)
def encodeBoolField (tag : BitVec 32) (v : Bool) : Bytes :=
  if v then encodeKey tag .varint ++ [1#8] else []
/-- Encodes a `bool` member of a `oneof` (always emitted, even when `false`). -/
def encodeBoolOneof (tag : BitVec 32) (v : Bool) : Bytes :=
  encodeKey tag .varint ++ encodeVarint (if v then 1#64 else 0#64)
def encodeBytesUncond (tag : BitVec 32) (v : Bytes) : Bytes :=
  encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 v.length) ++ v
def encodeBytesField (tag : BitVec 32) (v : Bytes) : Bytes :=
  if v.isEmpty then [] else encodeBytesUncond tag v
def encodeRepeatedBytes (tag : BitVec 32) (vs : List Bytes) : Bytes :=
  vs.foldr (fun v acc => encodeBytesUncond tag v ++ acc) []

def mergeFieldsLoop {M : Type}
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes)) :
    Nat → M → Bytes → Nat → Except DecodeErr M
  | _, m, [], _ => .ok m
  | 0, _, _ :: _, _ => .error .bufferUnderflow
  | fuel + 1, m, bs, depth => do
    let ((tag, wt), rest) ← decodeKey bs
    let (m', rest') ← mergeField m tag wt rest depth
    mergeFieldsLoop mergeField fuel m' rest' depth

/-- `prost::encoding::message::merge`: decodes a length-prefixed nested message with recursion
budget `depth`. -/
def mergeMessage {M : Type}
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (m : M) (bs : Bytes) (depth : Nat) : Except DecodeErr (M × Bytes) := do
  checkWireType .lengthDelimited wt
  match depth with
  | 0 => .error .recursionLimitExceeded
  | depth' + 1 => do
    let (len, rest) ← decodeVarint bs
    let (sub, after) ← takeExact len.toNat rest
    let m' ← mergeFieldsLoop mergeField sub.length m sub depth'
    .ok (m', after)

def mergeOptMessage {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (opt : Option M) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (Option M × Bytes) := do
  let (m', rest) ← mergeMessage mergeField wt (opt.getD default) bs depth; .ok (some m', rest)

def mergeRepeatedMessage {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (wt : WireType) (ms : List M) (bs : Bytes) (depth : Nat) :
    Except DecodeErr (List M × Bytes) := do
  let (m', rest) ← mergeMessage mergeField wt default bs depth; .ok (ms ++ [m'], rest)

def encodeMessage {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32) (m : M) : Bytes :=
  let raw := encodeRaw m
  encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 raw.length) ++ raw
def encodeOptMessage {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32) : Option M → Bytes
  | none => [] | some m => encodeMessage encodeRaw tag m
def encodeRepeatedMessage {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32) (ms : List M) : Bytes :=
  ms.foldr (fun m acc => encodeMessage encodeRaw tag m ++ acc) []

def mergeTopLevelMessage {M : Type}
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (m : M) (bs : Bytes) : Except DecodeErr M :=
  mergeFieldsLoop mergeField bs.length m bs RECURSION_LIMIT
def decodeTopLevelMessage {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (bs : Bytes) : Except DecodeErr M :=
  mergeTopLevelMessage mergeField default bs

end Proto

abbrev WireType := Proto.WireType
abbrev DecodeErr := Proto.DecodeErr

end CryptoVerification.LibsignalSpqrV1
