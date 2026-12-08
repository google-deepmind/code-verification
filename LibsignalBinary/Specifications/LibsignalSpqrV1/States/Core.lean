/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Wire
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth

/-!
# SPQR V1: Panics, Parameter APIs, and Incremental ML-KEM-768

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 1 of `LibsignalSpqrV1/States.lean`: byte helpers, `StatesPanic`/`StatesError`/`StatesResult`, `PolyApi`/`AuthApi`, and incremental ML-KEM-768 (`src/incremental_mlkem768.rs`).
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

/-! ## Byte helpers -/

/-- Big-endian 8-byte encoding (`u64::to_be_bytes`). -/
def u64ToBeBytes (v : BitVec 64) : Bytes :=
  [ v.extractLsb' 56 8, v.extractLsb' 48 8, v.extractLsb' 40 8, v.extractLsb' 32 8,
    v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb'  8 8, v.extractLsb'  0 8 ]

def bytesToVector? (n : Nat) (xs : Bytes) : Option (List.Vector (BitVec 8) n) :=
  if h : xs.length = n then some ⟨xs, h⟩ else none

/-! ## Panics and results (`src/incremental_mlkem768.rs`, `src/v1/`) -/

/-- Explicit Rust panic sites in `src/incremental_mlkem768.rs` and `src/v1/{unchunked,chunked}/`. -/
inductive StatesPanic where
  | spqr (p : SpqrPanic)
  | rngExhausted (needed available : Nat)
  | encaps1Failed
  | encaps2BadSize (esLen ekLen : Nat)
  | issue1275BadLen (esLen : Nat)
  | flipEndiannessBadLen (esLen : Nat)
  | decapsBadSize (dkLen ct1Len ct2Len : Nat)
  | unchunkedRecvCt1EpochMismatch (epoch selfEpoch : Epoch)
  | unchunkedRecvCt2EpochOverflow
  | unchunkedRecvHeaderEpochMismatch (epoch selfEpoch : Epoch)
  | unchunkedRecvEkEpochMismatch (epoch selfEpoch : Epoch)
  | unchunkedRecvNextEpochOverflow
  | unchunkedRecvNextEpochMismatch (expected nextEpoch : Epoch)
  | polyExpectFailed (site : String)
  | chunkedEpochMismatch (site : String) (epoch selfEpoch : Epoch)
  | decodedSliceBounds (site : String) (decodedLen splitAt : Nat)
  deriving DecidableEq, Repr, Inhabited

class ToStatesPanic (ε : Type) where
  toStatesPanic : ε → StatesPanic

instance : ToStatesPanic StatesPanic where
  toStatesPanic := id

instance : ToStatesPanic SpqrPanic where
  toStatesPanic := StatesPanic.spqr

def liftSpqrPanic {α : Type} (r : Except SpqrPanic α) : Except StatesPanic α :=
  match r with
  | .ok v => .ok v
  | .error p => .error (.spqr p)

instance : MonadLift (Except SpqrPanic) (Except StatesPanic) where
  monadLift r := liftSpqrPanic r

/-- Clean `Err(Error)` return versus Rust panic (`StatesPanic`). -/
inductive StatesError where
  | err (e : Error)
  | panic (p : StatesPanic)
  deriving DecidableEq, Repr, Inhabited

namespace StatesError

def isPanic : StatesError → Bool
  | .panic _ => true
  | .err _ => false

end StatesError

abbrev StatesResult (α : Type) := Except StatesError α

namespace StatesResult

def ofPanic {ε : Type} [ToStatesPanic ε] (r : Except ε α) : StatesResult α :=
  match r with
  | .ok v => .ok v
  | .error p => .error (.panic (ToStatesPanic.toStatesPanic p))

def ofError (r : Except Error α) : StatesResult α :=
  match r with
  | .ok v => .ok v
  | .error e => .error (.err e)

def isPanic (r : StatesResult α) : Bool :=
  match r with
  | .ok _ => false
  | .error e => e.isPanic

end StatesResult

/-! ## Parameter APIs: `PolyApi`, `AuthApi` -/

/-- Abstract polynomial erasure-coding interface (`src/encoding.rs`, `src/encoding/polynomial.rs`). -/
structure PolyApi where
  Chunk : Type
  PolynomialError : Type
  EncodingError : Type
  PolyEncoder : Type
  PolyDecoder : Type
  [decEqChunk : DecidableEq Chunk]
  [reprChunk : Repr Chunk]
  [inhabitedChunk : Inhabited Chunk]
  [decEqPolyErr : DecidableEq PolynomialError]
  [reprPolyErr : Repr PolynomialError]
  [decEqEncErr : DecidableEq EncodingError]
  [reprEncErr : Repr EncodingError]
  [decEqEncoder : DecidableEq PolyEncoder]
  [decEqDecoder : DecidableEq PolyDecoder]
  [reprEncoder : Repr PolyEncoder]
  [reprDecoder : Repr PolyDecoder]
  mkChunk : BitVec 16 → List.Vector (BitVec 8) 32 → Chunk
  chunkIndex : Chunk → BitVec 16
  chunkData : Chunk → List.Vector (BitVec 8) 32
  encode_bytes : Bytes → Except SpqrPanic (Except EncodingError PolyEncoder)
  next_chunk : PolyEncoder → Except SpqrPanic (PolyEncoder × Chunk)
  encoder_into_pb : PolyEncoder → PolynomialEncoder
  encoder_from_pb : PolynomialEncoder → Except SpqrPanic (Except PolynomialError PolyEncoder)
  decoder_new : Nat → Except SpqrPanic (Except EncodingError PolyDecoder)
  add_chunk : PolyDecoder → Chunk → Except SpqrPanic PolyDecoder
  decoded_message : PolyDecoder → Except SpqrPanic (Option Bytes)
  decoder_into_pb : PolyDecoder → PolynomialDecoder
  decoder_from_pb : PolynomialDecoder → Except SpqrPanic (Except PolynomialError PolyDecoder)

attribute [instance]
  PolyApi.decEqChunk PolyApi.reprChunk PolyApi.inhabitedChunk
  PolyApi.decEqPolyErr PolyApi.reprPolyErr
  PolyApi.decEqEncErr PolyApi.reprEncErr
  PolyApi.decEqEncoder PolyApi.decEqDecoder PolyApi.reprEncoder PolyApi.reprDecoder

def AUTHENTICATOR_MACSIZE : Nat := 32

/-- Abstract authenticator and HKDF interface (`src/authenticator.rs`, `src/kdf.rs`). -/
structure AuthApi where
  Authenticator : Type
  [decEqAuth : DecidableEq Authenticator]
  [reprAuth : Repr Authenticator]
  new : Bytes → Epoch → Except SpqrPanic Authenticator
  update : Authenticator → Epoch → Bytes → Except SpqrPanic Authenticator
  mac_hdr : Authenticator → Epoch → Bytes → Except SpqrPanic Bytes
  mac_ct : Authenticator → Epoch → Bytes → Except SpqrPanic Bytes
  /-- `Authenticator::verify_hdr` (`util::compare` panics if `expected_mac.len() > 32`). -/
  verify_hdr : Authenticator → Epoch → Bytes → Bytes →
    Except SpqrPanic (Except Error Unit)
  /-- `Authenticator::verify_ct` (`util::compare` panics if `expected_mac.len() > 32`). -/
  verify_ct : Authenticator → Epoch → Bytes → Bytes →
    Except SpqrPanic (Except Error Unit)
  into_pb : Authenticator → ProtoAuthenticator
  from_pb : ProtoAuthenticator → Authenticator
  /-- `kdf::hkdf_to_vec` (`src/kdf.rs:6–18`; panics if `okm_len > 255 * 32`). -/
  hkdf_to_vec : Bytes → Bytes → Bytes → Nat → Except SpqrPanic Bytes

attribute [instance] AuthApi.decEqAuth AuthApi.reprAuth

/-! ## Incremental ML-KEM-768 and issue-1275 fix-up (`src/incremental_mlkem768.rs`) -/

def CIPHERTEXT1_SIZE : Nat := 960

def CIPHERTEXT2_SIZE : Nat := 128

def HEADER_SIZE : Nat := 64

def ENCAPSULATION_KEY_SIZE : Nat := 1152

def ENCAPSULATION_STATE_SIZE : Nat := 2080

def DECAPSULATION_KEY_SIZE : Nat := 2400

def KEY_GENERATION_SEED_SIZE : Nat := 64

def SHARED_SECRET_SIZE : Nat := 32

abbrev Ciphertext1 := Bytes

abbrev EncapsulationState := Bytes

abbrev Ciphertext2 := Bytes

abbrev Header := Bytes

abbrev EncapsulationKey := Bytes

abbrev DecapsulationKey := Bytes

/-- Split ML-KEM-768 key pair (`pub struct Keys`, `src/incremental_mlkem768.rs:22–26`). -/
structure Keys where
  ek : EncapsulationKey
  dk : DecapsulationKey
  hdr : Header
  deriving DecidableEq, Repr, Inhabited

/-- Swap adjacent byte pairs `(b0, b1) ↦ (b1, b0)`. -/
def swapAdjacentPairs : Bytes → Bytes
  | b0 :: b1 :: rest => b1 :: b0 :: swapAdjacentPairs rest
  | xs => xs

/-- Swap each 2-byte pair in `es[0 .. es.len() - 32]`, leaving the trailing 32-byte randomness unchanged. -/
def flipEndiannessOfEncapsulationStateBytes (es : EncapsulationState) : EncapsulationState :=
  let prefixLen := es.length - 32
  swapAdjacentPairs (es.take prefixLen) ++ es.drop prefixLen

/-- `flip_endianness_of_encapsulation_state` (`src/incremental_mlkem768.rs:143–153`). -/
def flip_endianness_of_encapsulation_state (es : EncapsulationState) :
    Except StatesPanic EncapsulationState :=
  if es.length % 2 != 0 || !(es.length > 32) then
    .error (.flipEndiannessBadLen es.length)
  else
    .ok (flipEndiannessOfEncapsulationStateBytes es)

/-- Scan `es[1536..2048]` in 2-byte LE words (`src/incremental_mlkem768.rs:117–137`): skip `0`/`-1`,
return `false` on valid LE (`1`, `2`, `0xFFFE`), `true` on byte-swapped BE (`0x0100`, `0x0200`,
`0xFEFF`), and `false` otherwise. -/
def issue1275NeedsFlip : Bytes → Bool
  | b0 :: b1 :: rest =>
    let w : BitVec 16 := (b1.zeroExtend 16 <<< 8) ||| b0.zeroExtend 16
    if w == 0x0000#16 || w == 0xFFFF#16 then
      issue1275NeedsFlip rest
    else if w == 0x0001#16 || w == 0x0002#16 || w == 0xFFFE#16 then
      false
    else if w == 0x0100#16 || w == 0x0200#16 || w == 0xFEFF#16 then
      true
    else
      false
  | _ => false

def potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes
    (es : EncapsulationState) : Option EncapsulationState :=
  let error2Bytes := (es.drop 1536).take (2080 - 32 - 1536)
  if issue1275NeedsFlip error2Bytes then
    some (flipEndiannessOfEncapsulationStateBytes es)
  else
    none

/-- `potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275`
(`src/incremental_mlkem768.rs:92–138`), checking `es.len() == 2080`. -/
def potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275
    (es : EncapsulationState) : Except StatesPanic (Option EncapsulationState) :=
  if es.length != ENCAPSULATION_STATE_SIZE then
    .error (.issue1275BadLen es.length)
  else
    let error2Bytes := (es.drop 1536).take (2080 - 32 - 1536)
    if issue1275NeedsFlip error2Bytes then do
      let fixed ← flip_endianness_of_encapsulation_state es
      .ok (some fixed)
    else
      .ok none

/-- `ek_matches_header` (`src/incremental_mlkem768.rs:28–30`). -/
def ek_matches_header (K : MlKem) (ek : EncapsulationKey) (hdr : Header) : Bool :=
  K.validPkBytes hdr ek

def validate_pk_bytes (K : MlKem) (hdr : Header) (ek : EncapsulationKey) : Bool :=
  K.validPkBytes hdr ek

abbrev validate_pk := validate_pk_bytes

/-- `generate` (`src/incremental_mlkem768.rs:34–43`): consumes 64 seed bytes from `tape`. -/
def generate (K : MlKem) (tape : Bytes) : Except StatesPanic (Keys × Bytes) :=
  match bytesToVector? KEY_GENERATION_SEED_SIZE (tape.take KEY_GENERATION_SEED_SIZE) with
  | none => .error (.rngExhausted KEY_GENERATION_SEED_SIZE tape.length)
  | some seed =>
    let (hdr, ek, dk) := K.fromSeed seed
    .ok ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList },
      tape.drop KEY_GENERATION_SEED_SIZE)

/-- `encaps1` (`src/incremental_mlkem768.rs:48–66`): consumes 32 random bytes from `tape` and panics
if `K.encaps1` returns `none`. -/
def encaps1 (K : MlKem) (hdr : Header) (tape : Bytes) :
    Except StatesPanic ((Ciphertext1 × EncapsulationState × Secret) × Bytes) :=
  match bytesToVector? SHARED_SECRET_SIZE (tape.take SHARED_SECRET_SIZE) with
  | none => .error (.rngExhausted SHARED_SECRET_SIZE tape.length)
  | some rand =>
    match K.encaps1 hdr rand with
    | none => .error .encaps1Failed
    | some (ct1, es, ss) =>
      .ok ((ct1.toList, es.toList, ss.toList), tape.drop SHARED_SECRET_SIZE)

/-- `encaps2` (`src/incremental_mlkem768.rs:71–79`), applying the issue-1275 fix-up before `K.encaps2`. -/
def encaps2 (K : MlKem) (ek : EncapsulationKey) (es : EncapsulationState) :
    Except StatesPanic Ciphertext2 := do
  let maybeFix ← potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275 es
  let es' := maybeFix.getD es
  match bytesToVector? ENCAPSULATION_STATE_SIZE es', bytesToVector? ENCAPSULATION_KEY_SIZE ek with
  | some esVec, some ekVec => .ok (K.encaps2 esVec ekVec).toList
  | _, _ => .error (.encaps2BadSize es'.length ek.length)

/-- `decaps` (`src/incremental_mlkem768.rs:158–171`). -/
def decaps (K : MlKem) (dk : DecapsulationKey) (ct1 : Ciphertext1) (ct2 : Ciphertext2) :
    Except StatesPanic Secret :=
  match bytesToVector? CIPHERTEXT1_SIZE ct1,
        bytesToVector? CIPHERTEXT2_SIZE ct2,
        bytesToVector? DECAPSULATION_KEY_SIZE dk with
  | some ct1Vec, some ct2Vec, some dkVec => .ok (K.decaps dkVec ct1Vec ct2Vec).toList
  | _, _, _ => .error (.decapsBadSize dk.length ct1.length ct2.length)

end CryptoVerification.LibsignalSpqrV1
