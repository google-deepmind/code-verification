/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr -- proof-setup: allow-public-import

/-!
# AArch64 Memory Layouts & Ownership Predicates (`LibsignalBinary.Proofs.Protocol.DefsLayout`)

Exact `rustc 1.98.1` (`aarch64-unknown-linux-gnu`) representation predicates for
`libsignal-core`, `signal-crypto`, and `libsignal-protocol` (`LibsignalBinary`),
cross-checked against
`third_party/libsignal/libsignal-session/tools/layout-replica/consts_aarch64.rs` and the compiled
`GeneratedLean.ProtocolAtoms` disassembly.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DefsLayout

open Arm64
open AtomSep (SepProp Dfrac emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  PublicKey PrivateKey KeyPair IdentityKey ChainKey MessageKeyGenerator MessageKeys
  SenderChain ReceiverChain RatchetState OutgoingTripleRatchet TripleRatchet SessionState
  SignalMessage MessageType SignalProtocolError
)
open CryptoGames.LibsignalSessionApi (
  PendingPreKey PendingKyberPreKey Session SessionRecord KyberPayload PreKeySignalMessage
)

/-! ## 1. Niche Sentinels & Rust `Vec` / `Box<[u8]>` / `Option` Ownership Predicates -/

/-- Signed `-1` niche sentinel (`0xffffffff_ffffffff`) used at word `0` (`cap`) of
`Option<Vec<T>>`, `Option<String>`, `Option<ProtocolAddress>`, `Option<Chain>`,
`Option<chain::ChainKey>`, `Option<PendingPreKey>`, `Option<PendingKyberPreKey>`,
`Option<SessionStructure>`, and `Err(SPE)` inside `Result<SignalMessage, SPE>`,
`Result<OutgoingTripleRatchet, SPE>`, and `Result<TripleRatchet, SPE>`. -/
@[expose] def vecNoneNicheWord : BitVec 64 := 0xffffffffffffffff#64

/-- Niche word `0xffffffff_fffffffe` (`-2`) used at word `0` of `Ok(v)` in 48-byte
`Result<T, SignalProtocolError>` envelopes when `size_of::<T>() ≤ 40` and `T` does not occupy `-2`
(`Result<Vec<u8>, SPE>`, `Result<Box<[u8]>, SPE>`, `Result<bool, SPE>`, `Result<(), SPE>`,
`Result<PublicKey, SPE>`, `Result<IdentityKey, SPE>`, `Result<kem::KeyPair, SPE>`). -/
@[expose] def resultOkNeg2Word : BitVec 64 := 0xfffffffffffffffe#64

/-- Discriminant base `0x8000_0000_0000_0000` (`M`) of non-`SessionNotFound` variants of
`SignalProtocolError` and `prost::error::DecodeErrorKind`. -/
@[expose] def speTagBaseWord : BitVec 64 := 0x8000000000000000#64

/-- Rust `Box<[u8]>` (`16` B fat pointer `[ptr @ +0x00, len @ +0x08]` at `hdrPtr`).
When `bs = []`, `bufPtr ≠ 0` is dangling and owns no heap block; when `bs ≠ []`, owns
`block bufPtr bs.length` under `.full` fraction. -/
@[expose] def RustBoxSliceOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq bufPtr ∗
    ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if bs.length = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then block bufPtr bs.length else emp))

/-- Niche-encoded `Option<Box<[u8]>>` (`16` B at `hdrPtr`; `None` stores `0#64` at `+0x00`). -/
@[expose] def OptBoxSliceOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (opt : Option (List (BitVec 8))) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
      ptsToU64 hdrPtr dq 0#64 ∗
      ptsTo (hdrPtr + 8#64) dq tail
  | some bs => RustBoxSliceOwn block hdrPtr dq bs

/-- Rust `Vec<u8>` / `String` (`24` B header `[cap @ +0x00, ptr @ +0x08, len @ +0x10]` at
`hdrPtr`, definitionally matching `Spqr.Defs.SpqrByteVecOwn`). -/
@[expose] def RustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap
        else emp))

/-- Niche-encoded `Option<Vec<u8>>` / `Option<String>` (`24` B at `hdrPtr`; `None` has
`vecNoneNicheWord` at `+0x00`). -/
@[expose] def OptVecU8Own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (opt : Option (List (BitVec 8))) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ tail.length = 16⌝ ∗
      ptsToU64 hdrPtr dq vecNoneNicheWord ∗
      ptsTo (hdrPtr + 8#64) dq tail
  | some bs => RustVecU8Own block hdrPtr dq bs

/-- Contiguous array of `Vec<u8>` headers (`24` B per inner `Vec<u8>`) starting at `basePtr`. -/
@[expose] def RustVecU8SliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List (List (BitVec 8)) → SepProp
  | [] => emp
  | v :: vs =>
    RustVecU8Own block basePtr dq v ∗
    RustVecU8SliceOwn block (basePtr + 24#64) dq vs

/-- Nested `Vec<Vec<u8>>` (`24` B outer header `[cap @ +0x00, ptr @ +0x08, len @ +0x10]`, `24` B
aligned-`8` elements; used by `SessionRecord.previous_sessions` and `RecordStructure`). -/
@[expose] def RustVecVecU8Own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      vecs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 24 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + 24 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp
     else RustVecU8SliceOwn block bufPtr dq vecs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * vecs.length)) (24 * (cap - vecs.length)) ∗
          block bufPtr (24 * cap)
        else emp))

/-! ## 2. `prost::error::DecodeError` & `SignalProtocolError` / `Result` Envelopes -/

/-- One `32`-byte `(&'static str, &'static str)` stack frame `(msgPtr, msgLen, fieldPtr, fieldLen)`
in `prost::error::DecodeError` (matching `Wire.Prost.ProstStackEntry`). -/
structure ProstStackEntry where
  msgPtr   : BitVec 64
  msgLen   : BitVec 64
  fieldPtr : BitVec 64
  fieldLen : BitVec 64
  deriving DecidableEq, Repr

/-- `32`-byte little-endian layout of `ProstStackEntry`. -/
@[expose] def prostStackEntryBytes (e : ProstStackEntry) : List (BitVec 8) :=
  leBytes64 e.msgPtr ++ leBytes64 e.msgLen ++ leBytes64 e.fieldPtr ++ leBytes64 e.fieldLen

/-- Contiguous byte representation of `es` (`32 * es.length` B). -/
@[expose] def prostStackBytes : List ProstStackEntry → List (BitVec 8)
  | [] => []
  | e :: es => prostStackEntryBytes e ++ prostStackBytes es

/-- Backing heap buffer ownership for `Vec<(&str, &str)>` inside `DecodeError` (matching
`Wire.Prost.ProstStackBufOwn`). -/
@[expose] def ProstStackBufOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (es : List ProstStackEntry) : SepProp :=
  if 0 < cap then
    ⌜es.length ≤ cap ∧
      32 * cap ≤ MAX_MALLOC_REQ ∧
      ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + 32 * cap ≤ USER_VA_LIMIT ∧
      ptr.toNat + 32 * cap ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (prostStackBytes es) ∗
    ptsToUninit (ptr + BitVec.ofNat 64 (32 * es.length)) (32 * cap - 32 * es.length) ∗
    block ptr (32 * cap)
  else
    ⌜es = [] ∧ ptr ≠ 0#64⌝

/-- Non-owning `DecodeErrorKind` tag invariant (`word0 = M + k` with `k < 11`, holding for all
`prost::encoding` variants `InvalidVarint`, `InvalidWireType`, `BufferUnderflow`,
`DelimiterTooLarge`, `RecursionLimitExceeded`, etc. so `drop_glue<DecodeError>` takes the fast
non-`String` path). -/
@[expose] def ProstKindNonOwning (kindBytes : List (BitVec 8)) : Prop :=
  kindBytes.length = 48 ∧
  ∃ k : Nat, k < 11 ∧
    kindBytes.take 8 = leBytes64 (speTagBaseWord + BitVec.ofNat 64 k)

/-- `72`-byte `Box<prost::error::Inner>` ownership (matching `Wire.Prost.ProstDecodeErrorInnerOwn`). -/
@[expose] def ProstDecodeErrorInnerOwn (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) : SepProp :=
  ∃ₛ stackPtr : BitVec 64,
    ⌜boxPtr ≠ 0#64 ∧
      boxPtr.toNat % 16 = 0 ∧
      boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
      boxPtr.toNat + 72 ≤ 2 ^ 64 ∧
      kindBytes.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
    ptsTo (boxPtr + 24#64) .full kindBytes ∗
    block boxPtr 72 ∗
    ProstStackBufOwn block cap stackPtr es

/-- Existentially packaged `DecodeError` (`Box<Inner>` pointer `boxPtr` with non-owning
`DecodeErrorKind` and at most `cap` stack frames). -/
@[expose] def ProstDecodeErrorBoxOwn (block : BitVec 64 → Nat → SepProp)
    (maxStackCap : Nat) (boxPtr : BitVec 64) : SepProp :=
  ∃ₛ kindBytes : List (BitVec 8), ∃ₛ cap : Nat, ∃ₛ es : List ProstStackEntry,
    ⌜ProstKindNonOwning kindBytes ∧ cap ≤ maxStackCap⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es

/-- Discriminant classification of `SignalProtocolError` (`0..34`, excluding `19 = SessionNotFound`
which uses the `Option<ProtocolAddress>` niche at `+0x00` and `26 = ApplicationCallbackError` which
is never constructed). Matches the 28-byte jump table of `drop_glue<SignalProtocolError>`:
- `isSpeStringTag tag = true`: tags `{0, 1, 12, 18, 22, 24, 25, 27}` carry an owned `String` at
  `+0x08..+0x20`.
- `isSpeCopyTag tag = true`: tags `{2..11, 13..17, 20, 21, 23, 28..34}` own no heap memory. -/
@[expose] def isSpeStringTag (tag : Nat) : Bool :=
  tag == 0 || tag == 1 || tag == 12 || tag == 18 ||
  tag == 22 || tag == 24 || tag == 25 || tag == 27

@[expose] def isSpeCopyTag (tag : Nat) : Bool :=
  decide (tag ≤ 34) && tag != 19 && tag != 26 && !isSpeStringTag tag

/-- Wire byte of `CiphertextMessageType` stored at `+0x20` of `SignalProtocolError::InvalidMessage`
(`consts_aarch64.rs:54-55`: `Whisper = 2`, `PreKey = 3`). -/
@[expose] def messageTypeByte : MessageType → BitVec 8
  | .whisper => 2#8
  | .preKey => 3#8

/-- Runtime shape of a `48`-byte `SignalProtocolError`, capturing heap-drop structure and the
modeled `DuplicatedMessage` / `InvalidMessage` payloads inspected by `libsignal-protocol`. -/
inductive SpeRuntimeVal where
  | copy (tag : Nat) (payload40 : List (BitVec 8))
  | withString (tag : Nat) (strBytes : List (BitVec 8)) (tail16 : List (BitVec 8))
  | sessionNotFound (addrName : Option (List (BitVec 8))) (tail : List (BitVec 8))
  deriving DecidableEq

/-- Relates a runtime `SpeRuntimeVal` to a modeled `CryptoGames.LibsignalSession.SignalProtocolError`
on `try_decrypt_from_record` / `SignalMessage` / `RatchetState` error paths (`DuplicatedMessage` vs
non-`DuplicatedMessage` errors). -/
@[expose] def SpeMatchesModel (rv : SpeRuntimeVal) (err : SignalProtocolError) : Prop :=
  match err with
  | .duplicatedMessage chainIdx counter =>
    ∃ tail32 : List (BitVec 8),
      tail32.length = 32 ∧
      rv = .copy 23 (leBytes32 chainIdx ++ leBytes32 counter ++ tail32)
  | .invalidMessage mt _ =>
    ∃ strBytes tail15 : List (BitVec 8),
      tail15.length = 15 ∧
      rv = .withString 24 strBytes (messageTypeByte mt :: tail15)
  | .panic => False
  | _ =>
    (∀ pl40, rv ≠ .copy 23 pl40)

/-- `48`-byte (`0x30` B, align `8`) `SignalProtocolError` ownership at `ptr`, parameterized by the
maximum heap byte capacity `maxCap` owned by any embedded `String` / `ProtocolAddress.name` (so
`drop_glue<SignalProtocolError>` has statically bounded deallocation). -/
@[expose] def SignalProtocolErrorValOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (rv : SpeRuntimeVal) : SepProp :=
  match rv with
  | .copy tag payload40 =>
    ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ isSpeCopyTag tag = true ∧ payload40.length = 40⌝ ∗
    ptsToU64 ptr dq (speTagBaseWord + BitVec.ofNat 64 tag) ∗
    ptsTo (ptr + 8#64) dq payload40
  | .withString tag strBytes tail16 =>
    ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ isSpeStringTag tag = true ∧ tail16.length = 16⌝ ∗
    ptsToU64 ptr dq (speTagBaseWord + BitVec.ofNat 64 tag) ∗
    RustVecU8Own block (ptr + 8#64) dq strBytes ∗
    ptsTo (ptr + 32#64) dq tail16
  | .sessionNotFound none tail40 =>
    ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
    ptsToU64 ptr dq vecNoneNicheWord ∗
    ptsTo (ptr + 8#64) dq tail40
  | .sessionNotFound (some nameBytes) tail24 =>
    ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ tail24.length = 24⌝ ∗
    RustVecU8Own block ptr dq nameBytes ∗
    ptsTo (ptr + 24#64) dq tail24

/-- Existential `48`-byte `SignalProtocolError` ownership at `ptr` (for callers that only propagate
or drop the error). -/
@[expose] def SignalProtocolErrorAnyOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) : SepProp :=
  ∃ₛ rv : SpeRuntimeVal, SignalProtocolErrorValOwn block ptr dq rv

/-- `48`-byte `SignalProtocolError` ownership refined by `SpeMatchesModel rv err`. -/
@[expose] def SignalProtocolErrorOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (err : SignalProtocolError) : SepProp :=
  ∃ₛ rv : SpeRuntimeVal,
    ⌜SpeMatchesModel rv err⌝ ∗
    SignalProtocolErrorValOwn block ptr dq rv

/-- `48`-byte `Result<T, SignalProtocolError>` envelope where `Ok(v)` writes `resultOkNeg2Word`
(`-2`) at `+0x00` and `valOwn (sretPtr + 8)` (`size ≤ 40` B, padded to `+0x30`), while `Err` writes
a `SignalProtocolError` directly at `sretPtr` (`consts_aarch64.rs:72-76`). -/
@[expose] def ResultNeg2AnyErrOwn {α : Type} (block : BitVec 64 → Nat → SepProp)
    (valSize : Nat) (valOwn : BitVec 64 → Dfrac → α → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Option α) : SepProp :=
  match res with
  | some v =>
    ∃ₛ pad : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ valSize ≤ 40 ∧ pad.length = 40 - valSize⌝ ∗
      ptsToU64 sretPtr dq resultOkNeg2Word ∗
      valOwn (sretPtr + 8#64) dq v ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (8 + valSize)) dq pad
  | none => SignalProtocolErrorAnyOwn block sretPtr dq

/-- Refined `48`-byte `Result<T, SignalProtocolError>` envelope tracking `Except SignalProtocolError α`. -/
@[expose] def ResultNeg2Own {α : Type} (block : BitVec 64 → Nat → SepProp)
    (valSize : Nat) (valOwn : BitVec 64 → Dfrac → α → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac) (res : Except SignalProtocolError α) : SepProp :=
  match res with
  | .ok v =>
    ∃ₛ pad : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ valSize ≤ 40 ∧ pad.length = 40 - valSize⌝ ∗
      ptsToU64 sretPtr dq resultOkNeg2Word ∗
      valOwn (sretPtr + 8#64) dq v ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (8 + valSize)) dq pad
  | .error err => SignalProtocolErrorOwn block sretPtr dq err

/-! ## 3. Core Keys, `ServiceId`, `ProtocolAddress`, & `PreKeyRecord` Layouts -/

/-- `32`-byte Curve25519 `PublicKey` / `IdentityKey` (`consts_aarch64.rs:133`: `PublicKey` is a
32-byte newtype around `[u8; 32]` since `CurveKeyType::Djb` is a 1-variant ZST enum). -/
@[expose] def PublicKeyAt (ptr : BitVec 64) (dq : Dfrac) (pk : PublicKey) : SepProp :=
  ⌜ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq pk.bytes.toList

@[expose] def IdentityKeyAt (ptr : BitVec 64) (dq : Dfrac) (ik : IdentityKey) : SepProp :=
  PublicKeyAt ptr dq ik.publicKey

/-- `32`-byte Curve25519 `PrivateKey` (`[u8; 32]`). -/
@[expose] def PrivateKeyAt (ptr : BitVec 64) (dq : Dfrac) (sk : PrivateKey) : SepProp :=
  ⌜ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq sk.bytes.toList

/-- `64`-byte Curve25519 `KeyPair` (`consts_aarch64.rs:139`: `public_key @ +0x00`,
`private_key @ +0x20`). -/
@[expose] def KeyPairAt (ptr : BitVec 64) (dq : Dfrac) (kp : KeyPair) : SepProp :=
  ⌜ptr.toNat + 64 ≤ 2 ^ 64⌝ ∗
  PublicKeyAt ptr dq kp.publicKey ∗
  PrivateKeyAt (ptr + 32#64) dq kp.privateKey

/-- `64`-byte `IdentityKeyPair` (`identity_key @ +0x00`, `private_key @ +0x20`). -/
@[expose] def IdentityKeyPairAt (ptr : BitVec 64) (dq : Dfrac)
    (ik : IdentityKey) (sk : PrivateKey) : SepProp :=
  ⌜ptr.toNat + 64 ≤ 2 ^ 64⌝ ∗
  IdentityKeyAt ptr dq ik ∗
  PrivateKeyAt (ptr + 32#64) dq sk

/-- `32`-byte ML-KEM-1024 `kem::KeyPair` (`public_key: Box<[u8]>` of length `1568` at `+0x00`,
`private_key: Box<[u8]>` of length `3168` at `+0x10`). -/
@[expose] def KemKeyPairOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ek dk : List (BitVec 8)) : SepProp :=
  ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ ek.length = 1568 ∧ dk.length = 3168⌝ ∗
  RustBoxSliceOwn block ptr dq ek ∗
  RustBoxSliceOwn block (ptr + 16#64) dq dk

/-- `17`-byte `ServiceId` (`kind: u8 @ +0x00` where `0 = Aci` (`false`), `1 = Pni` (`true`);
`raw_uuid: [u8; 16] @ +0x01`). -/
@[expose] def ServiceIdAt (ptr : BitVec 64) (dq : Dfrac)
    (sid : Bool × List.Vector (BitVec 8) 16) : SepProp :=
  ⌜ptr.toNat + 17 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (CryptoVerification.LibsignalTripleRatchetRepr.kindByte sid.1 :: sid.2.toList)

/-- `32`-byte `ProtocolAddress` (`consts_aarch64.rs:148`: `name: String @ +0x00..+0x18`,
`device_id: u32 @ +0x18`, `4` B pad `+0x1c..+0x20`). -/
@[expose] def ProtocolAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (deviceId : BitVec 32) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    RustVecU8Own block ptr dq nameBytes ∗
    ptsToU32 (ptr + 24#64) dq deviceId ∗
    ptsTo (ptr + 28#64) dq pad

/-- `56`-byte `PreKeyRecord` (`PreKeyStructure`: `public_key: Vec<u8> @ +0x00`,
`private_key: Vec<u8> @ +0x18`, `id: u32 @ +0x30`, `4` B pad `+0x34..+0x38`). -/
@[expose] def PreKeyRecordOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    RustVecU8Own block ptr dq pubBytes ∗
    RustVecU8Own block (ptr + 24#64) dq privBytes ∗
    ptsToU32 (ptr + 48#64) dq preKeyId ∗
    ptsTo (ptr + 52#64) dq pad

/-! ## 4. `storage.proto` (`SessionStructure` 344B, `Chain` 104B, `MessageKey` 104B) & `SessionRecord` 368B -/

/-- `proto::storage::session_structure::chain::MessageKey` (`104` B, align `8`). -/
structure ProtoMessageKeyData where
  cipherKey : List (BitVec 8)
  macKey    : List (BitVec 8)
  iv        : List (BitVec 8)
  seed      : List (BitVec 8)
  index     : BitVec 32
  deriving DecidableEq

@[expose] def ProtoMessageKeyData.ofGenerator (mkg : MessageKeyGenerator) : ProtoMessageKeyData :=
  { cipherKey := [], macKey := [], iv := [], seed := mkg.seed, index := mkg.counter }

@[expose] def ProtoMessageKeyOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    RustVecU8Own block ptr dq mk.cipherKey ∗
    RustVecU8Own block (ptr + 24#64) dq mk.macKey ∗
    RustVecU8Own block (ptr + 48#64) dq mk.iv ∗
    RustVecU8Own block (ptr + 72#64) dq mk.seed ∗
    ptsToU32 (ptr + 96#64) dq mk.index ∗
    ptsTo (ptr + 100#64) dq pad

@[expose] def ProtoMessageKeySliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List ProtoMessageKeyData → SepProp
  | [] => emp
  | mk :: mks =>
    ProtoMessageKeyOwn block basePtr dq mk ∗
    ProtoMessageKeySliceOwn block (basePtr + 104#64) dq mks

/-- `Vec<chain::MessageKey>` (`24` B header, `104` B elements). -/
@[expose] def VecProtoMessageKeyOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (mks : List ProtoMessageKeyData) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      mks.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 mks.length) ∗
    (if cap = 0 then emp
     else ProtoMessageKeySliceOwn block bufPtr dq mks ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
          block bufPtr (104 * cap)
        else emp))

/-- `proto::storage::session_structure::chain::ChainKey` (`32` B). -/
structure ProtoChainKeyData where
  key   : List (BitVec 8)
  index : BitVec 32
  deriving DecidableEq

@[expose] def ProtoChainKeyData.ofChainKey (ck : ChainKey) : ProtoChainKeyData :=
  { key := keyToBytes32 ck.key, index := ck.index }

@[expose] def OptProtoChainKeyOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ProtoChainKeyData) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some ck =>
    ∃ₛ pad : List (BitVec 8),
      ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
      RustVecU8Own block ptr dq ck.key ∗
      ptsToU32 (ptr + 24#64) dq ck.index ∗
      ptsTo (ptr + 28#64) dq pad

/-- `proto::storage::session_structure::Chain` (`104` B, align `8`). -/
structure ProtoChainData where
  senderRatchetKey        : List (BitVec 8)
  senderRatchetKeyPrivate : List (BitVec 8)
  messageKeys             : List ProtoMessageKeyData
  chainKey                : Option ProtoChainKeyData
  deriving DecidableEq

@[expose] def ProtoChainData.ofSenderChain (sc : SenderChain) : ProtoChainData :=
  { senderRatchetKey := sc.ratchetKey.publicKey.serialize
    senderRatchetKeyPrivate := sc.ratchetKey.privateKey.bytes.toList
    messageKeys := []
    chainKey := some (.ofChainKey sc.chainKey) }

@[expose] def ProtoChainData.ofReceiverChain (rc : ReceiverChain) : ProtoChainData :=
  { senderRatchetKey := rc.senderRatchetKey.serialize
    senderRatchetKeyPrivate := []
    messageKeys := rc.messageKeys.map .ofGenerator
    chainKey := rc.chainKey.map .ofChainKey }

@[expose] def ProtoChainOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) : SepProp :=
  ⌜ptr.toNat + 104 ≤ 2 ^ 64⌝ ∗
  RustVecU8Own block ptr dq ch.senderRatchetKey ∗
  RustVecU8Own block (ptr + 24#64) dq ch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyOwn block (ptr + 48#64) dq ch.messageKeys ∗
  OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey

/-- `Option<Chain>` (`104` B; `None` has `vecNoneNicheWord` at `+0x00`). -/
@[expose] def OptProtoChainOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ProtoChainData) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some ch => ProtoChainOwn block ptr dq ch

@[expose] def ProtoChainSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List ProtoChainData → SepProp
  | [] => emp
  | ch :: chs =>
    ProtoChainOwn block basePtr dq ch ∗
    ProtoChainSliceOwn block (basePtr + 104#64) dq chs

/-- `Vec<Chain>` (`24` B header, `104` B elements). -/
@[expose] def VecProtoChainOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (chs : List ProtoChainData) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 chs.length) ∗
    (if cap = 0 then emp
     else ProtoChainSliceOwn block bufPtr dq chs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
          block bufPtr (104 * cap)
        else emp))

/-- `Option<PendingPreKey>` (`48` B; `Option<u32>` at `+0x18` has 32-bit `0#32`/`1#32` discriminant). -/
structure ProtoPendingPreKeyData where
  baseKey        : List (BitVec 8)
  preKeyId       : Option (BitVec 32)
  timestamp      : BitVec 64
  signedPreKeyId : BitVec 32
  deriving DecidableEq

@[expose] def ProtoPendingPreKeyData.ofModel (p : PendingPreKey) : ProtoPendingPreKeyData :=
  { baseKey := p.baseKey.serialize
    preKeyId := p.preKeyId
    timestamp := p.timestamp
    signedPreKeyId := p.signedPreKeyId }

@[expose] def OptPendingPreKeyOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ProtoPendingPreKeyData) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some p =>
    ∃ₛ padEnd : List (BitVec 8),
      ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4⌝ ∗
      RustVecU8Own block ptr dq p.baseKey ∗
      (match p.preKeyId with
       | none =>
         ∃ₛ padId : List (BitVec 8),
           ⌜padId.length = 4⌝ ∗
           ptsToU32 (ptr + 24#64) dq 0#32 ∗
           ptsTo (ptr + 28#64) dq padId
       | some id =>
         ptsToU32 (ptr + 24#64) dq 1#32 ∗
         ptsToU32 (ptr + 28#64) dq id) ∗
      ptsToU64 (ptr + 32#64) dq p.timestamp ∗
      ptsToU32 (ptr + 40#64) dq p.signedPreKeyId ∗
      ptsTo (ptr + 44#64) dq padEnd

/-- `Option<PendingKyberPreKey>` (`32` B). -/
structure ProtoPendingKyberData where
  ciphertext : List (BitVec 8)
  preKeyId   : BitVec 32
  deriving DecidableEq

@[expose] def ProtoPendingKyberData.ofModel (p : PendingKyberPreKey) : ProtoPendingKyberData :=
  { ciphertext := p.ciphertext, preKeyId := p.preKeyId }

@[expose] def OptPendingKyberOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ProtoPendingKyberData) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some p =>
    ∃ₛ pad : List (BitVec 8),
      ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
      RustVecU8Own block ptr dq p.ciphertext ∗
      ptsToU32 (ptr + 24#64) dq p.preKeyId ∗
      ptsTo (ptr + 28#64) dq pad

/-- Full `SessionStructure` / `SessionState` (`344 = 0x158` B, align `8`). -/
structure ProtoSessionData where
  localIdentityPublic  : List (BitVec 8)
  remoteIdentityPublic : List (BitVec 8)
  rootKey              : List (BitVec 8)
  receiverChains       : List ProtoChainData
  aliceBaseKey         : List (BitVec 8)
  pqRatchetState       : List (BitVec 8)
  senderChain          : Option ProtoChainData
  pendingPreKey        : Option ProtoPendingPreKeyData
  pendingKyberPreKey   : Option ProtoPendingKyberData
  sessionVersion       : BitVec 32
  previousCounter      : BitVec 32
  remoteRegistrationId : BitVec 32
  localRegistrationId  : BitVec 32
  deriving DecidableEq

@[expose] def ProtoSessionData.ofSession (s : Session (List (BitVec 8))) : ProtoSessionData :=
  let st := s.state
  { localIdentityPublic := st.localIdentity.serialize
    remoteIdentityPublic := (st.remoteIdentity.map IdentityKey.serialize).getD []
    rootKey := keyToBytes32 st.rootKey
    receiverChains := st.receiverChains.map .ofReceiverChain
    aliceBaseKey := s.aliceBaseKey
    pqRatchetState := st.pqRatchetState
    senderChain := st.senderChain.map .ofSenderChain
    pendingPreKey := s.pendingPreKey.map .ofModel
    pendingKyberPreKey := s.pendingKyberPreKey.map .ofModel
    sessionVersion := st.sessionVersion
    previousCounter := st.previousCounter
    remoteRegistrationId := s.remoteRegistrationId
    localRegistrationId := s.localRegistrationId }

@[expose] def SessionStructureOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗
  RustVecU8Own block ptr dq sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) dq sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) dq sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) dq sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) dq sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) dq sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) dq sd.localRegistrationId

/-- `Option<SessionStructure>` / `Option<SessionState>` (`344` B; `vecNoneNicheWord` at `+0x00`). -/
@[expose] def OptSessionStructureOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option ProtoSessionData) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 344 ≤ 2 ^ 64 ∧ tail.length = 336⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail
  | some sd => SessionStructureOwn block ptr dq sd

/-- `SessionRecord` / `RecordStructure` (`368 = 0x170` B, align `8`). -/
@[expose] def SessionRecordRawOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : SepProp :=
  ⌜ptr.toNat + 368 ≤ 2 ^ 64⌝ ∗
  RustVecVecU8Own block ptr dq prev ∗
  OptSessionStructureOwn block (ptr + 0x18#64) dq curr

@[expose] def SessionRecordOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (rec : SessionRecord (List (BitVec 8))) : SepProp :=
  SessionRecordRawOwn block ptr dq [] (rec.currentSession.map .ofSession)

/-! ## 5. `SignalMessage` (120B), `PreKeySignalMessage`, `RatchetState` (176B), & `TripleRatchet` (200B / 264B) -/

/-- `SignalMessage` (`120 = 0x78` B, align `8`). -/
@[expose] def SignalMessageOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8))) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 120 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
    RustVecU8Own block ptr dq sm.pqRatchet ∗
    RustBoxSliceOwn block (ptr + 0x18#64) dq sm.ciphertext ∗
    RustBoxSliceOwn block (ptr + 0x28#64) dq sm.serialized ∗
    PublicKeyAt (ptr + 0x38#64) dq sm.senderRatchetKey ∗
    OptBoxSliceOwn block (ptr + 0x58#64) dq addrs ∗
    ptsToU32 (ptr + 0x68#64) dq sm.counter ∗
    ptsToU32 (ptr + 0x6c#64) dq sm.previousCounter ∗
    ptsToU8 (ptr + 0x70#64) dq sm.messageVersion ∗
    ptsTo (ptr + 0x71#64) dq pad

/-- `120`-byte `Result<SignalMessage, SignalProtocolError>`. -/
@[expose] def SignalMessageResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (SignalMessage × Option (List (BitVec 8)))) : SepProp :=
  match res with
  | .ok (sm, addrs) => SignalMessageOwn block sretPtr dq sm addrs
  | .error err =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 120 ≤ 2 ^ 64 ∧ tail.length = 64⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail

/-- `36`-byte runtime `ratchet::ChainKey` (`key: [u8; 32] @ +0x00`, `index: u32 @ +0x20`). -/
@[expose] def ChainKeyAt (ptr : BitVec 64) (dq : Dfrac) (ck : ChainKey) : SepProp :=
  ⌜ptr.toNat + 36 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (keyToBytes32 ck.key) ∗
  ptsToU32 (ptr + 0x20#64) dq ck.index

/-- `104`-byte `Option<SenderChain>` inside `RatchetState`. -/
@[expose] def OptSenderChainAt (ptr : BitVec 64) (dq : Dfrac)
    (opt : Option SenderChain) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ tail.length = 100⌝ ∗
      ptsToU32 ptr dq 0#32 ∗
      ptsTo (ptr + 4#64) dq tail
  | some sc =>
    ⌜ptr.toNat + 104 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    KeyPairAt (ptr + 4#64) dq sc.ratchetKey ∗
    ChainKeyAt (ptr + 0x44#64) dq sc.chainKey

/-- `176 = 0xb0`-byte `RatchetState`. -/
@[expose] def RatchetStateOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (rs : RatchetState) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 176 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    VecProtoChainOwn block ptr dq (rs.receiverChains.map .ofReceiverChain) ∗
    OptSenderChainAt (ptr + 0x18#64) dq rs.senderChain ∗
    ptsTo (ptr + 0x80#64) dq (keyToBytes32 rs.rootKey) ∗
    ptsToU64 (ptr + 0xa0#64) dq (BitVec.ofNat 64 rs.maxForwardJumps) ∗
    ptsToU32 (ptr + 0xa8#64) dq rs.previousCounter ∗
    ptsTo (ptr + 0xac#64) dq pad

/-- `200 = 0xc8`-byte `OutgoingTripleRatchet`. -/
@[expose] def OutgoingTripleRatchetOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 200 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
    RustVecU8Own block ptr dq otr.pqrState ∗
    KeyPairAt (ptr + 0x18#64) dq otr.senderRatchetKey ∗
    IdentityKeyAt (ptr + 0x58#64) dq otr.localIdentityKey ∗
    IdentityKeyAt (ptr + 0x78#64) dq otr.remoteIdentityKey ∗
    ChainKeyAt (ptr + 0x98#64) dq otr.senderChainKey ∗
    ptsToU32 (ptr + 0xbc#64) dq otr.previousCounter ∗
    ptsToU8 (ptr + 0xc0#64) dq otr.sessionVersion ∗
    ptsTo (ptr + 0xc1#64) dq pad

/-- `200`-byte `Result<OutgoingTripleRatchet, SignalProtocolError>`. -/
@[expose] def OutgoingTripleRatchetResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8)))) : SepProp :=
  match res with
  | .ok otr => OutgoingTripleRatchetOwn block sretPtr dq otr
  | .error err =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 200 ≤ 2 ^ 64 ∧ tail.length = 144⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail

/-- `264 = 0x108`-byte `TripleRatchet`. -/
@[expose] def TripleRatchetOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (tr : TripleRatchet (List (BitVec 8))) : SepProp :=
  ⌜ptr.toNat + 264 ≤ 2 ^ 64⌝ ∗
  RatchetStateOwn block ptr dq tr.ratchet ∗
  RustVecU8Own block (ptr + 0xb0#64) dq tr.pqrState ∗
  IdentityKeyAt (ptr + 0xc8#64) dq tr.localIdentityKey ∗
  IdentityKeyAt (ptr + 0xe8#64) dq tr.remoteIdentityKey

/-- `264`-byte `Result<TripleRatchet, SignalProtocolError>`. -/
@[expose] def TripleRatchetResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (TripleRatchet (List (BitVec 8)))) : SepProp :=
  match res with
  | .ok tr => TripleRatchetOwn block sretPtr dq tr
  | .error err =>
    ∃ₛ tail : List (BitVec 8),
      ⌜sretPtr.toNat + 264 ≤ 2 ^ 64 ∧ tail.length = 208⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail

end LibsignalBinary.Proofs.Protocol.DefsLayout
