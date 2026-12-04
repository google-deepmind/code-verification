/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `prost` Codec & `decode_state` / `encode_to_vec` `AbiSpec` Contracts (`ProtoCodecDefs`)

Shared separation-logic cursor predicates, bounded `prost::DecodeError` envelopes, and `AbiSpec`
contracts for `decode_varint`, `encode_varint`, `skip_field`, `bytes::merge`,
`bytes::encode_repeated`, `Message::encoded_len`, `message::encode`, `message::merge`,
`PqRatchetState::encode_to_vec`, and `spqr::decode_state` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoCodecDefs

open Arm64
open Carbon (
  AbiSpec SepProp Dfrac
  ptsTo ptsToU64 ptsToUninit
)
open CryptoVerification.LibsignalSpqrV1 (
  PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT
  decodeVarint skipField mergeBytes encodeVarint encodeRepeatedBytes
  mergeMessage encodeState spqrDecodeState
)
open LibsignalBinary.Proofs.Wire.Prost (
  ProstStackEntry ProstDecodeErrorInnerOwn
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn SpqrByteVecSliceOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PqRatchetStatePBOwn PqRatchetStateResultOwn
)

/-! ## 1. `&mut &[u8]` Double-Pointer Slice Cursor & Bounded `prost::DecodeError` Envelope -/

/-- Rust `&mut &[u8]` cursor (`bufPtrPtr -> slicePtr -> (dataPtr, bs.length)`). -/
@[expose] def ProstBufCursorOwn (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧
    slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
    dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
  ptsToU64 bufPtrPtr .full slicePtr ∗
  ptsToU64 slicePtr .full dataPtr ∗
  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)

/-- `prost::DecodeErrorKind` non-owning niche invariant (`0x8000_0000_0000_0000 + k` with `k < 11`),
preserved by `DecodeError::from` and `DecodeError::push`, ensuring `drop_glue<DecodeError>` does
not treat `kindBytes[8..24]` as an owned `String` allocation. -/
@[expose] def ProstKindNonOwning (kindBytes : List (BitVec 8)) : Prop :=
  ∃ k : Nat, k < 11 ∧ kindBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)

/-- Non-null `prost::DecodeError` (`Box<DecodeErrorInner>`) with non-owning kind tag and inductive
stack-capacity invariant `es.length ≤ maxStack ∧ stackCap ≤ 4 * es.length` preserved by
`DecodeError::from` (`0 ≤ 0`) and each `DecodeError::push` (`maxStack -> maxStack + 1`). -/
@[expose] def ProstDecodeErrOwn (block : BitVec 64 → Nat → SepProp)
    (errPtr : BitVec 64) (maxStack : Nat) : SepProp :=
  ∃ₛ kindBytes : List (BitVec 8), ∃ₛ stackCap : Nat, ∃ₛ es : List ProstStackEntry,
    ⌜errPtr ≠ 0#64 ∧
      ProstKindNonOwning kindBytes ∧
      es.length ≤ maxStack ∧
      stackCap ≤ 4 * es.length⌝ ∗
    ProstDecodeErrorInnerOwn block errPtr kindBytes stackCap es

/-! ## 2. Primitive `prost::encoding` `AbiSpec` Contracts -/

/-- `prost::encoding::varint::decode_varint(bufPtrPtr @ x0) -> Result<u64, DecodeError>`
(`x0 = 0, x1 = val` on `Ok`; `x0 = 1, x1 = errPtr` on `Err`). -/
@[expose] def prostDecodeVarintSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = bufPtrPtr ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match decodeVarint bs with
    | .ok (val, bs') =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail
    | .error _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜rb'.x0 = 1#64 ∧
          physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb'.x1 0 ∗
        heap physAfter slotsAfter

@[simp]
theorem prostDecodeVarintSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem prostDecodeVarintSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `prost::encoding::skip_field(wt @ w0, tag @ w1, bufPtrPtr @ x2, depth @ w3)
-> Result<(), DecodeError>` (`x0 = 0` on `Ok`; `x0 = errPtr` on `Err`). -/
@[expose] def prostSkipFieldSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧
      rb.x1.truncate 32 = tag ∧
      rb.x2 = bufPtrPtr ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧
      depth < 2 ^ 32 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match skipField wt tag bs depth with
    | .ok bs' =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail
    | .error _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb'.x0 0 ∗
        heap physAfter slotsAfter

@[simp]
theorem prostSkipFieldSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem prostSkipFieldSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `prost::encoding::bytes::merge<Vec<u8>, &[u8]>(wt @ w0, vecPtr @ x1, bufPtrPtr @ x2)
-> Result<(), DecodeError>`. -/
@[expose] def prostBytesMergeSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧
      rb.x1 = vecPtr ∧
      rb.x2 = bufPtrPtr ∧
      bs.length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SpqrByteVecOwn block vecPtr .full oldBs ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeBytes wt bs with
    | .ok (newBs, bs') =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜rb'.x0 = 0#64 ∧
          physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block vecPtr .full newBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        heap physAfter slotsAfter
    | .error _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb'.x0 0 ∗
        heap physAfter slotsAfter

@[simp]
theorem prostBytesMergeSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostBytesMergeSpec heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem prostBytesMergeSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostBytesMergeSpec heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `prost::encoding::varint::encode_varint<Vec<u8>>(val @ x0, vecPtr @ x1)`. -/
@[expose] def prostEncodeVarintSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (val : BitVec 64) (vecPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧
      bs.length + 10 < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SpqrByteVecOwn block vecPtr .full bs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block vecPtr .full (bs ++ encodeVarint val) ∗
      heap physAfter slotsAfter

@[simp]
theorem prostEncodeVarintSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (val : BitVec 64) (vecPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostEncodeVarintSpec heap block val vecPtr bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem prostEncodeVarintSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (val : BitVec 64) (vecPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostEncodeVarintSpec heap block val vecPtr bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `prost::encoding::bytes::encode_repeated<Vec<u8>, Vec<u8>>(tag @ w0, slicePtr @ x1,
sliceLen @ x2, vecPtr @ x3)`. -/
@[expose] def prostBytesEncodeRepeatedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = tag ∧
      rb.x1 = slicePtr ∧
      rb.x2 = BitVec.ofNat 64 vss.length ∧
      rb.x3 = vecPtr ∧
      1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
      slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
      bs.length + (encodeRepeatedBytes tag vss).length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SpqrByteVecSliceOwn block slicePtr dq vss ∗
    SpqrByteVecOwn block vecPtr .full bs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecSliceOwn block slicePtr dq vss ∗
      SpqrByteVecOwn block vecPtr .full (bs ++ encodeRepeatedBytes tag vss) ∗
      heap physAfter slotsAfter

@[simp]
theorem prostBytesEncodeRepeatedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostBytesEncodeRepeatedSpec heap block tag slicePtr vecPtr dq vss bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem prostBytesEncodeRepeatedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (tag : BitVec 32) (slicePtr vecPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostBytesEncodeRepeatedSpec heap block tag slicePtr vecPtr dq vss bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. Generic `Message::encoded_len`, `message::merge`, & Top-Level Entrypoint `AbiSpec`s -/

/-- Generic `prost::Message::encoded_len(&self @ x0) -> usize @ x0` contract. -/
@[expose] def prostEncodedLenSpec (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ encLen < 2 ^ 63⌝ ∗
    ownPred
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 encLen⌝ ∗
    ownPred

@[simp]
theorem prostEncodedLenSpec_frameX16 (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) :
    (prostEncodedLenSpec selfPtr ownPred encLen stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem prostEncodedLenSpec_frameX30 (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) :
    (prostEncodedLenSpec selfPtr ownPred encLen stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Generic `prost::encoding::message::merge<M, &[u8]>(wt @ w0, msgPtr @ x1, bufPtrPtr @ x2,
depth @ w3) -> Result<(), DecodeError>` contract:
- on `.ok (m', bs')`, updates `msgPtr` to `msgOwn block msgPtr .full m'` and advances cursor;
- on `.error _`, leaves some valid `mErr : M` at `msgPtr` (ready for `drop_glue<M>`) and returns
  `ProstDecodeErrOwn block rb'.x0 maxStack`. -/
@[expose] def prostMessageMergeSpec {M : Type}
    (msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat →
      Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (m : M) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧
      rb.x1 = msgPtr ∧
      rb.x2 = bufPtrPtr ∧
      depth ≤ RECURSION_LIMIT ∧
      bs.length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    msgOwn block msgPtr .full m ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeMessage mergeField wt m bs depth with
    | .ok (m', bs') =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜rb'.x0 = 0#64 ∧
          physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        msgOwn block msgPtr .full m' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        heap physAfter slotsAfter
    | .error _ =>
      ∃ₛ mErr : M, ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        msgOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb'.x0 maxStack ∗
        heap physAfter slotsAfter

@[simp]
theorem prostMessageMergeSpec_frameX16 {M : Type}
    (msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat →
      Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (m : M) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostMessageMergeSpec msgOwn mergeField heap block wt depth maxStack
      msgPtr bufPtrPtr slicePtr dataPtr dq m bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem prostMessageMergeSpec_frameX30 {M : Type}
    (msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat →
      Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (m : M) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (prostMessageMergeSpec msgOwn mergeField heap block wt depth maxStack
      msgPtr bufPtrPtr slicePtr dataPtr dq m bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ABI contract for `PqRatchetState::encode_to_vec(outVecPtr @ x0, selfPtr @ x1)`:
internal Rust ABI writing `SpqrByteVecOwn` of `Proto.encodeState st` at `x0` (NOT `x8`). -/
@[expose] def pqRatchetEncodeToVecSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outVecPtr ∧ rb.x1 = selfPtr ∧
      outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ outVecPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
      (encodeState st).length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outVecPtr 24 ∗
    PqRatchetStatePBOwn block selfPtr dq st ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block outVecPtr .full (encodeState st) ∗
      PqRatchetStatePBOwn block selfPtr dq st ∗
      heap physAfter slotsAfter

@[simp]
theorem pqRatchetEncodeToVecSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (pqRatchetEncodeToVecSpec heap block outVecPtr selfPtr dq st
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem pqRatchetEncodeToVecSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (pqRatchetEncodeToVecSpec heap block outVecPtr selfPtr dq st
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ABI contract for `spqr::decode_state(vecHdrPtr @ x0, sretPtr @ x8)` (`spqrDecodeStateSym`),
connected directly to `Proto.spqrDecodeState` (and hence `(spqrDeps F K).decodeState`). -/
@[expose] def spqrDecodeStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecHdrPtr ∧ rb.x8 = sretPtr ∧
      vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecHdrPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      bs.length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x160 ∗
    SpqrByteVecOwn block vecHdrPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗
      heap physAfter slotsAfter

@[simp]
theorem spqrDecodeStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (spqrDecodeStateSpec heap block vecHdrPtr sretPtr dq bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem spqrDecodeStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (spqrDecodeStateSpec heap block vecHdrPtr sretPtr dq bs
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
