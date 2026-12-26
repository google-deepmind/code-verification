/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import

/-!
# Unified `P043` `PreKeyRecord::deserialize` Allocator-Parametric Backend (`Protocol.CodecsPreKey6`)

Defines `pkrResOfLoop`, the five primitive `AbiSpec`s, and `PkrLoopBackend` shared by
`MallocngIface` (`Protocol.CodecsPreKey`) and pooled `Deser2State` (`Protocol.PoolAlloc4g`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey6

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac ptsTo ptsToU32 ptsToU64 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint skipField mergeBytes)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.RecordCodecs (PreKeyRecord PreKeyRecordStructure)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn invalidVarintKindWord)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom prostInt32MergeAtom prostBytesMergeVecAtom prostSkipFieldAtom
  ProstBufCursorOwn ProstDecodeErr0Own mergeVarintField
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)

@[expose] def pkrResOfLoop (o : Option PreKeyRecordStructure) : Except SignalProtocolError PreKeyRecord :=
  match o with | none => .error .invalidProtobufEncoding | some s => .ok ⟨s⟩

section PrimitiveSpecs

variable {State : Type} (heapM : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)

@[expose] def pkrBytesMergeSpec
    (FieldOwn OtherOwn : BitVec 64 → State → List (BitVec 8) → SepProp)
    (Heap : State → SepProp) (Inv : State → Nat → Prop) (subStack physMin slotsMin : Nat)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (dqSlice : Dfrac)
    (oldBs rest : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr⌝ ∗
    FieldOwn vecPtr s oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
    ptsTo restPtr dqSlice rest ∗ Heap s
  post := fun _ rb' =>
    match mergeBytes wt rest with
    | some (valBs, nextBs) =>
      ∃ₛ s' : State,
        ⌜rb'.x0 = 0#64 ∧ Inv s' nextBs.length ∧ (∀ p bs, OtherOwn p s' bs = OtherOwn p s bs)⌝ ∗
        FieldOwn vecPtr s' valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (restPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
        ptsTo restPtr dqSlice rest ∗ Heap s'
    | none =>
      ∃ₛ pa sa : Nat, ⌜physMin + 2200000 ≤ pa ∧ slotsMin + 36 ≤ sa⌝ ∗
        RustVecU8Own block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo restPtr dqSlice rest ∗ ProstDecodeErr0Own block rb'.x0 ∗ heapM pa sa

@[expose] def pkrInt32MergeSpec (Heap : State → SepProp) (subStack physMin slotsMin : Nat)
    (wt : WireType) (valPtr bufPtrPtr slicePtr restPtr : BitVec 64) (dqSlice : Dfrac)
    (oldVal : BitVec 32) (rest : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧ valPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
    ptsTo restPtr dqSlice rest ∗ Heap s
  post := fun _ rb' =>
    match mergeVarintField wt rest with
    | some (val, nextBs) =>
      ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 valPtr .full (val.truncate 32) ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (restPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
      ptsTo restPtr dqSlice rest ∗ Heap s
    | none =>
      ∃ₛ pa sa : Nat, ⌜physMin + 2200000 ≤ pa ∧ slotsMin + 36 ≤ sa⌝ ∗
        ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo restPtr dqSlice rest ∗ ProstDecodeErr0Own block rb'.x0 ∗ heapM pa sa

@[expose] def pkrSkipFieldSpec (Heap : State → SepProp) (subStack physMin slotsMin : Nat)
    (wt : WireType) (tag32 : BitVec 32) (bufPtrPtr slicePtr restPtr : BitVec 64)
    (dqSlice : Dfrac) (rest : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1.truncate 32 = tag32 ∧
      rb.x2 = bufPtrPtr ∧ rb.x3.truncate 32 = BitVec.ofNat 32 100⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗ ptsTo restPtr dqSlice rest ∗ Heap s
  post := fun _ rb' =>
    match skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
    | some nextBs =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (restPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
      ptsTo restPtr dqSlice rest ∗ Heap s
    | none =>
      ∃ₛ pa sa : Nat, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo restPtr dqSlice rest ∗ ProstDecodeErr0Own block rb'.x0 ∗ heapM pa sa

@[expose] def pkrDecodeVarintSliceSpec (Heap : State → SepProp) (subStack physMin slotsMin : Nat)
    (sretPtr curPtr : BitVec 64) (dqSlice : Dfrac) (curBs : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = curPtr ∧ rb.x2 = BitVec.ofNat 64 curBs.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo curPtr dqSlice curBs ∗ Heap s
  post := fun _ _ =>
    match decodeVarint curBs with
    | some (val, rest) =>
      ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full val ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (curBs.length - rest.length)) ∗
      ptsTo curPtr dqSlice curBs ∗ Heap s
    | none =>
      ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8), ∃ₛ pa sa : Nat,
        ⌜pad8.length = 8 ∧ physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
        ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
        ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own block boxPtr ∗
        ptsTo curPtr dqSlice curBs ∗ heapM pa sa

@[expose] def pkrDecodeVarintSlowSpec (Heap : State → SepProp) (subStack physMin slotsMin : Nat)
    (outerPtr slicePtr curPtr : BitVec 64) (dqSlice : Dfrac) (curBs : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0 = outerPtr ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 outerPtr .full slicePtr ∗ SliceRefOwn slicePtr curPtr curBs.length ∗
    ptsTo curPtr dqSlice curBs ∗ Heap s
  post := fun _ rb' =>
    match varintSlow curBs with
    | some (val, k) =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗ ptsToU64 outerPtr .full slicePtr ∗
      SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 k) (curBs.length - k) ∗
      ptsTo curPtr dqSlice curBs ∗ Heap s
    | none =>
      ∃ₛ padBs : List (BitVec 8), ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 1#64 ∧ padBs.length = 40 ∧ physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
        ptsToU64 outerPtr .full slicePtr ∗
        SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 curBs.length)) (curBs.length - min 10 curBs.length) ∗
        ptsTo curPtr dqSlice curBs ∗
        ProstDecodeErrorInnerOwn block rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗ heapM pa sa

#derive_abi_frames pkrBytesMergeSpec pkrInt32MergeSpec pkrSkipFieldSpec pkrDecodeVarintSliceSpec pkrDecodeVarintSlowSpec

end PrimitiveSpecs

/-- Allocator-parametric backend for the `P043` `PreKeyRecord::deserialize` decode loop. -/
structure PkrLoopBackend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dqSlice : Dfrac) (physMin slotsMin stackCap : Nat) : Type 1 where
  State : Type
  Inv : State → Nat → Prop
  inv_shrink : ∀ {s n k}, Inv s n → k ≤ n → Inv s k
  Heap : State → SepProp
  Field1Own : BitVec 64 → State → List (BitVec 8) → SepProp
  Field2Own : BitVec 64 → State → List (BitVec 8) → SepProp
  field1_to_own : ∀ p s bs, Field1Own p s bs ⊢ RustVecU8Own m.Block p .full bs
  field2_to_own : ∀ p s bs, Field2Own p s bs ⊢ RustVecU8Own m.Block p .full bs
  exit_ok_heap : ∀ s, Inv s 0 →
    Heap s ⊢ ∃ₛ pa sa : Nat, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗ m.Heap pa sa
  exit_err_heap : ∀ s curLen, 1 ≤ curLen → Inv s curLen →
    Heap s ⊢ ∃ₛ pa sa : Nat, ⌜physMin + 2200000 ≤ pa ∧ slotsMin + 36 ≤ sa⌝ ∗ m.Heap pa sa
  bytes_merge_1 : ∀ (s : State) (curLen : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldBs rest : List (BitVec 8)),
    rest.length + 1 ≤ curLen → rest.length ≤ FILE_CAP → Inv s curLen →
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (pkrBytesMergeSpec m.Heap m.Block Field1Own Field2Own Heap Inv (stackCap - 208)
        physMin slotsMin wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s)
  bytes_merge_2 : ∀ (s : State) (curLen : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldBs rest : List (BitVec 8)),
    rest.length + 1 ≤ curLen → rest.length ≤ FILE_CAP → Inv s curLen →
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (pkrBytesMergeSpec m.Heap m.Block Field2Own Field1Own Heap Inv (stackCap - 208)
        physMin slotsMin wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s)
  int32_merge : ∀ (s : State) (curLen : Nat) (wt : WireType)
    (valPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldVal : BitVec 32) (rest : List (BitVec 8)),
    rest.length + 1 ≤ curLen → rest.length ≤ FILE_CAP → Inv s curLen →
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (pkrInt32MergeSpec m.Heap m.Block Heap (stackCap - 208)
        physMin slotsMin wt valPtr bufPtrPtr slicePtr restPtr dqSlice oldVal rest s)
  skip_field : ∀ (s : State) (curLen : Nat) (wt : WireType) (tag32 : BitVec 32)
    (bufPtrPtr slicePtr restPtr : BitVec 64) (rest : List (BitVec 8)),
    rest.length + 1 ≤ curLen → rest.length ≤ FILE_CAP → Inv s curLen →
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (pkrSkipFieldSpec m.Heap m.Block Heap (stackCap - 208)
        physMin slotsMin wt tag32 bufPtrPtr slicePtr restPtr dqSlice rest s)
  decode_varint_slice : ∀ (s : State) (curLen : Nat)
    (sretPtr curPtr : BitVec 64) (curBs : List (BitVec 8)),
    1 ≤ curBs.length → curBs.length = curLen → curBs.length ≤ FILE_CAP →
    (∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false) →
    Inv s curLen →
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (pkrDecodeVarintSliceSpec m.Heap m.Block Heap (stackCap - 208)
        physMin slotsMin sretPtr curPtr dqSlice curBs s)
  decode_varint_slow : ∀ (s : State) (curLen : Nat)
    (outerPtr slicePtr curPtr : BitVec 64) (curBs : List (BitVec 8)),
    1 ≤ curBs.length → curBs.length = curLen → curBs.length ≤ FILE_CAP →
    Inv s curLen →
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (pkrDecodeVarintSlowSpec m.Heap m.Block Heap (stackCap - 208)
        physMin slotsMin outerPtr slicePtr curPtr dqSlice curBs s)

end LibsignalBinary.Proofs.Protocol.CodecsPreKey6
