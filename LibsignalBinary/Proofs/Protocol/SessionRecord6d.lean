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
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3b

/-!
# `SessionRecord::deserialize` Unified `RecordDeserEnv` (`P055`, `Protocol.SessionRecord6d`)

Defines the allocator-agnostic `RecordDeserEnv` interface and sub-specs (`uSsMergeField99Spec`,
`uGrow24FreshSpec`, `uGrow24ReallocSpec`) unifying stateless `RecordDeserCodecs` and `.gib2`
pooled `DeserHeap0` / `DeserErr` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6d

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  ptsTo ptsToU64 ptsToUninit sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open LibsignalBinary.Proofs.Runtime.Defs (growOneVecU8Sym rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Spqr.Varint (spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom prostSkipFieldAtom prostBytesMergeVecAtom ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData mergeSessionStructureField skipUnknownAt
  varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn ssMaxVecLen)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps chainMergeSubStack)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionStructureMergeFieldAtom mergeRecordField)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  RecordDeserCodecs recordFieldGenPhys recordFieldGenSlots
  recordDecodeGenPhys recordDecodeGenSlots)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost genLoopCost_congr
  genLoopCost_eq_submessageLoopPhys genLoopCost_eq_submessageLoopSlots
  genDelimitedCost_eq_lengthDelimitedPhys genDelimitedCost_eq_lengthDelimitedSlots
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubBytesMergeSpec uSubSkipFieldSpec
  pack_mallocng_errHeap)

theorem grow24_file_cap_bounds {oldCap : Nat} (hle : oldCap ≤ FILE_CAP) :
    oldCap < rawVecGrowOne24Cap oldCap ∧ rawVecGrowOne24Cap oldCap < 2 ^ 63 ∧
    24 * rawVecGrowOne24Cap oldCap < 2 ^ 63 ∧ 24 * rawVecGrowOne24Cap oldCap ≤ MAX_MALLOC_REQ := by
  dsimp only [rawVecGrowOne24Cap, Nat.max, FILE_CAP, MAX_MALLOC_REQ] at hle ⊢; omega

/-! ## 1. Unified `RecordDeserEnv` Interface & Sub-Specs -/

section RecordUSpecs

variable (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)

@[expose] def uSsMergeField99Spec (errHeap : Nat → Nat → Nat → SepProp) (stackNeed : Nat)
    (ssP ssS : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat)
    (tag : Nat) (wt : WireType) (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x3 = bufPtrPtr ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 99 ∧ 1 ≤ tag ∧ tag < 2 ^ 29 ∧
      bs.length ≤ FILE_CAP ∧ ssMaxVecLen sd + bs.length ≤ FILE_CAP ∧
      ssP sd tag wt bs ≤ physAvail ∧ ssS sd tag wt bs ≤ slotsAvail⌝ ∗
    SessionStructureOwn block selfPtr .full sd ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeSessionStructureField 99 sd tag wt bs with
    | some (sd', bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗ SessionStructureOwn block selfPtr .full sd' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗ heap (physAvail - ssP sd tag wt bs) (slotsAvail - ssS sd tag wt bs)
    | none =>
      ∃ₛ sdErr : ProtoSessionData,
        SessionStructureOwn block selfPtr .full sdErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn block 3 rb'.x0 ∗
        errHeap 2 (physAvail - ssP sd tag wt bs) (slotsAvail - ssS sd tag wt bs)

#derive_abi_frames uSsMergeField99Spec

@[expose] def uGrow24FreshSpec (mallocSN growP growS : Nat) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + mallocSN
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      growP ≤ physAvail ∧ growS ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 96 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr 96 ∗ block newPtr 96 ∗ heap (physAvail - growP) (slotsAvail - growS)

#derive_abi_frames uGrow24FreshSpec

@[expose] def uGrow24ReallocSpec (reallocSN growP growS : Nat) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max 64 reallocSN
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      0 < oldCap ∧ oldCap ≤ FILE_CAP ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ 24 * oldCap ∧
      growP ≤ physAvail ∧ growS ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (24 * oldCap - bs.length) ∗
    block oldPtr (24 * oldCap) ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let newCap := rawVecGrowOne24Cap oldCap; let newReq := 24 * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heap (physAvail - growP) (slotsAvail - growS)

#derive_abi_frames uGrow24ReallocSpec

end RecordUSpecs

/-- Allocator-agnostic environment for `SessionRecord::deserialize` (`P055`), unifying stateless
`RecordDeserCodecs` (`m.Heap`) and `.gib2` pooled `DeserHeap0` / `DeserErr`. -/
structure RecordDeserEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (physOut slotsOut : Nat) : Type 1 where
  Heap : Nat → Nat → SepProp
  ErrHeap : Nat → Nat → Nat → SepProp
  floorP : Nat
  floorS : Nat
  errP : Nat
  errS : Nat
  errPushP : Nat
  errPushS : Nat
  err72P : Nat
  err72S : Nat
  err_sum_eq : err72P + errPushP = errP ∧ err72S + errPushS = errS
  ssP : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat
  ssS : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat
  bytesP : WireType → List (BitVec 8) → Nat
  bytesS : WireType → List (BitVec 8) → Nat
  bytes_ge_err72 : ∀ wt bs, err72P ≤ bytesP wt bs ∧ err72S ≤ bytesS wt bs
  grow24P : Nat → Nat
  grow24S : Nat → Nat
  hext_m : ProtocolMergeExtDeps onExit pl ctx m
  sub_decode_varint_slice_ok : ∀ sretPtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (uSubDecodeVarintSliceSpec Heap m.Block ErrHeap m.mallocStackNeed errP errS err72P err72S sretPtr dataPtr dq bs cur pa sa)
  sub_decode_varint_slow_ok : ∀ bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.symAddr spqrDecodeVarintSlowSym) ctx
      (uSubDecodeVarintSlowSpec Heap m.Block ErrHeap m.mallocStackNeed errP errS err72P err72S bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
  sub_bytes_merge_ok : ∀ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (uSubBytesMergeSpec Heap m.Block ErrHeap m.mallocStackNeed m.reallocStackNeed m.freeStackNeed
        errPushP errPushS bytesP bytesS wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa)
  sub_skip_field_ok : ∀ wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (uSubSkipFieldSpec Heap m.Block ErrHeap m.mallocStackNeed errP errS err72P err72S wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
  merge_field_ok : ∀ tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa,
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (uSsMergeField99Spec Heap m.Block ErrHeap (512 + chainMergeSubStack 99 m) ssP ssS tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa)
  grow_24_fresh_ok : ∀ selfPtr oldPtr pa sa,
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (uGrow24FreshSpec Heap m.Block m.mallocStackNeed (grow24P 0) (grow24S 0) selfPtr oldPtr pa sa)
  grow_24_realloc_ok : ∀ selfPtr oldPtr oldCap bs pa sa,
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (uGrow24ReallocSpec Heap m.Block m.reallocStackNeed (grow24P oldCap) (grow24S oldCap) selfPtr oldPtr oldCap bs pa sa)
  exit_ok : ∀ {paCur saCur}, floorP ≤ paCur → floorS ≤ saCur →
    Heap paCur saCur ⊢ ∃ₛ pa sa : Nat, ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗ m.Heap pa sa
  exit_err_from_heap : ∀ {paCur saCur}, floorP + errP ≤ paCur → floorS + errS ≤ saCur →
    Heap paCur saCur ⊢ ∃ₛ pa sa : Nat,
      ⌜physOut + mallocPhysCost 72 + mallocPhysCost 128 ≤ pa ∧
       slotsOut + mallocSlotsCost 72 + mallocSlotsCost 128 ≤ sa⌝ ∗ m.Heap pa sa
  exit_err_from_tier : ∀ {t errPIn errSIn}, t ≤ 2 → floorP + errPushP ≤ errPIn → floorS + errPushS ≤ errSIn →
    ErrHeap t errPIn errSIn ⊢ ∃ₛ pa sa : Nat,
      ⌜physOut + mallocPhysCost 128 ≤ pa ∧ slotsOut + mallocSlotsCost 128 ≤ sa⌝ ∗ m.Heap pa sa

section RecordEnvOps

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {physOut slotsOut : Nat}
  (R : RecordDeserEnv onExit pl ctx m physOut slotsOut)

@[expose] def RecordDeserEnv.recordFieldP (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 => genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP wt (st.2.getD emptySessionData) bs + R.errPushP
  | 2 => R.bytesP wt bs + R.grow24P st.1.length + R.errPushP
  | _ => R.errP

@[expose] def RecordDeserEnv.recordFieldS (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 => genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS wt (st.2.getD emptySessionData) bs + R.errPushS
  | 2 => R.bytesS wt bs + R.grow24S st.1.length + R.errPushS
  | _ => R.errS

@[expose] def RecordDeserEnv.recordDecodeP (bs : List (BitVec 8)) : Nat :=
  genLoopCost mergeRecordField R.recordFieldP R.errP 0 (bs.length + 1) ([], none) bs

@[expose] def RecordDeserEnv.recordDecodeS (bs : List (BitVec 8)) : Nat :=
  genLoopCost mergeRecordField R.recordFieldS R.errS 0 (bs.length + 1) ([], none) bs

end RecordEnvOps

private theorem mono_r4 {A B C D P Q : SepProp} (h : P ⊢ Q) : (A ∗ B ∗ C ∗ D ∗ P) ⊢ (A ∗ B ∗ C ∗ D ∗ Q) :=
  sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ h)))
private theorem mono_r5 {A B C D E P Q : SepProp} (h : P ⊢ Q) : (A ∗ B ∗ C ∗ D ∗ E ∗ P) ⊢ (A ∗ B ∗ C ∗ D ∗ E ∗ Q) :=
  sepConj_mono_right _ (mono_r4 h)

section OfCodecs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)
  {ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat}
  {bPhys : Nat → Nat} {bSlots : Nat} {gPhys gSlots : Nat → Nat}
  (rc : RecordDeserCodecs onExit pl ctx m ssPhys ssSlots bPhys bSlots gPhys gSlots)
  (hb72_p : ∀ n, mallocPhysCost 72 ≤ bPhys n) (hb72_s : mallocSlotsCost 72 ≤ bSlots)
  (physOut slotsOut : Nat)

/-- Instantiates `RecordDeserEnv` from a stateless `RecordDeserCodecs` bundle (`m.Heap`). -/
def RecordDeserEnv.ofCodecs : RecordDeserEnv onExit pl ctx m physOut slotsOut where
  Heap := m.Heap; ErrHeap := fun _ ep es => ∃ₛ pa sa : Nat, ⌜ep ≤ pa ∧ es ≤ sa⌝ ∗ m.Heap pa sa
  floorP := physOut; floorS := slotsOut; errP := varintErrPhys; errS := varintErrSlots
  errPushP := mallocPhysCost 128; errPushS := mallocSlotsCost 128
  err72P := mallocPhysCost 72; err72S := mallocSlotsCost 72; err_sum_eq := ⟨rfl, rfl⟩
  ssP := ssPhys; ssS := ssSlots; bytesP := fun _ bs => bPhys bs.length; bytesS := fun _ _ => bSlots
  bytes_ge_err72 := fun _ bs => ⟨hb72_p bs.length, hb72_s⟩
  grow24P := gPhys; grow24S := gSlots; hext_m := rc.mergeExt
  sub_decode_varint_slice_ok := fun sretPtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_decode_varint_slice_ok rc.mergeExt.prost sretPtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionMerge3b.subDecodeVarintSliceSpec, uSubDecodeVarintSliceSpec]
      cases decodeVarint cur with
      | some _ => exact Entails.rfl
      | none => exact sepExists_mono fun _ => sepExists_mono fun _ => sepConj_mono_right _ (mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _)))
  sub_decode_varint_slow_ok := fun bufPtrPtr slicePtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_decode_varint_slow_ok rc.mergeExt bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionMerge3b.subDecodeVarintSlowSpec, uSubDecodeVarintSlowSpec]
      cases decodeVarint cur with
      | some _ => exact Entails.rfl
      | none => exact mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  sub_bytes_merge_ok := fun wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (rc.bytes_merge_ok wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa)
    · dsimp only [SessionRecord6a.subBytesMergeGenSpec, uSubBytesMergeSpec, CodecsProstSpecs.prostBytesMergeSubStack, AutoArm64W1S7Defs.uAllocStack]
      exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionRecord6a.subBytesMergeGenSpec, uSubBytesMergeSpec]
      cases mergeBytes wt cur with
      | some _ =>
        exact sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨hr0, hp', hs', hle', hdrop'⟩ =>
            pure_sepConj_intro_left ⟨hr0, hle', hdrop'⟩ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono hp' hs'))))
      | none =>
        exact sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨_, _, _, _⟩ => mono_r5 (pack_mallocng_errHeap m (by omega) (by omega))
  sub_skip_field_ok := fun wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (SessionMerge3b.sub_skip_field_ok rc.mergeExt.prost wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionMerge3b.subSkipFieldSpec, uSubSkipFieldSpec]
      cases skipUnknownAt subDepth tag wt cur with
      | some _ => exact Entails.rfl
      | none => exact mono_r5 (pack_mallocng_errHeap m (Nat.le_refl _) (Nat.le_refl _))
  merge_field_ok := fun tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
      (rc.merge_field_ok tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa)
    · exact Nat.le_refl _
    · dsimp only [SessionRecord6a.sessionStructureMergeFieldGenSpec, uSsMergeField99Spec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, ht1, ht29, hbs, hss, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, ht1, ht29, by decide, by decide,
          by unfold FILE_CAP at hbs; unfold PROTO_LEN_CAP; omega,
          by unfold FILE_CAP at hss; unfold PROTO_LEN_CAP; omega, hp, hs⟩ Entails.rfl
    · dsimp only [SessionRecord6a.sessionStructureMergeFieldGenSpec, uSsMergeField99Spec]
      cases mergeSessionStructureField 99 sd tag wt bs with
      | some _ =>
        exact sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨hr0, hp', hs'⟩ =>
            pure_sepConj_intro_left hr0 (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono hp' hs'))))
      | none =>
        exact sepExists_mono fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨hp', hs'⟩ => mono_r5 (pack_mallocng_errHeap m hp' hs')
  grow_24_fresh_ok := fun selfPtr oldPtr pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) (rc.grow_fresh_ok selfPtr oldPtr pa sa)
    · exact Nat.le_refl _
    · exact Entails.rfl
    · dsimp only [SessionRecord6a.growVec24FreshGenSpec, uGrow24FreshSpec]
      exact sepExists_mono fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
        pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hp', hs'⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (mono_r4 (m.Heap_mono hp' hs'))
  grow_24_realloc_ok := fun selfPtr oldPtr oldCap bs pa sa => by
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) (rc.grow_realloc_ok selfPtr oldPtr oldCap bs pa sa)
    · exact Nat.le_refl _
    · dsimp only [SessionRecord6a.growVec24ReallocGenSpec, uGrow24ReallocSpec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hpos, hfc, hop, hbs, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, hpos, hop, hbs, (grow24_file_cap_bounds hfc).2.2.2, hp, hs⟩ Entails.rfl
    · dsimp only [SessionRecord6a.growVec24ReallocGenSpec, uGrow24ReallocSpec]
      exact sepExists_mono fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
        pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hp', hs'⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (mono_r5 (m.Heap_mono hp' hs'))
  exit_ok := fun hp hs => pack_mallocng_errHeap m hp hs
  exit_err_from_heap := fun hp hs => pack_mallocng_errHeap m (by unfold varintErrPhys at hp; omega) (by unfold varintErrSlots at hs; omega)
  exit_err_from_tier := fun _ hp hs => sepExists_elim fun _ => sepExists_elim fun _ =>
    pure_sepConj_elim_left fun ⟨_, _⟩ => pack_mallocng_errHeap m (by omega) (by omega)

theorem ofCodecs_Heap : (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).Heap = m.Heap := by rfl
theorem ofCodecs_floorP : (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).floorP = physOut := by rfl
theorem ofCodecs_floorS : (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).floorS = slotsOut := by rfl

theorem ofCodecs_recordDecodeP_eq (bs : List (BitVec 8)) :
    (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).recordDecodeP bs =
      recordDecodeGenPhys ssPhys bPhys gPhys bs := by
  unfold RecordDeserEnv.recordDecodeP recordDecodeGenPhys
  refine (genLoopCost_congr mergeRecordField (fun _ tag _ _ => ?_) varintErrPhys 0 _ _ bs).trans
    (genLoopCost_eq_submessageLoopPhys mergeRecordField _ 0 _ _ bs)
  unfold RecordDeserEnv.recordFieldP recordFieldGenPhys; dsimp only [RecordDeserEnv.ofCodecs]
  match tag with | 1 => exact congrArg (· + mallocPhysCost 128) (genDelimitedCost_eq_lengthDelimitedPhys _ _ _ _ _) | 2 | 0 | _ + 3 => rfl

theorem ofCodecs_recordDecodeS_eq (bs : List (BitVec 8)) :
    (RecordDeserEnv.ofCodecs m rc hb72_p hb72_s physOut slotsOut).recordDecodeS bs =
      recordDecodeGenSlots ssSlots bSlots gSlots bs := by
  unfold RecordDeserEnv.recordDecodeS recordDecodeGenSlots
  refine (genLoopCost_congr mergeRecordField (fun _ tag _ _ => ?_) varintErrSlots 0 _ _ bs).trans
    (genLoopCost_eq_submessageLoopSlots mergeRecordField _ 0 _ _ bs)
  unfold RecordDeserEnv.recordFieldS recordFieldGenSlots; dsimp only [RecordDeserEnv.ofCodecs]
  match tag with | 1 => exact congrArg (· + mallocSlotsCost 128) (genDelimitedCost_eq_lengthDelimitedSlots _ _ _ _ _) | 2 | 0 | _ + 3 => rfl

end OfCodecs

end LibsignalBinary.Proofs.Protocol.SessionRecord6d
