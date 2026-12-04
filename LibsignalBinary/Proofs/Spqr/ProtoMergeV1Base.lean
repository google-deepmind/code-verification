/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit

/-!
# SPQR v1.6.0 `V1State::merge` Shared Dependencies, Frame, & Join Blocks (`ProtoMergeV1Base`)

Shared dependency bundle (`V1MergeDeps`), `0x330`-byte stack frame (`SavedFrameV1`), loop register
invariant (`V1LoopRegs`), `drop_glue` no-refund wrapper, epilogues (`0x70`, `0x80`, `0xd30`), and
loop-back joins (`0xa78`, `0xa84`, `0xa8c`) for `mergeV1StateAtom` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit ptsTo_uninit_of_full ptsToUninit_merge_step regsOwn
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_frame_l length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeKey_length_lt mergeLoopBin
  protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word PolynomialEncoderPBOwn
  UnchunkedCt1SentEkReceivedPBOwn ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn
  ChunkedNoHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn
  ChunkedEkReceivedCt1SampledPBOwn ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeV1StateAtom mergeV1StateJtAtom
  mergeChunkedKeysUnsampledAtom mergeChunkedKeysSampledAtom mergeChunkedHeaderSentAtom
  mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom mergeChunkedNoHeaderReceivedAtom
  mergeChunkedHeaderReceivedAtom mergeChunkedCt1SampledAtom mergeChunkedEkRecvCt1SampledAtom
  mergeChunkedCt1AcknowledgedAtom mergeChunkedCt2SampledAtom
  dropOptInnerStateAtom dropPolyEncoderPbAtom dropChunkedHeaderSentPbAtom
  dropChunkedCt1ReceivedPbAtom dropChunkedHeaderReceivedPbAtom dropChunkedNoHeaderReceivedPbAtom
  dropChunkedEkSentCt1ReceivedPbAtom dropUnchunkedCt1SentEkReceivedPbAtom
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots mergeMessage_suffix mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  LoopBudget mergeLoopBin_limit_le_of_some loopBudget_step_err)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (err_ptr_ne_zero loop_ok_of_field loop_err_of_field)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU loopU_err_of_field
  prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chunkedKUStepCanon chunkedKSStepCanon
  chunkedHSStepCanon chunkedCRStepCanon chunkedESCRStepCanon chunkedNHRStepCanon
  chunkedHRStepCanon chunkedCSStepCanon chunkedERCSStepCanon chunkedCAStepCanon
  chunkedC2SStepCanon v1StateStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU)

/-! ## 1. Call Offsets, `dropNoRefundSpec`, & `V1MergeDeps` -/

/-- All 56 `bl` call-site offsets inside `mergeV1StateAtom`. -/
@[expose] def v1StateCallOffs : List Nat :=
  [0x38, 0x78, 0xcc, 0xe8, 0x144, 0x170, 0x1a0, 0x1d0, 0x1f8, 0x228, 0x250, 0x280, 0x2b0, 0x2e0,
   0x310, 0x32c, 0x368, 0x380, 0x3cc, 0x40c, 0x428, 0x46c, 0x484, 0x4e8, 0x50c, 0x564, 0x578,
   0x5b8, 0x5d4, 0x604, 0x618, 0x630, 0x66c, 0x684, 0x6b0, 0x6c8, 0x700, 0x718, 0x768, 0x77c,
   0x790, 0x7a8, 0x7fc, 0x810, 0x838, 0x86c, 0x8ec, 0x980, 0xa08, 0xa54, 0xac4, 0xb2c, 0xb94,
   0xc04, 0xc84, 0xd50]

@[expose] def dropNoRefundSpec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr.toNat + size ≤ 2 ^ 64⌝ ∗ ownPred ∗ heap pa sa
  post := fun _ _ => ptsToUninit ptr size ∗ heap pa sa

@[simp]
theorem dropNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp) (pa sa stackNeed : Nat) :
    (dropNoRefundSpec heap ptr size ownPred pa sa stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem dropNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp) (pa sa stackNeed : Nat) :
    (dropNoRefundSpec heap ptr size ownPred pa sa stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem drop_no_refund_u_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entry : BitVec 64} {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {ptr : BitVec 64} {size : Nat} {ownPred : SepProp} {pa sa stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (dropGlueSpec heap ptr size ownPred pa sa stackNeed)) :
    AbiCallOk onExit entry ctx (dropNoRefundSpec heap ptr size ownPred pa sa stackNeed) := by
  refine AbiCallOk.conseq
    (spec := dropGlueSpec heap ptr size ownPred pa sa stackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  dsimp only [dropGlueSpec, dropNoRefundSpec]
  apply sepExists_elim; intro pa'
  apply pure_sepConj_elim_left; intro hle
  exact sepConj_mono_right _ (codec.heap_mono hle (Nat.le_refl _))

structure V1MergeDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mode : BudgetMode)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) where
  codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block
  dropInnerStack : Nat
  dropPolyEncStack : Nat
  dropChunkedStack : Nat
  h_canon_dropInner : mode = .canon → dropInnerStack ≤ 5600
  h_code_v1 : ctx ⊢ CodeAtomLoaded mergeV1StateAtom pl
  h_ro_jt : ctx ⊢ RODataAtomLoaded mergeV1StateJtAtom pl
  h_ven_v1 : AtomNoVeneers pl mergeV1StateAtom.id v1StateCallOffs
  drop_opt_inner_ok : ∀ (ptr : BitVec 64) (v : V1State) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropOptInnerStateAtom.id) ctx
      (dropGlueSpec heap ptr 0xe0 (V1StatePBOwn block ptr .full v) pa sa dropInnerStack)
  drop_poly_enc_ok : mode = .linear → ∀ (ptr : BitVec 64) (enc : PolynomialEncoder) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropPolyEncoderPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x38 (PolynomialEncoderPBOwn block ptr .full enc) pa sa dropPolyEncStack)
  drop_chunked_hs_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.HeaderSent) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedHeaderSentPbAtom.id) ctx
      (dropGlueSpec heap ptr 0xb0 (ChunkedHeaderSentPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_cr_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.Ct1Received) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedCt1ReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0xa0 (ChunkedCt1ReceivedPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_hr_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.HeaderReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedHeaderReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x78 (ChunkedHeaderReceivedPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_nhr_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.NoHeaderReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedNoHeaderReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x60 (ChunkedNoHeaderReceivedPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_chunked_escr_ok : mode = .linear → ∀ (ptr : BitVec 64) (v : V1State.Chunked.EkSentCt1Received) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropChunkedEkSentCt1ReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x90 (ChunkedEkSentCt1ReceivedPBOwn block ptr .full v) pa sa dropChunkedStack)
  drop_unchunked_cser_ok : mode = .linear → ∀ (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (pa sa : Nat),
    AbiCallOk onExit (pl.atomAddr dropUnchunkedCt1SentEkReceivedPbAtom.id) ctx
      (dropGlueSpec heap ptr 0x80 (UnchunkedCt1SentEkReceivedPBOwn block ptr .full u) pa sa dropChunkedStack)
  merge_ku_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.KeysUnsampled) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedKeysUnsampledPBOwn ChunkedKeysUnsampledPBOwn V1State.Chunked.KeysUnsampled.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_ks_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.KeysSampled) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → optEncMax v.sendingHdr + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedKeysSampledPBOwn ChunkedKeysSampledPBOwn V1State.Chunked.KeysSampled.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_hs_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.HeaderSent) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen →
    Nat.max (optEncMax v.sendingEk) (optDecMax v.receivingCt1) + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedHeaderSentAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedHeaderSentPBOwn ChunkedHeaderSentPBOwn V1State.Chunked.HeaderSent.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_cr_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.Ct1Received) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → optEncMax v.sendingEk + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.Ct1Received.mergeField chunkedCRStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedCt1ReceivedAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedCt1ReceivedPBOwn ChunkedCt1ReceivedPBOwn V1State.Chunked.Ct1Received.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.Ct1Received.mergeField chunkedCRStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.Ct1Received.mergeField chunkedCRStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_escr_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.EkSentCt1Received) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → optDecMax v.receivingCt2 + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.EkSentCt1Received.mergeField chunkedESCRStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedEkSentCt1ReceivedAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedEkSentCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn V1State.Chunked.EkSentCt1Received.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.EkSentCt1Received.mergeField chunkedESCRStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.EkSentCt1Received.mergeField chunkedESCRStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_nhr_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.NoHeaderReceived) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → optDecMax v.receivingHdr + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedNoHeaderReceivedPBOwn ChunkedNoHeaderReceivedPBOwn V1State.Chunked.NoHeaderReceived.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_hr_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.HeaderReceived) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → optDecMax v.receivingEk + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedHeaderReceivedAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn V1State.Chunked.HeaderReceived.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_cs_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.Ct1Sampled) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen →
    Nat.max (optEncMax v.sendingCt1) (optDecMax v.receivingEk) + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedCt1SampledPBOwn ChunkedCt1SampledPBOwn V1State.Chunked.Ct1Sampled.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_ercs_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.EkReceivedCt1Sampled) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → optEncMax v.sendingCt1 + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedEkRecvCt1SampledAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedEkReceivedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn V1State.Chunked.EkReceivedCt1Sampled.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_ca_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.Ct1Acknowledged) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → optDecMax v.receivingEk + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedCt1AcknowledgedAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedCt1AcknowledgedPBOwn ChunkedCt1AcknowledgedPBOwn V1State.Chunked.Ct1Acknowledged.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))
  merge_c2s_ok : ∀ (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (v : V1State.Chunked.Ct2Sampled) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ codec.maxWireLen → optEncMax v.sendingCt2 + bs.length ≤ codec.maxVecCap →
    (mode = .canon → (mergeMsgCanon V1State.Chunked.Ct2Sampled.mergeField chunkedC2SStepCanon wt () v bs 99).isSome = true) →
    AbiCallOk onExit (pl.atomAddr mergeChunkedCt2SampledAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedCt2SampledPBOwn ChunkedCt2SampledPBOwn V1State.Chunked.Ct2Sampled.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
        (msgPhysNeedU mode V1State.Chunked.Ct2Sampled.mergeField chunkedC2SStepCanon codec.stepPhys codec.errPhys 3 wt () v bs 99)
        (msgSlotsNeedU mode V1State.Chunked.Ct2Sampled.mergeField chunkedC2SStepCanon codec.stepSlots codec.errSlots 3 wt () v bs 99)
        (codec.stackNeedU 2 5600))

namespace V1MergeDepsU

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}

@[expose] def calleeStackU (d : V1MergeDepsU onExit pl ctx mode heap block) : Nat :=
  match mode with
  | .linear => Nat.max (d.codec.levelStackNeed 2)
      (Nat.max d.dropInnerStack (Nat.max d.dropPolyEncStack d.dropChunkedStack))
  | .canon => 5600

@[expose] def stackNeedU (d : V1MergeDepsU onExit pl ctx mode heap block) : Nat :=
  0x330 + d.calleeStackU

theorem calleeStackU_bounds (d : V1MergeDepsU onExit pl ctx mode heap block) :
    d.codec.stackNeedU 2 5600 ≤ d.calleeStackU ∧
    d.dropInnerStack ≤ d.calleeStackU ∧
    d.codec.varintStack ≤ d.calleeStackU ∧
    (mode = .linear → d.codec.baseCalleeStack ≤ d.calleeStackU) ∧
    (mode = .linear → d.dropPolyEncStack ≤ d.calleeStackU) ∧
    (mode = .linear → d.dropChunkedStack ≤ d.calleeStackU) := by
  cases mode with
  | linear =>
    have h0 : d.codec.baseCalleeStack ≤ d.codec.levelStackNeed 2 := by
      dsimp only [SpqrProtoCodecDepsU.levelStackNeed]; omega
    have h1 := d.codec.baseCalleeStack_bounds
    unfold calleeStackU SpqrProtoCodecDepsU.stackNeedU
    simp only [Nat.max_def]; split_ifs <;> omega
  | canon =>
    have hdi := d.h_canon_dropInner rfl
    have hdv := (d.codec.h_canon_stacks rfl).1
    dsimp only [calleeStackU, SpqrProtoCodecDepsU.stackNeedU]
    exact ⟨Nat.le_refl _, hdi, by omega, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩

end V1MergeDepsU

/-! ## 2. `0x330`-Byte Stack Frame, `SimdPreserved`, & `V1LoopRegs` -/

abbrev trunc64 := @BitVec.truncate 128 64

@[expose] def SimdPreserved (rb0 rb : MachineRegs) : Prop :=
  trunc64 rb.simd.v8 = trunc64 rb0.simd.v8 ∧
  trunc64 rb.simd.v9 = trunc64 rb0.simd.v9 ∧
  trunc64 rb.simd.v10 = trunc64 rb0.simd.v10 ∧
  trunc64 rb.simd.v11 = trunc64 rb0.simd.v11 ∧
  trunc64 rb.simd.v12 = trunc64 rb0.simd.v12 ∧
  trunc64 rb.simd.v13 = trunc64 rb0.simd.v13 ∧
  trunc64 rb.simd.v14 = trunc64 rb0.simd.v14 ∧
  trunc64 rb.simd.v15 = trunc64 rb0.simd.v15

theorem SimdPreserved.refl (rb0 : MachineRegs) : SimdPreserved rb0 rb0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SimdPreserved.of_step {rb0 rb : MachineRegs} (h : SimdPreserved rb0 rb) (rb' : MachineRegs)
    (hv8 : trunc64 rb'.simd.v8 = trunc64 rb.simd.v8 := by rfl)
    (hv9 : trunc64 rb'.simd.v9 = trunc64 rb.simd.v9 := by rfl)
    (hv10 : trunc64 rb'.simd.v10 = trunc64 rb.simd.v10 := by rfl)
    (hv11 : trunc64 rb'.simd.v11 = trunc64 rb.simd.v11 := by rfl)
    (hv12 : trunc64 rb'.simd.v12 = trunc64 rb.simd.v12 := by rfl)
    (hv13 : trunc64 rb'.simd.v13 = trunc64 rb.simd.v13 := by rfl)
    (hv14 : trunc64 rb'.simd.v14 = trunc64 rb.simd.v14 := by rfl)
    (hv15 : trunc64 rb'.simd.v15 = trunc64 rb.simd.v15 := by rfl) :
    SimdPreserved rb0 rb' :=
  ⟨hv8.trans h.1, hv9.trans h.2.1, hv10.trans h.2.2.1, hv11.trans h.2.2.2.1,
   hv12.trans h.2.2.2.2.1, hv13.trans h.2.2.2.2.2.1, hv14.trans h.2.2.2.2.2.2.1,
   hv15.trans h.2.2.2.2.2.2.2⟩

theorem SimdPreserved.of_sym_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : SimdPreserved rb0 rb) (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hc8 : trunc64 rb_call.simd.v8 = trunc64 rb.simd.v8 := by rfl)
    (hc9 : trunc64 rb_call.simd.v9 = trunc64 rb.simd.v9 := by rfl)
    (hc10 : trunc64 rb_call.simd.v10 = trunc64 rb.simd.v10 := by rfl)
    (hc11 : trunc64 rb_call.simd.v11 = trunc64 rb.simd.v11 := by rfl)
    (hc12 : trunc64 rb_call.simd.v12 = trunc64 rb.simd.v12 := by rfl)
    (hc13 : trunc64 rb_call.simd.v13 = trunc64 rb.simd.v13 := by rfl)
    (hc14 : trunc64 rb_call.simd.v14 = trunc64 rb.simd.v14 := by rfl)
    (hc15 : trunc64 rb_call.simd.v15 = trunc64 rb.simd.v15 := by rfl)
    (hr8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hr9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hr10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hr11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hr12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hr13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hr14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hr15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    SimdPreserved rb0 rbCur :=
  ⟨(congrArg trunc64 hr8).trans (hcs.d8_eq.trans (hc8.trans h.1)),
   (congrArg trunc64 hr9).trans (hcs.d9_eq.trans (hc9.trans h.2.1)),
   (congrArg trunc64 hr10).trans (hcs.d10_eq.trans (hc10.trans h.2.2.1)),
   (congrArg trunc64 hr11).trans (hcs.d11_eq.trans (hc11.trans h.2.2.2.1)),
   (congrArg trunc64 hr12).trans (hcs.d12_eq.trans (hc12.trans h.2.2.2.2.1)),
   (congrArg trunc64 hr13).trans (hcs.d13_eq.trans (hc13.trans h.2.2.2.2.2.1)),
   (congrArg trunc64 hr14).trans (hcs.d14_eq.trans (hc14.trans h.2.2.2.2.2.2.1)),
   (congrArg trunc64 hr15).trans (hcs.d15_eq.trans (hc15.trans h.2.2.2.2.2.2.2))⟩

@[expose] def SavedFrameV1 (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp + 0x2d0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp + 0x2e0#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp + 0x2f0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp + 0x300#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp + 0x310#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp + 0x320#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def V1LoopRegs (rb0 rb : MachineRegs) (pl : LinkPlacement)
    (msgPtr bufPtrPtr slicePtr : BitVec 64) (endLen : Nat) : Prop :=
  let sp := rb0.sp - 0x330#64
  rb.sp = sp ∧
  rb.x29 = sp + 0x2d0#64 ∧
  rb.x19 = bufPtrPtr ∧
  rb.x20 = msgPtr ∧
  rb.x22 = 0x8000000000000000#64 ∧
  rb.x23 = vecNoneNicheWord ∧
  rb.x24 = pl.atomAddr mergeV1StateJtAtom.id ∧
  rb.x25 = sp + 0xf0#64 ∧
  rb.x26 = slicePtr ∧
  rb.x27 = nicheMinus2Word ∧
  rb.x28 = BitVec.ofNat 64 endLen ∧
  SimdPreserved rb0 rb

theorem v1Regs_norm {rb0 rb : MachineRegs} {pl : LinkPlacement}
    {msgPtr bufPtrPtr slicePtr : BitVec 64} {endLen : Nat}
    (h : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr endLen) :
    rb =
      { rb with
        sp := rb0.sp - 0x330#64, x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 endLen } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩
  cases rb; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; rfl

theorem v1_sp_bounds {rb0 : MachineRegs} (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_b : 0x330 ≤ rb0.sp.toNat) :
    let sp := rb0.sp - 0x330#64
    sp.toNat % 16 = 0 ∧
    sp.toNat + 0x330 ≤ 2 ^ 64 ∧
    (sp + 0x10#64).toNat + 0xe0 ≤ 2 ^ 64 ∧
    (sp + 0x10#64).toNat % 8 = 0 ∧
    (sp + 0xf0#64).toNat + 0xf0 ≤ 2 ^ 64 ∧
    (sp + 0xf0#64).toNat % 8 = 0 ∧
    (sp + 0x1e0#64).toNat + 0xf0 ≤ 2 ^ 64 ∧
    (sp + 0x1e0#64).toNat % 8 = 0 ∧
    rb0.sp - 0x60#64 = sp + 0x2d0#64 ∧
    (sp + 0x2d0#64) - 0xf0#64 = sp + 0x1e0#64 := by
  dsimp only
  have hlt := rb0.sp.isLt
  have hsub : (rb0.sp - 0x330#64).toNat = rb0.sp.toNat - 0x330 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x330 ≤ rb0.sp.toNat; exact hsp_b)]
    rfl
  have h10_nat : ((rb0.sp - 0x330#64) + 0x10#64).toNat = (rb0.sp - 0x330#64).toNat + 0x10 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hf0_nat : ((rb0.sp - 0x330#64) + 0xf0#64).toNat = (rb0.sp - 0x330#64).toNat + 0xf0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1e0_nat : ((rb0.sp - 0x330#64) + 0x1e0#64).toNat = (rb0.sp - 0x330#64).toNat + 0x1e0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by bv_omega, by bv_omega⟩

theorem split_v1_scratch (sp : BitVec 64) :
    ptsToUninit sp 0x2d0 =
      (ptsToUninit sp 0x10 ∗ ptsToUninit (sp + 0x10#64) 0xe0 ∗
       ptsToUninit (sp + 0xf0#64) 0xf0 ∗ ptsToUninit (sp + 0x1e0#64) 0xf0) := by
  have m0 := (ptsToUninit_merge_step (base := sp) (m := 0x10) (n := 0x2c0) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := sp + 0x10#64) (m := 0xe0) (n := 0x1e0) (by decide)).symm
  have m2 := (ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 0xf0) (n := 0xf0) (by decide)).symm
  rw [show (0x10 + 0x2c0 : Nat) = 0x2d0 from rfl] at m0
  rw [BitVec.add_assoc, show (0x10#64 + BitVec.ofNat 64 0xe0) = 0xf0#64 from rfl,
      show (0xe0 + 0x1e0 : Nat) = 0x2c0 from rfl] at m1
  rw [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 0xf0) = 0x1e0#64 from rfl] at m2
  have m2' : ptsToUninit (sp + 0xf0#64) 0x1e0 =
      ptsToUninit (sp + 0xf0#64) 0xf0 ∗ ptsToUninit (sp + 0x1e0#64) 0xf0 := m2
  rw [m0, m1, m2']

theorem split_f0_err48 (sp : BitVec 64) :
    ptsToUninit sp 0x2d0 =
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 48 ∗ ptsToUninit (sp + 0x120#64) 0x1b0) := by
  have m0 := (ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := 0x1e0) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 48) (n := 0x1b0) (by decide)).symm
  rw [show (0xf0 + 0x1e0 : Nat) = 0x2d0 from rfl] at m0
  rw [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 48) = 0x120#64 from rfl,
      show (48 + 0x1b0 : Nat) = 0x1e0 from rfl] at m1
  rw [m0, m1]

theorem split_f0_push8 (sp : BitVec 64) :
    ptsToUninit sp 0x2d0 =
      (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 8 ∗ ptsToUninit (sp + 0xf8#64) 0x1d8) := by
  have m0 := (ptsToUninit_merge_step (base := sp) (m := 0xf0) (n := 0x1e0) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := sp + 0xf0#64) (m := 8) (n := 0x1d8) (by decide)).symm
  rw [show (0xf0 + 0x1e0 : Nat) = 0x2d0 from rfl] at m0
  rw [BitVec.add_assoc, show (0xf0#64 + BitVec.ofNat 64 8) = 0xf8#64 from rfl,
      show (8 + 0x1d8 : Nat) = 0x1e0 from rfl] at m1
  rw [m0, m1]

/-! ## 3. Epilogues (`0x80`, `0x70`, `0xd30`) & Loop Joins (`0xa8c`, `0xa84`, `0xa78`) -/

section SharedBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

abbrev v1Post (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp deps.stackNeedU ∗
    (prostMessageMergeUnifiedSpec V1StatePBOwn V1StatePBOwn V1State.mergeField
      heap block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100)
      (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100)
      deps.stackNeedU).post rb0 rb'

abbrev V1IH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curM : V1State) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap →
    V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat) →
    mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99 →
    LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots →
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xd8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

theorem v1_ret80_ok (m' : V1State) (bs' : List (BitVec 8)) (pa' sa' : Nat)
    (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .ok (m', bs'))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hx1 : rb.x1 = 0#64) (hsimd : SimdPreserved rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited () msg bs 100 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited () msg bs 100 ≤ sa') :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x80#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full m' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  unfold v1Post prostMessageMergeUnifiedSpec V1MergeDepsU.stackNeedU; rw [hmm]
  rcases hsimd with ⟨_, _, _, _, _, _, _, _⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 0x330#64, x1 := 0#64 } := by
    cases rb; subst hrb_sp hx1; rfl
  conv in regsOwn _ => rw [hrb_eq]
  dsimp only [SavedFrameV1]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp : (0#64 : BitVec 64) = 0#64 ∧
      physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited () msg bs 100 ≤ pa' ∧
      slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited () msg bs 100 ≤ sa' :=
    ⟨rfl, hpa', hsa'⟩
  sep_frame

theorem v1_join_a8c_ok {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} {fuel : Nat}
    (ih : V1IH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    (nextM : V1State) (rest' : List (BitVec 8)) (pa' sa' : Nat) (rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hfuel : rest'.length - (rest0.length - len.toNat) ≤ fuel) (hcur_le : rest'.length ≤ rest0.length)
    (hvec_le : v1MaxVecLen nextM + rest'.length ≤ deps.codec.maxVecCap)
    (hregs : V1LoopRegs rb0 rb pl msgPtr bufPtrPtr slicePtr (rest0.length - len.toNat))
    (hx21 : rb.x21 = 0#64)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () nextM rest'
      (rest0.length - len.toNat) 99 pa' sa') :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa8c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full nextM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x330#64, x29 := (rb0.sp - 0x330#64) + 0x2d0#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := 0#64, x22 := 0x8000000000000000#64,
        x23 := vecNoneNicheWord, x24 := pl.atomAddr mergeV1StateJtAtom.id,
        x25 := (rb0.sp - 0x330#64) + 0xf0#64, x26 := slicePtr,
        x27 := nicheMinus2Word, x28 := BitVec.ofNat 64 (rest0.length - len.toNat) } := by
    have hn := v1Regs_norm hregs; (conv_lhs => rw [hn]); cases rb; subst hx21; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xd8; sym_bind_regs rbd8
  exact ih nextM rest' pa' sa' rbd8 hfuel hcur_le hvec_le
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hregs.2.2.2.2.2.2.2.2.2.2.2.of_step rbd8⟩
    hloop hb

end SharedBlocks

section SharedErrBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx .linear heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

theorem v1_ret80_err (wt : WireType) (mErr : V1State) (pa' sa' : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField wt msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 wt msg bs 100 ≤ pa')
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 wt msg bs 100 ≤ sa') :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x80#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 4 ∗ heap pa' sa')
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  unfold v1Post prostMessageMergeUnifiedSpec V1MergeDepsU.stackNeedU msgPhysNeedU msgSlotsNeedU; rw [hmm]
  rcases hsimd with ⟨_, _, _, _, _, _, _, _⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 0x330#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  dsimp only [SavedFrameV1]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

theorem v1_err70 (wt : WireType) (mErr : V1State) (initAfter8 : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField wt msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hinit_len : initAfter8.length ≤ 40)
    (hkind : ∃ k : Nat, k < 11 ∧ rb.x8 = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 wt msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 wt msg bs 100 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0x70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0xf0 ∗
        ptsToUninit ((rb0.sp - 0x330#64) + 0xf0#64) 8 ∗
        ptsTo ((rb0.sp - 0x330#64) + 0xf8#64) .full initAfter8 ∗
        ptsToUninit ((rb0.sp - 0x330#64) + 0xf8#64 + BitVec.ofNat 64 initAfter8.length) (40 - initAfter8.length) ∗
        ptsToUninit ((rb0.sp - 0x330#64) + 0x120#64) 0x1b0 ∗
        SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  have _hcode := deps.h_code_v1; have hv78 := veneerAt_of_all deps.h_ven_v1 (off := 0x78)
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  let sp := rb0.sp - 0x330#64
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
    ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 8 ∗ ptsTo (sp + 0xf8#64) .full initAfter8 ∗
    ptsToUninit (sp + 0xf8#64 + BitVec.ofNat 64 initAfter8.length) (40 - initAfter8.length) ∗
    ptsToUninit (sp + 0x120#64) 0x1b0 ∗ SavedFrameV1 sp rb0 ∗
    V1StatePBOwn block msgPtr .full mErr ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) _
  have hneed_le : 32 + deps.codec.allocStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.2.2.2.1 (hstk.2.2.2.1 rfl)
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x78
  have hjoin : (ptsTo (sp + 0xf0#64) .full (leBytes64 rb.x8) ∗ ptsTo (sp + 0xf8#64) .full initAfter8) =
      ptsTo (sp + 0xf0#64) .full (leBytes64 rb.x8 ++ initAfter8) := by
    have h := Carbon.ptsTo_append (addr := sp + 0xf0#64) (dq := .full)
      (bs1 := leBytes64 rb.x8) (bs2 := initAfter8) (by rw [length_leBytes64]; omega)
    rw [length_leBytes64, BitVec.add_assoc, show (0xf0#64 + 8#64 : BitVec 64) = 0xf8#64 from rfl] at h
    exact h.symm
  have ha_eq : sp + 0xf8#64 + BitVec.ofNat 64 initAfter8.length =
      sp + BitVec.ofNat 64 (240 + (8 + initAfter8.length)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn_eq : 40 - initAfter8.length = 48 - (8 + initAfter8.length) := by omega
  sep_rw [Entails.of_eq hjoin]
  rw [ha_eq, hn_eq]
  obtain ⟨k, hk11, hkx8⟩ := hkind
  have hkind_take : ∃ k' : Nat, k' < 11 ∧
      (leBytes64 rb.x8 ++ initAfter8).take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k') :=
    ⟨k, hk11, by rw [List.take_append_of_le_length (by rw [length_leBytes64]),
      List.take_of_length_le (by rw [length_leBytes64]), hkx8]⟩
  have h48_b : (sp + 0xf0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [sp]; omega
  have hlen48 : (leBytes64 rb.x8 ++ initAfter8).length ≤ 48 := by rw [List.length_append, length_leBytes64]; omega
  have hlen8 : 8 ≤ (leBytes64 rb.x8 ++ initAfter8).length := by rw [List.length_append, length_leBytes64]; omega
  sym_call (err_from_uninit_u_ok deps.codec rfl (sp + 0xf0#64) (leBytes64 rb.x8 ++ initAfter8) 4 pa sa)
  sym_steps to 0x80; sym_bind_regs rb80
  have hrejoin := (split_f0_err48 sp).symm
  exact Reaches.mono_pre
    (by
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToUninit sp 0xf0 ∗ ptsToUninit (sp + 0xf0#64) 48 ∗ ptsToUninit (sp + 0x120#64) 0x1b0) ∗ _) ?_
      rw [hrejoin]; sep_perm)
    (v1_ret80_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt mErr
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb80 hmm hsp0 hsp_b rfl
      (hsimd.of_sym_call rb80 hcs) hpa' hsa')

theorem v1_err_d30 (mErr : V1State) (pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xd30#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1; have hvd50 := veneerAt_of_all deps.h_ven_v1 (off := 0xd50)
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, hb_f0, hal_f0, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  let sp := rb0.sp - 0x330#64
  change Reaches onExit _ (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
    ptsToUninit sp 0x2d0 ∗ SavedFrameV1 sp rb0 ∗ V1StatePBOwn block msgPtr .full mErr ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
    ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa) _
  have hneed_le : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU :=
    Nat.le_trans hbstk.2.2.2.2.2.2.2 (hstk.2.2.2.1 rfl)
  sep_rw [Entails.of_eq (split_f0_push8 sp)]
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xd50; sym_bind_regs rbPush
  let entry : ProstStackEntry := ⟨rbPush.x1, rbPush.x2, rbPush.x3, rbPush.x4⟩
  have hpure_push : rbPush.x0 = sp + 0xf0#64 ∧ rbPush.x1 = entry.msgPtr ∧ rbPush.x2 = entry.msgLen ∧
      rbPush.x3 = entry.fieldPtr ∧ rbPush.x4 = entry.fieldLen ∧ (3 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  sym_call (err_push_wrap_u_ok deps.codec rfl (sp + 0xf0#64) rb.x21 entry 3 pa sa)
  sym_open_inv as ⟨pa', sa'⟩
  sym_steps to 0x80; sym_bind_regs rb80
  have hu : ptsToU64 (sp + 0xf0#64) .full rb.x21 ⊢ |==> ptsToUninit (sp + 0xf0#64) 8 := by
    unfold ptsToU64; simpa [length_leBytes64] using ptsTo_uninit_of_full (sp + 0xf0#64) (leBytes64 rb.x21)
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left _ hu) (Carbon.bupd_frame_r _ _))) ?_
  sep_rw [Entails.of_eq (split_f0_push8 sp).symm]
  exact Reaches.mono_pre (by sep_perm)
    (v1_ret80_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      .lengthDelimited mErr pa' sa' e rb0 rb80 hmm hsp0 hsp_b rfl
      (hsimd.of_sym_call rb80 hcs) (by omega) (by omega))

theorem v1_join_a8c_err (mErr : V1State) (pa sa : Nat) (e : DecodeErr)
    (rb0 rb : MachineRegs)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x330 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x330#64) (hsimd : SimdPreserved rb0 rb)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeV1StateAtom.id + 0xa8c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x330#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x330#64) 0x2d0 ∗ SavedFrameV1 (rb0.sp - 0x330#64) rb0 ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x21 3 ∗ heap pa sa)
      (v1Post deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have _hcode := deps.h_code_v1
  have ⟨hsp_al, _, _, _, _, _, _, _, _, _⟩ := v1_sp_bounds hsp0 hsp_b
  sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb.x21) (k := 3)]
  sym_open_inv
  have hne : rb.x21 ≠ 0#64 := ‹_›
  have hrb_eq : rb = { rb with sp := rb0.sp - 0x330#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_branch hcbnz
  · sym_bind_regs rbd30
    exact Reaches.mono_pre (by sep_perm)
      (v1_err_d30 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail mErr
        pa sa e rb0 rbd30 hmm hsp0 hsp_b rfl (hsimd.of_step rbd30) hp_step hs_step hpa' hsa')
  · exfalso; exact hne (bne_eq_false_iff_eq.mp hcbnz)

end SharedErrBlocks

/-! ## 4. Sub-Message `LoopBudget` / `LoopBudgetU` Bridge Lemmas (`V1State.mergeField`) -/

section SubBridge

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

theorem v1_sub_need_le {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {wrap : M → V1State.InnerState} {C E avail curP : Nat}
    {curM : V1State} {subInit : M} {cur rest : List (BitVec 8)}
    {endLen : Nat} {tag : BitVec 32} {wt_f : WireType}
    (hgt : endLen < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_eq : ∀ d, V1State.mergeField curM tag wt_f rest d =
      (mergeMessage subMf wt_f subInit rest d >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (wrap v') }, rest')))
    (hbp : LoopBudget V1State.mergeField C E 4 avail msg bs 100 curM cur endLen 99 curP) :
    mergePhysNeed subMf C E 3 wt_f subInit rest 99 ≤ curP := by
  have hlt := decodeKey_length_lt hdk
  unfold mergePhysNeed
  rcases hsub : mergeMessage subMf wt_f subInit rest 99 with esub | ⟨v', rest'⟩
  · dsimp only
    have herr : V1State.mergeField curM tag wt_f rest 99 = .error esub := by
      rw [hmf_eq 99, hsub]; rfl
    have hberr := loopBudget_step_err hgt hdk herr hbp
    omega
  · dsimp only
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    have hok : V1State.mergeField curM tag wt_f rest 99 =
        .ok ({ curM with innerState := some (wrap v') }, rest') := by
      rw [hmf_eq 99, hsub]; rfl
    unfold LoopBudget at hbp
    rcases hml : mergeLoopBin V1State.mergeField (cur.length - endLen) curM cur endLen 99 with _ | mFin
    · rw [hml] at hbp
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length by omega)
      omega
    · rw [hml] at hbp
      obtain ⟨f', hf'⟩ : ∃ f', cur.length - endLen = f' + 1 := ⟨cur.length - endLen - 1, by omega⟩
      rw [hf', mergeLoopBin.eq_def] at hml
      simp only [show ¬ (cur.length ≤ endLen) by omega, ↓reduceIte, hdk, hok, Except.toOption] at hml
      have hlim := mergeLoopBin_limit_le_of_some hml
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length - endLen by omega)
      omega

omit [SepPersistent ctx] in
theorem v1_sub_need_le_u {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (subSc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat))
    {wrap : M → V1State.InnerState} {curPhys curSlots : Nat}
    {curM : V1State} {subInit : M} {cur rest : List (BitVec 8)}
    {endLen : Nat} {tag : BitVec 32} {wt_f : WireType}
    (hgt : endLen < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_eq : ∀ d, V1State.mergeField curM tag wt_f rest d =
      (mergeMessage subMf wt_f subInit rest d >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (wrap v') }, rest')))
    (hcan_sc : mode = .canon → ∀ f' p s, v1StateStepCanon () curM tag wt_f rest = some (f', p, s) →
      f' = () ∧ ∃ rf, mergeMsgCanon subMf subSc wt_f () subInit rest 99 = some (rf, p, s))
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      endLen 99 curPhys curSlots) :
    msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99 ≤ curPhys ∧
    msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99 ≤ curSlots ∧
    (mode = .canon → (mergeMsgCanon subMf subSc wt_f () subInit rest 99).isSome = true) ∧
    (mode = .canon → v1StateStepCanon () curM tag wt_f rest =
      some ((),
        msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99,
        msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99)) :=
  sub_msg_need_le_u (subSc := subSc) (subF0 := ()) (nextF := ()) (by decide : 3 ≤ 4)
    hgt (decodeKey_length_lt hdk) hdk
    (fun e h => by rw [hmf_eq 99, h]; rfl)
    (fun s' r' h => ⟨_, by rw [hmf_eq 99, h]; rfl⟩)
    hcan_sc hb

omit [SepPersistent ctx] in
theorem v1_sub_ok_loopU {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {subSc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {wrap : M → V1State.InnerState} {curPhys curSlots pa' sa' : Nat}
    {curM : V1State} {subInit v' : M} {rest0 cur rest rest' : List (BitVec 8)}
    {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_eq : V1State.mergeField curM tag wt_f rest 99 =
      (mergeMessage subMf wt_f subInit rest 99 >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (wrap v') }, rest')))
    (hsub : mergeMessage subMf wt_f subInit rest 99 = .ok (v', rest'))
    (hcan_eq : mode = .canon → v1StateStepCanon () curM tag wt_f rest =
      some ((),
        msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99,
        msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99))
    (hpa_sub : curPhys - msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99 ≤ pa')
    (hsa_sub : curSlots - msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99 ≤ sa')
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots) :
    mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (rest'.length - (rest0.length - len.toNat))
        { curM with innerState := some (wrap v') } rest' (rest0.length - len.toNat) 99 ∧
    LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      { curM with innerState := some (wrap v') } rest' (rest0.length - len.toNat) 99 pa' sa' :=
  sub_msg_ok_loopU protoPrefixStep_v1State_mergeField hgt (decodeKey_length_lt hdk) hdk hsub
    (by rw [hmf_eq, hsub]; rfl) hcan_eq hpa_sub hsa_sub hloop hb

omit [SepPersistent ctx] in
theorem v1_sub_err_rem_u {M : Type}
    {subMf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {subSc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)}
    {wrap : M → V1State.InnerState} {subInit : M}
    {rest0 cur rest : List (BitVec 8)} {len : BitVec 64} {curM : V1State}
    {tag : BitVec 32} {wt_f : WireType} {esub : DecodeErr} {curPhys curSlots pa' sa' : Nat}
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_eq : V1State.mergeField curM tag wt_f rest 99 =
      (mergeMessage subMf wt_f subInit rest 99 >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (wrap v') }, rest')))
    (hsub : mergeMessage subMf wt_f subInit rest 99 = .error esub)
    (hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 () curM cur
      (rest0.length - len.toNat) 99 curPhys curSlots)
    (hpa_sub : curPhys - msgPhysNeedU mode subMf subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () subInit rest 99 ≤ pa')
    (hsa_sub : curSlots - msgSlotsNeedU mode subMf subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () subInit rest 99 ≤ sa') :
    mode = .linear ∧
    ∃ e, mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e ∧
      prostErrStepPhys ≤ pa' ∧ prostErrStepSlots ≤ sa' ∧
      physAvail - mergePhysNeed V1State.mergeField deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited msg bs 100 ≤ pa' - prostErrStepPhys ∧
      slotsAvail - mergeSlotsNeed V1State.mergeField deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited msg bs 100 ≤ sa' - prostErrStepSlots := by
  have herr : V1State.mergeField curM tag wt_f rest 99 = .error esub := by
    rw [hmf_eq, hsub]; rfl
  obtain ⟨hlin, e, hmm, hp_rem, hs_rem⟩ := loopU_err_of_field protoPrefixStep_v1State_mergeField
    hdv0 hlen_le hgt hdk herr hloop hb
  subst hlin
  dsimp only [msgPhysNeedU, msgSlotsNeedU] at hp_rem hs_rem
  dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hpa_sub hsa_sub
  rw [hsub] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
  have hep := deps.codec.errPhys_bounds; have hes := deps.codec.errSlots_bounds
  have hsp := deps.codec.stepPhys_bounds; have hss := deps.codec.stepSlots_bounds
  exact ⟨rfl, e, hmm, by omega, by omega, by omega, by omega⟩

end SubBridge

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base
