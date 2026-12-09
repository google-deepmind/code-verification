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
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import GeneratedLean.VDec.SpqrMergeUnchEkSentCt1RecvDecomp
import GeneratedLean.VDec.SpqrMergeUnchCt1SentDecomp

/-!
# SPQR v1.6.0 Standalone `unchunked::*` `prost::encoding::message::merge` Proofs (`ProtoMergeUnchunked`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) unified `.linear`/`.canon` `0-sorry` `AbiCallOk`
contracts (`depth = 98`, `maxStack = 2`, `deps.stackNeedU 1 5472`) for both standalone
`v1_state::unchunked::*` merge atoms:
- `mergeUnchunkedEkSentCt1ReceivedAtom` (`merge_unchunked_ek_sent_ct1_received_unified_atom_ok`)
- `mergeUnchunkedCt1SentAtom` (`merge_unchunked_ct1_sent_unified_atom_ok`)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked

open Arm64 (ConditionHolds leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU64 ptsToUninit AbiCallOk)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig)
open VDec.IR (AllocaId Val)
open VDec.V2 (wpBlock CallCfg)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey skipField mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin
  protoPrefixStep_unchunked_ekSentCt1Received_mergeField
  protoPrefixStep_unchunked_ct1Sent_mergeField)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn UnchunkedCt1SentPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  decodeVarintAtom skipFieldAtom bytesMergeAtom
  mergeAuthenticatorAtom mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom
  prostErrStepPhys prostErrStepSlots ProstSubCursorOwn
  decodeVarint_suffix mergeBytes_suffix mergeMessage_suffix
  prostDecodeErrOwn_mono mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeUint64_ne mergeUint64_err mergeUint64_ok mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs
  merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (
  sub_msg_err_rem add_flags_niche_eq bv64_add_nat_add
  optAuth_none_to_uninit_off authFlexOwn_of_v2_stps_off protoAuth_open_cap)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopU_step_not_canon loopU_step_canon_info loopU_err_of_field loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn
  AuthFlexOwn UcEkSentCt1RecvFlexOwn ucEkSentCt1RecvFlexOwn_to_own
  UcCt1SentFlexOwn ucCt1SentFlexOwn_to_own
  bytesCostP bytesCostS prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok
  sub_skip_field_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_sub_le
  loopBudgetU_varint_le entry_dv_ok_or_lin
  authStepCanon ucEkSentCt1RecvStepCanon ucCt1SentStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (
  sub_msg_need_le_u sub_msg_ok_loopU bytes_step_budget_u bytes_step_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (
  unchunkedEkSentCt1ReceivedCallOffs unchunkedCt1SentCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  checkCall_ofFn_c fnSpecAt_atom_add_zero fnSpecAt_errFromUninit fnSpecAt_errPushWrap
  fnSpecAt_subBytesMerge fnSpecAt_subDecodeVarint fnSpecAt_subMessageMerge fnSpecAt_subSkipField
  forget_subCursor_v2 liftFn_prostMerge_abiCallOk pmPost pm_errKind_tail_ok pm_err_ptr_ne_zero
  pm_join2_b8 pm_ret_err pm_ret_ok pm_tag_eq pm_tag_gt_false pm_tag_gt_true pm_tag_le_false
  pm_tag_le_true pm_tag_lt29 pm_tag_ne pm_tag_trunc32_zext64 pm_wt_eq0 pm_wt_ne0
  prostErrFromUninitV2Spec prostErrPushWrapV2Spec ptsToU64_to_raw raw_to_ptsToU64
  subBytesMergeV2Spec subDecodeVarintV2Spec subMessageMergeV2Spec subSkipFieldV2Spec
  uninit_48_for_err10 uninit_split_8)
open GeneratedLean.VDec.SpqrMergeUnchEkSentCt1RecvDecomp (
  spqrMergeUnchEkSentCt1RecvHints spqrMergeUnchEkSentCt1RecvIR
  spqrMergeUnchEkSentCt1RecvMachCFG spqrMergeUnchEkSentCt1Recv_decompiled)
open GeneratedLean.VDec.SpqrMergeUnchCt1SentDecomp (
  spqrMergeUnchCt1SentHints spqrMergeUnchCt1SentIR
  spqrMergeUnchCt1SentMachCFG spqrMergeUnchCt1Sent_decompiled)

/-! ## 1. Field-Focus Lenses for `Unchunked.{EkSentCt1Received, Ct1Sent}` -/

private theorem ucA_open_epoch (f : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜∀ v, (ptsToU64 (p + 0x60#64) .full v ∗ R) ⊢
          UcEkSentCt1RecvFlexOwn f block p { m with epoch := v }⌝ ∗
        ptsToU64 (p + 0x60#64) .full m.epoch ∗ R := by
  iStart as h; unfold UcEkSentCt1RecvFlexOwn; iDestruct h as ⟨%hb, h0, h1, ha, he⟩
  iExists (MaybeZeroCapByteVecOwn f.1 block p m.dk ∗
    MaybeZeroCapByteVecOwn f.2 block (p + 0x18#64) m.ct1 ∗
    OptProtoAuthenticatorOwn block (p + 0x30#64) .full m.auth)
  iSplit
  · exact fun v => by iStart as [he' [h0 [h1 ha]]]; iSplit; · exact hb
                      · iFrame
  · iFrame

private theorem ucB_open_epoch (f : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜∀ v, (ptsToU64 (p + 0x78#64) .full v ∗ R) ⊢
          UcCt1SentFlexOwn f block p { m with epoch := v }⌝ ∗
        ptsToU64 (p + 0x78#64) .full m.epoch ∗ R := by
  iStart as h; unfold UcCt1SentFlexOwn; iDestruct h as ⟨%hb, h0, h1, h2, ha, he⟩
  iExists (MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
    MaybeZeroCapByteVecOwn f.2.1 block (p + 0x18#64) m.es ∗
    MaybeZeroCapByteVecOwn f.2.2 block (p + 0x30#64) m.ct1 ∗
    OptProtoAuthenticatorOwn block (p + 0x48#64) .full m.auth)
  iSplit
  · exact fun v => by iStart as [he' [h0 [h1 [h2 ha]]]]; iSplit; · exact hb
                      · iFrame
  · iFrame

private theorem ucA_open_auth (f : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ a, (ProtoAuthenticatorOwn block (p + 0x30#64) .full a ∗ R) ⊢
            UcEkSentCt1RecvFlexOwn f block p { m with auth := some a }) ∧
          (∀ a, (ProtoAuthenticatorOwn block (p + 0x30#64) .full a ∗ R) ⊢
            UnchunkedEkSentCt1ReceivedPBOwn block p .full { m with auth := some a })⌝ ∗
        OptProtoAuthenticatorOwn block (p + 0x30#64) .full m.auth ∗ R := by
  iStart as h; unfold UcEkSentCt1RecvFlexOwn; iDestruct h as ⟨%hb, h0, h1, ha, he⟩
  iExists (MaybeZeroCapByteVecOwn f.1 block p m.dk ∗
    MaybeZeroCapByteVecOwn f.2 block (p + 0x18#64) m.ct1 ∗ ptsToU64 (p + 0x60#64) .full m.epoch)
  iSplit
  · exact ⟨fun a => by
      iStart as [ha' [h0 [h1 he]]]; unfold OptProtoAuthenticatorOwn
      iSplit; · exact hb
      · iFrame,
     fun a => by
      iStart as [ha' [h0 [h1 he]]]
      iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.1 block p m.dk) with [h0] as h0'
      iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.2 block (p + 0x18#64) m.ct1) with [h1] as h1'
      unfold UnchunkedEkSentCt1ReceivedPBOwn OptProtoAuthenticatorOwn
      iSplit; · exact hb
      · iFrame⟩
  · iFrame

private theorem ucB_open_auth (f : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ a, (ProtoAuthenticatorOwn block (p + 0x48#64) .full a ∗ R) ⊢
            UcCt1SentFlexOwn f block p { m with auth := some a }) ∧
          (∀ a, (ProtoAuthenticatorOwn block (p + 0x48#64) .full a ∗ R) ⊢
            UnchunkedCt1SentPBOwn block p .full { m with auth := some a })⌝ ∗
        OptProtoAuthenticatorOwn block (p + 0x48#64) .full m.auth ∗ R := by
  iStart as h; unfold UcCt1SentFlexOwn; iDestruct h as ⟨%hb, h0, h1, h2, ha, he⟩
  iExists (MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
    MaybeZeroCapByteVecOwn f.2.1 block (p + 0x18#64) m.es ∗
    MaybeZeroCapByteVecOwn f.2.2 block (p + 0x30#64) m.ct1 ∗ ptsToU64 (p + 0x78#64) .full m.epoch)
  iSplit
  · exact ⟨fun a => by
      iStart as [ha' [h0 [h1 [h2 he]]]]; unfold OptProtoAuthenticatorOwn
      iSplit; · exact hb
      · iFrame,
     fun a => by
      iStart as [ha' [h0 [h1 [h2 he]]]]
      iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.1 block p m.hdr) with [h0] as h0'
      iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.2.1 block (p + 0x18#64) m.es) with [h1] as h1'
      iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.2.2 block (p + 0x30#64) m.ct1) with [h2] as h2'
      unfold UnchunkedCt1SentPBOwn OptProtoAuthenticatorOwn
      iSplit; · exact hb
      · iFrame⟩
  · iFrame

private def ucA_fldTag : Fin 2 → BitVec 32 | ⟨0, _⟩ => 3#32 | ⟨1, _⟩ => 4#32
private def ucA_fldBid : Fin 2 → Nat | ⟨0, _⟩ => 31 | ⟨1, _⟩ => 23
private def ucA_fldOff : Fin 2 → BitVec 64 | ⟨0, _⟩ => 0#64 | ⟨1, _⟩ => 0x18#64
private def ucA_fldBit (f : Bool × Bool) : Fin 2 → Bool | ⟨0, _⟩ => f.1 | ⟨1, _⟩ => f.2
private def ucA_fldNext (f : Bool × Bool) : Fin 2 → Bool × Bool
  | ⟨0, _⟩ => (false, f.2) | ⟨1, _⟩ => (f.1, false)
private def ucA_fldGet (m : V1State.Unchunked.EkSentCt1Received) : Fin 2 → List (BitVec 8)
  | ⟨0, _⟩ => m.dk | ⟨1, _⟩ => m.ct1
private def ucA_fldSet (m : V1State.Unchunked.EkSentCt1Received) (nb : List (BitVec 8)) :
    Fin 2 → V1State.Unchunked.EkSentCt1Received
  | ⟨0, _⟩ => { m with dk := nb } | ⟨1, _⟩ => { m with ct1 := nb }

private theorem ucA_open_bytes (w : Fin 2) (f : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ nb, (SpqrByteVecOwn block (p + ucA_fldOff w) .full nb ∗ R) ⊢
            UcEkSentCt1RecvFlexOwn (ucA_fldNext f w) block p (ucA_fldSet m nb w)) ∧
          ((SpqrByteVecOwn block (p + ucA_fldOff w) .full (ucA_fldGet m w) ∗ R) ⊢
            UnchunkedEkSentCt1ReceivedPBOwn block p .full m)⌝ ∗
        MaybeZeroCapByteVecOwn (ucA_fldBit f w) block (p + ucA_fldOff w) (ucA_fldGet m w) ∗ R := by
  rcases w with ⟨w, hw⟩; match w, hw with
  | 0, _ =>
    iStart as h; unfold UcEkSentCt1RecvFlexOwn; iDestruct h as ⟨%hb, h0, h1, ha, he⟩
    simp only [ucA_fldOff, ucA_fldBit, ucA_fldNext, ucA_fldGet, ucA_fldSet, BitVec.add_zero]
    iExists (MaybeZeroCapByteVecOwn f.2 block (p + 0x18#64) m.ct1 ∗
      OptProtoAuthenticatorOwn block (p + 0x30#64) .full m.auth ∗ ptsToU64 (p + 0x60#64) .full m.epoch)
    iSplit
    · exact ⟨fun nb => by
        iStart as [h0' [h1 [ha he]]]
        simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; iSplit; · exact hb
        · iFrame,
       by iStart as [h0' [h1 [ha he]]]
          iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.2 block (p + 0x18#64) m.ct1) with [h1] as h1'
          unfold UnchunkedEkSentCt1ReceivedPBOwn; iSplit; · exact hb
          · iFrame⟩
    · iFrame
  | 1, _ =>
    iStart as h; unfold UcEkSentCt1RecvFlexOwn; iDestruct h as ⟨%hb, h0, h1, ha, he⟩
    simp only [ucA_fldOff, ucA_fldBit, ucA_fldNext, ucA_fldGet, ucA_fldSet]
    iExists (MaybeZeroCapByteVecOwn f.1 block p m.dk ∗
      OptProtoAuthenticatorOwn block (p + 0x30#64) .full m.auth ∗ ptsToU64 (p + 0x60#64) .full m.epoch)
    iSplit
    · exact ⟨fun nb => by
        iStart as [h1' [h0 [ha he]]]
        simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; iSplit; · exact hb
        · iFrame,
       by iStart as [h1' [h0 [ha he]]]
          iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.1 block p m.dk) with [h0] as h0'
          unfold UnchunkedEkSentCt1ReceivedPBOwn; iSplit; · exact hb
          · iFrame⟩
    · iFrame

private def ucB_fldTag : Fin 3 → BitVec 32 | ⟨0, _⟩ => 3#32 | ⟨1, _⟩ => 4#32 | ⟨2, _⟩ => 5#32
private def ucB_fldBid : Fin 3 → Nat | ⟨0, _⟩ => 26 | ⟨1, _⟩ => 28 | ⟨2, _⟩ => 18
private def ucB_fldOff : Fin 3 → BitVec 64 | ⟨0, _⟩ => 0#64 | ⟨1, _⟩ => 0x18#64 | ⟨2, _⟩ => 0x30#64
private def ucB_fldBit (f : Bool × Bool × Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => f.1 | ⟨1, _⟩ => f.2.1 | ⟨2, _⟩ => f.2.2
private def ucB_fldNext (f : Bool × Bool × Bool) : Fin 3 → Bool × Bool × Bool
  | ⟨0, _⟩ => (false, f.2.1, f.2.2) | ⟨1, _⟩ => (f.1, false, f.2.2) | ⟨2, _⟩ => (f.1, f.2.1, false)
private def ucB_fldGet (m : V1State.Unchunked.Ct1Sent) : Fin 3 → List (BitVec 8)
  | ⟨0, _⟩ => m.hdr | ⟨1, _⟩ => m.es | ⟨2, _⟩ => m.ct1
private def ucB_fldSet (m : V1State.Unchunked.Ct1Sent) (nb : List (BitVec 8)) :
    Fin 3 → V1State.Unchunked.Ct1Sent
  | ⟨0, _⟩ => { m with hdr := nb } | ⟨1, _⟩ => { m with es := nb } | ⟨2, _⟩ => { m with ct1 := nb }

private theorem ucB_open_bytes (w : Fin 3) (f : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn f block p m ⊢
      ∃ₛ R : SepProp,
        ⌜(∀ nb, (SpqrByteVecOwn block (p + ucB_fldOff w) .full nb ∗ R) ⊢
            UcCt1SentFlexOwn (ucB_fldNext f w) block p (ucB_fldSet m nb w)) ∧
          ((SpqrByteVecOwn block (p + ucB_fldOff w) .full (ucB_fldGet m w) ∗ R) ⊢
            UnchunkedCt1SentPBOwn block p .full m)⌝ ∗
        MaybeZeroCapByteVecOwn (ucB_fldBit f w) block (p + ucB_fldOff w) (ucB_fldGet m w) ∗ R := by
  rcases w with ⟨w, hw⟩; match w, hw with
  | 0, _ =>
    iStart as h; unfold UcCt1SentFlexOwn; iDestruct h as ⟨%hb, h0, h1, h2, ha, he⟩
    simp only [ucB_fldOff, ucB_fldBit, ucB_fldNext, ucB_fldGet, ucB_fldSet, BitVec.add_zero]
    iExists (MaybeZeroCapByteVecOwn f.2.1 block (p + 0x18#64) m.es ∗
      MaybeZeroCapByteVecOwn f.2.2 block (p + 0x30#64) m.ct1 ∗
      OptProtoAuthenticatorOwn block (p + 0x48#64) .full m.auth ∗ ptsToU64 (p + 0x78#64) .full m.epoch)
    iSplit
    · exact ⟨fun nb => by
        iStart as [h0' [h1 [h2 [ha he]]]]
        simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; iSplit; · exact hb
        · iFrame,
       by iStart as [h0' [h1 [h2 [ha he]]]]
          iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.2.1 block (p + 0x18#64) m.es) with [h1] as h1'
          iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.2.2 block (p + 0x30#64) m.ct1) with [h2] as h2'
          unfold UnchunkedCt1SentPBOwn; iSplit; · exact hb
          · iFrame⟩
    · iFrame
  | 1, _ =>
    iStart as h; unfold UcCt1SentFlexOwn; iDestruct h as ⟨%hb, h0, h1, h2, ha, he⟩
    simp only [ucB_fldOff, ucB_fldBit, ucB_fldNext, ucB_fldGet, ucB_fldSet]
    iExists (MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
      MaybeZeroCapByteVecOwn f.2.2 block (p + 0x30#64) m.ct1 ∗
      OptProtoAuthenticatorOwn block (p + 0x48#64) .full m.auth ∗ ptsToU64 (p + 0x78#64) .full m.epoch)
    iSplit
    · exact ⟨fun nb => by
        iStart as [h1' [h0 [h2 [ha he]]]]
        simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; iSplit; · exact hb
        · iFrame,
       by iStart as [h1' [h0 [h2 [ha he]]]]
          iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.1 block p m.hdr) with [h0] as h0'
          iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.2.2 block (p + 0x30#64) m.ct1) with [h2] as h2'
          unfold UnchunkedCt1SentPBOwn; iSplit; · exact hb
          · iFrame⟩
    · iFrame
  | 2, _ =>
    iStart as h; unfold UcCt1SentFlexOwn; iDestruct h as ⟨%hb, h0, h1, h2, ha, he⟩
    simp only [ucB_fldOff, ucB_fldBit, ucB_fldNext, ucB_fldGet, ucB_fldSet]
    iExists (MaybeZeroCapByteVecOwn f.1 block p m.hdr ∗
      MaybeZeroCapByteVecOwn f.2.1 block (p + 0x18#64) m.es ∗
      OptProtoAuthenticatorOwn block (p + 0x48#64) .full m.auth ∗ ptsToU64 (p + 0x78#64) .full m.epoch)
    iSplit
    · exact ⟨fun nb => by
        iStart as [h2' [h0 [h1 [ha he]]]]
        simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; iSplit; · exact hb
        · iFrame,
       by iStart as [h2' [h0 [h1 [ha he]]]]
          iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.1 block p m.hdr) with [h0] as h0'
          iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn f.2.1 block (p + 0x18#64) m.es) with [h1] as h1'
          unfold UnchunkedCt1SentPBOwn; iSplit; · exact hb
          · iFrame⟩
    · iFrame

/-! ## 2. Split V2 Proof Generators (`base`, `arms`, `loop`) -/

set_option linter.unusedVariables false in
local macro "def_v2_unchunked_base"
    kind:num cfgName:ident chkShapeName:ident mcsName:ident wpName:ident
    errRetName:ident okRetName:ident errFromName:ident errStoreName:ident errPushName:ident
    machCFG:ident hints:ident ir:ident : command => do
  let isB := kind.getNat != 0
  let M ← if isB then `(term| V1State.Unchunked.Ct1Sent) else `(term| V1State.Unchunked.EkSentCt1Received)
  let F ← if isB then `(term| Bool × Bool × Bool) else `(term| Bool × Bool)
  let Own ← if isB then `(ident| UnchunkedCt1SentPBOwn) else `(ident| UnchunkedEkSentCt1ReceivedPBOwn)
  let mf ← if isB then `(term| V1State.Unchunked.Ct1Sent.mergeField) else `(term| V1State.Unchunked.EkSentCt1Received.mergeField)
  let sc ← if isB then `(ident| ucCt1SentStepCanon) else `(ident| ucEkSentCt1RecvStepCanon)
  let bOk := Lean.Syntax.mkNumLit (if isB then "38" else "35")
  let bPush := Lean.Syntax.mkNumLit (if isB then "50" else "45")
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  let v_onExit := Lean.mkIdent `onExit
  let v_pl := Lean.mkIdent `pl
  let v_ctx := Lean.mkIdent `ctx
  let v_mode := Lean.mkIdent `mode
  let v_heap := Lean.mkIdent `heap
  let v_block := Lean.mkIdent `block
  let v_deps := Lean.mkIdent `deps
  let v_msgPtr := Lean.mkIdent `msgPtr
  let v_bufPtrPtr := Lean.mkIdent `bufPtrPtr
  let v_slicePtr := Lean.mkIdent `slicePtr
  let v_dataPtr := Lean.mkIdent `dataPtr
  let v_dq := Lean.mkIdent `dq
  let v_fr0 := Lean.mkIdent `fr0
  let v_msg := Lean.mkIdent `msg
  let v_bs := Lean.mkIdent `bs
  let v_physAvail := Lean.mkIdent `physAvail
  let v_slotsAvail := Lean.mkIdent `slotsAvail
  let v_ab := Lean.mkIdent `ab
  let v_tailPost := Lean.mkIdent `tailPost
  `(
    private abbrev $cfgName (pl0 : LinkPlacement) (mcs : Nat) : CallCfg :=
      CallCfg.ofFn pl0 $machCFG $hints mcs .sysv

    private theorem $chkShapeName :
        VDec.V2.checkFnCallSpecShape $machCFG $hints $ir
          (CallSig.c 3 1 0 .sysv).argLocs (CallSig.c 3 1 0 .sysv).retLocs = true := by
      dsimp only [CallSig.c]; decide

    private abbrev $mcsName : Nat := ($v_deps).stackNeedU 1 5472 - ($hints).layout.frameSize

    private abbrev $wpName (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
      wpBlock $v_onExit ($cfgName $v_pl ($mcsName $v_deps)) $ir $v_ab
        (pmPost $Own $mf
          $v_heap $v_block wt 98 2 $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_msg $v_bs $v_physAvail $v_slotsAvail
          (msgPhysNeedU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys 2 wt $v_fr0 $v_msg $v_bs 98)
          (msgSlotsNeedU $v_mode $mf $sc ($v_deps).stepSlots ($v_deps).errSlots 2 wt $v_fr0 $v_msg $v_bs 98) $v_ab 48)
        bid args $v_tailPost

    private theorem $errRetName (hlin : $v_mode = .linear) (wt : WireType) (mErr : $M)
        (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 2) (pa' sa' : Nat) (e : DecodeErr)
        (hmm : mergeMessage $mf wt $v_msg $v_bs 98 = .error e)
        (hpa' : $v_physAvail - msgPhysNeedU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys 2 wt $v_fr0 $v_msg $v_bs 98 ≤ pa')
        (hsa' : $v_slotsAvail - msgSlotsNeedU $v_mode $mf $sc ($v_deps).stepSlots ($v_deps).errSlots 2 wt $v_fr0 $v_msg $v_bs 98 ≤ sa') :
        ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Own $v_block $v_msgPtr .full mErr ∗
          ptsToU64 $v_bufPtrPtr .full $v_slicePtr ∗ ptsToUninit $v_slicePtr 16 ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗
          ProstDecodeErrOwn $v_block boxPtr k ∗ $v_heap pa' sa') ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          wt 7 [.i64 boxPtr] := by
      subst hlin; iStart as [#hctx ha48 hm hb hs hd herr hh]
      iDestruct (prostDecodeErrOwn_mono $v_block boxPtr hk) with [herr] as herr2
      wp_steps; wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm hpa' hsa'); iFrame

    private theorem $okRetName (msg' : $M) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
        (hmm : mergeMessage $mf .lengthDelimited $v_msg $v_bs 98 = .ok (msg', cur))
        (hpa' : $v_physAvail - msgPhysNeedU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys 2 .lengthDelimited $v_fr0 $v_msg $v_bs 98 ≤ curPhys)
        (hsa' : $v_slotsAvail - msgSlotsNeedU $v_mode $mf $sc ($v_deps).stepSlots ($v_deps).errSlots 2 .lengthDelimited $v_fr0 $v_msg $v_bs 98 ≤ curSlots) :
        ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Own $v_block $v_msgPtr .full msg' ∗
          ProstBufCursorOwn $v_bufPtrPtr $v_slicePtr ($v_dataPtr + BitVec.ofNat 64 (($v_bs).length - cur.length)) cur ∗
          ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap curPhys curSlots) ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          .lengthDelimited $bOk [] := by
      iStart as [#hctx ha48 hm hbuf hd hh]; wp_steps; wp_jump; wp_steps; wp_ret
      iApply (pm_ret_ok (pa := curPhys) (sa := curSlots) hmm hpa' hsa'); iFrame

    private theorem $errFromName (hlin : $v_mode = .linear) (wt : WireType) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : ($v_ab 0).toNat + 48 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf wt $v_msg $v_bs 98 = .error e)
        (hp_e : ($v_deps).errPhys ≤ pa) (hs_e : ($v_deps).errSlots ≤ sa)
        (hpa' : $v_physAvail - msgPhysNeedU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys 2 wt $v_fr0 $v_msg $v_bs 98 ≤ pa - ($v_deps).errPhys)
        (hsa' : $v_slotsAvail - msgSlotsNeedU $v_mode $mf $sc ($v_deps).stepSlots ($v_deps).errSlots 2 wt $v_fr0 $v_msg $v_bs 98 ≤ sa - ($v_deps).errSlots) :
        ($v_ctx ∗ ptsTo ($v_ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
          ptsTo ($v_ab 0 + 8#64) .full tailBs ∗
          ptsToUninit ($v_ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
          $Own $v_block $v_msgPtr .full mErr ∗
          ptsToU64 $v_bufPtrPtr .full $v_slicePtr ∗ ptsToUninit $v_slicePtr 16 ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap pa sa) ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          wt 6 [] := by
      subst hlin; have hstk := ($v_deps).baseCalleeStack_bounds
      have hep_b := ($v_deps).errPhys_bounds; have hes_b := ($v_deps).errSlots_bounds
      have hchk := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 1 1 1 (32 + ($v_deps).allocStack) (hstk := by
        dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
      have hkt := pm_errKind_tail_ok k hk tailBs ht
      have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok $v_deps rfl ($v_ab 0) init 0 pa sa)
      rw [show ($v_pl).symAddr Defs.extProstDecodeErrorFromSym = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 1 from rfl] at hspec
      iStart as [#hctx h0 htail hrem hm hb hs hd hh]
      pm_do_errFrom hctx, hspec, (prostErrFromUninitV2Spec $v_heap $v_block ($v_ab 0) init 0 pa sa ($v_deps).allocStack),
        $v_ab 0, (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
        [h0 htail hrem hh], ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48 herr hh'
      wp_jump; wp_steps; wp_ret
      iDestruct (prostDecodeErrOwn_mono $v_block retF (by decide : 0 ≤ 2)) with [herr] as herr2
      iApply (pm_ret_err (pa := pa - prostErrStepPhys) (sa := sa - prostErrStepSlots) mErr hmm (by omega) (by omega)); iFrame

    private theorem $errStoreName (hlin : $v_mode = .linear) (wt : WireType) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : ($v_ab 0).toNat + 48 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf wt $v_msg $v_bs 98 = .error e)
        (hp_e : ($v_deps).errPhys ≤ pa) (hs_e : ($v_deps).errSlots ≤ sa)
        (hpa' : $v_physAvail - msgPhysNeedU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys 2 wt $v_fr0 $v_msg $v_bs 98 ≤ pa - ($v_deps).errPhys)
        (hsa' : $v_slotsAvail - msgSlotsNeedU $v_mode $mf $sc ($v_deps).stepSlots ($v_deps).errSlots 2 wt $v_fr0 $v_msg $v_bs 98 ≤ sa - ($v_deps).errSlots) :
        ($v_ctx ∗ ptsToUninit ($v_ab 0) 8 ∗ ptsTo ($v_ab 0 + 8#64) .full tailBs ∗
          ptsToUninit ($v_ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
          $Own $v_block $v_msgPtr .full mErr ∗
          ptsToU64 $v_bufPtrPtr .full $v_slicePtr ∗ ptsToUninit $v_slicePtr 16 ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap pa sa) ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          wt 4 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
      subst hlin; iStart as [#hctx h8 htail hrem hm hb hs hd hh]; wp_steps; wp_jump
      iApply ($errFromName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
        rfl wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

    private theorem $errPushName (hlin : $v_mode = .linear) (wt : WireType) (mErr : $M)
        (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (k : Nat) (hk : k + 1 ≤ 2)
        (pa sa : Nat) (e : DecodeErr)
        (hmm : mergeMessage $mf wt $v_msg $v_bs 98 = .error e)
        (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
        (hpa' : $v_physAvail - msgPhysNeedU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys 2 wt $v_fr0 $v_msg $v_bs 98 ≤ pa - prostErrStepPhys)
        (hsa' : $v_slotsAvail - msgSlotsNeedU $v_mode $mf $sc ($v_deps).stepSlots ($v_deps).errSlots 2 wt $v_fr0 $v_msg $v_bs 98 ≤ sa - prostErrStepSlots) :
        ($v_ctx ∗ ptsTo ($v_ab 0) .full (leBytes64 boxPtr) ∗ ptsToUninit ($v_ab 0 + 8#64) 40 ∗
          $Own $v_block $v_msgPtr .full mErr ∗
          ptsToU64 $v_bufPtrPtr .full $v_slicePtr ∗ ptsToUninit $v_slicePtr 16 ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗
          ProstDecodeErrOwn $v_block boxPtr k ∗ $v_heap pa sa) ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          wt $bPush [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
      subst hlin; have hstk := ($v_deps).baseCalleeStack_bounds
      have hchk := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 0 5 0 (176 + Nat.max ($v_deps).allocStack ($v_deps).reallocStack) (hstk := by
        dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
      have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok $v_deps rfl ($v_ab 0) boxPtr entry k pa sa)
      rw [show ($v_pl).symAddr Defs.extProstDecodeErrorPushSym = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 0 from rfl] at hspec
      iStart as [#hctx hbox ha40 hm hb hs hd herr hh]
      pm_do_errPush hctx, hspec,
        (prostErrPushWrapV2Spec $v_heap $v_block ($v_ab 0) boxPtr entry k pa sa ($v_deps).allocStack ($v_deps).reallocStack),
        $v_ab 0, boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by omega, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
      wp_jump; wp_steps; wp_ret
      iDestruct (prostDecodeErrOwn_mono $v_block boxPtr hk) with [herr'] as herr2
      iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm (by omega) (by omega)); iFrame
  )

set_option linter.unusedVariables false in
local macro "def_v2_unchunked_arms"
    kind:num cfgName:ident mcsName:ident wpName:ident
    errRetName:ident errPushName:ident
    u64ArmName:ident authArmName:ident bytesArmName:ident skipArmName:ident
    machCFG:ident hints:ident : command => do
  let isB := kind.getNat != 0
  let M ← if isB then `(term| V1State.Unchunked.Ct1Sent) else `(term| V1State.Unchunked.EkSentCt1Received)
  let F ← if isB then `(term| Bool × Bool × Bool) else `(term| Bool × Bool)
  let Flex ← if isB then `(ident| UcCt1SentFlexOwn) else `(ident| UcEkSentCt1RecvFlexOwn)
  let toOwnFn ← if isB then `(ident| ucCt1SentFlexOwn_to_own) else `(ident| ucEkSentCt1RecvFlexOwn_to_own)
  let mf ← if isB then `(term| V1State.Unchunked.Ct1Sent.mergeField) else `(term| V1State.Unchunked.EkSentCt1Received.mergeField)
  let sc ← if isB then `(ident| ucCt1SentStepCanon) else `(ident| ucEkSentCt1RecvStepCanon)
  let hpre ← if isB then `(ident| protoPrefixStep_unchunked_ct1Sent_mergeField) else `(ident| protoPrefixStep_unchunked_ekSentCt1Received_mergeField)
  let openEp ← if isB then `(ident| ucB_open_epoch) else `(ident| ucA_open_epoch)
  let openAu ← if isB then `(ident| ucB_open_auth) else `(ident| ucA_open_auth)
  let openBy ← if isB then `(ident| ucB_open_bytes) else `(ident| ucA_open_bytes)
  let fldTag ← if isB then `(ident| ucB_fldTag) else `(ident| ucA_fldTag)
  let fldBid ← if isB then `(ident| ucB_fldBid) else `(ident| ucA_fldBid)
  let fldOff ← if isB then `(ident| ucB_fldOff) else `(ident| ucA_fldOff)
  let fldBit ← if isB then `(ident| ucB_fldBit) else `(ident| ucA_fldBit)
  let fldNext ← if isB then `(ident| ucB_fldNext) else `(ident| ucA_fldNext)
  let fldGet ← if isB then `(ident| ucB_fldGet) else `(ident| ucA_fldGet)
  let fldSet ← if isB then `(ident| ucB_fldSet) else `(ident| ucA_fldSet)
  let whichTy ← if isB then `(term| Fin 3) else `(term| Fin 2)
  let isBTerm ← if isB then `(term| true) else `(term| false)
  let bU64 := Lean.Syntax.mkNumLit (if isB then "30" else "27")
  let bAuth := Lean.Syntax.mkNumLit (if isB then "22" else "17")
  let bAuthCall := Lean.Syntax.mkNumLit (if isB then "24" else "19")
  let bSkip := Lean.Syntax.mkNumLit (if isB then "34" else "25")
  let ht5Ty ← if isB then `(term| keyVal.truncate 32 >>> 3 ≠ 5#32) else `(term| True)
  let skipScTac ← if isB then `(tactic| simp [$sc:ident, ht1, ht2, ht3, ht4, ht5]) else `(tactic| simp [$sc:ident, ht1, ht2, ht3, ht4])
  let skipErrTac ← if isB then `(tactic| (simp [$mf:term, ht1, ht2, ht3, ht4, ht5, Bind.bind, Except.bind, hsk]; rfl))
                   else `(tactic| (simp [$mf:term, ht1, ht2, ht3, ht4, Bind.bind, Except.bind, hsk]; rfl))
  let skipOkTac ← if isB then `(tactic| simp [$mf:term, ht1, ht2, ht3, ht4, ht5, Bind.bind, Except.bind, hsk])
                  else `(tactic| simp [$mf:term, ht1, ht2, ht3, ht4, Bind.bind, Except.bind, hsk])
  let authOff := Lean.Syntax.mkNumLit (if isB then "72" else "48")
  let epochOff := Lean.Syntax.mkNumLit (if isB then "120" else "96")
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  let v_onExit := Lean.mkIdent `onExit
  let v_pl := Lean.mkIdent `pl
  let v_ctx := Lean.mkIdent `ctx
  let v_mode := Lean.mkIdent `mode
  let v_heap := Lean.mkIdent `heap
  let v_block := Lean.mkIdent `block
  let v_deps := Lean.mkIdent `deps
  let v_msgPtr := Lean.mkIdent `msgPtr
  let v_bufPtrPtr := Lean.mkIdent `bufPtrPtr
  let v_slicePtr := Lean.mkIdent `slicePtr
  let v_dataPtr := Lean.mkIdent `dataPtr
  let v_dq := Lean.mkIdent `dq
  let v_fr0 := Lean.mkIdent `fr0
  let v_msg := Lean.mkIdent `msg
  let v_bs := Lean.mkIdent `bs
  let v_physAvail := Lean.mkIdent `physAvail
  let v_slotsAvail := Lean.mkIdent `slotsAvail
  let v_ab := Lean.mkIdent `ab
  let v_tailPost := Lean.mkIdent `tailPost
  `(
    private theorem $u64ArmName (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hab0 : ($v_ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : ($v_bs).length ≤ ($v_deps).maxWireLen)
        (hdv0 : decodeVarint $v_bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ ($v_bs).length)
        (hlen_le : len.toNat ≤ rest0.length)
        (curF : $F) (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
        (hlt_dv : rest.length < cur.length) (hwt_lt : (keyVal &&& 7#64).toNat < 6)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
        (hb : LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
          2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
        (hih : ∀ (nextF : $F) (nextM : $M) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
          nextCur.length < cur.length → nextCur.length ≤ rest0.length →
          mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
            mergeLoopBin $mf (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 97 →
          LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
            2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 nextF nextM nextCur (rest0.length - len.toNat) 97 nextP nextS →
          ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex nextF $v_block $v_msgPtr nextM ∗
            ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs nextCur ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap nextP nextS) ⊢
          $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
            .lengthDelimited 9 [.i64 $v_slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 $v_bufPtrPtr, .i64 $v_msgPtr, .i64 1#64]) :
        ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex curF $v_block $v_msgPtr curM ∗
          ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs rest ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap curPhys curSlots) ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          .lengthDelimited $bU64 [.i64 (keyVal &&& 7#64), .i64 $v_bufPtrPtr, .i64 $v_msgPtr, .i64 $v_slicePtr,
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64] := by
      have hep_b := ($v_deps).errPhys_bounds; have hes_b := ($v_deps).errSlots_bounds
      have hsp_b := ($v_deps).stepPhys_bounds; have hss_b := ($v_deps).stepSlots_bounds
      have hmax_lt := ($v_deps).h_maxWireLen_lt; have hstk := ($v_deps).baseCalleeStack_bounds
      have hchk_dv := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 4 1 2 ($v_deps).varintStack
        (hstk := stackNeedU_varint_le $v_deps 1 5472 112 (by decide) (by decide))
      iStart as [#hctx ha48 hm hcur hdata hh]
      wp_steps; wp_branch hwt_nz
      · have hwt_ne0 := pm_wt_ne0 hwt_lt hwt_tr8 (by simpa using hwt_nz)
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $hpre
          hdv0 hlen_le hgt hdk (show $mf curM 1#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) by
            simp only [$mf:term, beq_self_eq_true, ↓reduceIte, mergeUint64_ne rest hwt_ne0, Bind.bind, Except.bind]) hloop_eq hb
        subst hlin
        have hchk_from := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 1 1 1 (32 + ($v_deps).allocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        iDestruct ($toOwnFn curF $v_block $v_msgPtr curM) with [hm] as hm_own
        iMod (forget_subCursor_v2 $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs rest) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err10 ($v_ab 0))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
        let init := leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 0#8]
        have hspec_f := fnSpecAt_errFromUninit (err_from_uninit_u_ok $v_deps rfl ($v_ab 0) init 0 curPhys curSlots)
        rw [show ($v_pl).symAddr Defs.extProstDecodeErrorFromSym = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 1 from rfl] at hspec_f
        wp_steps
        iDestruct (pm_join2_b8 ($v_ab 0) ((keyVal &&& 7#64).truncate 8) 0#8) with [ha1a ha1b] as htail2
        have hkt := pm_errKind_tail_ok 6 (by decide) [(keyVal &&& 7#64).truncate 8, 0#8] (by simp)
        pm_do_errFrom hctx, hspec_f,
          (prostErrFromUninitV2Spec $v_heap $v_block ($v_ab 0) init 0 curPhys curSlots ($v_deps).allocStack),
          $v_ab 0, 0x8000000000000006#64, [(keyVal &&& 7#64).truncate 8, 0#8], (by simp),
          [ha8 htail2 ha38 hh], ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
        wp_jump
        iDestruct (Entails.of_eq (uninit_split_8 ($v_ab 0) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
        wp_steps; wp_jump
        iApply ($errPushName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
          rfl .lengthDelimited curM retF _ _ _ _ 0 (by decide) (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots) e hmm
          (by omega) (by omega) (by omega) (by omega)); iFrame
      · have hwt0 := pm_wt_eq0 hwt_lt hwt_tr8 (by simpa using hwt_nz); subst hwt0
        have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le $v_deps hgt hb
        have hdv_can : $v_mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
          cases $v_mode:term with
          | linear => exact Or.inl rfl
          | canon =>
            obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
            rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
            · simp [$mf:term, mergeUint64_err hdv, Bind.bind, Except.bind] at hmf_ok
            · exact Or.inr ⟨v, r, rfl⟩
        have hspec_dv := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
          (sub_decode_varint_u_ok $v_deps $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_bs rest curPhys curSlots (by omega) hdv_can))
        rw [show ($v_pl).atomAddr decodeVarintAtom.id + 0#64 = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 4 from rfl] at hspec_dv
        pm_call_dv hctx, hspec_dv,
          (subDecodeVarintV2Spec $v_heap $v_block $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_bs rest curPhys curSlots ($v_deps).varintPhys ($v_deps).varintSlots ($v_deps).varintStack),
          [hcur hdata hh], ⟨rfl, hdv_p, hdv_s⟩ => ret0 ret1 hpostDv
        rcases hdv_v : decodeVarint rest with edv | ⟨v, rest'⟩
        · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
          rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
          iDestruct (pm_err_ptr_ne_zero (block := $v_block) (errPtr := ret1) (k := 0)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $hpre
            hdv0 hlen_le hgt hdk (show $mf curM 1#32 .varint rest 97 = .error edv by
              simp only [$mf:term, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_v, Bind.bind, Except.bind]) hloop_eq hb
          subst hlin; wp_steps; wp_branch hbz
          · exfalso; simp [hret_dv] at hbz
          · wp_steps; wp_branch hnz
            · iDestruct ($toOwnFn curF $v_block $v_msgPtr curM) with [hm] as hm_own
              iDestruct (Entails.of_eq (uninit_split_8 ($v_ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
              wp_steps; wp_jump
              iApply ($errPushName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
                rfl .lengthDelimited curM ret1 _ _ _ _ 0 (by decide) pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
            · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostDv as ⟨%hpok, hcur', hd', hh'⟩
          have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
          wp_steps; wp_branch hbz
          · rw [hpok.2]
            iDestruct ($openEp curF $v_block $v_msgPtr curM) with [hm] as ⟨%R, %hclose, hepoch, hR⟩
            iDestruct (ptsToU64_to_raw ($v_msgPtr + BitVec.ofNat 64 $epochOff) curM.epoch) with [hepoch] as hepoch
            wp_steps; wp_jump
            have ⟨hloop', hb'⟩ := loopU_ok_of_field $hpre hgt hdk
              (show $mf curM 1#32 .varint rest 97 = .ok ({ curM with epoch := v }, rest') by
                simp only [$mf:term, beq_self_eq_true, ↓reduceIte, mergeUint64_ok hdv_v, Bind.bind, Except.bind])
              (costP := 0) (costS := 0) (nextF := curF)
              (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [$sc:ident])
              (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
            iDestruct (raw_to_ptsToU64 ($v_msgPtr + BitVec.ofNat 64 $epochOff) v) with [hepoch] as hepoch
            iDestruct (hclose v) with [hepoch hR] as hm'
            iApply (hih curF { curM with epoch := v } rest' curPhys curSlots (by omega) (by omega) hloop' hb'); iFrame
          · exfalso; simp [hpok.1] at hbz

    private theorem $authArmName (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hbs_max : ($v_bs).length ≤ ($v_deps).maxWireLen)
        (hcode_auth : $v_ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom $v_pl)
        (h_ro_cst8_48 : $v_ctx ⊢ RODataAtomLoaded cst8_off48Atom $v_pl)
        (hven_auth : AtomNoVeneers $v_pl mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint $v_bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ ($v_bs).length)
        (hlen_le : len.toNat ≤ rest0.length)
        (curF : $F) (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
        (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok ((2#32, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
        (hb : LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
          2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
        (hih : ∀ (nextF : $F) (nextM : $M) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
          nextCur.length < cur.length → nextCur.length ≤ rest0.length →
          mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
            mergeLoopBin $mf (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 97 →
          LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
            2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 nextF nextM nextCur (rest0.length - len.toNat) 97 nextP nextS →
          ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex nextF $v_block $v_msgPtr nextM ∗
            ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs nextCur ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap nextP nextS) ⊢
          $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
            .lengthDelimited 9 [.i64 $v_slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 $v_bufPtrPtr, .i64 $v_msgPtr, .i64 1#64]) :
        ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex curF $v_block $v_msgPtr curM ∗
          ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs rest ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap curPhys curSlots) ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          .lengthDelimited $bAuth [.i64 $v_msgPtr, .i64 $v_bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 1#64, .i64 $v_slicePtr,
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
      have hep_b := ($v_deps).errPhys_bounds; have hes_b := ($v_deps).errSlots_bounds
      have hmax_lt := ($v_deps).h_maxWireLen_lt; have hstk := ($v_deps).baseCalleeStack_bounds
      have hchk_auth := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 5 3 1 (($v_deps).stackNeedU 0 5360) (hstk := by
        have := stackNeedU_sub_le $v_deps 0 1 5360 5472 112 (by omega) (by omega) (by omega)
        dsimp only [$mcsName:term, $hints:term]; omega)
      iStart as [#hctx ha48 hm hcur hdata hh]
      iDestruct ($openAu curF $v_block $v_msgPtr curM) with [hm] as ⟨%R, %hclose, hauth_v, hR⟩
      rcases hclose with ⟨hclose_fl, hclose_own⟩
      have hcall_auth : ∀ (authInit : ProtoAuthenticator),
          authInit = curM.auth.getD default → ($v_mode = .canon → curM.auth = none) →
          ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗
            AuthFlexOwn ($v_mode == .canon, $v_mode == .canon) $v_block ($v_msgPtr + BitVec.ofNat 64 $authOff) authInit ∗
            R ∗ ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs rest ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap curPhys curSlots) ⊢
          $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
            .lengthDelimited $bAuthCall [.i64 $v_msgPtr, .i64 $v_bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 $v_slicePtr,
              .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64] := by
        intro authInit hauth_init hauth_can
        have herr_imp : ∀ e, mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest 97 = .error e →
            $mf curM 2#32 wt_f rest 97 = .error e := by
          intro e he; subst hauth_init
          simp only [$mf:term, show (2#32 == 1#32) = false from rfl,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_imp : ∀ a' rest', mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest 97 = .ok (a', rest') →
            ∃ nextM, $mf curM 2#32 wt_f rest 97 = .ok (nextM, rest') := by
          intro a' rest' hok; subst hauth_init
          exact ⟨{ curM with auth := some a' }, by
            simp only [$mf:term, show (2#32 == 1#32) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
        have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
          (subSc := authStepCanon) (subF0 := ($v_mode == .canon, $v_mode == .canon)) (nextF := curF)
          (by decide : 1 ≤ 2) hgt hlt_dv hdk herr_imp hok_imp
          (fun hcan f' p s hsc => by
            have hnone := hauth_can hcan
            have hinit_eq : authInit = default := by rw [hauth_init, hnone]; rfl
            subst hcan; subst hinit_eq
            simp only [$sc:ident, show (2#32 == 1#32) = false from rfl, beq_self_eq_true,
              hnone, Option.isNone_none, Bool.false_eq_true, ↓reduceIte] at hsc
            rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f (true, true) default rest 97 with _ | ⟨rf, p0, s0⟩
            · simp [hmc] at hsc
            · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
              rcases hsc with ⟨hf, hp, hs⟩; subst hf; subst hp; subst hs; exact ⟨rfl, rf, hmc⟩) hb
        have hspec_a := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
          (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok $v_deps ($v_msgPtr + BitVec.ofNat 64 $authOff) $v_bufPtrPtr $v_slicePtr
            ($v_dataPtr + BitVec.ofNat 64 (($v_bs).length - rest.length)) $v_dq ($v_mode == .canon, $v_mode == .canon) authInit rest
            curPhys curSlots wt_f (by omega) hsub_can hcode_auth h_ro_cst8_48 hven_auth)))
        rw [show ($v_pl).atomAddr mergeAuthenticatorAtom.id + 0#64 = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 5 from rfl] at hspec_a
        iStart as [#hctx ha48 hauth hR hcur hdata hh]
        pm_call_submsg hctx, hspec_a,
          (subMessageMergeV2Spec (fun b p _ u => AuthFlexOwn ($v_mode == .canon, $v_mode == .canon) b p u)
            ProtoAuthenticatorOwn ProtoAuthenticator.mergeField $v_heap $v_block wt_f 97 1
            ($v_msgPtr + BitVec.ofNat 64 $authOff) $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq authInit $v_bs rest curPhys curSlots
            (msgPhysNeedU $v_mode ProtoAuthenticator.mergeField authStepCanon ($v_deps).stepPhys ($v_deps).errPhys 1 wt_f ($v_mode == .canon, $v_mode == .canon) authInit rest 97)
            (msgSlotsNeedU $v_mode ProtoAuthenticator.mergeField authStepCanon ($v_deps).stepSlots ($v_deps).errSlots 1 wt_f ($v_mode == .canon, $v_mode == .canon) authInit rest 97)
            (($v_deps).stackNeedU 0 5360)),
          [hauth hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ => retA hpostA
        rcases hsub : mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest 97 with esub | ⟨a', rest'⟩
        · dsimp only; iDestruct hpostA as ⟨%mErrA, %pa', %sa', %hpe, hauth', hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := $v_block) (errPtr := retA) (k := 1)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, _, _⟩ := loopU_err_of_field $hpre hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
          subst hlin; obtain ⟨hbp, hbs⟩ := hb
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpe
          have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 1 < 2) hgt hdk hsub (herr_imp esub hsub) hpe.1 hbp
          have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 1 < 2) hgt hdk hsub (herr_imp esub hsub) hpe.2 hbs
          wp_steps; wp_branch hnz
          · iDestruct (hclose_own mErrA) with [hauth' hR] as hm_err
            iDestruct (Entails.of_eq (uninit_split_8 ($v_ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            wp_steps; wp_jump
            iApply ($errPushName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
              rfl .lengthDelimited { curM with auth := some mErrA } retA _ _ _ _ 1 (by decide) pa' sa' e hmm
              (by omega) (by omega)
              (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
              (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hsa_rem ⊢; omega)); iFrame
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostA as ⟨%pa', %sa', %hpe, hauth', hcur', hd', hh'⟩
          have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
          have hmf : $mf curM 2#32 wt_f rest 97 = .ok ({ curM with auth := some a' }, rest') := by
            subst hauth_init
            simp only [$mf:term, show (2#32 == 1#32) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mergeOptMessage_ok hsub, Bind.bind, Except.bind]
          have ⟨hloop', hb'⟩ := sub_msg_ok_loopU $hpre hgt hlt_dv hdk hsub hmf hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          wp_steps; wp_branch hnz
          · exfalso; simp [hpe.1] at hnz
          · wp_steps; wp_jump
            iDestruct (hclose_fl a') with [hauth' hR] as hm'
            iApply (hih curF { curM with auth := some a' } rest' pa' sa' (by omega) (by omega) hloop' hb'); iFrame
      rcases hopt : curM.auth with _ | a0
      · dsimp only [OptProtoAuthenticatorOwn]
        iDestruct hauth_v as ⟨%tail, %ht_p, hniche, htail⟩
        iDestruct (ptsToU64_to_raw ($v_msgPtr + BitVec.ofNat 64 $authOff) vecNoneNicheWord) with [hniche] as hniche
        wp_steps; wp_branch hne
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne
        · have hn48 := optAuth_none_to_uninit_off $v_msgPtr $authOff tail ht_p.2
          iMod (hn48) with [hniche htail] as [$u0c:ident [$u10c:ident $u20c:ident]]
          wp_steps; wp_jump
          have haf := authFlexOwn_of_v2_stps_off ($v_mode == .canon) $v_block $v_msgPtr $authOff ht_p.1
          simp only [Nat.reduceAdd] at haf
          iApply (hcall_auth default (by rw [hopt]; rfl) (fun _ => hopt))
          iFrame; iApply (haf); iFrame
      · have hlin := loopU_step_not_canon hgt hdk (by simp [$sc:ident, hopt]) hb
        subst hlin; dsimp only [OptProtoAuthenticatorOwn]
        iDestruct (protoAuth_open_cap $v_block ($v_msgPtr + BitVec.ofNat 64 $authOff) a0) with [hauth_v] as ⟨%cap, %RA, %hcap, hcap_r, hRA⟩
        wp_steps; wp_branch hne
        · iDestruct (hcap.2) with [hcap_r hRA] as hauth_fl
          iApply (hcall_auth a0 (by rw [hopt]; rfl) (fun h => nomatch h)); iFrame
        · exfalso; rw [add_flags_niche_eq cap hcap.1] at hne; cases hne

    private theorem $bytesArmName (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hbs_max : ($v_bs).length ≤ ($v_deps).maxWireLen)
        (hdv0 : decodeVarint $v_bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ ($v_bs).length)
        (hlen_le : len.toNat ≤ rest0.length) (which : $whichTy)
        (curF : $F) (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
        (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok (($fldTag which, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
        (hb : LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
          2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
        (hih : ∀ (nextF : $F) (nextM : $M) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
          nextCur.length < cur.length → nextCur.length ≤ rest0.length →
          mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
            mergeLoopBin $mf (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 97 →
          LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
            2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 nextF nextM nextCur (rest0.length - len.toNat) 97 nextP nextS →
          ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex nextF $v_block $v_msgPtr nextM ∗
            ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs nextCur ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap nextP nextS) ⊢
          $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
            .lengthDelimited 9 [.i64 $v_slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 $v_bufPtrPtr, .i64 $v_msgPtr, .i64 1#64]) :
        ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex curF $v_block $v_msgPtr curM ∗
          ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs rest ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap curPhys curSlots) ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          .lengthDelimited ($fldBid which)
          [.i64 $v_msgPtr, .i64 $v_bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 $v_slicePtr,
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64] := by
      have hep_b := ($v_deps).errPhys_bounds; have hes_b := ($v_deps).errSlots_bounds
      have hsp_b := ($v_deps).stepPhys_bounds; have hss_b := ($v_deps).stepSlots_bounds
      have hmax_lt := ($v_deps).h_maxWireLen_lt; have hstk := ($v_deps).baseCalleeStack_bounds
      have hchk_bm := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 3 3 1 ($v_deps).bytesStack
        (hstk := stackNeedU_bytes_le $v_deps 1 5472 112 (by decide) (by decide))
      have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := bytes_step_budget_u $v_deps ($fldBit curF which)
        (nextF := $fldNext curF which) hgt hdk
        (by rcases which with ⟨_ | _ | _ | w, hw⟩ <;> first | (exfalso; omega) | simp [$sc:ident, $fldTag:ident, $fldBit:ident, $fldNext:ident]) hb
      have hspec := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
        (sub_bytes_merge_u_ok $v_deps ($fldBit curF which) wt_f ($v_msgPtr + $fldOff which)
          $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq ($fldGet curM which) $v_bs rest curPhys curSlots (by omega) hbm_can))
      rw [show ($v_pl).atomAddr bytesMergeAtom.id + 0#64 = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 3 from rfl] at hspec
      iStart as [#hctx ha48 hm hcur hdata hh]
      iDestruct ($openBy which curF $v_block $v_msgPtr curM) with [hm] as ⟨%R, %hclose, hfld, hR⟩
      rcases hclose with ⟨hclose_fl, hclose_own⟩
      have hmf_err : ∀ emb, mergeBytes wt_f rest = .error emb → $mf curM ($fldTag which) wt_f rest 97 = .error emb := by
        rcases which with ⟨_ | _ | _ | w, hw⟩ <;> first | (exfalso; omega) | (intro emb hmb; simp only [$mf:term, $fldTag:ident, Bind.bind, Except.bind, hmb]; rfl)
      have hmf_ok : ∀ nb r', mergeBytes wt_f rest = .ok (nb, r') → $mf curM ($fldTag which) wt_f rest 97 = .ok ($fldSet curM nb which, r') := by
        rcases which with ⟨_ | _ | _ | w, hw⟩ <;> first | (exfalso; omega) | (intro nb r' hmb; simp only [$mf:term, $fldTag:ident, $fldSet:ident, Bind.bind, Except.bind, hmb]; rfl)
      rcases which with ⟨_ | _ | _ | w, hw⟩ <;> first | (exfalso; omega) | (
        dsimp only [$fldTag:ident, $fldBid:ident, $fldOff:ident, $fldBit:ident, $fldNext:ident, $fldGet:ident, $fldSet:ident] at hdk hcan_eq hspec hbm_p hbm_s hclose_own hclose_fl hmf_err hmf_ok ⊢
        try rw [BitVec.add_zero] at hspec
        try rw [BitVec.add_zero] at hclose_own
        try rw [BitVec.add_zero] at hclose_fl
        try rw [BitVec.add_zero]
        pm_call_bytes hctx, hspec,
          (subBytesMergeV2Spec _ $v_heap $v_block wt_f _ $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq _ $v_bs rest
            curPhys curSlots (bytesCostP $v_mode ($v_deps).bytesPhys wt_f rest) (bytesCostS $v_mode ($v_deps).bytesSlots wt_f rest) ($v_deps).bytesStack),
          [hfld hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by omega, hbm_p, hbm_s⟩ => retBm hpost
        rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
        · dsimp only; iDestruct hpost as ⟨%pa', %sa', %hpe, hfld', hb', hs', hd', herr, hh'⟩
          rcases hpe with ⟨hpa_b, hsa_b⟩
          iDestruct (pm_err_ptr_ne_zero (block := $v_block) (errPtr := retBm) (k := 0)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $hpre
            hdv0 hlen_le hgt hdk (hmf_err emb hmb) hloop_eq hb
          subst hlin; dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
          wp_steps; wp_branch hnz
          · iDestruct (hclose_own) with [hfld' hR] as hm_err
            iDestruct (Entails.of_eq (uninit_split_8 ($v_ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            wp_steps; wp_jump; try (wp_steps; wp_jump)
            iApply ($errPushName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
              rfl .lengthDelimited curM retBm _ _ _ _ 0 (by decide) pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpost as ⟨%pa', %sa', %hpe, hfld', hcur', hd', hh'⟩
          have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
          have ⟨hloop', hb'⟩ := bytes_step_ok_loopU $v_deps $hpre
            hgt hlt_dv (Nat.le_of_lt hlt_mb) hdk (hmf_ok newBs rest' hmb) hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          wp_steps; wp_branch hnz
          · exfalso; simp [hpe.1] at hnz
          · wp_steps; wp_jump
            iDestruct (hclose_fl newBs) with [hfld' hR] as hm'
            iApply (hih _ _ rest' pa' sa' (by omega) (by omega) hloop' hb'); iFrame)

    private theorem $skipArmName (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hbs_max : ($v_bs).length ≤ ($v_deps).maxWireLen)
        (hdv0 : decodeVarint $v_bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ ($v_bs).length)
        (hlen_le : len.toNat ≤ rest0.length)
        (curF : $F) (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
        (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (ht1 : keyVal.truncate 32 >>> 3 ≠ 1#32) (ht2 : keyVal.truncate 32 >>> 3 ≠ 2#32)
        (ht3 : keyVal.truncate 32 >>> 3 ≠ 3#32) (ht4 : keyVal.truncate 32 >>> 3 ≠ 4#32)
        (ht5 : $ht5Ty)
        (hdk : decodeKey cur = .ok ((keyVal.truncate 32 >>> 3, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
        (hb : LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
          2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
        (hih : ∀ (nextF : $F) (nextM : $M) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
          nextCur.length < cur.length → nextCur.length ≤ rest0.length →
          mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
            mergeLoopBin $mf (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 97 →
          LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
            2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 nextF nextM nextCur (rest0.length - len.toNat) 97 nextP nextS →
          ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex nextF $v_block $v_msgPtr nextM ∗
            ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs nextCur ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap nextP nextS) ⊢
          $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
            .lengthDelimited 9 [.i64 $v_slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 $v_bufPtrPtr, .i64 $v_msgPtr, .i64 1#64]) :
        ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex curF $v_block $v_msgPtr curM ∗
          ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs rest ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap curPhys curSlots) ⊢
        $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
          .lengthDelimited $bSkip [.i64 $v_bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)),
            .i64 $v_slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 $v_msgPtr, .i64 1#64] := by
      have hep_b := ($v_deps).errPhys_bounds; have hes_b := ($v_deps).errSlots_bounds
      have hsp_b := ($v_deps).stepPhys_bounds; have hss_b := ($v_deps).stepSlots_bounds
      have hmax_lt := ($v_deps).h_maxWireLen_lt; have hstk := ($v_deps).baseCalleeStack_bounds
      have hlin := loopU_step_not_canon hgt hdk (by $skipScTac:tactic) hb
      subst hlin; have ⟨hc_p, hc_s⟩ := AutoArm64W1S3Base.loopBudgetU_has_step_lin hgt rfl hb
      have hchk_sk := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 2 4 1 ($v_deps).skipStack (hstk := by
        dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
        (sub_skip_field_u_ok $v_deps rfl wt_f (keyVal.truncate 32 >>> 3) 97 $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_bs rest curPhys curSlots (by omega)))
      rw [show ($v_pl).atomAddr skipFieldAtom.id + 0#64 = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 2 from rfl] at hspec_sk
      iStart as [#hctx ha48 hm hcur hdata hh]
      pm_skip_arm_eq hctx, hspec_sk,
        (subSkipFieldV2Spec $v_heap $v_block wt_f (keyVal.truncate 32 >>> 3) 97 $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_bs rest curPhys curSlots ($v_deps).skipPhys ($v_deps).skipSlots ($v_deps).skipStack),
        [hm hcur hdata hh], ⟨hwt_tr8.symm, pm_tag_trunc32_zext64 _, rfl, rfl, by omega, by omega, by omega⟩,
        curF, curM, $hpre, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
        flexToOwn := $toOwnFn curF $v_block $v_msgPtr curM,
        stepErr := (fun esk hsk => by $skipErrTac:tactic),
        stepOk := (fun rest' hsk => by $skipOkTac:tactic),
        errRet := (fun hlin bp pa sa e hmm hpa hsa => $errRetName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab hlin .lengthDelimited curM bp 1 (by decide) pa sa e hmm hpa hsa)
        => rest' hlt_sk hloop' hb'
      iApply (hih curF curM rest' curPhys curSlots (by omega) (by omega) hloop' hb'); iFrame
  )

set_option linter.unusedVariables false in
local macro "def_v2_unchunked_loop"
    kind:num topName:ident
    cfgName:ident chkShapeName:ident mcsName:ident wpName:ident
    errRetName:ident okRetName:ident errFromName:ident errStoreName:ident
    u64ArmName:ident authArmName:ident bytesArmName:ident skipArmName:ident loopName:ident
    atom:ident callOffs:ident machCFG:ident hints:ident ir:ident decomp:ident : command => do
  let isB := kind.getNat != 0
  let M ← if isB then `(term| V1State.Unchunked.Ct1Sent) else `(term| V1State.Unchunked.EkSentCt1Received)
  let F ← if isB then `(term| Bool × Bool × Bool) else `(term| Bool × Bool)
  let Own ← if isB then `(ident| UnchunkedCt1SentPBOwn) else `(ident| UnchunkedEkSentCt1ReceivedPBOwn)
  let Flex ← if isB then `(ident| UcCt1SentFlexOwn) else `(ident| UcEkSentCt1RecvFlexOwn)
  let toOwnFn ← if isB then `(ident| ucCt1SentFlexOwn_to_own) else `(ident| ucEkSentCt1RecvFlexOwn_to_own)
  let mf ← if isB then `(term| V1State.Unchunked.Ct1Sent.mergeField) else `(term| V1State.Unchunked.EkSentCt1Received.mergeField)
  let sc ← if isB then `(ident| ucCt1SentStepCanon) else `(ident| ucEkSentCt1RecvStepCanon)
  let hpre ← if isB then `(ident| protoPrefixStep_unchunked_ct1Sent_mergeField) else `(ident| protoPrefixStep_unchunked_ekSentCt1Received_mergeField)
  let fldTag ← if isB then `(ident| ucB_fldTag) else `(ident| ucA_fldTag)
  let isBTerm ← if isB then `(term| true) else `(term| false)
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  let v_onExit := Lean.mkIdent `onExit
  let v_pl := Lean.mkIdent `pl
  let v_ctx := Lean.mkIdent `ctx
  let v_mode := Lean.mkIdent `mode
  let v_heap := Lean.mkIdent `heap
  let v_block := Lean.mkIdent `block
  let v_deps := Lean.mkIdent `deps
  let v_msgPtr := Lean.mkIdent `msgPtr
  let v_bufPtrPtr := Lean.mkIdent `bufPtrPtr
  let v_slicePtr := Lean.mkIdent `slicePtr
  let v_dataPtr := Lean.mkIdent `dataPtr
  let v_dq := Lean.mkIdent `dq
  let v_fr0 := Lean.mkIdent `fr0
  let v_msg := Lean.mkIdent `msg
  let v_bs := Lean.mkIdent `bs
  let v_physAvail := Lean.mkIdent `physAvail
  let v_slotsAvail := Lean.mkIdent `slotsAvail
  let v_ab := Lean.mkIdent `ab
  let v_tailPost := Lean.mkIdent `tailPost
  `(
    private theorem $loopName (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hab0 : ($v_ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : ($v_bs).length ≤ ($v_deps).maxWireLen)
        (hcode_auth : $v_ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom $v_pl)
        (h_ro_cst8_48 : $v_ctx ⊢ RODataAtomLoaded cst8_off48Atom $v_pl)
        (hven_auth : AtomNoVeneers $v_pl mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint $v_bs = .ok (len, rest0))
        (hr0_sub : rest0 = ($v_bs).drop (($v_bs).length - rest0.length))
        (hr0_le : rest0.length ≤ ($v_bs).length) (hlen_le : len.toNat ≤ rest0.length) :
        ∀ (fuel : Nat) (curF : $F) (curM : $M) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
          cur.length ≤ fuel → cur.length ≤ rest0.length →
          mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) $v_msg rest0 (rest0.length - len.toNat) 97 =
            mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
          LoopBudgetU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys ($v_deps).stepSlots ($v_deps).errSlots
            2 $v_physAvail $v_slotsAvail $v_fr0 $v_msg $v_bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
          ($v_ctx ∗ ptsToUninit ($v_ab 0) 48 ∗ $Flex curF $v_block $v_msgPtr curM ∗
            ProstSubCursorOwn $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_bs cur ∗ ptsTo $v_dataPtr $v_dq $v_bs ∗ $v_heap curPhys curSlots) ⊢
          $wpName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab (tailPost := $v_tailPost)
            .lengthDelimited 9 [.i64 $v_slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 $v_bufPtrPtr, .i64 $v_msgPtr, .i64 1#64] := by
      intro fuel
      refine Nat.strongRecOn fuel fun fuel ih curF curM cur curPhys curSlots hfuel hcur_le hloop_eq hb => ?_
      have hmax_lt := ($v_deps).h_maxWireLen_lt; have hstk := ($v_deps).baseCalleeStack_bounds
      have hep_b := ($v_deps).errPhys_bounds; have hes_b := ($v_deps).errSlots_bounds
      have hcur_lt64 : cur.length < 2 ^ 64 := by omega
      have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
      have hdv_b := fun (hgt : rest0.length - len.toNat < cur.length) => loopBudgetU_varint_le $v_deps hgt hb
      have hchk_dv := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 4 1 2 ($v_deps).varintStack
        (hstk := stackNeedU_varint_le $v_deps 1 5472 112 (by decide) (by decide))
      have hih_next := fun nf nm nc np ns (hlt : nc.length < cur.length) hle =>
        ih nc.length (by omega) nf nm nc np ns (Nat.le_refl _) hle
      iStart as [#hctx ha48 hmsg hcur hdata hh]
      pm_loop_key_cascade $v_bufPtrPtr, $v_slicePtr, $v_dataPtr, $v_bs, rest0, len, cur, ($v_ab 0),
        [hctx ha48 hmsg hcur hdata hh], $hpre, hdv0, hr0_sub, hr0_le, hlen_le,
        hcur_lt64, hlim_lt64, hloop_eq, hb,
        (by
          have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
            (sub_decode_varint_u_ok $v_deps $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_bs cur curPhys curSlots (by omega)
              (AutoArm64W1S3Base.loopBudgetU_decode_varint_ok_or_lin ‹rest0.length - len.toNat < cur.length› hb)))
          rw [show ($v_pl).atomAddr decodeVarintAtom.id + 0#64 = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 4 from rfl] at h; exact h),
        (subDecodeVarintV2Spec $v_heap $v_block $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_bs cur curPhys curSlots ($v_deps).varintPhys ($v_deps).varintSlots ($v_deps).varintStack),
        (hdv_b ‹_›).1, (hdv_b ‹_›).2,
        flexToOwn := $toOwnFn curF $v_block $v_msgPtr curM,
        okRet := (fun hmm hpa hsa => $okRetName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab curM cur curPhys curSlots hmm hpa hsa),
        errRet := (fun hlin bp pa sa e hmm hpa hsa => $errRetName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab hlin .lengthDelimited curM bp 1 (by decide) pa sa e hmm hpa hsa),
        errStore := (fun hlin k hk tbs ht e hmm hp hs hpa hsa => $errStoreName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab hlin .lengthDelimited curM k hk tbs ht curPhys curSlots e hab0 hmm hp hs hpa hsa)
        => keyVal rest wt_f tag hgt hlt_dv hwt_lt hwt_tr8 hdk
      have htag_lt29 : (keyVal.truncate 32 >>> 3).toNat < 2 ^ 29 := pm_tag_lt29 keyVal
      wp_steps; wp_branch hcmp <;> first
      | (have htag_le2 : (keyVal.truncate 32 >>> 3).toNat ≤ 2 := by
           first | exact pm_tag_le_true htag_lt29 (by decide) hcmp
                 | exact pm_tag_gt_false htag_lt29 (by decide) hcmp
         have ht3_ne : keyVal.truncate 32 >>> 3 ≠ 3#32 := by intro h; simp [h] at htag_le2
         have ht4_ne : keyVal.truncate 32 >>> 3 ≠ 4#32 := by intro h; simp [h] at htag_le2
         wp_steps; wp_branch ht1
         · have ht1_eq : keyVal.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa [tag] using ht1)
           iApply ($u64ArmName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
             rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f curPhys curSlots
             hcur_le hgt hlt_dv hwt_lt hwt_tr8 (by rwa [← ht1_eq]) hloop_eq hb hih_next); iFrame
         · have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa [tag] using ht1)
           wp_steps; wp_branch ht2
           · have ht2_ne : keyVal.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa [tag] using ht2)
             iApply ($skipArmName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
               rest0 len hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f curPhys curSlots
               hcur_le hgt hlt_dv hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne (by first | trivial | (intro h; simp [h] at htag_le2)) hdk hloop_eq hb hih_next); iFrame
           · have ht2_eq : keyVal.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa [tag] using ht2)
             iApply ($authArmName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
               rest0 len hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f curPhys curSlots
               hcur_le hgt hlt_dv hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame)
      | (have htag_gt2 : 2 < (keyVal.truncate 32 >>> 3).toNat := by
           first | exact pm_tag_gt_true htag_lt29 (by decide) hcmp
                 | exact pm_tag_le_false htag_lt29 (by decide) hcmp
         have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := by intro h; simp [h] at htag_gt2
         have ht2_ne : keyVal.truncate 32 >>> 3 ≠ 2#32 := by intro h; simp [h] at htag_gt2
         wp_steps; wp_branch ht3
         · have ht3_eq : keyVal.truncate 32 >>> 3 = 3#32 := pm_tag_eq (by simpa [tag] using ht3)
           iApply ($bytesArmName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
             rest0 len hbs_max hdv0 hr0_le hlen_le ⟨0, by decide⟩ curF curM cur rest keyVal wt_f curPhys curSlots
             hcur_le hgt hlt_dv hwt_tr8 (by dsimp only [$fldTag:ident]; rwa [← ht3_eq]) hloop_eq hb hih_next); iFrame
         · have ht3_ne : keyVal.truncate 32 >>> 3 ≠ 3#32 := pm_tag_ne (by simpa [tag] using ht3)
           wp_steps; wp_branch ht4 <;> first
           | (have ht4_eq : keyVal.truncate 32 >>> 3 = 4#32 := pm_tag_eq (by simpa [tag] using ht4)
              iApply ($bytesArmName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
                rest0 len hbs_max hdv0 hr0_le hlen_le ⟨1, by decide⟩ curF curM cur rest keyVal wt_f curPhys curSlots
                hcur_le hgt hlt_dv hwt_tr8 (by dsimp only [$fldTag:ident]; rwa [← ht4_eq]) hloop_eq hb hih_next); iFrame)
           | (have ht4_ne : keyVal.truncate 32 >>> 3 ≠ 4#32 := pm_tag_ne (by simpa [tag] using ht4)
              first
              | (iApply ($skipArmName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
                   rest0 len hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f curPhys curSlots
                   hcur_le hgt hlt_dv hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne trivial hdk hloop_eq hb hih_next); iFrame)
              | (wp_steps; wp_branch ht5
                 · have ht5_ne : keyVal.truncate 32 >>> 3 ≠ 5#32 := pm_tag_ne (by simpa [tag] using ht5)
                   iApply ($skipArmName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
                     rest0 len hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f curPhys curSlots
                     hcur_le hgt hlt_dv hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne ht5_ne hdk hloop_eq hb hih_next); iFrame
                 · have ht5_eq : keyVal.truncate 32 >>> 3 = 5#32 := pm_tag_eq (by simpa [tag] using ht5)
                   iApply ($bytesArmName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail $v_ab
                     rest0 len hbs_max hdv0 hr0_le hlen_le ⟨2, by decide⟩ curF curM cur rest keyVal wt_f curPhys curSlots
                     hcur_le hgt hlt_dv hwt_tr8 (by dsimp only [$fldTag:ident]; rwa [← ht5_eq]) hloop_eq hb hih_next); iFrame)))

    public theorem $topName (wt : WireType)
        (hbs_max : ($v_bs).length ≤ ($v_deps).maxWireLen)
        (hcan : $v_mode = .canon → (mergeMsgCanon $mf $sc wt $v_fr0 $v_msg $v_bs 98).isSome = true)
        (hcode : $v_ctx ⊢ CodeAtomLoaded $atom $v_pl)
        (hcode_auth : $v_ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom $v_pl)
        (h_ro_cst8_48 : $v_ctx ⊢ RODataAtomLoaded cst8_off48Atom $v_pl)
        (hven : AtomNoVeneers $v_pl ($atom).id $callOffs)
        (hven_auth : AtomNoVeneers $v_pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
        AbiCallOk $v_onExit (($v_pl).atomAddr ($atom).id) $v_ctx
          (prostMessageMergeUnifiedSpec (fun b p _ u => $Flex $v_fr0 b p u) $Own $mf
            $v_heap $v_block wt 98 2 $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_msg $v_bs $v_physAvail $v_slotsAvail
            (msgPhysNeedU $v_mode $mf $sc ($v_deps).stepPhys ($v_deps).errPhys 2 wt $v_fr0 $v_msg $v_bs 98)
            (msgSlotsNeedU $v_mode $mf $sc ($v_deps).stepSlots ($v_deps).errSlots 2 wt $v_fr0 $v_msg $v_bs 98)
            (($v_deps).stackNeedU 1 5472)) := by
      have hmax_lt := ($v_deps).h_maxWireLen_lt; have hep_b := ($v_deps).errPhys_bounds; have hes_b := ($v_deps).errSlots_bounds
      have hstk := ($v_deps).baseCalleeStack_bounds
      have hframe : ($hints).layout.frameSize < ($v_deps).stackNeedU 1 5472 := by
        cases $v_mode:term <;> dsimp only [$hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] <;> omega
      refine liftFn_prostMerge_abiCallOk $atom $machCFG $hints $ir $callOffs 48
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hcode := hcode) (hven_no := hven) (hdec := $decomp) (hframe := hframe)
        (hchkShape := $chkShapeName) (hbody := ?_)
      intro ab0 wtVal tailPost0 hab0 hwt_tr _hdep hbs_lt62 hphys hslots
      have hchk_dv := checkCall_ofFn_c $v_pl $machCFG $hints ($mcsName $v_deps) 4 1 2 ($v_deps).varintStack
        (hstk := stackNeedU_varint_le $v_deps 1 5472 112 (by decide) (by decide))
      iStart as [#hctx ha48 hmsg hbuf hdata hh]
      pm_entry_styleB $mf, $v_msg, 98, 97, $v_bufPtrPtr, $v_slicePtr, $v_dataPtr, $v_bs, wt, wtVal, hwt_tr, (ab0 0),
        [hctx ha48 hmsg hbuf hdata hh], $hpre, hcan, hphys, hslots, $v_deps,
        (by
          have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
            (sub_decode_varint_u_ok $v_deps $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_bs $v_bs $v_physAvail $v_slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
          rw [show ($v_pl).atomAddr decodeVarintAtom.id + 0#64 = ($cfgName $v_pl ($mcsName $v_deps)).symAddr 4 from rfl] at h; exact h),
        (subDecodeVarintV2Spec $v_heap $v_block $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_bs $v_bs $v_physAvail $v_slotsAvail ($v_deps).varintPhys ($v_deps).varintSlots ($v_deps).varintStack),
        flexToOwn := $toOwnFn $v_fr0 $v_block $v_msgPtr $v_msg,
        errRet := (fun hlin bp pa sa e hmm hpa hsa => $errRetName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail ab0 (tailPost := tailPost0) hlin .lengthDelimited $v_msg bp 1 (by decide) pa sa e hmm hpa hsa),
        errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => $errStoreName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail ab0 (tailPost := tailPost0) hlin wt' $v_msg k hk tbs ht $v_physAvail $v_slotsAvail e hab0 hmm hp hs hpa hsa),
        errFrom := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => $errFromName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail ab0 (tailPost := tailPost0) hlin wt' $v_msg k hk tbs ht $v_physAvail $v_slotsAvail e hab0 hmm hp hs hpa hsa)
        => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
      wp_steps; wp_jump
      iApply ($loopName $v_deps $v_msgPtr $v_bufPtrPtr $v_slicePtr $v_dataPtr $v_dq $v_fr0 $v_msg $v_bs $v_physAvail $v_slotsAvail ab0 (tailPost := tailPost0)
        rest0 len hab0 hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
        rest0.length $v_fr0 $v_msg rest0 $v_physAvail $v_slotsAvail (Nat.le_refl _) (Nat.le_refl _) rfl hb0); iFrame
  )

/-! ## 3. Instantiations (`Unchunked.EkSentCt1Received` & `Unchunked.Ct1Sent`) -/

section UcAV2
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (fr0 : Bool × Bool) (msg : V1State.Unchunked.EkSentCt1Received)
  (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}

def_v2_unchunked_base 0 ucACfg ucA_chkShape ucAMcs UcAWp
  wp_ucA_7 wp_ucA_35 wp_ucA_6 wp_ucA_4 wp_ucA_45
  spqrMergeUnchEkSentCt1RecvMachCFG spqrMergeUnchEkSentCt1RecvHints spqrMergeUnchEkSentCt1RecvIR
def_v2_unchunked_arms 0 ucACfg ucAMcs UcAWp wp_ucA_7 wp_ucA_45
  wp_ucA_u64_arm wp_ucA_auth_arm wp_ucA_bytes_arm wp_ucA_skip
  spqrMergeUnchEkSentCt1RecvMachCFG spqrMergeUnchEkSentCt1RecvHints
def_v2_unchunked_loop 0 merge_unchunked_ek_sent_ct1_received_unified_atom_ok
  ucACfg ucA_chkShape ucAMcs UcAWp wp_ucA_7 wp_ucA_35 wp_ucA_6 wp_ucA_4
  wp_ucA_u64_arm wp_ucA_auth_arm wp_ucA_bytes_arm wp_ucA_skip wp_ucA_loop
  mergeUnchunkedEkSentCt1ReceivedAtom unchunkedEkSentCt1ReceivedCallOffs
  spqrMergeUnchEkSentCt1RecvMachCFG spqrMergeUnchEkSentCt1RecvHints spqrMergeUnchEkSentCt1RecvIR spqrMergeUnchEkSentCt1Recv_decompiled
end UcAV2

section UcBV2
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (fr0 : Bool × Bool × Bool) (msg : V1State.Unchunked.Ct1Sent)
  (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}

def_v2_unchunked_base 1 ucBCfg ucB_chkShape ucBMcs UcBWp
  wp_ucB_7 wp_ucB_38 wp_ucB_6 wp_ucB_4 wp_ucB_50
  spqrMergeUnchCt1SentMachCFG spqrMergeUnchCt1SentHints spqrMergeUnchCt1SentIR
def_v2_unchunked_arms 1 ucBCfg ucBMcs UcBWp wp_ucB_7 wp_ucB_50
  wp_ucB_u64_arm wp_ucB_auth_arm wp_ucB_bytes_arm wp_ucB_skip
  spqrMergeUnchCt1SentMachCFG spqrMergeUnchCt1SentHints
def_v2_unchunked_loop 1 merge_unchunked_ct1_sent_unified_atom_ok
  ucBCfg ucB_chkShape ucBMcs UcBWp wp_ucB_7 wp_ucB_38 wp_ucB_6 wp_ucB_4
  wp_ucB_u64_arm wp_ucB_auth_arm wp_ucB_bytes_arm wp_ucB_skip wp_ucB_loop
  mergeUnchunkedCt1SentAtom unchunkedCt1SentCallOffs
  spqrMergeUnchCt1SentMachCFG spqrMergeUnchCt1SentHints spqrMergeUnchCt1SentIR spqrMergeUnchCt1Sent_decompiled
end UcBV2

end LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked
