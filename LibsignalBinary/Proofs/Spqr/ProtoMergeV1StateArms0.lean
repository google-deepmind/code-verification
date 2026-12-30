/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateBase
import ProofLib.Arm64.V5
import GeneratedLean.SpqrAtoms
import GeneratedLean.VDec.SpqrV5MergeV1StateDecomp
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# SPQR v1.6.0 `V1State` Merge Arms: ERCS & C2S jump-table arms + inline error drops (`ProtoMergeV1StateArms0`)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms0

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec MachineRegs SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  length_leBytes64 length_leBytes128
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step bupd_frame_l bupd_frame_r bupd_mono bupd_trans)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_extract_slice)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig CallSpec FnSpecAt atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId CallConv CallConvId SymId Val V4CallSpec)
open ProofLib.Arm64.V4 (Arm64AtomCalleeDesc Arm64EnvCtx Arm64Loc FrameChunksAbLayout
  aapcs64CallConv callConvToCallSig? arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidProg midAllocaRes wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_gpr aapcs64GprVals ptsToU64_to_uninit)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Generated.Spqr (
  cst8_off48Atom cst16_off0Atom cst16_off10Atom cst16_off20Atom cst16_off30Atom
  cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom
  mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom
  mergeChunkedKeysUnsampledAtom mergeChunkedKeysSampledAtom mergeChunkedHeaderSentAtom
  mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom mergeChunkedNoHeaderReceivedAtom
  mergeChunkedHeaderReceivedAtom mergeChunkedCt1SampledAtom mergeChunkedEkRecvCt1SampledAtom
  mergeChunkedCt1AcknowledgedAtom mergeChunkedCt2SampledAtom
  mergeV1StateAtom mergeV1StateJtAtom decodeVarintAtom skipFieldAtom
  dropOptInnerStateAtom dropPolyEncoderPbAtom dropChunkedHeaderSentPbAtom
  dropChunkedCt1ReceivedPbAtom dropChunkedHeaderReceivedPbAtom dropChunkedNoHeaderReceivedPbAtom
  dropChunkedEkSentCt1ReceivedPbAtom dropUnchunkedCt1SentEkReceivedPbAtom
  ProstSubCursorOwn prostSubCursorOwn_init prostDecodeErrOwn_mono
  prostErrStepPhys prostErrStepSlots decodeVarint_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6
  decodeKey_err_of_zero_tag decodeKey_ok_of_checks skipField_suffix mergeMessage_suffix
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps
  prostSubCursorOwn_finish_ok prostSubCursorOwn_forget_slice
  freeBlockNoRefundSpec prostErrFromUninitSpec prostErrPushWrapSpec
  subDecodeVarintSpec subSkipFieldSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec subMessageMergeUnifiedSpec
  SpqrProtoCodecDepsU
  loopBudgetU_init loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_exit_ok loopU_err_of_eof loopU_err_of_dk loopU_step_not_canon loopU_err_of_field
  loopU_ok_of_field
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
  err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  chunkedKUStepCanon chunkedKSStepCanon chunkedHSStepCanon chunkedCRStepCanon
  chunkedESCRStepCanon chunkedNHRStepCanon chunkedHRStepCanon chunkedCSStepCanon
  chunkedERCSStepCanon chunkedCAStepCanon chunkedC2SStepCanon v1StateStepCanon
  spqrProtoCodecDepsToU need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (v1StateCallOffs v1DropContract V1MergeDepsU
  v1_sub_need_le_u v1_sub_ok_loopU v1_sub_err_rem_u)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec v1StatePBOwn_peek_word0_spec
  chunkedKeysSampled_eq_ct1Received unchunkedCt1Sent_eq_ct1SentEkReceived
  chunkedKS_mergeMessage_vec_le chunkedHS_mergeMessage_vec_le chunkedCR_mergeMessage_vec_le
  chunkedESCR_mergeMessage_vec_le chunkedNHR_mergeMessage_vec_le chunkedHR_mergeMessage_vec_le
  chunkedCS_mergeMessage_vec_le chunkedERCS_mergeMessage_vec_le chunkedCA_mergeMessage_vec_le
  chunkedC2S_mergeMessage_vec_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk u64At ptsToQ ptsTo_eq_ptsToQ
  ptsTo_eq_ptsToQ_u64 ptsTo_56_ku uninitChunks ptsToUninit_eq_chunks)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (
  relocatable_chunkedKeysUnsampled relocatable_chunkedKeysSampled relocatable_chunkedHeaderSent
  relocatable_chunkedCt1Received relocatable_chunkedEkSentCt1Received
  relocatable_chunkedNoHeaderReceived relocatable_chunkedHeaderReceived
  relocatable_chunkedCt1Sampled relocatable_chunkedEkReceivedCt1Sampled
  relocatable_chunkedCt1Acknowledged relocatable_chunkedCt2Sampled)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (
  unchunkedEkSentCt1ReceivedCallOffs unchunkedCt1SentCallOffs
  chunkedCt1ReceivedCallOffs chunkedEkSentCt1ReceivedCallOffs
  chunkedCt1SampledCallOffs chunkedCt1AcknowledgedCallOffs
  chunkedKeysUnsampledCallOffs chunkedNoHeaderReceivedCallOffs chunkedCt2SampledCallOffs
  chunkedKeysSampledCallOffs chunkedHeaderSentCallOffs
  chunkedHeaderReceivedCallOffs chunkedEkRecvCt1SampledCallOffs)
open GeneratedLean.VDec.SpqrV5MergeV1StateDecomp (
  spqrMergeV1State_cc spqrMergeV1State_ccTable spqrMergeV1State_hints
  spqrMergeV1State_l2 spqrMergeV1State_lowerSoundWith)


attribute [local irreducible] qChunk u64At

open LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateBase (
  uninit_rejoin_off'
  v1SymAddr v1StackOf v1EnvCtx v1Prog v1Prog_lookup v1_atomVeneersLoaded
  v1ExtSound v1ProgLinked v1_call_decodeVarint v1_call_errFrom v1_call_skipField v1_call_subMerge
  matchGprList_zero_entails matchGprList_const_entails v1_calls_void_post v1_call_dropGlue v1_call_dealloc v1_call_errPush
  v1MidCtx v1PostFn v1Post V1Wp V1ErrRes v1B110Args
  v1B109Args v1B108Args v1LoopArgs v1FastArgs v1SlowArgs11 v1SlowArgs10
  v1SlowArgs7 V1ErrRem V1OkStep V1LoopCtx V1LoopIH add_bnd_v5
  uninit_split_at uninit_rejoin_at uninit_split_eq uninit_rejoin_eq uninit_rejoin_off uninit_720_for_err
  uninit_720_rejoin_err uninit_720_for_slow uninit_720_rejoin_slow uninit_48_for_err8 uninit_48_for_err10 uninit_48_for_err16
  v1_uninit_256_32_eq ptsTo_raw_to_uninit ptsTo_u64_to_uninit ptsTo_nil_intro ptsTo_56_ku_to_uninit pm_errKind_tail_ok
  pm_err_ptr_ne_zero forget_bufCursor bv64_add_const_norm bv64_ofNat_add8_sub8 v1_loopBudgetU_mono_phys v1_word0_add2_eq_iff
  v1_word0_eq_tag_isSome v1_word0_cs_sle_iff v1_tag_ge60_not_range v1_tag_cases_lt60 cap_add1_ne_zero cap_add2_ne_zero
  cap_add2_not_lt2 cap_add2_ult2_false ofNat_eq_zero_of_lt64 wp_if_split entails_unpack_void_ret entails_unpack_drop_ret
  bupd_rejoin_lr bupd_rejoin_l bupd_rejoin_r bupd_rejoin_3m bupd_rejoin_3lr bupd_rejoin_3all
  ipm_cut_eq ipm_cut_ent uninit_split_8 v1_b125_elimBupd v1_b5_elimBupd v1_progArch_symAddr
  v1_wt_ne2 v1_wt_eq2 v1_b6_ok_bupd v1_b6_ok v1_b6_err v1_b5_err
  v1_b125_err v1_b110_ok_bupd v1_b110_ok v1_b109_ok_bupd v1_b108_ok_bupd v1_b110_err_bupd
  v1_b110_err v1_b109_err_bupd v1_b109_err v1_b108_err_bupd v1_b108_err v1_drop_one_byteVec
  v1_byteVec_hdr24_to_uninit_at v1_byteVec_buf_to_uninit v1_niche_none_to_uninit_at v1_polyenc_peek_word0 v1_uc_cser_peek_word0 v1_polydec_tail_to_uninit_at
  v1_drop_escr v1_drop_hs v1_drop_cr v1_drop_ks v1_drop_nhr v1_drop_hr
  v1_niche_init_2 v1_niche_init_3 v1_niche_init_2_eq v1_niche_init_3_eq v1_sub_post_err_id v1_sub_post_ok_id
  v1_pack_ex3 v1_pack_ex3_eq v1_pack_errRes uninitQ ptsToUninit_eq_uninitQ ptsToUninit_eq_uninitQ0
  ptsToUninit_eq_uninitQ_u64 v1_hs_tag_eq)

section V1StateCore

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
  {msg : V1State} {bs : List (BitVec 8)}
  {physAvail slotsAvail : Nat} {ab : AllocaId → BitVec 64} {xs : List (BitVec 64)}

section V1LoopScope
variable (rest0 : List (BitVec 8)) (len : BitVec 64)

private theorem v1_drop_ercs (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (curM : V1State) (mSub : V1State.Chunked.EkReceivedCt1Sampled) (boxPtr : BitVec 64)
    {pa sa : Nat} {e : DecodeErr} (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 240 ∗ ChunkedEkReceivedCt1SampledPBOwn block (ab 0 + 240#64) .full mSub ∗
      |==> ptsToUninit (ab 0 + 424#64) 56 ∗ ptsToUninit (ab 0 + 480#64) 240 ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 97 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  have hlin := herr.hlin; subst hlin; have hcb := deps.calleeStackU_bounds
  have hab240 : (ab 0 + 240#64).toNat + 128 ≤ 2 ^ 64 := add_bnd_v5 (off := 240) (sz := 128) (by omega)
  have hab368 : (ab 0 + 368#64).toNat + 56 ≤ 2 ^ 64 := add_bnd_v5 (off := 368) (sz := 56) (by omega)
  have hb99 : ∀ (pa1 : Nat), pa ≤ pa1 →
      (ctx ∗ |==> ptsToUninit (ab 0) 240 ∗ |==> ptsToUninit (ab 0 + 240#64) 128 ∗
        OptPolyEncoderPBOwn block (ab 0 + 368#64) .full mSub.sendingCt1 ∗
        |==> ptsToUninit (ab 0 + 424#64) 56 ∗ ptsToUninit (ab 0 + 480#64) 240 ∗
        heap pa1 sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        .lengthDelimited xs 99 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    intro pa1 hpa1; ipm enter as [pers hctx, ha0, hu128, hpe, ha424, ha480, hh, hres]
    v1_drop_opt_niche 0 368 368#64 mSub.sendingCt1, pa1, sa, hab368, hpe, hh => hu56 pa2 hpa2; (
      ipm have hu184 consuming [hu128, hu56] by bupd_rejoin_lr (uninit_rejoin_off (ab 0) 240 128 56 (by decide))
      ipm have ha240 consuming [hu184, ha424] by bupd_rejoin_lr (uninit_rejoin_off (ab 0) 240 184 56 (by decide))
      ipm have ha720 consuming [ha0, ha240, ha480] by bupd_rejoin_3lr (uninit_720_rejoin_slow (ab 0))
      v5_ipm_apply (v1_b110_err_bupd deps rest0 len hab0 curM boxPtr (herr.mono_phys (by omega : pa ≤ pa2))))
  ipm enter as [pers hctx, ha0, hsub, ha424, ha480, hh, hres]
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn]
  ipm have [pure hbm, huc, hpe] from hyp hsub
  rw [show (ab 0 + 240#64) + 0x80#64 = ab 0 + 368#64 by rw [BitVec.add_assoc]; rfl] at *
  v1_drop_opt_niche 1 240 240#64 mSub.uc, pa, sa, hab240, huc, hh => hu128 pa1 hpa1; (
    v5_ipm_apply (hb99 pa1 hpa1))



private theorem v1_drop_c2s (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (curM : V1State) (mSub : V1State.Chunked.Ct2Sampled) (boxPtr : BitVec 64)
    {pa sa : Nat} {e : DecodeErr} (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 240 ∗ ChunkedCt2SampledPBOwn block (ab 0 + 240#64) .full mSub ∗
      |==> ptsToUninit (ab 0 + 352#64) 128 ∗ ptsToUninit (ab 0 + 480#64) 240 ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 88 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  have hlin := herr.hlin; subst hlin
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds
  have hab240 : (ab 0 + 240#64).toNat + 56 ≤ 2 ^ 64 := add_bnd_v5 (off := 240) (sz := 56) (by omega)
  have hb94 :
      (ctx ∗ |==> ptsToUninit (ab 0) 240 ∗ OptPolyEncoderPBOwn block (ab 0 + 240#64) .full mSub.sendingCt2 ∗
        |==> ptsToUninit (ab 0 + 296#64) 424 ∗ heap pa sa ∗
        V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        .lengthDelimited xs 94 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    ipm enter as [pers hctx, ha0, hpe, ha296, hh, hres]
    v1_drop_opt_niche 0 240 240#64 mSub.sendingCt2, pa, sa, hab240, hpe, hh => hu56 pa1 hpa1; (
      ipm have ha296_l consuming [ha0, hu56] by bupd_rejoin_lr (uninit_rejoin_at (ab 0) 240 56 (by decide))
      ipm have ha720 consuming [ha296_l, ha296] by bupd_rejoin_lr (uninit_rejoin_at (ab 0) 296 424 (by decide))
      v5_ipm_apply (v1_b110_err_bupd deps rest0 len hab0 curM boxPtr (herr.mono_phys hpa1)))
  ipm enter as [pers hctx, ha0, hsub, ha352, ha480, hh, hres]
  ipm have ha352_all consuming [ha352, ha480] by bupd_rejoin_l (uninit_rejoin_off (ab 0) 352 128 240 (by decide))
  dsimp only [ChunkedCt2SampledPBOwn]; ipm have [pure hbm, hpe, huc] from hyp hsub
  rw [show (ab 0 + 240#64) + 0x38#64 = ab 0 + 296#64 by rw [BitVec.add_assoc]; rfl] at *
  rcases huc_c : mSub.uc with _ | u
  · dsimp only [OptUnchunkedCt2SentPBOwn]; ipm have exists t, [pure ht, hw, htl] from hyp huc
    v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_true by simp [nicheMinus2Word])
    ipm have hu56 consuming [hw, htl] by v1_niche_none_to_uninit_at (ab 0) 296 nicheMinus2Word t 56 ht.2 (by decide) (by decide)
    ipm have ha296 consuming [hu56, ha352_all] by bupd_rejoin_lr (uninit_rejoin_off (ab 0) 296 56 368 (by decide))
    v5_ipm_apply hb94
  · dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]; ipm have [pure hbu, hauth, hep] from hyp huc
    rcases ha_c : u.auth with _ | a
    · dsimp only [OptProtoAuthenticatorOwn]; ipm have exists t, [pure ht, hw, htl] from hyp hauth
      v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_false by simp [vecNoneNicheWord])
      v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_true by simp [vecNoneNicheWord])
      ipm have hu48 consuming [hw, htl] by v1_niche_none_to_uninit_at (ab 0) 296 vecNoneNicheWord t 48 ht.2 (by decide) (by decide)
      rw [show (ab 0 + 296#64) + 0x30#64 = ab 0 + 344#64 by rw [BitVec.add_assoc]; rfl] at *
      ipm have huep consuming hep by ptsToU64_to_uninit (ab 0 + 344#64) u.epoch
      ipm have hu56 consuming [hu48, huep] by bupd_rejoin_lr (uninit_rejoin_off (ab 0) 296 48 8 (by decide))
      ipm have ha296 consuming [hu56, ha352_all] by bupd_rejoin_lr (uninit_rejoin_off (ab 0) 296 56 368 (by decide))
      v5_ipm_apply hb94
    · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; ipm have [pure hba, hct, hhmac] from hyp hauth
      rw [show (ab 0 + 296#64) + 24#64 = ab 0 + 320#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 296#64) + 0x30#64 = ab 0 + 344#64 by rw [BitVec.add_assoc]; rfl] at *
      ipm have exists c1, exists p1, [pure hcp1, hc1, hp1, hl1, hr1] consuming hct by
        v1_drop_one_byteVec (ab 0 + 296#64) a.rootKey
      ipm have exists c2, exists p2, [pure hcp2, hc2, hp2, hl2, hr2] consuming hhmac by
        v1_drop_one_byteVec (ab 0 + 320#64) a.macKey
      rw [show (ab 0 + 296#64) + 8#64 = ab 0 + 304#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 296#64) + 16#64 = ab 0 + 312#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 320#64) + 8#64 = ab 0 + 328#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 320#64) + 16#64 = ab 0 + 336#64 by rw [BitVec.add_assoc]; rfl] at *
      ipm have huep consuming hep by ptsToU64_to_uninit (ab 0 + 344#64) u.epoch
      ipm have ha344 consuming [huep, ha352_all] by bupd_rejoin_lr (uninit_rejoin_off (ab 0) 344 8 368 (by decide))
      have hb92 :
          (ctx ∗ |==> ptsToUninit (ab 0) 240 ∗ OptPolyEncoderPBOwn block (ab 0 + 240#64) .full mSub.sendingCt2 ∗
            |==> ptsToUninit (ab 0 + 296#64) 24 ∗
            ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (ab 0 + 328#64) .full p2 ∗
            ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
            (if c2 = 0 then emp else ptsTo p2 .full a.macKey ∗ ptsToUninit (p2 + BitVec.ofNat 64 a.macKey.length) (c2 - a.macKey.length) ∗ block p2 c2) ∗
            |==> ptsToUninit (ab 0 + 344#64) 376 ∗ heap pa sa ∗
            V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
          V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            .lengthDelimited xs 92 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
        ipm enter as [pers hctx, ha0, hpe, hu24, hc2, hp2, hl2, hr2, ha344, hh, hres]
        v5_ipm_do prog_steps_block
        v1_free_bv c2 p2 a.macKey, hcp2, hr2, pa, sa, hh, (
          ipm have hu24b consuming [hc2, hp2, hl2] by
            v1_byteVec_hdr24_to_uninit_at (ab 0) 320 _ p2 (BitVec.ofNat 64 a.macKey.length)
          ipm have hu48 consuming [hu24, hu24b] by bupd_rejoin_lr (uninit_rejoin_off (ab 0) 296 24 24 (by decide))
          ipm have ha296 consuming [hu48, ha344] by bupd_rejoin_lr (uninit_rejoin_off (ab 0) 296 48 376 (by decide))
          v5_ipm_apply hb94)
      v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_false by simpa using cap_add2_ne_zero hcp1.1)
      v5_ipm_do prog_steps_block; v5_ipm_do (prog_branch_false by simpa using cap_add1_ne_zero hcp1.1)
      v5_ipm_do prog_steps_block
      v1_free_bv c1 p1 a.rootKey, hcp1, hr1, pa, sa, hh, (
        ipm have hu24 consuming [hc1, hp1, hl1] by
          v1_byteVec_hdr24_to_uninit_at (ab 0) 296 _ p1 (BitVec.ofNat 64 a.rootKey.length)
        v5_ipm_apply hb92)

def_v1_tagged_arm v1_arm_ercs 9#32 0x8000000000000008#64 184 32 11 1 46 96 15 0 11 0 0 128 120 48 0 0
  V1State.Chunked.EkReceivedCt1Sampled V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon ChunkedEkReceivedCt1SampledPBOwn
  (fun (v : V1State.Chunked.EkReceivedCt1Sampled) => optEncMax v.sendingCt1) ekReceivedCt1Sampled merge_ercs_ok relocatable_chunkedEkReceivedCt1Sampled chunkedERCS_mergeMessage_vec_le v1_drop_ercs

def_v1_tagged_arm v1_arm_c2s 11#32 0x800000000000000a#64 112 104 7 0 43 87 14 0 11 1 1 56 48 48 0 0
  V1State.Chunked.Ct2Sampled V1State.Chunked.Ct2Sampled.mergeField chunkedC2SStepCanon ChunkedCt2SampledPBOwn
  (fun (v : V1State.Chunked.Ct2Sampled) => optEncMax v.sendingCt2) ct2Sampled merge_c2s_ok relocatable_chunkedCt2Sampled chunkedC2S_mergeMessage_vec_le v1_drop_c2s

end V1LoopScope
end V1StateCore

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms0
