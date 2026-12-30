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
# SPQR v1.6.0 `V1State` Merge Arms: CS & CA jump-table arms + inline PolyDec error drops (`ProtoMergeV1StateArms1`)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms1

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

private theorem v1_drop_outer_101 (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (curM : V1State) (boxPtr : BitVec 64)
    (outerCap : Nat) (outerBufPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (hcap_lt : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerCap ≠ 0 → outerBufPtr ≠ 0#64)
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗
      (if outerCap = 0 then emp else (|==> ptsToUninit outerBufPtr (outerCap * 24)) ∗ block outerBufPtr (outerCap * 24)) ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 101
      [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 outerBufPtr,
       .int .w64 (BitVec.ofNat 64 outerCap), .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 boxPtr] := by
  have hlin := herr.hlin; subst hlin
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds
  ipm enter as [pers hctx, ha720, hout, hh, hres]
  v5_ipm_do prog_steps_block
  v5_ipm_do (refine wp_if_split (fun hzr => ?_) (fun hzr => ?_))
  · have h0 : outerCap = 0 := ofNat_eq_zero_of_lt64 (by omega) (by simpa using hzr)
    subst h0; simp only [↓reduceIte]
    v5_ipm_apply (v1_b109_err_bupd deps rest0 len hab0 curM boxPtr herr)
  · have hne : outerCap ≠ 0 := fun h => by subst h; simp at hzr
    simp only [hne, ↓reduceIte]; ipm have [hou, hblk] from hyp hout
    have hcall18 := v1_call_dealloc (mcs := deps.calleeStackU) outerBufPtr (outerCap * 24) pa sa
      deps.codec.freeStack (by have := hcb.2.2.2.1 rfl; omega)
      (deps.codec.dealloc_ok rfl outerBufPtr (outerCap * 24) pa sa)
    v5_ipm_do prog_steps_block
    ipm update hou from hyp hou
    have _hne := hbuf_ne hne
    v5_ipm_do (prog_ext_call! hcall18; intro rets; apply entails_unpack_void_ret; rintro rfl; dsimp only [List.reverse_nil, List.nil_append]; prog_term)
    v5_ipm_apply (v1_b109_err_bupd deps rest0 len hab0 curM boxPtr herr)


set_option hygiene false in
set_option linter.unusedVariables false in
local macro "def_v1_polydec_drop" thmName:ident pdOff:num b55:num b56:num b57:num b58:num b59:num : command => do
  let d := Lean.mkIdent `deps
  let off8 := Lean.Syntax.mkNumLit (toString (pdOff.getNat + 8))
  let off16 := Lean.Syntax.mkNumLit (toString (pdOff.getNat + 16))
  let off24 := Lean.Syntax.mkNumLit (toString (pdOff.getNat + 24))
  let remSz := Lean.Syntax.mkNumLit (toString (720 - (pdOff.getNat + 24)))
  `(
  private theorem $thmName (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
      (curM : V1State) (dec : PolynomialDecoder) (boxPtr : BitVec 64)
      (outerCap : Nat) (outerBufPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
      (hcap_lt : outerCap * 24 < 2 ^ 63) (hlen_le : dec.pts.length ≤ outerCap)
      (hbuf_ne : outerCap ≠ 0 → outerBufPtr ≠ 0#64)
      (hbuf_bnd : outerCap ≠ 0 → outerBufPtr.toNat + outerCap * 24 ≤ 2 ^ 64)
      (herr : V1ErrRem $d msg bs physAvail slotsAvail pa sa e) :
      (ctx ∗ |==> ptsToUninit (ab 0) $off8 ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 $off8) .full outerBufPtr ∗
        ptsToU64 (ab 0 + BitVec.ofNat 64 $off16) .full (BitVec.ofNat 64 dec.pts.length) ∗
        |==> ptsToUninit (ab 0 + BitVec.ofNat 64 $off24) $remSz ∗
        (if outerCap = 0 then emp
         else SpqrByteVecSliceOwn block outerBufPtr .full dec.pts ∗
           ptsToUninit (outerBufPtr + BitVec.ofNat 64 (dec.pts.length * 24)) ((outerCap - dec.pts.length) * 24) ∗
           block outerBufPtr (outerCap * 24)) ∗
        heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        .lengthDelimited xs $b55
        [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
         .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 (BitVec.ofNat 64 outerCap),
         .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 boxPtr] := by
    have hlin := herr.hlin; subst hlin
    have hcb := ($d).calleeStackU_bounds; have hstk := ($d).codec.baseCalleeStack_bounds
    ipm enter as [pers hctx, haL, hptr, hlen, haR, hout, hh, hres]
    v5_ipm_do prog_steps_block
    ipm have hu_p consuming hptr by ptsToU64_to_uninit (ab 0 + BitVec.ofNat 64 $off8) outerBufPtr
    ipm have hu_l consuming hlen by ptsToU64_to_uninit (ab 0 + BitVec.ofNat 64 $off16) (BitVec.ofNat 64 dec.pts.length)
    ipm have haL1 consuming [haL, hu_p] by bupd_rejoin_lr (uninit_rejoin_eq (ab 0) $off8 8 $off16 (by decide) (by decide))
    ipm have haL2 consuming [haL1, hu_l] by bupd_rejoin_lr (uninit_rejoin_eq (ab 0) $off16 8 $off24 (by decide) (by decide))
    ipm have ha720 consuming [haL2, haR] by bupd_rejoin_lr (uninit_rejoin_eq (ab 0) $off24 $remSz 720 (by decide) (by decide))
    v5_ipm_do (refine wp_if_split (fun hzr_len => ?_) (fun hzr_len => ?_))
    · have hl0 : dec.pts.length = 0 := ofNat_eq_zero_of_lt64 (by omega) (by simpa using hzr_len)
      have hnil : dec.pts = [] := List.eq_nil_of_length_eq_zero hl0
      ipm have hout' consuming hout by
        (show (if outerCap = 0 then emp else SpqrByteVecSliceOwn block outerBufPtr .full dec.pts ∗
             ptsToUninit (outerBufPtr + BitVec.ofNat 64 (dec.pts.length * 24)) ((outerCap - dec.pts.length) * 24) ∗
             block outerBufPtr (outerCap * 24)) ⊢
          (if outerCap = 0 then emp else (|==> ptsToUninit outerBufPtr (outerCap * 24)) ∗ block outerBufPtr (outerCap * 24)) by
          rw [hnil]; simp only [List.length_nil, SpqrByteVecSliceOwn, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero, AtomSep.emp_sepConj]
          split
          · exact Entails.refl _
          · ipm enter as [hu, hblk]; ipm have hu_b consuming hu by AtomSep.bupd_intro _; ipm frame!)
      v5_ipm_apply (v1_drop_outer_101 $d rest0 len hab0 curM boxPtr outerCap outerBufPtr hcap_lt hbuf_ne herr)
    · have hl_pos : 0 < dec.pts.length := Nat.pos_of_ne_zero (fun h => by rw [h] at hzr_len; simp at hzr_len)
      have hcap_ne : outerCap ≠ 0 := by omega
      simp only [hcap_ne, ↓reduceIte]; ipm have [hslice, htail_u, hblk] from hyp hout
      v5_ipm_do prog_steps_block
      have hloop : ∀ (rem : List (List (BitVec 8))) (idx : Nat), 0 < rem.length → idx + rem.length = dec.pts.length →
          (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ |==> ptsToUninit outerBufPtr (idx * 24) ∗
            SpqrByteVecSliceOwn block (outerBufPtr + BitVec.ofNat 64 (idx * 24)) .full rem ∗
            ptsToUninit (outerBufPtr + BitVec.ofNat 64 (dec.pts.length * 24)) ((outerCap - dec.pts.length) * 24) ∗
            block outerBufPtr (outerCap * 24) ∗ heap pa sa ∗
            V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
          V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            .lengthDelimited xs $b58
            [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
             .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 outerBufPtr,
             .int .w64 (BitVec.ofNat 64 outerCap), .int .w64 (BitVec.ofNat 64 rem.length),
             .int .w64 (outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8)),
             .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 boxPtr] := by
        intro rem; induction rem with
        | nil => intro _ hpos; simp at hpos
        | cons v vs ih =>
          intro idx _ hsum; simp only [List.length_cons] at hsum
          have hsub8_nat : outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8) + 0xfffffffffffffff8#64 =
              outerBufPtr + BitVec.ofNat 64 (idx * 24) := bv64_ofNat_add8_sub8 outerBufPtr (idx * 24)
          have hadd24 : (outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8)) + 24#64 =
              outerBufPtr + BitVec.ofNat 64 ((idx + 1) * 24 + 8) := by
            rw [BitVec.add_assoc]; refine congrArg (outerBufPtr + ·) (BitVec.eq_of_toNat_eq ?_)
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hstep_addr : (outerBufPtr + BitVec.ofNat 64 (idx * 24)) + 24#64 = outerBufPtr + BitVec.ofNat 64 ((idx + 1) * 24) := by
            rw [BitVec.add_assoc]; refine congrArg (outerBufPtr + ·) (BitVec.eq_of_toNat_eq ?_)
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hsub1 : BitVec.ofNat 64 (vs.length + 1) - 1#64 = BitVec.ofNat 64 vs.length := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          have hb57 :
              (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ |==> ptsToUninit outerBufPtr ((idx + 1) * 24) ∗
                SpqrByteVecSliceOwn block (outerBufPtr + BitVec.ofNat 64 ((idx + 1) * 24)) .full vs ∗
                ptsToUninit (outerBufPtr + BitVec.ofNat 64 (dec.pts.length * 24)) ((outerCap - dec.pts.length) * 24) ∗
                block outerBufPtr (outerCap * 24) ∗ heap pa sa ∗
                V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
              V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                .lengthDelimited xs $b57
                [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
                 .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 outerBufPtr,
                 .int .w64 (BitVec.ofNat 64 outerCap), .int .w64 (BitVec.ofNat 64 (vs.length + 1)),
                 .int .w64 (outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8)),
                 .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 boxPtr] := by
            ipm enter as [pers hctx, ha720, hpre, hvs, htail_u, hblk, hh, hres]
            v5_ipm_do prog_steps_block
            v5_ipm_do (refine wp_if_split (fun hdone => ?_) (fun hdone => ?_))
            · have hvs0 : vs.length = 0 := by
                have h2 := congrArg BitVec.toNat (show BitVec.ofNat 64 (vs.length + 1) = 1#64 by simpa using hdone)
                simp only [BitVec.toNat_ofNat] at h2; omega
              have hnil : vs = [] := List.eq_nil_of_length_eq_zero hvs0
              subst hnil; dsimp only [SpqrByteVecSliceOwn]
              have hidx_eq : idx + 1 = dec.pts.length := by simp at hsum; omega
              rw [hidx_eq]
              have hm := ptsToUninit_merge_step (base := outerBufPtr) (m := dec.pts.length * 24)
                (n := (outerCap - dec.pts.length) * 24) (by rw [← Nat.add_mul, Nat.add_sub_of_le hlen_le]; omega)
              rw [← Nat.add_mul, Nat.add_sub_of_le hlen_le] at hm
              ipm have hou_all consuming [hpre, htail_u] by bupd_rejoin_l (Entails.of_eq hm)
              v5_ipm_apply (v1_drop_outer_101 $d rest0 len hab0 curM boxPtr outerCap outerBufPtr hcap_lt hbuf_ne herr)
              try (simp only [hcap_ne, ↓reduceIte]; ipm frame!)
            · have hvs_pos : 0 < vs.length := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hdone; simp at hdone
              rw [hsub1, hadd24]; v5_ipm_apply (ih (idx + 1) hvs_pos (by omega))
          ipm enter as [pers hctx, ha720, hpre, hslice, htail_u, hblk, hh, hres]
          dsimp only [SpqrByteVecSliceOwn]; ipm have [hv, hvs] from hyp hslice; rw [hstep_addr] at *
          ipm have exists ecap, exists eptr, [pure hecp, hecap, heptr, helen, herest] consuming hv by
            v1_drop_one_byteVec (outerBufPtr + BitVec.ofNat 64 (idx * 24)) v
          ipm have hecap' consuming hecap by
            Entails.of_eq (congrArg (fun a => ptsToU64 a .full (BitVec.ofNat 64 ecap)) hsub8_nat.symm)
          v5_ipm_do prog_steps_block
          ipm have hecap consuming hecap' by
            Entails.of_eq (congrArg (fun a => ptsToU64 a .full (BitVec.ofNat 64 ecap)) hsub8_nat)
          have hptr8 : (outerBufPtr + BitVec.ofNat 64 (idx * 24)) + 8#64 = outerBufPtr + BitVec.ofNat 64 (idx * 24 + 8) :=
            bv64_add_const_norm outerBufPtr (idx * 24) 8
          have hlen16 : (outerBufPtr + BitVec.ofNat 64 (idx * 24)) + 16#64 = outerBufPtr + BitVec.ofNat 64 (idx * 24 + 16) :=
            bv64_add_const_norm outerBufPtr (idx * 24) 16
          rw [hptr8, hlen16] at *
          clear hsub8_nat hadd24 hstep_addr hsub1 hptr8 hlen16
          v1_free_bv ecap eptr v, hecp, herest, pa, sa, hh, (
            ipm have hu24 consuming [hecap, heptr, helen] by
              v1_byteVec_hdr24_to_uninit_at outerBufPtr (idx * 24) _ eptr (BitVec.ofNat 64 v.length)
            have hm := ptsToUninit_merge_step (base := outerBufPtr) (m := idx * 24) (n := 24) (by omega)
            rw [show idx * 24 + 24 = (idx + 1) * 24 by omega] at hm
            ipm have hpre' consuming [hpre, hu24] by bupd_rejoin_lr (Entails.of_eq hm)
            v5_ipm_apply hb57)
      have h0 : outerBufPtr + BitVec.ofNat 64 (0 * 24) = outerBufPtr := by simp
      have h8 : outerBufPtr + BitVec.ofNat 64 (0 * 24 + 8) = outerBufPtr + 8#64 := by simp
      have hloop0 := hloop dec.pts 0 hl_pos (by omega)
      rw [h0, h8, Nat.zero_mul, AtomSep.ptsToUninit_zero] at hloop0
      ipm have hemp_b by AtomSep.bupd_intro emp
      v5_ipm_apply hloop0
  )

def_v1_polydec_drop v1_drop_polydec_ca 368 55 56 57 58 59
def_v1_polydec_drop v1_drop_polydec_cs 424 70 71 72 73 74

private theorem v1_drop_ca (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (curM : V1State) (mSub : V1State.Chunked.Ct1Acknowledged) (boxPtr : BitVec 64)
    {pa sa : Nat} {e : DecodeErr} (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 240 ∗ ChunkedCt1AcknowledgedPBOwn block (ab 0 + 240#64) .full mSub ∗
      |==> ptsToUninit (ab 0 + 408#64) 72 ∗ ptsToUninit (ab 0 + 480#64) 240 ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 52 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  have hlin := herr.hlin; subst hlin; have hcb := deps.calleeStackU_bounds
  have hab240 : (ab 0 + 240#64).toNat + 128 ≤ 2 ^ 64 := add_bnd_v5 (off := 240) (sz := 128) (by omega)
  have hb54 : ∀ (pa1 : Nat), pa ≤ pa1 →
      (ctx ∗ |==> ptsToUninit (ab 0) 368 ∗ OptPolyDecoderPBOwn block (ab 0 + 368#64) .full mSub.receivingEk ∗
        |==> ptsToUninit (ab 0 + 408#64) 312 ∗ heap pa1 sa ∗
        V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        .lengthDelimited xs 54 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    intro pa1 hpa1; ipm enter as [pers hctx, ha368, hpd, ha408, hh, hres]
    v1_drop_opt_pd 368 368#64 376 392 408 312 v1_drop_polydec_ca mSub.receivingEk, hpa1, ha368, hpd, ha408
  ipm enter as [pers hctx, ha0, hsub, ha408, ha480, hh, hres]
  ipm have ha408_all consuming [ha408, ha480] by bupd_rejoin_l (uninit_rejoin_off (ab 0) 408 72 240 (by decide))
  dsimp only [ChunkedCt1AcknowledgedPBOwn]; ipm have [pure hbm, huc, hpd] from hyp hsub
  rw [show (ab 0 + 240#64) + 0x80#64 = ab 0 + 368#64 by rw [BitVec.add_assoc]; rfl] at *
  v1_drop_opt_niche 2 240 240#64 mSub.uc, pa, sa, hab240, huc, hh => hu128 pa1 hpa1; (
    ipm have ha368 consuming [ha0, hu128] by bupd_rejoin_lr (uninit_rejoin_at (ab 0) 240 128 (by decide))
    v5_ipm_apply (hb54 pa1 hpa1))

private theorem v1_drop_cs (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (curM : V1State) (mSub : V1State.Chunked.Ct1Sampled) (boxPtr : BitVec 64)
    {pa sa : Nat} {e : DecodeErr} (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 240 ∗ ChunkedCt1SampledPBOwn block (ab 0 + 240#64) .full mSub ∗
      |==> ptsToUninit (ab 0 + 464#64) 256 ∗ heap pa sa ∗
      V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 65 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  have hlin := herr.hlin; subst hlin; have hcb := deps.calleeStackU_bounds
  have hab240 : (ab 0 + 240#64).toNat + 128 ≤ 2 ^ 64 := add_bnd_v5 (off := 240) (sz := 128) (by omega)
  have hab368 : (ab 0 + 368#64).toNat + 56 ≤ 2 ^ 64 := add_bnd_v5 (off := 368) (sz := 56) (by omega)
  have hb69 : ∀ (pa2 : Nat), pa ≤ pa2 →
      (ctx ∗ |==> ptsToUninit (ab 0) 424 ∗ OptPolyDecoderPBOwn block (ab 0 + 424#64) .full mSub.receivingEk ∗
        |==> ptsToUninit (ab 0 + 464#64) 256 ∗ heap pa2 sa ∗
        V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        .lengthDelimited xs 69 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    intro pa2 hpa2; ipm enter as [pers hctx, ha424, hpd, ha464, hh, hres]
    v1_drop_opt_pd 424 424#64 432 448 464 256 v1_drop_polydec_cs mSub.receivingEk, hpa2, ha424, hpd, ha464
  have hb67 : ∀ (pa1 : Nat), pa ≤ pa1 →
      (ctx ∗ |==> ptsToUninit (ab 0) 368 ∗ OptPolyEncoderPBOwn block (ab 0 + 368#64) .full mSub.sendingCt1 ∗
        OptPolyDecoderPBOwn block (ab 0 + 424#64) .full mSub.receivingEk ∗ |==> ptsToUninit (ab 0 + 464#64) 256 ∗
        heap pa1 sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        .lengthDelimited xs 67 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
    intro pa1 hpa1; ipm enter as [pers hctx, ha368, hpe, hpd, ha464, hh, hres]
    v1_drop_opt_niche 0 368 368#64 mSub.sendingCt1, pa1, sa, hab368, hpe, hh => hu56 pa2 hpa2; (
      ipm have ha424 consuming [ha368, hu56] by bupd_rejoin_lr (uninit_rejoin_at (ab 0) 368 56 (by decide))
      v5_ipm_apply (hb69 pa2 (by omega)))
  ipm enter as [pers hctx, ha0, hsub, ha464, hh, hres]
  dsimp only [ChunkedCt1SampledPBOwn]; ipm have [pure hbm, huc, hpe, hpd] from hyp hsub
  rw [show (ab 0 + 240#64) + 0x80#64 = ab 0 + 368#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 240#64) + 0xb8#64 = ab 0 + 424#64 by rw [BitVec.add_assoc]; rfl] at *
  v1_drop_opt_niche 2 240 240#64 mSub.uc, pa, sa, hab240, huc, hh => hu128 pa1 hpa1; (
    ipm have ha368 consuming [ha0, hu128] by bupd_rejoin_lr (uninit_rejoin_at (ab 0) 240 128 (by decide))
    v5_ipm_apply (hb67 pa1 hpa1))

private theorem v1_arm_cs_b106_ok (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (curM : V1State) (cur rest' : List (BitVec 8)) (v' : V1State.Chunked.Ct1Sampled) (pa' sa' : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur { curM with innerState := some (.ct1Sampled v') } rest' pa' sa')
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur)
    (raw : List (BitVec 8)) (H : SepProp)
    (hraw : raw.length = 224 ∧ ∀ dst, dst.toNat + 224 ≤ 2 ^ 64 → (ptsTo dst .full raw ∗ H) ⊢ ChunkedCt1SampledPBOwn block dst .full v') :
    (ctx ∗ ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full raw ∗ H ∗
      |==> ptsToUninit (ab 0 + 240#64) 240 ∗ ptsToUninit (ab 0 + 480#64) 240 ∗
      V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa') ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 106 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr 0#64 rest0 len) := by
  have hcb := deps.calleeStackU_bounds
  have hcall20 := v1_call_dropGlue (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
    (heap := heap) 20 msgPtr 224 (V1StatePBOwn block msgPtr .full curM) pa' sa' deps.dropInnerStack
    hcb.2.1 (by decide) (deps.drop_opt_inner_ok msgPtr curM pa' sa')
  ipm enter as [pers hctx, ha16, hraw_p, hH, ha240', ha480, hm, hcur', hd', hh']
  ipm have hq_src consuming hraw_p by Entails.of_eq (ptsTo_eq_ptsToQ (ab 0 + 16#64) raw 14 (by decide) hraw.1)
  v1_unpack_ptsToQ hq_src 14
  ipm have [hr_dst, hr_rem] consuming ha480 by Entails.of_eq (uninit_split_eq (ab 0 + 480#64) 224 16 240 (by decide) (by decide))
  ipm have hr_dst_q consuming hr_dst by Entails.of_eq (ptsToUninit_eq_uninitQ0 (ab 0 + 480#64) 14 (by decide))
  v1_unpack_uninitQ hr_dst_q 14
  v5_ipm_do prog_steps_block
  v1_fold_raw_uninit (ab 0 + 16#64), raw, 14, 0, hraw.1 as hu_src
  ipm have ha0' consuming [ha16, hu_src] by bupd_rejoin_r (uninit_rejoin_at (ab 0) 16 224 (by decide))
  v5_ipm_do (
    prog_ext_call! hcall20
    intro rets; apply entails_unpack_drop_ret; rintro rfl pa2 hpa2
    dsimp only [List.reverse_nil, List.nil_append])
  ipm have hm_dst_q by Entails.of_eq (ptsToUninit_eq_uninitQ0 msgPtr 14 (by decide))
  v1_unpack_uninitQ hm_dst_q 14
  v5_ipm_do prog_steps_block
  v1_fold_raw_uninit (ab 0 + 480#64), raw, 14, 0, hraw.1 as hu_rl
  ipm have ha480' consuming [hu_rl, hr_rem] by bupd_rejoin_l (uninit_rejoin_off (ab 0) 480 224 16 (by decide))
  ipm have ha720' consuming [ha0', ha240', ha480'] by bupd_rejoin_3all (uninit_720_rejoin_slow (ab 0))
  v1_fold_raw_eq msgPtr, raw, 14, 0, hraw.1 as hraw_m
  ipm have hm_fin consuming [hraw_m, hH] by
    (show (ptsTo msgPtr .full raw ∗ H) ⊢ V1StatePBOwn block msgPtr .full { curM with innerState := some (.ct1Sampled v') } from hraw.2 msgPtr hb_msg)
  v5_ipm_apply (v1_b109_ok_bupd deps rest0 len cur rest' { curM with innerState := some (.ct1Sampled v') } pa2 sa' (hok.mono_phys hpa2) hih)

def_v1_tagged_arm v1_arm_cs 8#32 0x8000000000000007#64 224 0 14 0 31 64 10 0 10 0 2 128 120 48 184 32
  V1State.Chunked.Ct1Sampled V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon ChunkedCt1SampledPBOwn
  (fun (v : V1State.Chunked.Ct1Sampled) => Nat.max (optEncMax v.sendingCt1) (optDecMax v.receivingEk)) ct1Sampled merge_cs_ok relocatable_chunkedCt1Sampled chunkedCS_mergeMessage_vec_le v1_drop_cs

def_v1_tagged_arm v1_arm_ca 10#32 0x8000000000000009#64 168 48 10 1 22 51 7 0 10 0 0 128 120 32 0 0
  V1State.Chunked.Ct1Acknowledged V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon ChunkedCt1AcknowledgedPBOwn
  (fun (v : V1State.Chunked.Ct1Acknowledged) => optDecMax v.receivingEk) ct1Acknowledged merge_ca_ok relocatable_chunkedCt1Acknowledged chunkedCA_mergeMessage_vec_le v1_drop_ca

end V1LoopScope
end V1StateCore

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms1
