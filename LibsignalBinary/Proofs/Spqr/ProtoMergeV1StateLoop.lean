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
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateBase
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms0
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms1
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms2
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms3
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# SPQR v1.6.0 `V1State` Merge Main Loop & `V1MergeDepsU` Top Proof (`ProtoMergeV1StateLoop`)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateLoop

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
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms0 (v1_arm_ercs v1_arm_c2s)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms1 (v1_arm_cs v1_arm_ca)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms2 (v1_arm_ks v1_arm_hs v1_arm_cr)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms3 (v1_arm_escr v1_arm_nhr v1_arm_hr v1_arm_ku)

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

/-! ## 5. Main Loop (`B9..B15`, `B8` `skip_field`), Entry (`B0..B4`, `B7`), & Top-Level `AbiCallOk` -/

private theorem v1_jt_byte (pl : LinkPlacement) (off : Nat) (b : BitVec 8)
    (hsub : off + 1 ≤ mergeV1StateJtAtom.size)
    (hb : (mergeV1StateJtAtom.bytes.drop off).take 1 = [b]) :
    RODataAtomLoaded mergeV1StateJtAtom pl ⊢
      ptsTo (pl.atomAddr mergeV1StateJtAtom.id + BitVec.ofNat 64 off) .discarded [b] := by
  rw [← hb]; exact roDataAtomLoaded_extract_slice hsub rfl (by decide)

private theorem v1_dv_post_err_id {P : Nat → Nat → SepProp} :
    (∃ₛ pa sa : Nat, P pa sa) ⊢ (∃ₛ pa sa : Nat, P pa sa) :=
  Entails.refl _

private theorem v1_dv_post_ok_id {p : Prop} {P : SepProp} :
    (⌜p⌝ ∗ P) ⊢ (⌜p⌝ ∗ P) :=
  Entails.refl _

private theorem v1_subcur_peek (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ⊢
      ptsTo bufPtrPtr .full (leBytes64 slicePtr) ∗
      ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗
      ((ptsTo bufPtrPtr .full (leBytes64 slicePtr) ∗
        ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))) -∗
       ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur) := by
  unfold ProstSubCursorOwn ProstBufCursorOwn AtomSep.ptsToU64
  ipm enter as [pure h1, [pure h2, hbp, hsp0, hsp8]]
  ipm goal split left [hbp]; · ipm goal exact hbp
  ipm goal split left [hsp8]; · ipm goal exact hsp8
  ipm intro [hbp', hsp8']
  ipm goal split; · exact h1
  ipm goal split; · exact h2
  ipm frame!

private theorem v1_subcur_repack {A B C : SepProp} :
    (A ∗ B ∗ ((A ∗ B) -∗ C)) ⊢ C := by
  ipm enter as [ha, hb, hw]
  ipm goal apply hyp hw
  ipm frame!

private theorem v1_pers_elim_l {A B : SepProp} : (A ∗ B) ⊢ A := by
  ipm enter as [ha, _]; ipm goal exact ha

set_option hygiene false in
local macro "v1_jt_arm" off:num jtByte:term:max armThm:ident : tactic => do
  let zeroSimp ← if off.getNat == 0 then `(tactic| simp only [BitVec.add_zero]) else `(tactic| skip)
  let clearJt ← if off.getNat == 0 then
      `(tactic| ipm have pers hjt_p by Entails.refl (ptsTo (pl.atomAddr mergeV1StateJtAtom.id) .discarded [$jtByte]))
    else
      `(tactic| ipm have pers hjt_p by Entails.refl (ptsTo (pl.atomAddr mergeV1StateJtAtom.id + BitVec.ofNat 64 $off) .discarded [$jtByte]))
  `(tactic| (
    ipm have hjt borrowing hctx by Entails.trans deps.h_ro_jt (v1_jt_byte pl $off $jtByte (by decide) (by decide))
    rw [ht] at hctxL ⊢; rw [hwt_val]
    $zeroSimp:tactic
    v5_ipm_do prog_steps_block
    try (simp only [BitVec.add_assoc, BitVec.reduceAdd, beq_self_eq_true]; v5_ipm_do prog_steps_block)
    $clearJt:tactic
    ipm have hw0 consuming hw0_r by
      (show ptsTo msgPtr .full (leBytes64 word0) ⊢ ptsToU64 msgPtr .full word0 from Entails.refl _)
    ipm have hm consuming [hw0, hR0] by hpk.2.2
    v5_ipm_apply ($armThm deps rest0 len curM cur rest wt_f word0 curPhys curSlots hctxL hpk.2.1 hih)))

private theorem v1_loop_jt (curM : V1State) (cur rest : List (BitVec 8)) (keyVal : BitVec 64)
    (wt_f : WireType) (curPhys curSlots : Nat)
    (hhi_eq : keyVal >>> 32 = 0#64) (htag_ne0 : keyVal.truncate 32 >>> 3 ≠ 0#32)
    (hlt60 : ¬ (96#64 ≤ keyVal)) (hwt_val : keyVal &&& 7#64 = wt_f.toU32.setWidth 64)
    (hctxL : V1LoopCtx deps msg bs rest0 len physAvail slotsAvail ab curM cur rest (keyVal.truncate 32 >>> 3) wt_f curPhys curSlots)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur) :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 15
      [.int .w64 (keyVal &&& 7#64), .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)),
       .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
       .int .w64 0x8000000000000000#64, .int .w64 vecNoneNicheWord,
       .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 (ab 0 + 240#64),
       .int .w64 nicheMinus2Word] := by
  have hcases := v1_tag_cases_lt60 hhi_eq htag_ne0 hlt60
  ipm enter as [pers hctx, ha720, hm, hcur, hdata, hh]
  ipm have exists word0, exists Rest0, [pure hpk, hw0, hR0] consuming hm by v1StatePBOwn_peek_word0_spec block msgPtr curM
  ipm have hw0_r consuming hw0 by (show ptsToU64 msgPtr .full word0 ⊢ ptsTo msgPtr .full (leBytes64 word0) from Entails.refl _)
  rcases hcases with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  · v1_jt_arm 0 0x00#8 v1_arm_ku
  · v1_jt_arm 1 0x42#8 v1_arm_ks
  · v1_jt_arm 2 0x20#8 v1_arm_hs
  · v1_jt_arm 3 0x2c#8 v1_arm_cr
  · v1_jt_arm 4 0x09#8 v1_arm_escr
  · v1_jt_arm 5 0x4c#8 v1_arm_nhr
  · v1_jt_arm 6 0x58#8 v1_arm_hr
  · v1_jt_arm 7 0x36#8 v1_arm_cs
  · v1_jt_arm 8 0x70#8 v1_arm_ercs
  · v1_jt_arm 9 0x14#8 v1_arm_ca
  · v1_jt_arm 10 0x64#8 v1_arm_c2s

private theorem v1_loop (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (curM : V1State) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
    (hfuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ rest0.length)
    (hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hloop_eq : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99)
    (hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
      deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
      curM cur (rest0.length - len.toNat) 99 curPhys curSlots) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 9 (v1LoopArgs pl ab msgPtr bufPtrPtr slicePtr rest0 len) := by
  have hmax_lt := deps.codec.h_maxWireLen_lt; have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds
  revert curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb
  refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb => ?_
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  have hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur :=
    fun nm nc np ns hok => ih nc.length (by have := hok.hlt; omega) nm nc np ns (Nat.le_refl _) hok.hle hok.hvec hok.hloop hok.hb
  ipm enter as [pers hctx, ha720, hm, hcur, hdata, hh]
  ipm have [hbp_r, hsp8_r, hcur_back] consuming hcur by v1_subcur_peek bufPtrPtr slicePtr dataPtr bs cur
  v5_ipm_do prog_steps_block
  ipm have hcur consuming [hbp_r, hsp8_r, hcur_back] by v1_subcur_repack
  v5_ipm_do (refine wp_if_split (fun hle_b => ?_) (fun hle_b => ?_))
  · have hle : cur.length ≤ rest0.length - len.toNat := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64,
        Nat.mod_eq_of_lt hlim_lt64] at hle_b
      exact hle_b
    v5_ipm_do prog_steps_block
    v5_ipm_do (refine wp_if_split (fun heq_b => ?_) (fun heq_b => ?_))
    · have heq_lim : cur.length = rest0.length - len.toNat := by
        simp only [beq_iff_eq] at heq_b
        have h1 := congrArg BitVec.toNat heq_b
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at h1
        exact h1
      obtain ⟨hmm, hpa', hsa'⟩ := loopU_exit_ok protoPrefixStep_v1State_mergeField hdv0 hlen_le heq_lim hloop_eq hb
      have ⟨_, hr0_sub⟩ := decodeVarint_suffix hdv0
      ipm have [pure hfin, hbuf] consuming hcur by
        prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim
      rw [← hfin] at hmm ⊢
      v5_ipm_do prog_steps_block
      v5_ipm_apply (v1_b6_ok_bupd deps hab0 curM cur curPhys curSlots hmm hpa' hsa')
    · have hne_lim : cur.length ≠ rest0.length - len.toNat := by
        intro h; rw [h] at heq_b; simp at heq_b
      obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ :=
        loopU_err_of_eof protoPrefixStep_v1State_mergeField hdv0 hlen_le hle hne_lim hloop_eq hb
      subst hlin
      v5_ipm_do prog_steps_block
      have := v1_b5_elimBupd deps (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
        (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail)
        (slotsAvail := slotsAvail) (ab := ab) (wt := .lengthDelimited) (xs := xs)
        (args := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 8)])
      ipm update ha720 from hyp ha720
      ipm update [hbp', hsp'] consuming hcur by prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs cur
      ipm have [ha0, ha48, ha288] consuming ha720 by Entails.of_eq (uninit_720_for_err (ab 0))
      ipm have [ha8, ha40] consuming ha48 by Entails.of_eq (uninit_48_for_err8 (ab 0 + 240#64))
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ipm have htail0 by ptsTo_nil_intro (ab 0 + 248#64)
      v5_ipm_apply (v1_b5_err deps rfl .lengthDelimited curM 8 (by decide) [] (by simp) curPhys curSlots e hab0 hmm
        (by omega) (by omega)
        (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
        (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega))
  · have hgt : rest0.length - len.toNat < cur.length := by
      simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64,
        Nat.mod_eq_of_lt hlim_lt64] at hle_b
      omega
    have ⟨hp_dv, hs_dv⟩ := loopBudgetU_varint_le deps.codec hgt hb
    have hdv_ok_or_lin := loopBudgetU_decode_varint_ok_or_lin hgt hb
    have hcall0 := v1_call_decodeVarint (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
      bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.codec.varintPhys deps.codec.varintSlots
      deps.codec.varintStack hcb.2.2.1
      (sub_decode_varint_u_ok deps.codec bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok_or_lin)
    v5_ipm_do prog_steps_block
    ipm update ha720 from hyp ha720
    v5_ipm_do (prog_ext_call! hcall0 => (ret0, ret1))
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only
      ipm have exists pa', exists sa', [pure hpe, hb', hs', hd', herr, hh'] by v1_dv_post_err_id
      obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
        (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      subst hlin
      v5_ipm_do prog_steps_block
      v5_ipm_do (prog_branch_true by simp [hpe.1])
      v5_ipm_apply (v1_b6_err deps hab0 rfl .lengthDelimited curM ret1 0 (by decide) pa' sa' e hmm
        (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
        (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega))
    · dsimp only
      ipm have [pure hpok, hcur, hdata, hh] by v1_dv_post_ok_id
      have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
      v5_ipm_do prog_steps_block
      v5_ipm_do (prog_branch_false by simp [hpok.1])
      rw [hpok.2]
      v5_ipm_do prog_steps_block
      v5_ipm_do (refine wp_if_split (fun hhi => ?_) (fun hhi => ?_))
      · have hhi_ne : keyVal >>> 32 ≠ 0#64 := by simpa using hhi
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
          (by simp [decodeKey_err_of_hi32 hdv_k hhi_ne]) hloop_eq hb
        subst hlin
        ipm have [ha0, ha48, ha288] consuming ha720 by Entails.of_eq (uninit_720_for_err (ab 0))
        ipm have [ha8, ha8b, ha32] consuming ha48 by Entails.of_eq (uninit_48_for_err16 (ab 0 + 240#64))
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        v5_ipm_do prog_steps_block
        have := v1_b5_elimBupd deps (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
          (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail)
          (slotsAvail := slotsAvail) (ab := ab) (wt := .lengthDelimited) (xs := xs)
          (args := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 4)])
        ipm update [hbp', hsp'] consuming hcur by prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest
        dsimp only [ProofLib.V4.Val.encodeLE]
        ipm have ha32' consuming ha32 by Entails.of_eq (v1_uninit_256_32_eq (ab 0) keyVal)
        v5_ipm_apply (v1_b5_err deps rfl .lengthDelimited curM 4 (by decide) (leBytes64 keyVal) (by simp) curPhys curSlots e hab0 hmm
          (by omega) (by omega)
          (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
          (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi
        v5_ipm_do prog_steps_block
        v5_ipm_do (refine wp_if_split (fun hwt6 => ?_) (fun hwt6 => ?_))
        · have hwt_ge : 6 ≤ (keyVal &&& 7#64).toNat := by
            simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hwt6
            exact hwt6
          obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
            (by simp [decodeKey_err_of_wt_ge6 hdv_k hhi_eq (by omega)]) hloop_eq hb
          subst hlin
          ipm have [ha0, ha48, ha288] consuming ha720 by Entails.of_eq (uninit_720_for_err (ab 0))
          ipm have [ha8, ha8b, ha32] consuming ha48 by Entails.of_eq (uninit_48_for_err16 (ab 0 + 240#64))
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          v5_ipm_do prog_steps_block
          have := v1_b5_elimBupd deps (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
            (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail)
            (slotsAvail := slotsAvail) (ab := ab) (wt := .lengthDelimited) (xs := xs)
            (args := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 3)])
          ipm update [hbp', hsp'] consuming hcur by prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest
          dsimp only [ProofLib.V4.Val.encodeLE]
          ipm have ha32' consuming ha32 by Entails.of_eq (v1_uninit_256_32_eq (ab 0) (keyVal &&& 7#64))
          v5_ipm_apply (v1_b5_err deps rfl .lengthDelimited curM 3 (by decide) (leBytes64 (keyVal &&& 7#64)) (by simp) curPhys curSlots e hab0 hmm
            (by omega) (by omega)
            (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
            (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
            simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hwt6
            omega
          v5_ipm_do prog_steps_block
          v5_ipm_do (refine wp_if_split (fun htag0 => ?_) (fun htag0 => ?_))
          · have htag_eq0 : keyVal.truncate 32 >>> 3 = 0#32 := by simpa using htag0
            obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt
              (by simp [decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt htag_eq0]) hloop_eq hb
            subst hlin
            v5_ipm_do prog_steps_block
            have := v1_b5_elimBupd deps (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
              (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail)
              (slotsAvail := slotsAvail) (ab := ab) (wt := .lengthDelimited) (xs := xs)
              (args := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 5)])
            ipm update [hbp', hsp'] consuming hcur by prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest
            ipm have [ha0, ha48, ha288] consuming ha720 by Entails.of_eq (uninit_720_for_err (ab 0))
            ipm have [ha8, ha40] consuming ha48 by Entails.of_eq (uninit_48_for_err8 (ab 0 + 240#64))
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            ipm have htail0 by ptsTo_nil_intro (ab 0 + 248#64)
            v5_ipm_apply (v1_b5_err deps rfl .lengthDelimited curM 5 (by decide) [] (by simp) curPhys curSlots e hab0 hmm
              (by omega) (by omega)
              (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
              (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega))
          · have htag_ne0 : keyVal.truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0
            obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            v5_ipm_do prog_steps_block
            v5_ipm_do (refine wp_if_split (fun hge60 => ?_) (fun hge60 => ?_))
            · have hge : 96#64 ≤ keyVal := by
                simp only [BitVec.ule, decide_eq_true_eq] at hge60
                exact BitVec.le_def.mpr hge60
              have hnot_rng := v1_tag_ge60_not_range hhi_eq hge
              have hsc_none : v1StateStepCanon () curM (keyVal.truncate 32 >>> 3) wt_f rest = none := by
                unfold v1StateStepCanon
                have h12 : ¬ (keyVal.truncate 32 >>> 3 ≤ 11#32) := by bv_omega
                have hne : ∀ k : BitVec 32, k ≤ 11#32 → (keyVal.truncate 32 >>> 3 == k) = false := fun k hk =>
                  beq_false_of_ne (fun h => h12 (h ▸ hk))
                simp [hne 1#32 (by decide), hne 2#32 (by decide), hne 3#32 (by decide), hne 4#32 (by decide),
                  hne 5#32 (by decide), hne 6#32 (by decide), hne 7#32 (by decide), hne 8#32 (by decide),
                  hne 9#32 (by decide), hne 10#32 (by decide), hne 11#32 (by decide)]
              have hlin := loopU_step_not_canon hgt hdk hsc_none hb; subst hlin
              have ⟨hp_sk, hs_sk⟩ := loopBudgetU_has_step_lin hgt rfl hb
              have hcall3 := v1_call_skipField (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
                wt_f (keyVal.truncate 32 >>> 3) 99 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots
                deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack
                (by have := hcb.2.2.2.1 rfl; omega)
                (sub_skip_field_u_ok deps.codec rfl wt_f (keyVal.truncate 32 >>> 3) 99 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega))
              v5_ipm_do prog_steps_block
              v5_ipm_do (prog_ext_call! hcall3 => retSk)
              · exact ⟨hwt_tr8.symm, by bv_omega, rfl, rfl, by decide, by omega, by omega⟩
              rcases hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 99 with esk | rest_sk
              · dsimp only
                ipm have exists pa', exists sa', [pure hpe, hb', hs', hd', herr, hh'] by v1_dv_post_err_id
                ipm have [pure hne0, herr] consuming herr by pm_err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)
                obtain ⟨_, e, hmm, hpa_rem, hsa_rem⟩ := loopU_err_of_field protoPrefixStep_v1State_mergeField hdv0 hlen_le hgt hdk
                  (show V1State.mergeField curM (keyVal.truncate 32 >>> 3) wt_f rest 99 = .error esk by
                    unfold V1State.mergeField; simp [hnot_rng, hsk, Bind.bind, Except.bind]) hloop_eq hb
                v5_ipm_do prog_steps_block
                v5_ipm_do (prog_branch_true by simpa using hne0)
                v5_ipm_apply (v1_b6_err deps hab0 rfl .lengthDelimited curM retSk 0 (by decide) pa' sa' e hmm
                  (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
                  (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; omega))
              · dsimp only
                ipm have [pure hpok_sk, hcur, hdata, hh] by v1_dv_post_ok_id
                have ⟨hlt_sk, _⟩ := skipField_suffix hsk
                have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_v1State_mergeField hgt hdk
                  (nextM := curM) (rest' := rest_sk)
                  (show V1State.mergeField curM (keyVal.truncate 32 >>> 3) wt_f rest 99 = .ok (curM, rest_sk) by
                    unfold V1State.mergeField; simp [hnot_rng, hsk, Bind.bind, Except.bind])
                  (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
                  (fun (h : BudgetMode.linear = .canon) => nomatch h) (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
                simp only [Nat.sub_zero] at hb'
                v5_ipm_do prog_steps_block
                v5_ipm_do (prog_branch_false by simp [hpok_sk])
                ipm have ha720_b consuming ha720 by AtomSep.bupd_intro (ptsToUninit (ab 0) 720)
                v5_ipm_apply (hih curM rest_sk curPhys curSlots ⟨by omega, by omega, by omega, hloop', hb'⟩)
            · have hlt60 : ¬ (96#64 ≤ keyVal) := by
                simp only [BitVec.ule, decide_eq_false_iff_not] at hge60
                rw [BitVec.le_def]; exact hge60
              have hwt_val : keyVal &&& 7#64 = wt_f.toU32.setWidth 64 := by
                cases wt_f <;> (dsimp only [WireType.toU32] at hwt_tr8 ⊢; bv_omega)
              v5_ipm_apply (v1_loop_jt deps rest0 len curM cur rest keyVal wt_f curPhys curSlots hhi_eq htag_ne0 hlt60 hwt_val
                ⟨hab0, hbs_max, hdv0, hr0_le, hlen_le, hcur_le, hvec_cur, hgt, hlt_dv, hdk, hloop_eq, hb⟩ hih)

end V1LoopScope
end V1StateCore

private theorem v1_b4_leBytes16 (wtVal : BitVec 64) :
    leBytes16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 wtVal)) 2#16) =
      [wtVal.truncate 8, 2#8] := by
  generalize wtVal.truncate 8 = b
  unfold leBytes16 ProofLib.V4.bvInsertBits
  simp only [List.cons.injEq, and_true]
  constructor <;> (
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem v1_b4_ptsTo (p wtVal : BitVec 64) :
    ptsTo p .full (leBytes16 (Val.asInt .w16 (Val.int .w16
      (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 wtVal)) 2#16)))) ⊢
    ptsTo p .full [wtVal.truncate 8, 2#8] := by
  rw [ProofLib.V4.Val.asInt_int, v1_b4_leBytes16 wtVal]
  exact Entails.refl _

private theorem v1_matchGprList_1_of_ex {rets : List Val} {k : List (BitVec 64) → SepProp} :
    (∃ₛ rs : List (BitVec 64), ⌜rets = rs.map (Val.int .w64) ∧ rs.length = 1⌝ ∗ k rs) ⊢
    ProofLib.Arm64.V4.Bridges.matchGprList 1 rets k := by
  ipm enter as [exists rs, [pure h, hk]]
  rw [h.1, ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 h.2]
  ipm goal exact hk

private theorem v1_enter_b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mcs : Nat} {Pre : SepProp}
    {k : List Val → SepProp} {args : List Val}
    (h : ∀ (ab : AllocaId → BitVec 64), (ab 0).toNat + 720 ≤ 2 ^ 64 →
      (Pre ∗ ptsToUninit (ab 0) 720) ⊢
        ProofLib.V4.wpBlockTerm
          (ProofLib.Core.V5.progArch arm64V4Arch .erased v1Prog (v1EnvCtx onExit pl ctx mcs) { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (v1EnvCtx onExit pl ctx mcs) { tlsBase := 0#64 } spqrMergeV1State_l2 ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic spqrMergeV1State_l2.allocas ab ∗ k rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic spqrMergeV1State_l2.allocas ab ∗ k rets))
          (fun o _ => onExit o) 0 args) :
    Pre ⊢ ProofLib.Core.V5.wpProgCall arm64V4Arch .erased v1Prog (v1EnvCtx onExit pl ctx mcs)
      { tlsBase := 0#64 } (fun o _ => onExit o) 100 0 args k := by
  refine ProofLib.Core.V5.wpProgCall_enter (A := arm64V4Arch) (lm := .erased) (P := v1Prog) v1Prog_lookup rfl fun ab _ => ?_
  have halloca : midAllocaRes arm64V4Arch.logic spqrMergeV1State_l2.allocas ab =
      (⌜(ab 0).toNat + 720 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 720 ∗ emp) := rfl
  change (Pre ∗ midAllocaRes arm64V4Arch.logic spqrMergeV1State_l2.allocas ab) ⊢ _
  rw [halloca]
  ipm enter as [hp, [pure hab0, ha, _]]
  ipm goal apply by h ab hab0
  ipm goal split left [hp]; · ipm goal exact hp
  ipm goal exact ha

public theorem merge_v1_state_deps_v5_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : V1MergeDepsU onExit pl ctx mode heap block)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ deps.codec.maxVecCap)
    (hcan : mode = .canon →
      (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () msg bs 100).isSome = true) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeUnifiedSpec V1StatePBOwn V1StatePBOwn V1State.mergeField
        heap block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100)
        (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100)
        deps.stackNeedU) := by
  have hmax_lt := deps.codec.h_maxWireLen_lt; have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hcb := deps.calleeStackU_bounds
  have hstk_le : v1StackOf deps.calleeStackU 100 ≤ deps.stackNeedU := by
    change 0x330 + deps.calleeStackU ≤ 0x330 + deps.calleeStackU
    exact Nat.le_refl _
  let physNeed := msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100
  let slotsNeed := msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1, x2] =>
      ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
        100 ≤ RECURSION_LIMIT ∧ bs.length < 2 ^ 62 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      V1StatePBOwn block msgPtr .full msg ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_gpr
    (v1ProgLinked deps.calleeStackU deps.h_code_v1 deps.h_ven_v1) (tp := 0#64) (sym := 100) (ccId := 0) (nArgs := 3) (nRets := 1)
    rfl hstk_le preFn
    (v1PostFn heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed)
    (fun rb => by simp only [aapcs64GprVals]; dsimp only [prostMessageMergeUnifiedSpec, preFn]; exact Entails.refl _)
    (fun rb rb' => by
      simp only [aapcs64GprVals]; dsimp only [prostMessageMergeUnifiedSpec, v1PostFn]
      rcases mergeMessage V1State.mergeField wt msg bs 100 with _ | ⟨_, _⟩ <;> exact Entails.refl _) ?_
  intro xs hxs
  cases xs with
  | nil => simp at hxs
  | cons wtVal xs1 =>
    cases xs1 with
    | nil => simp at hxs
    | cons x1 xs2 =>
      cases xs2 with
      | nil => simp at hxs
      | cons x2 xs3 =>
        cases xs3 with
        | cons _ _ => simp at hxs
        | nil =>
          dsimp only [preFn]
          ipm enter as [pers hctx, [pure hpre, hm, hbuf, hdata, hh]]
          rcases hpre with ⟨hwt_tr, hx1, hx2, _, _, hp_need, hs_need⟩
          subst x1; subst x2
          v5_ipm_do (
            refine Entails.trans ?_ (ProofLib.Core.V5.wpProgCall_mono arm64V4Arch .erased v1Prog _ _ _
              (k₁ := fun rets => ∃ₛ (rs : List (BitVec 64)), ⌜rets = rs.map (Val.int .w64) ∧ rs.length = 1⌝ ∗
                v1PostFn heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed
                  [wtVal, msgPtr, bufPtrPtr] rs)
              (fun _ => v1_matchGprList_1_of_ex))
            refine v1_enter_b0 fun ab hab0 => ?_
            dsimp only [List.map]
            ipm enter as [[pers hctx, [[hm, hbuf], hdata], hh], ha720]
            v5_ipm_do prog_steps_block
            v5_ipm_do (refine wp_if_split (fun hwt_ne => ?_) (fun hwt_ne => ?_))
            · have hne2 := v1_wt_ne2 hwt_tr (by simpa using hwt_ne)
              have hlin := entry_err_wt_is_linear hne2 hcan; subst hlin
              have herr : mergeMessage V1State.mergeField wt msg bs 100 = .error (.unexpectedWireType .lengthDelimited wt) := by
                simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, hne2.symm, Bind.bind, Except.bind]
              ipm have [ha0, ha48, ha288] consuming ha720 by Entails.of_eq (uninit_720_for_err (ab 0))
              ipm have [ha8, ha2, ha38] consuming ha48 by Entails.of_eq (uninit_48_for_err10 (ab 0 + 240#64))
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              v5_ipm_do prog_steps_block
              have := v1_b5_elimBupd deps (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
                (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail)
                (slotsAvail := slotsAvail) (ab := ab) (wt := wt) (xs := [wtVal, msgPtr, bufPtrPtr])
                (args := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 6)])
              ipm update [hbp', hsp'] consuming hbuf by forget_bufCursor bufPtrPtr slicePtr dataPtr bs
              dsimp only [ProofLib.V4.Val.encodeLE]
              ipm have hb4 by v1_b4_ptsTo (ab 0 + 248#64) wtVal
              v5_ipm_apply (v1_b5_err deps (physAvail := physAvail) (slotsAvail := slotsAvail) rfl wt msg 6 (by decide)
                [wtVal.truncate 8, 2#8] (by simp) physAvail slotsAvail
                (.unexpectedWireType .lengthDelimited wt) hab0 herr
                (by dsimp only [physNeed, msgPhysNeedU, mergePhysNeed] at hp_need; rw [herr] at hp_need; dsimp only at hp_need; omega)
                (by dsimp only [slotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hs_need; rw [herr] at hs_need; dsimp only at hs_need; omega)
                (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [herr]; dsimp only; omega)
                (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [herr]; dsimp only; omega))
            · have hwt2 := v1_wt_eq2 hwt_tr (by simpa using hwt_ne); subst hwt2
              ipm have hcur consuming hbuf by prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs
              have ⟨hp_dv, hs_dv⟩ := need_ge_varint_u deps.codec (by decide) hp_need hs_need
              have hdv_ok_or_lin := entry_dv_ok_or_lin (mf := V1State.mergeField) (sc := v1StateStepCanon) hcan
              have hcall0 := v1_call_decodeVarint (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
                bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.codec.varintPhys deps.codec.varintSlots
                deps.codec.varintStack hcb.2.2.1
                (sub_decode_varint_u_ok deps.codec bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail (by omega) hdv_ok_or_lin)
              v5_ipm_do prog_steps_block
              v5_ipm_do (prog_ext_call! hcall0 => (ret0, ret1))
              rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
              · dsimp only
                ipm have exists pa', exists sa', [pure hpe, hb', hs', hd', herr, hh'] by v1_dv_post_err_id
                have hlin := entry_err_dv_is_linear hdv0 hcan; subst hlin
                have herr : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error edv := by
                  simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, hdv0, Bind.bind, Except.bind]
                v5_ipm_do prog_steps_block
                v5_ipm_do (prog_branch_true by simp [hpe.1])
                v5_ipm_apply (v1_b6_err deps hab0 rfl .lengthDelimited msg ret1 0 (by decide) pa' sa' edv herr
                  (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [herr]; dsimp only; omega)
                  (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [herr]; dsimp only; omega))
              · dsimp only
                ipm have [pure hpok, hcur, hdata, hh] by v1_dv_post_ok_id
                have ⟨hlt_dv0, _⟩ := decodeVarint_suffix hdv0
                v5_ipm_do prog_steps_block
                v5_ipm_do (prog_branch_false by simp [hpok.1])
                rw [hpok.2]
                ipm have [hbp_r, hsp8_r, hcur_back] consuming hcur by v1_subcur_peek bufPtrPtr slicePtr dataPtr bs rest0
                v5_ipm_do prog_steps_block
                ipm have hcur consuming [hbp_r, hsp8_r, hcur_back] by v1_subcur_repack
                v5_ipm_do (refine wp_if_split (fun hcs => ?_) (fun hcs => ?_))
                · have hlen_le : len.toNat ≤ rest0.length := by
                    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : rest0.length < 2 ^ 64)] at hcs
                    exact hcs
                  have hsub_eq : BitVec.ofNat 64 rest0.length - len = BitVec.ofNat 64 (rest0.length - len.toNat) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen_le),
                        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hsub_eq]
                  v5_ipm_do prog_steps_block
                  rw [v1_progArch_symAddr]; dsimp only [v1SymAddr]
                  have hb0 := loopBudgetU_init protoPrefixStep_v1State_mergeField hdv0 hlen_le hcan hp_need hs_need
                  ipm have ha720_b consuming ha720 by AtomSep.bupd_intro (ptsToUninit (ab 0) 720)
                  v5_ipm_apply (v1_loop deps rest0 len hab0 hbs_max hdv0 (by omega) hlen_le rest0.length msg rest0 physAvail slotsAvail
                    (Nat.le_refl _) (Nat.le_refl _) (by omega) rfl hb0)
                · have hlen_gt : rest0.length < len.toNat := by
                    simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : rest0.length < 2 ^ 64)] at hcs
                    omega
                  have hlin := entry_err_len_is_linear hdv0 hlen_gt hcan; subst hlin
                  obtain ⟨e, herr⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeStep.mergeMessage_of_bin_none
                    protoPrefixStep_v1State_mergeField
                    (show CryptoVerification.SpqrV1.Prost.MessageMerge.mergeMessageBin V1State.mergeField .lengthDelimited msg bs 99 = none by
                      unfold CryptoVerification.SpqrV1.Prost.MessageMerge.mergeMessageBin; simp [hdv0, Except.toOption, hlen_gt])
                  v5_ipm_do prog_steps_block
                  have := v1_b5_elimBupd deps (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
                    (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail)
                    (slotsAvail := slotsAvail) (ab := ab) (wt := .lengthDelimited) (xs := [wtVal, msgPtr, bufPtrPtr])
                    (args := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 7)])
                  ipm update [hbp', hsp'] consuming hcur by prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest0
                  ipm have [ha0, ha48, ha288] consuming ha720 by Entails.of_eq (uninit_720_for_err (ab 0))
                  ipm have [ha8, ha40] consuming ha48 by Entails.of_eq (uninit_48_for_err8 (ab 0 + 240#64))
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  ipm have htail0 by ptsTo_nil_intro (ab 0 + 248#64)
                  v5_ipm_apply (v1_b5_err deps (physAvail := physAvail) (slotsAvail := slotsAvail) rfl .lengthDelimited msg 7 (by decide)
                    [] (by simp) physAvail slotsAvail e hab0 herr
                    (by dsimp only [physNeed, msgPhysNeedU, mergePhysNeed] at hp_need; rw [herr] at hp_need; dsimp only at hp_need; omega)
                    (by dsimp only [slotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hs_need; rw [herr] at hs_need; dsimp only at hs_need; omega)
                    (by dsimp only [msgPhysNeedU, mergePhysNeed]; rw [herr]; dsimp only; omega)
                    (by dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [herr]; dsimp only; omega)))


end LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateLoop
