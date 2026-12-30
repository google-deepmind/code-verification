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
# SPQR v1.6.0 `V1State` Merge Arms: ESCR, NHR, HR, & KU jump-table arms (`ProtoMergeV1StateArms3`)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms3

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

def_v1_tagged_arm v1_arm_escr 5#32 0x8000000000000004#64 144 72 9 0 19 49 6 0 11 0 0 104 96 32 0 0
  V1State.Chunked.EkSentCt1Received V1State.Chunked.EkSentCt1Received.mergeField chunkedESCRStepCanon ChunkedEkSentCt1ReceivedPBOwn
  (fun (v : V1State.Chunked.EkSentCt1Received) => optDecMax v.receivingCt2) ekSentCt1Received merge_escr_ok relocatable_chunkedEkSentCt1Received chunkedESCR_mergeMessage_vec_le v1_drop_escr

def_v1_tagged_arm v1_arm_nhr 6#32 0x8000000000000005#64 96 120 6 0 37 83 12 0 11 0 1 40 32 48 0 0
  V1State.Chunked.NoHeaderReceived V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon ChunkedNoHeaderReceivedPBOwn
  (fun (v : V1State.Chunked.NoHeaderReceived) => optDecMax v.receivingHdr) noHeaderReceived merge_nhr_ok relocatable_chunkedNoHeaderReceived chunkedNHR_mergeMessage_vec_le v1_drop_nhr

def_v1_tagged_arm v1_arm_hr 7#32 0x8000000000000006#64 120 96 7 1 40 85 13 0 11 0 0 80 72 32 0 0
  V1State.Chunked.HeaderReceived V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon ChunkedHeaderReceivedPBOwn
  (fun (v : V1State.Chunked.HeaderReceived) => optDecMax v.receivingEk) headerReceived merge_hr_ok relocatable_chunkedHeaderReceived chunkedHR_mergeMessage_vec_le v1_drop_hr

/-! ### Dedicated Arm 1 (`KU`: direct 56B merge at `ab 0 + 240` + inline 2-vec auth drop) -/

private theorem v1_split_tail_4x8 (p : BitVec 64) (t : List (BitVec 8)) (h32 : 32 ≤ t.length) (h48 : t.length ≤ 48) :
    ptsTo ((p + 240#64) + 8#64) .full t =
      (ptsTo (p + 248#64) .full (leBytes64 (word64OfBytesLE t 0)) ∗
       ptsTo (p + 256#64) .full (leBytes64 (word64OfBytesLE (t.drop 8) 0)) ∗
       ptsTo (p + 264#64) .full (leBytes64 (word64OfBytesLE (t.drop 16) 0)) ∗
       ptsTo (p + 272#64) .full (leBytes64 (word64OfBytesLE (t.drop 24) 0)) ∗
       ptsTo (p + 280#64) .full (t.drop 32)) := by
  have sp8 : ∀ (q : BitVec 64) (xs : List (BitVec 8)), 8 ≤ xs.length → xs.length ≤ 48 →
      ptsTo q .full xs = (ptsTo q .full (leBytes64 (word64OfBytesLE xs 0)) ∗ ptsTo (q + 8#64) .full (xs.drop 8)) := by
    intro q xs h8 hle
    have htk : leBytes64 (word64OfBytesLE xs 0) = xs.take 8 := by simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := xs) (off := 0) h8
    conv_lhs => rw [← List.take_append_drop 8 xs, ← htk]
    have ha := ptsTo_append (addr := q) (dq := .full) (bs1 := leBytes64 (word64OfBytesLE xs 0)) (bs2 := xs.drop 8) (by rw [length_leBytes64, List.length_drop]; omega)
    rwa [length_leBytes64] at ha
  rw [BitVec.add_assoc, show (240#64 + 8#64 : BitVec 64) = 248#64 from rfl, sp8 _ t (by omega) (by omega),
      BitVec.add_assoc, show (248#64 + 8#64 : BitVec 64) = 256#64 from rfl, sp8 _ (t.drop 8) (by simp; omega) (by simp; omega), List.drop_drop,
      BitVec.add_assoc, show (256#64 + 8#64 : BitVec 64) = 264#64 from rfl, sp8 _ (t.drop 16) (by simp; omega) (by simp; omega), List.drop_drop,
      BitVec.add_assoc, show (264#64 + 8#64 : BitVec 64) = 272#64 from rfl, sp8 _ (t.drop 24) (by simp; omega) (by simp; omega), List.drop_drop,
      BitVec.add_assoc, show (272#64 + 8#64 : BitVec 64) = 280#64 from rfl]

private theorem v1_rejoin_ku_6w (p : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64)
    (tail : List (BitVec 8)) (n rem : Nat) (ht : tail.length = n) (hsum : 280 + n + rem = 720) :
    (ptsToUninit p 240 ∗ ptsTo (p + 240#64) .full (leBytes64 w0) ∗
     ptsTo (p + 248#64) .full (leBytes64 w1) ∗ ptsTo (p + 256#64) .full (leBytes64 w2) ∗
     ptsTo (p + 264#64) .full (leBytes64 w3) ∗ ptsTo (p + 272#64) .full (leBytes64 w4) ∗
     ptsTo (p + 280#64) .full tail ∗ |==> ptsToUninit (p + BitVec.ofNat 64 (280 + n)) rem) ⊢
    |==> ptsToUninit p 720 := by
  ipm enter as [ha0, h0, h1, h2, h3, h4, h5, hrem]
  ipm update u0 consuming h0 by ptsTo_u64_to_uninit (p + 240#64) w0
  ipm update u1 consuming h1 by ptsTo_u64_to_uninit (p + 248#64) w1
  ipm update u2 consuming h2 by ptsTo_u64_to_uninit (p + 256#64) w2
  ipm update u3 consuming h3 by ptsTo_u64_to_uninit (p + 264#64) w3
  ipm update u4 consuming h4 by ptsTo_u64_to_uninit (p + 272#64) w4
  ipm update u5 consuming h5 by ptsTo_raw_to_uninit (p + 280#64) tail ht
  ipm update hrem from hyp hrem
  ipm update intro
  ipm have ua1 consuming [ha0, u0] by uninit_rejoin_at p 240 8 (by decide)
  ipm have ua2 consuming [ua1, u1] by uninit_rejoin_at p 248 8 (by decide)
  ipm have ua3 consuming [ua2, u2] by uninit_rejoin_at p 256 8 (by decide)
  ipm have ua4 consuming [ua3, u3] by uninit_rejoin_at p 264 8 (by decide)
  ipm have ua5 consuming [ua4, u4] by uninit_rejoin_at p 272 8 (by decide)
  ipm have ua6 consuming [ua5, u5] by uninit_rejoin_eq p 280 n (280 + n) rfl (by omega)
  ipm have ha720 consuming [ua6, hrem] by uninit_rejoin_eq p (280 + n) rem 720 hsum (by decide)
  ipm goal exact ha720

private theorem v1_arm_ku_b107_ok (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (curM : V1State) (cur rest' : List (BitVec 8)) (v' : V1State.Chunked.KeysUnsampled) (pa' sa' : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur { curM with innerState := some (.keysUnsampled v') } rest' pa' sa')
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur)
    (raw : List (BitVec 8)) (H : SepProp)
    (hraw : raw.length = 56 ∧ ∀ q, q.toNat + 56 ≤ 2 ^ 64 → (ptsTo q .full raw ∗ H) ⊢ ChunkedKeysUnsampledPBOwn block q .full v') :
    (ctx ∗ ptsToUninit (ab 0) 240 ∗ ptsToUninit (ab 0 + 296#64) 424 ∗
      ptsTo (ab 0 + 240#64) .full (leBytes64 (u64At raw 0)) ∗ ptsTo (ab 0 + 248#64) .full (leBytes64 (u64At raw 8)) ∗
      ptsTo (ab 0 + 256#64) .full (leBytes64 (u64At raw 16)) ∗ ptsTo (ab 0 + 264#64) .full (leBytes64 (u64At raw 24)) ∗
      ptsTo (ab 0 + 272#64) .full (leBytes64 (u64At raw 32)) ∗
      ptsTo (ab 0 + 280#64) .full (leBytes128 (word128OfBytesLE (raw.drop 40) 0)) ∗ H ∗
      V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa') ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 107
      [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
       .int .w64 (u64At raw 24), .int .w64 (u64At raw 32),
       .int .w64 (u64At raw 0), .int .w64 (u64At raw 8),
       .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 0#64] := by
  have hcb := deps.calleeStackU_bounds
  have hcall20 := v1_call_dropGlue (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
    (heap := heap) 20 msgPtr 224 (V1StatePBOwn block msgPtr .full curM) pa' sa' deps.dropInnerStack
    hcb.2.1 (by decide) (deps.drop_opt_inner_ok msgPtr curM pa' sa')
  ipm enter as [pers hctx, ha0, ha296, hk0, hk1, hk2, hk3, hk4, hk5, hH, hm, hcur', hd', hh']
  ipm have [ha_0_8, ha_8_232] consuming ha0 by Entails.of_eq (uninit_split_eq (ab 0) 8 232 240 (by decide) (by decide))
  ipm have [ha_spill, ha_16_224] consuming ha_8_232 by Entails.of_eq (uninit_split_eq (ab 0 + 8#64) 8 224 232 (by decide) (by decide))
  v5_ipm_do prog_steps_block
  v5_ipm_do (
    prog_ext_call! hcall20
    intro rets; apply entails_unpack_drop_ret; rintro rfl pa2 hpa2
    dsimp only [List.reverse_nil, List.nil_append])
  ipm have [hm_64, hm_tl] by Entails.of_eq (uninit_split_at msgPtr 64 160 (by decide))
  ipm have hm_ch consuming hm_64 by Entails.of_eq (ptsToUninit_eq_chunks msgPtr [8, 8, 8, 8, 8, 8, 16] (by decide))
  dsimp only [uninitChunks]
  ipm have [hm0, hm8, hm16, hm24, hm32, hm40, hm48, _] from hyp hm_ch
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
  v5_ipm_do (prog_steps_block 8)
  ipm update exists tl_m, [pure htl_m, htl_mp] from hyp hm_tl
  v5_ipm_do prog_steps_block
  ipm have hu_sp by ptsTo_u64_to_uninit (ab 0 + 8#64) (u64At raw 16)
  ipm have ha_8_232' consuming [hu_sp, ha_16_224] by bupd_rejoin_l (uninit_rejoin_off (ab 0) 8 8 224 (by decide))
  ipm have ha0' consuming [ha_0_8, ha_8_232'] by bupd_rejoin_r (uninit_rejoin_at (ab 0) 8 232 (by decide))
  ipm have hu56 consuming [hk0, hk1, hk2, hk3, hk4, hk5] by (by
    have h := ptsTo_56_ku_to_uninit (ab 0 + 240#64) raw hraw.1
    unfold AtomSep.ptsToU64 at h
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
    exact h)
  ipm have ha480' consuming [hu56, ha296] by bupd_rejoin_l (uninit_rejoin_off (ab 0) 240 56 424 (by decide))
  ipm have ha720' consuming [ha0', ha480'] by bupd_rejoin_lr (uninit_rejoin_eq (ab 0) 240 480 720 (by decide) (by decide))
  ipm goal apply by ipm_cut_eq (ptsTo_56_ku (msgPtr + 8#64) raw hraw.1).symm
  unfold AtomSep.ptsToU64; dsimp only [ProofLib.V4.Val.encodeLE]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ipm frame; ipm intro hraw_m
  ipm have hku_m consuming [hraw_m, hH] by hraw.2 (msgPtr + 8#64) (add_bnd_v5 (off := 8) (sz := 56) (by omega))
  ipm have hm_tag by Entails.refl (ptsTo msgPtr .full (leBytes64 0x8000000000000000#64))
  ipm have hm_fin consuming [hm_tag, hku_m, htl_mp] by
    v1_pack_ex3_eq (A := ptsToU64 msgPtr .full 0x8000000000000000#64)
      (B := ChunkedKeysUnsampledPBOwn block (msgPtr + 8#64) .full v')
      (g := fun t => ptsTo (msgPtr + 64#64) .full t)
      (Q := V1StatePBOwn block msgPtr .full { curM with innerState := some (.keysUnsampled v') }) tl_m ⟨hb_msg, htl_m⟩ rfl
  v5_ipm_apply (v1_b108_ok_bupd deps rest0 len cur rest' { curM with innerState := some (.keysUnsampled v') } pa2 sa' (hok.mono_phys hpa2) hih)

private theorem v1_arm_ku_drop_auth (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (curM : V1State) (boxPtr : BitVec 64) (c1 c2 : Nat) (p1 p2 : BitVec 64)
    (rk mk : List (BitVec 8))
    (hcp1 : c1 < 2 ^ 63 ∧ rk.length ≤ c1 ∧ (c1 ≠ 0 → p1 ≠ 0#64 ∧ p1.toNat + c1 ≤ 2 ^ 64))
    (hcp2 : c2 < 2 ^ 63 ∧ mk.length ≤ c2 ∧ (c2 ≠ 0 → p2 ≠ 0#64 ∧ p2.toNat + c2 ≤ 2 ^ 64))
    {pa sa : Nat} {e : DecodeErr} (herrRem : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗
      (if c1 = 0 then emp else ptsTo p1 .full rk ∗ ptsToUninit (p1 + BitVec.ofNat 64 rk.length) (c1 - rk.length) ∗ block p1 c1) ∗
      (if c2 = 0 then emp else ptsTo p2 .full mk ∗ ptsToUninit (p2 + BitVec.ofNat 64 mk.length) (c2 - mk.length) ∗ block p2 c2) ∗
      heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 77
      [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
       .int .w64 (BitVec.ofNat 64 c2), .int .w64 p2,
       .int .w64 (BitVec.ofNat 64 c1), .int .w64 p1,
       .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 boxPtr] := by
  have hlin := herrRem.hlin; subst hlin
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds
  have hb79 :
      (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗
        (if c2 = 0 then emp else ptsTo p2 .full mk ∗ ptsToUninit (p2 + BitVec.ofNat 64 mk.length) (c2 - mk.length) ∗ block p2 c2) ∗
        heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
      V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        .lengthDelimited xs 79
        [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
         .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
         .int .w64 (BitVec.ofNat 64 c2), .int .w64 p2,
         .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 boxPtr] := by
    ipm enter as [pers hctx, ha720', hr2, hh', hres]
    v5_ipm_do prog_steps_block
    v1_free_bv c2 p2 mk, hcp2, hr2, pa, sa, hh', (v5_ipm_apply (v1_b108_err_bupd deps rest0 len hab0 curM boxPtr herrRem))
  ipm enter as [pers hctx, ha720', hr1, hr2, hh', hres]
  v5_ipm_do prog_steps_block
  v1_free_bv c1 p1 rk, hcp1, hr1, pa, sa, hh', (v5_ipm_apply hb79)

private theorem v1_arm_ku_slow (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
    (curPhys curSlots : Nat)
    (hctxL : V1LoopCtx deps msg bs rest0 len physAvail slotsAvail ab curM cur rest 1#32 wt_f curPhys curSlots)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur)
    (hne_ku : ∀ v, curM.innerState ≠ some (.keysUnsampled v)) :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 75 (v1SlowArgs7 pl ab msgPtr bufPtrPtr slicePtr rest0 len wt_f) := by
  rcases hctxL with ⟨hab0, hbs_max, hdv0, hr0_le, hlen_le, hcur_le, hvec_cur, hgt, hlt_dv, hdk, hloop_eq, hb⟩
  have hcb := deps.calleeStackU_bounds; have hstk := deps.codec.baseCalleeStack_bounds; have hmax_lt := deps.codec.h_maxWireLen_lt
  have hwt_tr8 : wt_f.toU32.truncate 8 = (wt_f.toU32.setWidth 64).truncate 8 := by cases wt_f <;> decide
  have hmf_eq : ∀ d, V1State.mergeField curM 1#32 wt_f rest d =
      (mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest d >>= fun (v', rest') =>
        .ok ({ curM with innerState := some (.keysUnsampled v') }, rest')) := by
    intro d; unfold V1State.mergeField V1State.InnerState.merge
    cases hst : curM.innerState with
    | none => simp [Bind.bind, Except.bind]; cases mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest d <;> rfl
    | some st =>
      cases st with
      | keysUnsampled _ => simp_all
      | _ => simp_all [Bind.bind, Except.bind]; cases mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest d <;> rfl
  have hcan_sc : mode = .canon → ∀ f' p s, v1StateStepCanon () curM 1#32 wt_f rest = some (f', p, s) →
      f' = () ∧ ∃ rf, mergeMsgCanon V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon wt_f () default rest 99 = some (rf, p, s) := by
    intro _ f' p s hsc; unfold v1StateStepCanon at hsc
    cases hst : curM.innerState with
    | none => simp only [hst, Option.isNone_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hsc; split at hsc <;> simp_all
    | some _ => simp [hst] at hsc
  have ⟨hsp_p, hsp_s, hsp_can, hcan_eq⟩ := v1_sub_need_le_u deps msg bs physAvail slotsAvail chunkedKUStepCanon hgt hdk hmf_eq hcan_sc hb
  have hcall5 := v1_call_subMerge (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
    5 ChunkedKeysUnsampledPBOwn V1State.Chunked.KeysUnsampled.mergeField wt_f 99 3
    (ab 0 + 240#64) bufPtrPtr slicePtr dataPtr dq default bs rest curPhys curSlots
    (msgPhysNeedU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon deps.codec.stepPhys deps.codec.errPhys 3 wt_f () default rest 99)
    (msgSlotsNeedU mode V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon deps.codec.stepSlots deps.codec.errSlots 3 wt_f () default rest 99)
    (deps.codec.stackNeedU 2 5600) hcb.1 (by decide)
    (sub_message_merge_u_ok (deps.merge_ku_ok wt_f (ab 0 + 240#64) bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest curPhys curSlots (by omega) hsp_can))
  ipm enter as [pers hctx, ha720, hm, hcur, hdata, hh]
  ipm have exists w_p, exists Rest_p, [pure hpk, hw_p, hR_p] consuming hm by v1StatePBOwn_peek_word0_spec block msgPtr curM
  have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := hpk.1
  ipm have hm consuming [hw_p, hR_p] by hpk.2.2
  ipm have [ha0, ha480] consuming ha720 by Entails.of_eq (uninit_split_at (ab 0) 240 480 (by decide))
  ipm have [ha56, ha296] consuming ha480 by Entails.of_eq (uninit_split_at (ab 0 + 240#64) 56 424 (by decide))
  ipm have [ha8, ha48] consuming ha56 by Entails.of_eq (uninit_split_8 (ab 0 + 240#64) 56 (by decide) (by decide))
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_ipm_do prog_steps_block
  ipm update exists tl_ku, [pure htl_ku, htl_kup] from hyp ha48
  have hdef_ku_ent : (ptsTo (ab 0 + 240#64) .full (leBytes64 0xfffffffffffffffe#64) ∗ ptsTo (ab 0 + 248#64) .full tl_ku) ⊢
      ChunkedKeysUnsampledPBOwn block (ab 0 + 240#64) .full default := by
    have heq : OptUnchunkedKeysUnsampledPBOwn block (ab 0 + 240#64) .full none =
        ChunkedKeysUnsampledPBOwn block (ab 0 + 240#64) .full default := rfl
    rw [← heq]; unfold OptUnchunkedKeysUnsampledPBOwn AtomSep.ptsToU64; dsimp only [nicheMinus2Word]
    ipm enter as [hw, ht]
    ipm goal exists tl_ku; ipm goal split; · exact ⟨add_bnd_v5 (off := 240) (sz := 56) (by omega), htl_ku⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; ipm frame!
  ipm goal apply by ipm_cut_ent hdef_ku_ent
  dsimp only [ProofLib.V4.Val.encodeLE]
  ipm frame; ipm intro hdef_ku
  v5_ipm_do (prog_ext_call! hcall5 => retSub)
  · exact ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsp_p, hsp_s⟩
  rcases hsub : mergeMessage V1State.Chunked.KeysUnsampled.mergeField wt_f default rest 99 with esub | ⟨v', rest'⟩
  · dsimp only
    ipm have exists mSub, exists pa', exists sa', [pure hpe, hsub_e, hb', hs', hd', herr, hh'] by v1_sub_post_err_id
    ipm have [pure hne0, herr] consuming herr by pm_err_ptr_ne_zero (block := block) (errPtr := retSub) (k := 3)
    obtain ⟨hlin, e, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩ := v1_sub_err_rem_u deps msg bs physAvail slotsAvail
      (subSc := chunkedKUStepCanon) hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop_eq hb hpe.1 hpe.2
    subst hlin
    have herrRem : V1ErrRem deps msg bs physAvail slotsAvail pa' sa' e := ⟨rfl, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩
    rcases huc_c : mSub.uc with _ | u
    · unfold ChunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn; rw [huc_c]; dsimp only
      ipm have exists t, [pure ht, hw, htl] from hyp hsub_e
      ipm have [ht0, ht1, ht2, ht3, ht4] consuming htl by Entails.of_eq (v1_split_tail_4x8 (ab 0) t (by omega) (by omega))
      ipm have hw_r consuming hw by (show ptsToU64 (ab 0 + 240#64) .full nicheMinus2Word ⊢ ptsTo (ab 0 + 240#64) .full (leBytes64 nicheMinus2Word) from Entails.refl _)
      v5_ipm_do prog_steps_block
      v5_ipm_do (prog_branch_false by simpa using hne0)
      v5_ipm_do prog_steps_block
      v5_ipm_do (prog_branch_true by decide)
      ipm have ha296_b consuming ha296 by AtomSep.bupd_intro (ptsToUninit (ab 0 + 296#64) 424)
      ipm have ha720' consuming [ha0, hw_r, ht0, ht1, ht2, ht3, ht4, ha296_b] by
        v1_rejoin_ku_6w (ab 0) nicheMinus2Word _ _ _ _ (t.drop 32) 16 424 (by simp [ht.2]) (by decide)
      ipm have hres consuming [hm, hb', hs', hd', herr] by
        v1_pack_errRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM retSub
      v5_ipm_apply (v1_b108_err_bupd deps rest0 len hab0 curM retSub herrRem)
    · unfold ChunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn UnchunkedKeysUnsampledPBOwn; rw [huc_c]; dsimp only
      ipm have [pure hbu, hauth, hep] from hyp hsub_e
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ipm have huep consuming hep by ptsToU64_to_uninit (ab 0 + 288#64) u.epoch
      ipm have ha288 consuming [huep, ha296] by bupd_rejoin_l (uninit_rejoin_off (ab 0) 288 8 424 (by decide))
      rcases ha_c : u.auth with _ | a
      · dsimp only [OptProtoAuthenticatorOwn]
        ipm have exists t, [pure ht, hw, htl] from hyp hauth
        ipm have [ht0, ht1, ht2, ht3, ht4] consuming htl by Entails.of_eq (v1_split_tail_4x8 (ab 0) t (by omega) (by omega))
        ipm have hw_r consuming hw by (show ptsToU64 (ab 0 + 240#64) .full vecNoneNicheWord ⊢ ptsTo (ab 0 + 240#64) .full (leBytes64 vecNoneNicheWord) from Entails.refl _)
        v5_ipm_do prog_steps_block
        v5_ipm_do (prog_branch_false by simpa using hne0)
        v5_ipm_do prog_steps_block
        v5_ipm_do (prog_branch_true by decide)
        ipm have ha720' consuming [ha0, hw_r, ht0, ht1, ht2, ht3, ht4, ha288] by
          v1_rejoin_ku_6w (ab 0) vecNoneNicheWord _ _ _ _ (t.drop 32) 8 432 (by simp [ht.2]) (by decide)
        ipm have hres consuming [hm, hb', hs', hd', herr] by
          v1_pack_errRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM retSub
        v5_ipm_apply (v1_b108_err_bupd deps rest0 len hab0 curM retSub herrRem)
      · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
        ipm have [pure hba, hct, hhmac] from hyp hauth
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ipm have exists c1, exists p1, [pure hcp1, hc1, hp1, hl1, hr1] consuming hct by
          v1_drop_one_byteVec (ab 0 + 240#64) a.rootKey
        ipm have exists c2, exists p2, [pure hcp2, hc2, hp2, hl2, hr2] consuming hhmac by
          v1_drop_one_byteVec (ab 0 + 264#64) a.macKey
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ipm have hc1_r consuming hc1 by (show ptsToU64 _ .full _ ⊢ ptsTo _ .full (leBytes64 _) from Entails.refl _)
        ipm have hp1_r consuming hp1 by (show ptsToU64 _ .full _ ⊢ ptsTo _ .full (leBytes64 _) from Entails.refl _)
        ipm have hl1_r consuming hl1 by (show ptsToU64 _ .full _ ⊢ ptsTo _ .full (leBytes64 _) from Entails.refl _)
        ipm have hc2_r consuming hc2 by (show ptsToU64 _ .full _ ⊢ ptsTo _ .full (leBytes64 _) from Entails.refl _)
        ipm have hp2_r consuming hp2 by (show ptsToU64 _ .full _ ⊢ ptsTo _ .full (leBytes64 _) from Entails.refl _)
        ipm have hl2_r consuming hl2 by (show ptsToU64 _ .full _ ⊢ ptsTo _ .full (leBytes64 _) from Entails.refl _)
        v5_ipm_do prog_steps_block
        ipm have ha720' consuming [ha0, hc1_r, hp1_r, hl1_r, hc2_r, hp2_r, hl2_r, ha288] by
          v1_rejoin_ku_6w (ab 0) _ _ _ _ _ (leBytes64 (BitVec.ofNat 64 a.macKey.length)) 8 432 (length_leBytes64 _) (by decide)
        v5_ipm_do (prog_branch_false by simpa using hne0)
        v5_ipm_do prog_steps_block
        v5_ipm_do (prog_branch_false by exact cap_add2_ult2_false hcp1.1)
        ipm have hres consuming [hm, hb', hs', hd', herr] by
          v1_pack_errRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM retSub
        v5_ipm_apply (v1_arm_ku_drop_auth deps rest0 len hab0 curM retSub c1 c2 p1 p2 a.rootKey a.macKey hcp1 hcp2 herrRem)
  · dsimp only
    ipm have exists pa', exists sa', [pure hpe, hsub_ok, hcur', hd', hh'] by v1_sub_post_ok_id
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    have hvec' : v1MaxVecLen { curM with innerState := some (.keysUnsampled v') } + rest'.length ≤ deps.codec.maxVecCap := by
      dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hvec_cur ⊢; omega
    have ⟨hloop', hb'⟩ := v1_sub_ok_loopU deps msg bs physAvail slotsAvail hgt hdk (hmf_eq 99) hsub hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
    ipm have exists raw, exists H, [pure hraw, hraw_p, hH] consuming hsub_ok by
      relocatable_chunkedKeysUnsampled block v' (ab 0 + 240#64) (add_bnd_v5 (off := 240) (sz := 56) (by omega))
    ipm have [hk0, hk1, hk2, hk3, hk4, hk5] consuming hraw_p by Entails.of_eq (ptsTo_56_ku (ab 0 + 240#64) raw hraw.1)
    unfold AtomSep.ptsToU64; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_branch_true by simp [hpe.1])
    rw [hpe.1]
    v5_ipm_apply (v1_arm_ku_b107_ok deps rest0 len hb_msg curM cur rest' v' pa' sa' ⟨by omega, by omega, hvec', hloop', hb'⟩ hih raw H hraw)

def_v1_fast_arm v1_arm_ku v1_arm_ku_slow 1#32 0x8000000000000000#64 16 5 1 64
  V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon ChunkedKeysUnsampledPBOwn keysUnsampled merge_ku_ok chunkedKS_mergeMessage_vec_le

end V1LoopScope
end V1StateCore

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateArms3
