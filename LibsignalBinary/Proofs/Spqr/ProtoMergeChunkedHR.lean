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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHRBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHRInner
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked

/-!
# SPQR v1.6.0 `Chunked::HeaderReceived` `prost::encoding::message::merge` Proof (`ProtoMergeChunkedHR`)

Proves `0-sorry` `AbiCallOk` contract matching `prostMessageMergeSpec` for
`V1State.Chunked.HeaderReceived` (`depth = 99`, `maxStack = 3`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHR

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches sepExists_intro pure_sepConj_intro_left sepConj_elim_left sepConj_mono_left
  sepConj_mono_right bupd_mono bupd_frame_r ptsTo_append ptsTo_uninit_of_full length_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder pbToProtoPolyDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey checkWireType skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt mergeLoopBin
  mergeMessageBin protoPrefixStep_unchunked_headerReceived_mergeField
  protoPrefixStep_chunked_headerReceived_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrNestedByteVecOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialDecoderPBOwn
  OptPolyDecoderPBOwn UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom mergePolyDecoderAtom
  mergeChunkedHeaderReceivedAtom decodeVarint_suffix skipField_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  reaches_with_roData mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame144X25 regs_x24_norm regs_with_x0
  regs_with_x0_x1 wt_ne2_of_branch wt_eq2_of_branch subs_hs_iff_le ofNat_le_iff ofNat_lt_iff ofNat_eq_iff
  wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero reaches_forget_sub_cursor reaches_forget_buf_cursor
  refold_sub_cursor join_pts_8_8 join_pts_8_1_1 uninit_8_eq uninit_8_8_eq uninit_9_1_eq nonown_init_8
  nonown_init_append cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs polyDec_mergeMessage_pts_le
  merge_polynomial_decoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHRBase (chunkedHeaderReceivedCallOffs
  chunkedHeaderReceivedMaxVecLen chunkedHR_mergeMessage_vec_le receivingEk_getD_pts_len spFrame144_bounds
  uninit64_split uninit64_join reaches_forget_sp16 byteVec_open byteVec_close
  nestedVec_open nestedVec_close hr_hcan_sc hrPost OuterCtx InnerCtx HrOuterIH hr_err80 hr_err78 hr_err2e4 hr_err2d8 hr_err320)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHRInner (hr_inner_loop)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (cst16NicheBytes)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  PolyDecFlexOwn SpqrProtoCodecDepsU
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
  loopBudgetU_init loopBudgetU_has_step_lin
  loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field
  loopU_ok_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU
  stackNeedU_frame_le stackNeedU_varint_le stackNeedU_sub_le
  need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_err_dv_is_linear entry_err_len_is_linear
  entry_dv_ok_or_lin sub_len_bv_u UcHdrRecvFlexOwn ucHdrRecvFlexOwn_to_own
  polyDecStepCanon ucHeaderRecvStepCanon chunkedHRStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (polyDecFlexOwn_default_of_stps
  ucHdrRecvFlexOwn_default_of_stps innerBudgetU_init)
open LibsignalBinary.Generated.Spqr (cst16_off40Atom cst8_off48Atom)

export ProtoMergeChunkedHRBase (chunkedHeaderReceivedCallOffs chunkedHeaderReceivedMaxVecLen chunkedHR_mergeMessage_vec_le)

/-! ## 1. Outer Niche Initializers & `PolynomialDecoder` Sub-Call Budget -/

private theorem w0_orr_from_x8 {wt_f : WireType} {keyVal : BitVec 64}
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 (keyVal &&& 7#64))))) = wt_f.toU32.truncate 8 := by
  rw [hwt_tr8]; apply BitVec.eq_of_toNat_eq; simp

private theorem reaches_optPolyDec_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)} (htail : tail.length = 32)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr 33 ∗ ptsTo (ptr + 33#64) .full (tail.drop 25)) ∗ R) post) :
    Reaches onExit pc P post := by
  have ht25 : (tail.take 25).length = 25 := by simp [htail]
  have hp_tail : ptsTo (ptr + 8#64) .full tail = (ptsTo (ptr + 8#64) .full (tail.take 25) ∗ ptsTo (ptr + 33#64) .full (tail.drop 25)) := by
    conv_lhs => rw [(List.take_append_drop 25 tail).symm]
    rw [ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := tail.take 25) (by simp [htail]), ht25,
        show (ptr + 8#64) + BitVec.ofNat 64 25 = ptr + 33#64 by rw [BitVec.add_assoc]; rfl]
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take 25)
    (by rw [length_leBytes64, ht25]; decide)).symm
  rw [length_leBytes64] at hjoin
  have hu33 : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 25) ⊢ |==> ptsToUninit ptr 33 := by
    simpa [List.length_append, length_leBytes64, ht25] using ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take 25)
  have h1 : (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr 33 ∗ ptsTo (ptr + 33#64) .full (tail.drop 25)) := by
    rw [hp_tail, ← Carbon.sepConj_assoc, hjoin]; exact Entails.trans (sepConj_mono_left _ hu33) (bupd_frame_r _ _)
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))) hk

private theorem reaches_optUcHR_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)} (htail : tail.length = 72)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr 32 ∗ ptsTo (ptr + 32#64) .full ((tail.drop 24).take 40) ∗
        ptsToUninit (ptr + 72#64) 8) ∗ R) post) : Reaches onExit pc P post := by
  have ⟨ht24, ht40, hd8⟩ : (tail.take 24).length = 24 ∧ ((tail.drop 24).take 40).length = 40 ∧ ((tail.drop 24).drop 40).length = 8 := by simp [htail]
  have hp1 : ptsTo (ptr + 8#64) .full tail = (ptsTo (ptr + 8#64) .full (tail.take 24) ∗
      ptsTo (ptr + 32#64) .full ((tail.drop 24).take 40) ∗ ptsTo (ptr + 72#64) .full ((tail.drop 24).drop 40)) := by
    conv_lhs => rw [(List.take_append_drop 24 tail).symm, (List.take_append_drop 40 (tail.drop 24)).symm]
    rw [ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := tail.take 24) (by simp [htail]), ht24,
        show (ptr + 8#64) + BitVec.ofNat 64 24 = ptr + 32#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_append (addr := ptr + 32#64) (dq := .full) (bs1 := (tail.drop 24).take 40) (by simp [htail]), ht40,
        show (ptr + 32#64) + BitVec.ofNat 64 40 = ptr + 72#64 by rw [BitVec.add_assoc]; rfl]
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take 24) (by rw [length_leBytes64, ht24]; decide)).symm
  rw [length_leBytes64] at hjoin
  have hu32 : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 24) ⊢ |==> ptsToUninit ptr 32 := by
    simpa [List.length_append, length_leBytes64, ht24] using ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take 24)
  have hu8 : ptsTo (ptr + 72#64) .full ((tail.drop 24).drop 40) ⊢ |==> ptsToUninit (ptr + 72#64) 8 := by
    have h := ptsTo_uninit_of_full (ptr + 72#64) ((tail.drop 24).drop 40); rwa [hd8] at h
  have hstep1 : P ⊢ |==> (ptsTo (ptr + 72#64) .full ((tail.drop 24).drop 40) ∗
      (ptsToUninit ptr 32 ∗ ptsTo (ptr + 32#64) .full ((tail.drop 24).take 40) ∗ R)) := by
    refine Entails.trans hsplit ?_; rw [hp1, ← Carbon.sepConj_assoc, hjoin]
    exact Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hu32) (bupd_frame_r _ _)))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm : _ ⊢
        ptsTo (ptr + 72#64) .full ((tail.drop 24).drop 40) ∗
          (ptsToUninit ptr 32 ∗ ptsTo (ptr + 32#64) .full ((tail.drop 24).take 40) ∗ R))))
  refine Reaches.bupd_left hstep1 (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hu8) (bupd_frame_r _ _))
    (Reaches.mono_pre (P := ptsToUninit (ptr + 72#64) 8 ∗
      (ptsToUninit ptr 32 ∗ ptsTo (ptr + 32#64) .full ((tail.drop 24).take 40) ∗ R)) (by sep_perm) hk))

private theorem cst16_off40_word_eq :
    leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0) = cst16NicheBytes := by decide

/-! ## 2. Outer Tag 2 (`receivingEk`), Outer Tag 1 (`uc`), Dispatch, Loop, & Top-Level `AbiCallOk` -/

section ChunkedHeaderReceived

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.HeaderReceived) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private abbrev hrNeedP (wt : WireType) : Nat := msgPhysNeedU mode V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99
private abbrev hrNeedS (wt : WireType) : Nat := msgSlotsNeedU mode V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99

private abbrev hrFrame (rb0 rb : MachineRegs) (P : SepProp) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
    ptsTo (rb0.sp - 144#64) .full cst16_off40Atom.bytes ∗ ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ P

private abbrev hrErrPre (rb0 rb : MachineRegs) (initBytes : List (BitVec 8)) (P : SepProp) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
    ptsTo (rb0.sp - 144#64) .full cst16_off40Atom.bytes ∗ ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
    ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ P

private structure OuterStep {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (_oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat) (curM : V1State.Chunked.HeaderReceived) (cur : List (BitVec 8)) (curPhys curSlots : Nat) : Prop where
  hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1
  hcur_le : cur.length ≤ rest0.length
  hvec_cur : chunkedHeaderReceivedMaxVecLen curM + cur.length ≤ deps.maxVecCap
  hgt : rest0.length - len.toNat < cur.length
  hloop_eq : mergeLoopBin V1State.Chunked.HeaderReceived.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin V1State.Chunked.HeaderReceived.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98
  hb : LoopBudgetU mode V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon
    deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail
    () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots

private structure OuterRegs (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 rb : MachineRegs) : Prop where
  hrb_sp : rb.sp = rb0.sp - 144#64
  hx19 : rb.x19 = bufPtrPtr
  hx20 : rb.x20 = msgPtr
  hx21 : rb.x21 = slicePtr
  hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hx23 : rb.x23 = 1#64
  hx24 : rb.x24 = 8#64
  hcs0 : CsAboveX25 rb0 rb

omit [SepPersistent ctx] in
private theorem reaches_drop_ro16 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ R ∗ ptsTo (pl.atomAddr cst16_off40Atom.id) .discarded cst16_off40Atom.bytes)
    (hreach : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hsplit (sepConj_elim_left _ _)) hreach

omit [SepPersistent ctx] in
private theorem hrOwn_some_ek (curM : V1State.Chunked.HeaderReceived) (d : PolynomialDecoder) (hb120 : msgPtr.toNat + 0x78 ≤ 2 ^ 64) :
    (OptUnchunkedHeaderReceivedPBOwn block msgPtr .full curM.uc ∗ PolynomialDecoderPBOwn block (msgPtr + 0x50#64) .full d) ⊢
      ChunkedHeaderReceivedPBOwn block msgPtr .full { curM with receivingEk := some d } :=
  pure_sepConj_intro_left hb120 Entails.rfl

omit [SepPersistent ctx] in
private theorem hrOwn_some_uc (curM : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived) (hb120 : msgPtr.toNat + 0x78 ≤ 2 ^ 64) :
    (UnchunkedHeaderReceivedPBOwn block msgPtr .full u ∗ OptPolyDecoderPBOwn block (msgPtr + 0x50#64) .full curM.receivingEk) ⊢
      ChunkedHeaderReceivedPBOwn block msgPtr .full { curM with uc := some u } :=
  pure_sepConj_intro_left hb120 Entails.rfl

omit [SepPersistent ctx] in
private theorem reaches_close_polyDec {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (d : PolynomialDecoder) (pad7 : List (BitVec 8)) (hb40 : (msgPtr + 0x50#64).toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hsplit : P ⊢ (SpqrNestedByteVecOwn block (msgPtr + 0x50#64) .full (pbToProtoPolyDecoder d).pts ∗
      ptsToU32 ((msgPtr + 0x50#64) + 0x18#64) .full (pbToProtoPolyDecoder d).ptsNeeded ∗
      ptsToU32 ((msgPtr + 0x50#64) + 0x1c#64) .full (pbToProtoPolyDecoder d).polys ∗
      ptsToU8 ((msgPtr + 0x50#64) + 0x20#64) .full (if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8) ∗
      ptsTo ((msgPtr + 0x50#64) + 0x21#64) .full pad7) ∗ R)
    (hk : Reaches onExit pc (PolynomialDecoderPBOwn block (msgPtr + 0x50#64) .full d ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hsplit (sepConj_mono_left _ ?_)) hk; unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7); exact pure_sepConj_intro_left (And.intro hb40 hpad7) Entails.rfl

omit [SepPersistent ctx] in
private theorem top_err_budget (hlin : mode = .linear) {wt : WireType} {e : DecodeErr}
    (hmm : mergeMessage V1State.Chunked.HeaderReceived.mergeField wt msg bs 99 = .error e)
    (hp : hrNeedP deps msg bs wt ≤ physAvail) (hs : hrNeedS deps msg bs wt ≤ slotsAvail) :
    prostErrStepPhys ≤ physAvail ∧ prostErrStepSlots ≤ slotsAvail ∧
    physAvail - hrNeedP deps msg bs wt ≤ physAvail - prostErrStepPhys ∧
    slotsAvail - hrNeedS deps msg bs wt ≤ slotsAvail - prostErrStepSlots ∧
    physAvail - hrNeedP deps msg bs wt ≤ physAvail - deps.errPhys ∧
    slotsAvail - hrNeedS deps msg bs wt ≤ slotsAvail - deps.errSlots := by
  subst hlin
  have := deps.errPhys_bounds; have := deps.errSlots_bounds
  dsimp only [hrNeedP, hrNeedS, msgPhysNeedU, msgSlotsNeedU] at *
  unfold mergeSlotsNeed mergePhysNeed at *; rw [hmm] at *; dsimp only at *; omega

private theorem hr_sub_err78 (hlin : mode = .linear) {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (curM : V1State.Chunked.HeaderReceived) (cur : List (BitVec 8))
    {initBytes : List (BitVec 8)} {curPhys curSlots : Nat} {e : DecodeErr} {rb : MachineRegs}
    (hmm : mergeMessage V1State.Chunked.HeaderReceived.mergeField .lengthDelimited msg bs 99 = .error e)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧ ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hpa_rem : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ curPhys - deps.errPhys)
    (hsa_rem : slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ curSlots - deps.errSlots)
    (hep : deps.errPhys ≤ curPhys) (hes : deps.errSlots ≤ curSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderReceivedAtom.id + 0x78#64)
      (hrErrPre deps rb0 rb initBytes (ChunkedHeaderReceivedPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots))
      (hrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have ⟨hb1, hb2⟩ : prostErrStepPhys ≤ curPhys ∧ prostErrStepSlots ≤ curSlots := by omega
  have ⟨hb3, hb4⟩ : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ curPhys - prostErrStepPhys ∧
      slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ curSlots - prostErrStepSlots := by omega
  exact reaches_forget_sp16 (bs16 := cst16_off40Atom.bytes) (rb0.sp - 144#64) (by decide) (by dsimp only [hrErrPre]; sep_frame; exact Entails.rfl)
    (reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (hr_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hlin .lengthDelimited curM initBytes
        curPhys curSlots e rb0 rb oc.hcode oc.hven hmm oc.hsp0 oc.hsp_bound hrb_sp hcs0 hinit hb1 hb2 hb3 hb4)))

private theorem hr_sub_err2d8 (hlin : mode = .linear) {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (curM : V1State.Chunked.HeaderReceived) (inF0 : Bool) (rest : List (BitVec 8))
    {initBytes : List (BitVec 8)} {curPhys curSlots : Nat} {e : DecodeErr} {rb : MachineRegs} (hb120 : msgPtr.toNat + 0x78 ≤ 2 ^ 64)
    (hmm : mergeMessage V1State.Chunked.HeaderReceived.mergeField .lengthDelimited msg bs 99 = .error e)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧ ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hb1 : 2 * prostErrStepPhys ≤ curPhys) (hb2 : 2 * prostErrStepSlots ≤ curSlots)
    (hb3 : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ curPhys - 2 * prostErrStepPhys)
    (hb4 : slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ curSlots - 2 * prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderReceivedAtom.id + 0x2d8#64)
      (hrErrPre deps rb0 rb initBytes (UcHdrRecvFlexOwn inF0 block msgPtr (curM.uc.getD default) ∗
        OptPolyDecoderPBOwn block (msgPtr + 0x50#64) .full curM.receivingEk ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots))
      (hrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  refine reaches_forget_sp16 (bs16 := cst16_off40Atom.bytes) (rb0.sp - 144#64) (by decide) (by dsimp only [hrErrPre]; sep_frame; exact Entails.rfl)
    (reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
      (hr_err2d8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hlin .lengthDelimited
        { curM with uc := some (curM.uc.getD default) } initBytes curPhys curSlots e rb0 rb
        oc.hcode oc.hven hmm oc.hsp0 oc.hsp_bound hrb_sp hcs0 hinit hb1 hb2 hb3 hb4)))
  sep_rw [ucHdrRecvFlexOwn_to_own inF0 block msgPtr (curM.uc.getD default), hrOwn_some_uc (block := block) msgPtr curM (curM.uc.getD default) hb120]; sep_perm

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem hr_outer_tag2_at114 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {fuel : Nat}
    (ih : HrOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.HeaderReceived} {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType}
    {curPhys curSlots : Nat} {rb : MachineRegs} (os : OuterStep deps msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots)
    (or_ : OuterRegs msgPtr bufPtrPtr slicePtr rest0 len rb0 rb) (hb120 : msgPtr.toNat + 0x78 ≤ 2 ^ 64)
    (hlt_dv : rest.length < cur.length) (hdec_can : mode = .canon → curM.receivingEk = none)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest)) (hx8 : rb.x8 = keyVal &&& 7#64) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderReceivedAtom.id + 0x114#64)
      (hrFrame deps rb0 rb (OptUnchunkedHeaderReceivedPBOwn block msgPtr .full curM.uc ∗
        PolyDecFlexOwn (mode == .canon) block (msgPtr + 0x50#64) (curM.receivingEk.getD default) ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots))
      (hrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
  have hcur_le := os.hcur_le; have hvec_cur := os.hvec_cur; have hfuel := os.hfuel
  have ⟨_, _, hsp_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound; have hv120 := veneerAt_of_all oc.hven (off := 0x120)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hpd_err : ∀ ed, mergeMessage PolynomialDecoder.mergeField wt_f (curM.receivingEk.getD default) rest 98 = .error ed →
      V1State.Chunked.HeaderReceived.mergeField curM 2#32 wt_f rest 98 = .error ed := by
    intro ed hed
    simp only [V1State.Chunked.HeaderReceived.mergeField, show (2#32 == 1#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_err hed, Bind.bind, Except.bind]
  have hpd_ok : ∀ d' r', mergeMessage PolynomialDecoder.mergeField wt_f (curM.receivingEk.getD default) rest 98 = .ok (d', r') →
      ∃ nextM, V1State.Chunked.HeaderReceived.mergeField curM 2#32 wt_f rest 98 = .ok (nextM, r') := by
    intro d' r' hok
    exact ⟨{ curM with receivingEk := some d' }, by
      simp only [V1State.Chunked.HeaderReceived.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
  have ⟨hp_pd, hs_pd, hpd_can, hcan_eq⟩ := sub_msg_need_le_u
    (subSc := polyDecStepCanon) (subF0 := ()) (nextF := ())
    (by decide : 1 ≤ 3) os.hgt hlt_dv hdk hpd_err hpd_ok
    (fun hcan f' p s hsc => by
      have hnone := hdec_can hcan
      simp only [chunkedHRStepCanon, show (2#32 == 1#32) = false from rfl, beq_self_eq_true,
        Bool.false_and, Bool.false_eq_true, hnone, Option.isNone_none, Bool.and_self, ↓reduceIte] at hsc
      rw [hnone]; dsimp only [Option.getD]
      rcases hmc : mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
      · simp [hmc] at hsc
      · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    os.hb
  have hneed_pd : deps.stackNeedU 0 5424 ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_sub_le deps 0 2 5424 5600 144 (by omega) (by omega) (by omega)
  have htr_wt := w0_orr_from_x8 hwt_tr8; have hlen_lt62 : rest.length < 2 ^ 62 := by omega
  have hpts_max : (curM.receivingEk.getD default).pts.length + rest.length ≤ deps.maxVecCap := by rw [receivingEk_getD_pts_len]; omega
  rcases or_ with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x8 := keyVal &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
                x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx8 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  dsimp only [hrFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_steps to 0x120
  generalize hd0 : curM.receivingEk.getD default = d0 at hp_pd hs_pd hpts_max hpd_can hcan_eq ⊢
  sym_call (sub_message_merge_u_ok (merge_polynomial_decoder_unified_atom_ok deps (msgPtr + 0x50#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq d0 rest curPhys curSlots wt_f (by omega) hpts_max oc.hgrow_min hpd_can oc.hcode_pd oc.hven_pd))
  rcases hmpd0 : mergeMessage PolynomialDecoder.mergeField wt_f d0 rest 98 with ed | ⟨d', rest'⟩ <;> (have hmpd := hd0 ▸ hmpd0; dsimp only)
  · sym_open_inv as ⟨dErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 1 ≤ 2)]
    have hmf : V1State.Chunked.HeaderReceived.mergeField curM 2#32 wt_f rest 98 = .error ed := hpd_err ed hmpd
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
      protoPrefixStep_chunked_headerReceived_mergeField oc.hdv0 oc.hlen_le os.hgt hdk hmf os.hloop_eq os.hb
    subst hlin
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
    unfold ProtoMergeBase.mergePhysNeed at hpa_sub; rw [hmpd0] at hpa_sub; dsimp only at hpa_sub
    unfold ProtoMergeBase.mergeSlotsNeed ProtoMergeBase.mergePhysNeed at hsa_sub; rw [hmpd0] at hsa_sub; dsimp only at hsa_sub
    have ⟨hb1, hb2⟩ : prostErrStepPhys ≤ pa' ∧ prostErrStepSlots ≤ sa' := by omega
    have ⟨hb3, hb4⟩ : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ pa' - prostErrStepPhys ∧
        slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ sa' - prostErrStepSlots := by dsimp only [hrNeedP, hrNeedS]; omega
    sym_branch hcbnz
    · sym_bind_regs rb320
      refine reaches_forget_sp16 (bs16 := cst16_off40Atom.bytes) (rb0.sp - 144#64) (by decide)
        (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
          (hr_err320 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            { curM with receivingEk := some dErr } pa' sa' e rb0 rb320 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rb320 hcs) hb1 hb2 hb3 hb4))
      sep_rw [hrOwn_some_ek (block := block) msgPtr curM dErr hb120]; sep_perm
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt2, _⟩ := mergeMessage_suffix hmpd0
    have hpts_le := polyDec_mergeMessage_pts_le hmpd; rw [receivingEk_getD_pts_len] at hpts_le
    have hmf : V1State.Chunked.HeaderReceived.mergeField curM 2#32 wt_f rest 98 = .ok ({ curM with receivingEk := some d' }, rest') := by
      simp only [V1State.Chunked.HeaderReceived.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hmpd, Bind.bind, Except.bind]
    have ⟨hloop', hb'⟩ := sub_msg_ok_loopU protoPrefixStep_chunked_headerReceived_mergeField
      os.hgt hlt_dv hdk hmpd hmf (hd0 ▸ hcan_eq) (hd0 ▸ hpa_sub) (hd0 ▸ hsa_sub) os.hloop_eq os.hb
    have ⟨hf', hcl'⟩ : rest'.length - (rest0.length - len.toNat) ≤ fuel ∧ rest'.length ≤ rest0.length := by omega
    have hvc' : chunkedHeaderReceivedMaxVecLen { curM with receivingEk := some d' } + rest'.length ≤ deps.maxVecCap := by dsimp only [chunkedHeaderReceivedMaxVecLen]; omega
    (conv in regsOwn _ => rw [regs_with_x0 hx0_ok]); sym_steps to 0xb0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_
      (ih { curM with receivingEk := some d' } rest' pa' sa' rbNext hf' hcl' hvc' rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop' hb')
    sep_rw [hrOwn_some_ek (block := block) msgPtr curM d' hb120]; sep_perm

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem hr_outer_tag1_at14c {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {fuel : Nat}
    (ih : HrOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.HeaderReceived} {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType}
    {curPhys curSlots : Nat} {rb : MachineRegs} (os : OuterStep deps msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots)
    (or_ : OuterRegs msgPtr bufPtrPtr slicePtr rest0 len rb0 rb) (hb120 : msgPtr.toNat + 0x78 ≤ 2 ^ 64)
    (hlt_dv : rest.length < cur.length) (inF0 : Bool) (huc_can : mode = .canon → curM.uc = none ∧ inF0 = true)
    (hwt2 : ((keyVal &&& 7#64) == 2#64) = true ↔ wt_f = .lengthDelimited)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest)) (hx8 : rb.x8 = keyVal &&& 7#64) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderReceivedAtom.id + 0x14c#64)
      (hrFrame deps rb0 rb (UcHdrRecvFlexOwn inF0 block msgPtr (curM.uc.getD default) ∗
        OptPolyDecoderPBOwn block (msgPtr + 0x50#64) .full curM.receivingEk ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots))
      (hrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
  have hcur_le := os.hcur_le; have ⟨_, _, hsp_al, _, _, hsp10⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv158 := veneerAt_of_all oc.hven (off := 0x158); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  rcases or_ with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x8 := keyVal &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
                x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx8 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  dsimp only [hrFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_steps to 0x150; sym_branch hwt_ne2
  · have hwt_ne : wt_f ≠ .lengthDelimited := fun heq => (by simpa using hwt_ne2 : keyVal &&& 7#64 ≠ 2#64) (beq_iff_eq.mp (hwt2.mpr heq))
    have hmm_in : mergeMessage V1State.Unchunked.HeaderReceived.mergeField wt_f (curM.uc.getD default) rest 98 =
        .error (.unexpectedWireType .lengthDelimited wt_f) := by simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    have hmf : V1State.Chunked.HeaderReceived.mergeField curM 1#32 wt_f rest 98 = .error (.unexpectedWireType .lengthDelimited wt_f) := by
      simp only [V1State.Chunked.HeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
      protoPrefixStep_chunked_headerReceived_mergeField oc.hdv0 oc.hlen_le os.hgt hdk hmf os.hloop_eq os.hb
    subst hlin
    have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ curPhys ∧ 2 * prostErrStepSlots ≤ curSlots := by omega
    have ⟨hb3, hb4⟩ : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ curPhys - 2 * prostErrStepPhys ∧
        slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ curSlots - 2 * prostErrStepSlots := by dsimp only [hrNeedP, hrNeedS]; omega
    sym_steps to 0x2d8; simp only [BitVec.add_assoc]
    rw [show (rb0.sp - 144#64) + 24#64 = ((rb0.sp - 144#64) + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.sp - 144#64) + (16#64 + 9#64) = ((rb0.sp - 144#64) + 16#64) + 9#64 by rw [BitVec.add_assoc],
        show (rb0.sp - 144#64) + (16#64 + (9#64 + 1#64)) = ((rb0.sp - 144#64) + 16#64) + 10#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 2#8 hsp10),
            Entails.of_eq (uninit_9_1_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 2#8)]
    sym_bind_regs rb2d8
    exact Reaches.mono_pre (by dsimp only [hrErrPre]; sep_perm) (hr_sub_err2d8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail rfl oc curM inF0 rest hb120 hmm rfl (hcs0.of_step rb2d8)
      (nonown_init_append 0x8000000000000006#64 [(keyVal &&& 7#64).truncate 8, 2#8] 6 (by simp)) hb1 hb2 hb3 hb4)
  · have hwt_eq : wt_f = .lengthDelimited := hwt2.mp (beq_iff_eq.mpr (by simpa using hwt_ne2))
    subst hwt_eq; sym_steps to 0x158
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps os.hgt os.hb
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint rest with edv | ⟨v, r⟩
        · exfalso
          have hmm_c : mergeMessage V1State.Unchunked.HeaderReceived.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error edv := by
            simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv_c]
          have hmf_c : V1State.Chunked.HeaderReceived.mergeField curM 1#32 .lengthDelimited rest 98 = .error edv := by
            simp only [V1State.Chunked.HeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_c, Bind.bind, Except.bind]
          exact nomatch (loopU_err_of_field protoPrefixStep_chunked_headerReceived_mergeField
            oc.hdv0 oc.hlen_le os.hgt hdk hmf_c os.hloop_eq os.hb).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_ok)
    rcases hdv_in : decodeVarint rest with edv | ⟨innerLen, innerRest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_in, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      have hmm_in : mergeMessage V1State.Unchunked.HeaderReceived.mergeField .lengthDelimited (curM.uc.getD default) rest 98 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv_in]
      have hmf : V1State.Chunked.HeaderReceived.mergeField curM 1#32 .lengthDelimited rest 98 = .error edv := by
        simp only [V1State.Chunked.HeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
        protoPrefixStep_chunked_headerReceived_mergeField oc.hdv0 oc.hlen_le os.hgt hdk hmf os.hloop_eq os.hb
      subst hlin
      have ⟨hb1, hb2⟩ : prostErrStepPhys ≤ pa' ∧ prostErrStepSlots ≤ sa' := by omega
      have ⟨hb3, hb4⟩ : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ pa' - prostErrStepPhys ∧
          slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ sa' - prostErrStepSlots := by dsimp only [hrNeedP, hrNeedS]; omega
      (conv in regsOwn _ => rw [regs_with_x0 hx0_in]); sym_steps to 0x160; sym_branch hcbnz
      · sym_bind_regs rb2e4
        refine reaches_forget_sp16 (bs16 := cst16_off40Atom.bytes) (rb0.sp - 144#64) (by decide)
          (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
            (hr_err2e4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
              { curM with uc := some (curM.uc.getD default) } pa' sa' e rb0 rb2e4 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rb2e4 hcs) hb1 hb2 hb3 hb4))
        dsimp only [rb2e4]
        sep_rw [ucHdrRecvFlexOwn_to_own inF0 block msgPtr (curM.uc.getD default), hrOwn_some_uc (block := block) msgPtr curM (curM.uc.getD default) hb120]; sep_perm
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_in, hx1_in⟩; have hlt_dvin := decodeVarint_length_lt hdv_in
      have hir_lt64 : innerRest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨hir_le, h1b, hir_sub, h2a, h2b, h2c⟩
      (conv in regsOwn _ => rw [regs_with_x0_x1 hx0_in hx1_in]); sym_steps to 0x18c
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs innerRest0 ⟨hir_le, h1b, hir_sub⟩ ⟨h2a, h2b, h2c⟩]
      sym_branch hhs_in
      · have hlen_in : innerLen.toNat ≤ innerRest0.length := (subs_hs_iff_le hir_lt64).mp (by simpa using hhs_in)
        let ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots :=
          ⟨os.hcur_le, os.hvec_cur, os.hgt, hdk, hdv_in, hir_sub, hir_le, hlen_in, huc_can, os.hloop_eq, os.hb⟩
        have hb_in0 := innerBudgetU_init
          (inMf := V1State.Unchunked.HeaderReceived.mergeField) (inSc := ucHeaderRecvStepCanon)
          (inF0 := inF0) (inM0 := curM.uc.getD default)
          os.hgt hdk hdv_in hlen_in (hr_hcan_sc huc_can) os.hb
        sym_bind_regs rb1ac
        refine Reaches.mono_pre ?_
          (hr_inner_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc fuel ih ic os.hfuel
            (innerRest0.length - (innerRest0.length - innerLen.toNat)) inF0 (curM.uc.getD default) innerRest0
            curPhys curSlots rb1ac (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl
            (sub_len_bv_u hir_lt64 hlen_in) (hcs0.of_sym_call rb1ac hcs) rfl hb_in0)
        have hp := hb120; sep_frame
      · have hlt_len_in : innerRest0.length < innerLen.toNat := by
          have : ¬ (innerLen.toNat ≤ innerRest0.length) := fun hle => by have := (subs_hs_iff_le hir_lt64).mpr hle; simp [this] at hhs_in
          omega
        obtain ⟨ef, hmm_in⟩ := mergeMessage_of_bin_none protoPrefixStep_unchunked_headerReceived_mergeField
          (show mergeMessageBin V1State.Unchunked.HeaderReceived.mergeField .lengthDelimited (curM.uc.getD default) rest 97 = none by
            unfold mergeMessageBin; simp [hdv_in, Except.toOption, hlt_len_in])
        have hmf : V1State.Chunked.HeaderReceived.mergeField curM 1#32 .lengthDelimited rest 98 = .error ef := by
          simp only [V1State.Chunked.HeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
          protoPrefixStep_chunked_headerReceived_mergeField oc.hdv0 oc.hlen_le os.hgt hdk hmf os.hloop_eq os.hb
        subst hlin
        have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ curPhys ∧ 2 * prostErrStepSlots ≤ curSlots := by omega
        have ⟨hb3, hb4⟩ : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ curPhys - 2 * prostErrStepPhys ∧
            slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ curSlots - 2 * prostErrStepSlots := by dsimp only [hrNeedP, hrNeedS]; omega
        sym_steps to 0x2d8; sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000007#64)]; sym_bind_regs rb2d8
        exact Reaches.mono_pre (by dsimp only [hrErrPre]; sep_perm) (hr_sub_err2d8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rfl oc curM inF0 innerRest0 hb120 hmm rfl (hcs0.of_sym_call rb2d8 hcs) (nonown_init_8 0x8000000000000007#64 7) hb1 hb2 hb3 hb4)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem hr_outer_step {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {fuel : Nat}
    (ih : HrOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.HeaderReceived} {cur rest : List (BitVec 8)} {keyVal : BitVec 64}
    {curPhys curSlots : Nat} {rb : MachineRegs} (os : OuterStep deps msg bs physAvail slotsAvail oc fuel curM cur curPhys curSlots)
    (or_ : OuterRegs msgPtr bufPtrPtr slicePtr rest0 len rb0 rb)
    (hdv_k : decodeVarint cur = .ok (keyVal, rest)) (hx0 : rb.x0 = keyVal) :
    Reaches onExit (pl.atomAddr mergeChunkedHeaderReceivedAtom.id + 0xd0#64)
      (hrFrame deps rb0 rb (ChunkedHeaderReceivedPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots))
      (hrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le
  have hcur_le := os.hcur_le; have hvec_cur := os.hvec_cur; have hfuel := os.hfuel
  have ⟨_, _, hsp_al, _, hsp16, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound; have hlt_dv := decodeVarint_length_lt hdv_k
  have hv178 := veneerAt_of_all oc.hven (off := 0x178); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  rcases or_ with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x0 := keyVal, x19 := bufPtrPtr, x20 := msgPtr,
                x21 := slicePtr, x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  dsimp only [hrFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_steps to 0xd4; sym_branch hhi32
  · obtain ⟨hlin, e, hmm, hep, hpa_rem, hes, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_chunked_headerReceived_mergeField
      oc.hdv0 oc.hlen_le os.hgt (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) os.hloop_eq os.hb
    subst hlin
    sym_steps to 0x78; sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal hsp16),
      Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal)]; sym_bind_regs rb78
    exact Reaches.mono_pre (by dsimp only [hrErrPre]; sep_perm) (hr_sub_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail rfl oc curM rest hmm rfl (hcs0.of_step rb78)
      (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide)) hpa_rem hsa_rem hep hes)
  · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
    sym_steps to 0xe0; sym_branch hwt6
    · obtain ⟨hlin, e, hmm, hep, hpa_rem, hes, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_chunked_headerReceived_mergeField
        oc.hdv0 oc.hlen_le os.hgt (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) os.hloop_eq os.hb
      subst hlin
      sym_steps to 0x78
      have hun16 : ptsToUninit (((rb0.sp - 144#64) + 16#64) + 16#64) 32 = ptsToUninit (((rb0.sp - 144#64) + 16#64) +
          BitVec.ofNat 64 (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)).length)
          (48 - (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)).length) := by
        rw [List.length_append, length_leBytes64, length_leBytes64]
      sep_rw [Entails.of_eq hun16]; sym_bind_regs rb78
      exact Reaches.mono_pre (by dsimp only [hrErrPre]; sep_perm) (hr_sub_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail rfl oc curM rest hmm rfl (hcs0.of_step rb78)
        (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide)) hpa_rem hsa_rem hep hes)
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      sym_steps to 0xe8; sym_branch htag0
      · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨hlin, e, hmm, hep, hpa_rem, hes, hsa_rem⟩ := loopU_err_of_dk protoPrefixStep_chunked_headerReceived_mergeField
          oc.hdv0 oc.hlen_le os.hgt (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) os.hloop_eq os.hb
        subst hlin
        sym_steps to 0x78; sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000005#64)]; sym_bind_regs rb78
        exact Reaches.mono_pre (by dsimp only [hrErrPre]; sep_perm) (hr_sub_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rfl oc curM rest hmm rfl (hcs0.of_step rb78) (nonown_init_8 0x8000000000000005#64 5) hpa_rem hsa_rem hep hes)
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨wt_f, hwt_tr8, _hwt0, hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        sym_steps to 0xf0; sym_branch htag1
        · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
          rw [ht1] at hdk; sym_open_inv [ChunkedHeaderReceivedPBOwn] as ⟨hb120⟩
          rcases huc : curM.uc with _ | u
          · dsimp only [OptUnchunkedHeaderReceivedPBOwn]; sym_open_inv as ⟨tail72, hb80, ht72⟩; sym_steps to 0x13c
            refine reaches_optUcHR_to_uninit msgPtr ht72 (by sep_frame; exact Entails.rfl) ?_
            sym_steps to 0x14c; sym_bind_regs rb14c; have hdef_u : curM.uc.getD default = default := by rw [huc]; rfl
            refine Reaches.mono_pre ?_ (hr_outer_tag1_at14c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
              ih os ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb14c⟩ hb120 hlt_dv
              (mode == .canon) (fun hcan => ⟨huc, by simp [hcan]⟩) hwt2 hdk rfl)
            dsimp only [hrFrame]; rw [hdef_u, cst16_off40_word_eq]
            sep_rw [ucHdrRecvFlexOwn_default_of_stps (mode == .canon) block msgPtr ((tail72.drop 24).take 40) hb80 (by simp [ht72])]; sep_perm
          · have hlin : mode = .linear := loopU_step_not_canon os.hgt hdk
              (by simp [chunkedHRStepCanon, huc]) os.hb
            subst hlin
            dsimp only [OptUnchunkedHeaderReceivedPBOwn]; sym_open_inv [UnchunkedHeaderReceivedPBOwn] as ⟨hb80⟩
            sep_rw [byteVec_open block msgPtr u.hdr]; sym_open_inv as ⟨cap, hcap63⟩
            sym_steps to 0x138; sym_branch hcmn1
            · sym_bind_regs rb14c; have hdef_u : curM.uc.getD default = u := by rw [huc]; rfl
              refine Reaches.mono_pre ?_ (hr_outer_tag1_at14c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
                ih os ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb14c⟩ hb120 hlt_dv
                false (fun h => nomatch h) hwt2 hdk rfl)
              dsimp only [hrFrame]; rw [hdef_u, show UcHdrRecvFlexOwn false block msgPtr u = UnchunkedHeaderReceivedPBOwn block msgPtr .full u from rfl]
              sep_rw [byteVec_close block msgPtr u.hdr cap hcap63]
              dsimp only [UnchunkedHeaderReceivedPBOwn]; have hp := hb80; sep_frame
            · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)
        · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
          sym_steps to 0xf8; sym_branch htag2_ne
          · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
            have hlin : mode = .linear := loopU_step_not_canon os.hgt hdk
              (by simp [chunkedHRStepCanon, ht1_ne, ht2_ne]) os.hb
            subst hlin
            have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin os.hgt rfl os.hb
            sym_steps to 0x178; have htr_wt := w0_orr_from_x8 hwt_tr8; have htr_tag := w_lsr3_trunc_eq keyVal
            have ⟨hsk_p, hsk_s⟩ : deps.skipPhys ≤ curPhys ∧ deps.skipSlots ≤ curSlots := by omega
            have hneed_sk : deps.skipStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
            sym_call (sub_skip_field_u_ok deps rfl wt_f ((keyVal.truncate 32) >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega))
            rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest 98 with esk | rest'
            · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
              sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
              sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 3)]
              have hmf : V1State.Chunked.HeaderReceived.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = .error esk := by
                simp only [V1State.Chunked.HeaderReceived.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
              obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field
                protoPrefixStep_chunked_headerReceived_mergeField oc.hdv0 oc.hlen_le os.hgt hdk hmf os.hloop_eq os.hb
              have ⟨hb3, hb4⟩ : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ pa' ∧
                  slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ sa' := by dsimp only [hrNeedP, hrNeedS]; omega
              sym_branch hcbz
              · exfalso; exact hbox_ne (by simpa using hcbz)
              · sym_steps to 0x80; sym_bind_regs rb80
                refine reaches_forget_sp16 (bs16 := cst16_off40Atom.bytes) (rb0.sp - 144#64) (by decide)
                  (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm) (hr_err80 deps msgPtr bufPtrPtr slicePtr dataPtr
                    dq msg bs physAvail slotsAvail rfl .lengthDelimited curM pa' sa' e rb0 rb80 hcode hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rb80 hcs) hb3 hb4))
            · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
              have hmf : V1State.Chunked.HeaderReceived.mergeField curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = .ok (curM, rest') := by
                simp only [V1State.Chunked.HeaderReceived.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
              have ⟨hloop', hb'⟩ := loopU_ok_of_field (mode := .linear) protoPrefixStep_chunked_headerReceived_mergeField os.hgt hdk hmf
                (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h)
                (Nat.sub_le _ _) (Nat.sub_le _ _) os.hloop_eq os.hb
              have ⟨hf', hcl'⟩ : rest'.length - (rest0.length - len.toNat) ≤ fuel ∧ rest'.length ≤ rest0.length := by omega
              have hvc' : chunkedHeaderReceivedMaxVecLen curM + rest'.length ≤ deps.maxVecCap := by omega
              (conv in regsOwn _ => rw [regs_with_x0 hx0_sk]); sym_steps to 0xb0; sym_bind_regs rbNext
              exact Reaches.mono_pre (by sep_perm) (ih curM rest' curPhys curSlots rbNext hf' hcl' hvc'
                rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop' hb')
          · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
            rw [ht2] at hdk; sym_open_inv [ChunkedHeaderReceivedPBOwn] as ⟨hb120⟩
            rcases hek : curM.receivingEk with _ | d
            · dsimp only [OptPolyDecoderPBOwn]; sym_open_inv as ⟨tail32, hb40, ht32⟩
              sym_steps to 0x108; simp only [BitVec.add_assoc]
              refine reaches_optPolyDec_to_uninit (msgPtr + 0x50#64) ht32
                (by rw [show (msgPtr + 0x50#64) + 8#64 = msgPtr + 0x58#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
              sym_steps to 0x114; simp only [BitVec.add_assoc]; sym_bind_regs rb114
              have hdef_d : curM.receivingEk.getD default = default := by rw [hek]; rfl
              refine Reaches.mono_pre ?_
                (hr_outer_tag2_at114 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ih os
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb114⟩ hb120 hlt_dv (fun _ => hek) hwt_tr8 hdk rfl)
              dsimp only [hrFrame]; rw [hdef_d]
              have h_init := polyDecFlexOwn_default_of_stps (mode == .canon) block (msgPtr + 0x50#64) (tail32.drop 25) hb40 (by simp [ht32])
              rw [show (msgPtr + 0x50#64) + 16#64 = msgPtr + 0x60#64 by rw [BitVec.add_assoc]; rfl,
                  show (msgPtr + 0x50#64) + 32#64 = msgPtr + 0x70#64 by rw [BitVec.add_assoc]; rfl,
                  show (msgPtr + 0x50#64) + 33#64 = msgPtr + 0x71#64 by rw [BitVec.add_assoc]; rfl] at h_init
              sep_rw [h_init]; sep_perm
            · have hlin : mode = .linear := loopU_step_not_canon os.hgt hdk
                (by simp [chunkedHRStepCanon, hek]) os.hb
              subst hlin
              dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn]; sym_open_inv [ProtoPolyDecoderOwn] as ⟨pad7, hb40, hpad7⟩
              sep_rw [nestedVec_open block (msgPtr + 0x50#64) (pbToProtoPolyDecoder d).pts]
              sym_open_inv as ⟨cap, hcap63⟩; sym_steps to 0x104; sym_branch hcmn1
              · sym_bind_regs rb114; have hdef_d : curM.receivingEk.getD default = d := by rw [hek]; rfl
                sep_rw [nestedVec_close block (msgPtr + 0x50#64) (pbToProtoPolyDecoder d).pts cap]
                refine reaches_close_polyDec msgPtr d pad7 hb40 hpad7 (by sep_frame; exact Entails.rfl)
                  (Reaches.mono_pre (by
                    dsimp only [hrFrame]
                    rw [hdef_d, show PolyDecFlexOwn (BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x50#64) d =
                      PolynomialDecoderPBOwn block (msgPtr + 0x50#64) .full d from rfl]
                    sep_perm)
                    (hr_outer_tag2_at114 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ih os
                      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb114⟩ hb120 hlt_dv (fun h => nomatch h) hwt_tr8 hdk rfl))
              · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem hr_outer_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel : Nat) :
    HrOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong curM cur curPhys curSlots rb
    hfuel hcur_le hvec_cur hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hcs0 hloop_eq hb => ?_)
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
  have ⟨_, _, hsp_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hvc0 := veneerAt_of_all oc.hven (off := 0xc0); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have ⟨hcur_lt64, hlim_lt64⟩ : cur.length < 2 ^ 64 ∧ rest0.length - len.toNat < 2 ^ 64 := by omega
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
  (conv in regsOwn _ => rw [regs_x24_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24]); sym_steps to 0xb8
  sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur.length ≤ rest0.length - len.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur.length ≠ rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, hep, hpa_rem, hes, hsa_rem⟩ := loopU_err_of_eof
        protoPrefixStep_chunked_headerReceived_mergeField oc.hdv0 oc.hlen_le hle_lim hne_lim hloop_eq hb
      subst hlin
      sym_steps to 0x78; sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000008#64)]; sym_bind_regs rb78
      exact Reaches.mono_pre (by dsimp only [hrErrPre]; sep_perm) (hr_sub_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail rfl oc curM cur hmm rfl (hcs0.of_step rb78) (nonown_init_8 0x8000000000000008#64 8) hpa_rem hsa_rem hep hes)
    · have heq_lim : cur.length = rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok
        protoPrefixStep_chunked_headerReceived_mergeField oc.hdv0 oc.hlen_le heq_lim hloop_eq hb
      sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat oc.hr0_sub oc.hr0_le oc.hlen_le heq_lim]
      sym_open_inv as ⟨_⟩
      refine reaches_forget_sp16 (bs16 := cst16_off40Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq (uninit64_join (rb0.sp - 144#64))]; unfold hrPost prostMessageMergeUnifiedSpec; rw [hmm]
      rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; dsimp only [SavedFrame144X25]; sym_steps; sym_stack_free; sym_ret
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curPhys))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curSlots))
      have hp := And.intro (rfl : 0#64 = 0#64) (And.intro hpa_ok hsa_ok); sep_frame
  · have hgt : rest0.length - len.toNat < cur.length := by
      have : ¬ (cur.length ≤ rest0.length - len.toNat) := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb; sym_steps to 0xc0
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint cur with edv | ⟨v, r⟩
        · exfalso
          exact nomatch (loopU_err_of_dk protoPrefixStep_chunked_headerReceived_mergeField
            oc.hdv0 oc.hlen_le hgt (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3)]
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk
        protoPrefixStep_chunked_headerReceived_mergeField oc.hdv0 oc.hlen_le hgt
        (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      subst hlin
      have ⟨hb3, hb4⟩ : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ pa' ∧
          slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ sa' := by dsimp only [hrNeedP, hrNeedS]; omega
      (conv in regsOwn _ => rw [regs_with_x0 hx0_ret]); sym_steps to 0x80; sym_bind_regs rb80
      refine reaches_forget_sp16 (bs16 := cst16_off40Atom.bytes) (rb0.sp - 144#64) (by decide)
        (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
          (hr_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited curM pa' sa' e rb0 rb80 hcode hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rb80 hcs) hb3 hb4))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hf' : cur.length - (rest0.length - len.toNat) ≤ (fuel - 1) + 1 := by omega
      (conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]); sym_steps to 0xd0; sym_bind_regs rbd0
      exact Reaches.mono_pre (by dsimp only [hrFrame]; sep_perm)
        (hr_outer_step deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
          (fun m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) m' c' p' s' r' hf)
          ⟨hf', hcur_le, hvec_cur, hgt, hloop_eq, hb⟩
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_sym_call rbd0 hcs⟩ hdv_k rfl)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<V1State.Chunked.HeaderReceived>`
over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
theorem merge_chunked_header_received_unified_atom_ok (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hvec_max : chunkedHeaderReceivedMaxVecLen msg + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon → (mergeMsgCanon V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon wt () msg bs 99).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderReceivedAtom pl) (hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl) (h_ro_cst16_40 : ctx ⊢ RODataAtomLoaded cst16_off40Atom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderReceivedAtom.id chunkedHeaderReceivedCallOffs)
    (hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedHeaderReceivedAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn
        V1State.Chunked.HeaderReceived.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
        (msgSlotsNeedU mode V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
        (deps.stackNeedU 2 5600)) := by
  have hv34 := veneerAt_of_all hven (off := 0x34); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [prostMessageMergeUnifiedSpec]
  sym_open_inv as ⟨hx0_wt, hx1_msg, hx2_buf, _hdepth, hbs_lt62, hphys, hslots⟩
  have hrb0 : rb0 = { rb0 with x1 := msgPtr, x2 := bufPtrPtr } := by cases rb0; subst hx1_msg hx2_buf; rfl
  have hneed144 : 144 ≤ deps.stackNeedU 2 5600 := stackNeedU_frame_le deps 2 5600 144 (by omega) (by omega)
  (conv in regsOwn _ => rw [hrb0]); sym_stack_alloc 144
  have ⟨hsp16_lo, _, hsp_al, _, _, hsp10⟩ := spFrame144_bounds hsp0 hsp_bound
  sym_steps to 0x24; simp only [BitVec.add_assoc]; sep_rw [Entails.of_eq (uninit64_split (rb0.sp - 144#64))]
  sym_branch hwt_ne2
  · have hwt_ne := wt_ne2_of_branch hx0_wt hwt_ne2
    have hlin := entry_err_wt_is_linear hwt_ne hcan; subst hlin
    have hmm : mergeMessage V1State.Chunked.HeaderReceived.mergeField wt msg bs 99 = .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    have ⟨hb1, hb2, hb3, hb4, _, _⟩ := top_err_budget deps msg bs physAvail slotsAvail rfl hmm hphys hslots
    sym_steps to 0x78; simp only [BitVec.add_assoc]
    rw [show (rb0.sp - 144#64) + 24#64 = ((rb0.sp - 144#64) + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.sp - 144#64) + (16#64 + 9#64) = ((rb0.sp - 144#64) + 16#64) + 9#64 by rw [BitVec.add_assoc],
        show (rb0.sp - 144#64) + (16#64 + (9#64 + 1#64)) = ((rb0.sp - 144#64) + 16#64) + 10#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8 hsp10),
            Entails.of_eq (uninit_9_1_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8)]
    sym_bind_regs rb78
    exact reaches_forget_buf_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by dsimp only [SavedFrame144X25]; sep_perm)
        (hr_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt msg
          (leBytes64 0x8000000000000006#64 ++ [rb0.x0.truncate 8, 2#8]) physAvail slotsAvail _
          rb0 rb78 hcode hven hmm hsp0 hsp_bound rfl ((CsAboveX25.refl rb0).of_step rb78)
          (nonown_init_append 0x8000000000000006#64 [rb0.x0.truncate 8, 2#8] 6 (by simp)) hb1 hb2 hb3 hb4))
  · have hwt2 := wt_eq2_of_branch hx0_wt hwt_ne2; subst hwt2
    sep_rw [prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs]; sym_steps to 0x34
    have ⟨hp_dv0, hs_dv0⟩ := need_ge_varint_u deps (by decide : 1 ≤ 3) hphys hslots
    have hneed_dv0 : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan))
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin := entry_err_dv_is_linear hdv0 hcan; subst hlin
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3)]
      have hmm : mergeMessage V1State.Chunked.HeaderReceived.mergeField .lengthDelimited msg bs 99 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
      have ⟨_, _, _, _, hpeq, hseq⟩ := top_err_budget deps msg bs physAvail slotsAvail rfl hmm hphys hslots
      have ⟨hb3, hb4⟩ : physAvail - hrNeedP deps msg bs .lengthDelimited ≤ pa' ∧
          slotsAvail - hrNeedS deps msg bs .lengthDelimited ≤ sa' := by omega
      (conv in regsOwn _ => rw [regs_with_x0 hx0_ret]); sym_steps to 0x80; sym_bind_regs rb80
      exact Reaches.mono_pre (by dsimp only [SavedFrame144X25, rb80]; sep_perm)
        (hr_err80 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited msg pa' sa' edv rb0 rb80 hcode hmm hsp0 hsp_bound rfl ((CsAboveX25.refl rb0).of_sym_call rb80 hcs) hb3 hb4)
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
      (conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]); sym_steps to 0x50
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs rest0 ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
      sym_branch hhs
      · have hlen_le : len.toNat ≤ rest0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        have hb0 := loopBudgetU_init protoPrefixStep_chunked_headerReceived_mergeField hdv0 hlen_le hcan hphys hslots
        have hvc0 : chunkedHeaderReceivedMaxVecLen msg + rest0.length ≤ deps.maxVecCap := by omega
        let oc : OuterCtx deps bs rest0 len rb0 :=
          ⟨hcode, hcode_pd, hcode_auth, h_ro_cst16_40, h_ro_cst8_48, hven, hven_pd, hven_auth,
           hgrow_min, hsp0, hsp_bound, hbs_max, hdv0, hr0_sub, Nat.le_of_lt hlt0, hlen_le⟩
        refine reaches_with_roData (by sep_frame) hcode h_ro_cst16_40 (fun _hsub _hcode' hb_ro => ?_)
        have hq0_eq : leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0) = cst16_off40Atom.bytes := by decide
        sym_steps to 0xb0; rw [hq0_eq]; sym_bind_regs rbb0; refine reaches_drop_ro16 (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [SavedFrame144X25]; sep_perm)
          (hr_outer_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
            (rest0.length - (rest0.length - len.toNat)) msg rest0 physAvail slotsAvail rbb0
            (Nat.le_refl _) (Nat.le_refl _) hvc0 rfl rfl rfl rfl (sub_len_bv_u hr0_lt64 hlen_le)
            rfl rfl ((CsAboveX25.refl rb0).of_sym_call rbb0 hcs) rfl hb0)
      · have hlt_len : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun hle => by have := (subs_hs_iff_le hr0_lt64).mpr hle; simp [this] at hhs
          omega
        have hlin := entry_err_len_is_linear hdv0 hlt_len hcan; subst hlin
        obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_chunked_headerReceived_mergeField
          (show mergeMessageBin V1State.Chunked.HeaderReceived.mergeField .lengthDelimited msg bs 98 = none by
            unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
        have ⟨hb1, hb2, hb3, hb4, _, _⟩ := top_err_budget deps msg bs physAvail slotsAvail rfl hmm hphys hslots
        sym_steps to 0x78; sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000007#64)]; sym_bind_regs rb78
        exact reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre (by dsimp only [SavedFrame144X25]; sep_perm)
            (hr_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
              .lengthDelimited msg (leBytes64 0x8000000000000007#64) physAvail slotsAvail e
              rb0 rb78 hcode hven hmm hsp0 hsp_bound rfl ((CsAboveX25.refl rb0).of_sym_call rb78 hcs)
              (nonown_init_8 0x8000000000000007#64 7) hb1 hb2 hb3 hb4))

end ChunkedHeaderReceived

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<V1State.Chunked.HeaderReceived>`. -/
theorem merge_chunked_header_received_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State.Chunked.HeaderReceived) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hvec_max : chunkedHeaderReceivedMaxVecLen msg + bs.length ≤ deps.maxVecCap)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedHeaderReceivedAtom pl) (hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl) (h_ro_cst16_40 : ctx ⊢ RODataAtomLoaded cst16_off40Atom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedHeaderReceivedAtom.id chunkedHeaderReceivedCallOffs)
    (hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedHeaderReceivedAtom.id) ctx
      (prostMessageMergeSpec ChunkedHeaderReceivedPBOwn V1State.Chunked.HeaderReceived.mergeField
        m.Heap m.Block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed V1State.Chunked.HeaderReceived.mergeField deps.stepPhys deps.errPhys 3 wt msg bs 99)
        (mergeSlotsNeed V1State.Chunked.HeaderReceived.mergeField deps.stepSlots deps.errSlots 3 wt msg bs 99)
        (deps.levelStackNeed 2)) :=
  merge_chunked_header_received_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr dataPtr
    dq msg bs physAvail slotsAvail wt hbs_max hvec_max (fun _ => hgrow_min) (fun h => nomatch h)
    hcode hcode_pd hcode_auth h_ro_cst16_40 h_ro_cst8_48 hven hven_pd hven_auth

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedHR
