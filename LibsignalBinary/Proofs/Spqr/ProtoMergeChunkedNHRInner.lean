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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHRBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit

/-!
# SPQR v1.6.0 `Chunked::NoHeaderReceived` Inlined Inner Loop (`ProtoMergeChunkedNHRInner`)

Proves `0-sorry` correctness of the inlined `V1State.Unchunked.NoHeaderReceived` inner loop (`0x198`)
inside `prost::encoding::message::merge<V1State.Chunked.NoHeaderReceived>` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHRInner

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToU32 ptsToU8 ptsToUninit regsOwn StackBelow Reaches
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_remerge_eq length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialDecoder pbToProtoPolyDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_unchunked_noHeaderReceived_mergeField
  protoPrefixStep_chunked_noHeaderReceived_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn PolynomialDecoderPBOwn
  OptPolyDecoderPBOwn UnchunkedNoHeaderReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeChunkedNoHeaderReceivedAtom
  skipField_suffix mergeMessage_suffix decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6
  decodeKey_err_of_zero_tag decodeKey_ok_of_checks ProstSubCursorOwn prostErrStepPhys
  prostErrStepSlots prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX26 SavedFrame128X26
  regs_x26_norm regs_with_x0 regs_with_x0_x1 ofNat_le_iff ofNat_lt_iff ofNat_eq_iff
  wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero
  reaches_forget_sub_cursor refold_sub_cursor join_pts_8_8 join_pts_8_1_1
  uninit_8_eq uninit_8_8_eq nonown_init_8 nonown_init_append spFrame_align16
  cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHRBase (chunkedNoHeaderReceivedMaxVecLen
  reaches_optAuth_to_uninit protoAuth_open protoAuth_close nhrOwn_of_some_uc
  inner_exit_ok_field nhr_hout_err nhr_hout_split nhr_hcan_sc
  nhrPost OuterCtx InnerCtx NhrOuterIH NhrInnerIH nhr_err2b8 nhr_err2ac nhr_err398)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU AuthFlexOwn SpqrProtoCodecDepsU
  err_from_uninit_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_varint_le stackNeedU_sub_le authStepCanon ucNoHeaderRecvStepCanon chunkedNHRStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (authFlexOwn_default_of_stps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU
  inner_none_of_field_err_gen inner_none_of_dk_err_gen inner_none_of_eof_gen
  inner_has_step_lin innerBudgetU_varint_le innerBudgetU_err_of_none
  innerBudgetU_step_not_canon innerBudgetU_step_ok
  innerBudgetU_sub_msg_budget innerBudgetU_exit_loopU)

theorem split_optPolyDec_none_tail (ptr : BitVec 64) (tail : List (BitVec 8)) (htail : tail.length = 32) :
    ptsTo (ptr + 8#64) .full tail ⊢
      ptsTo (ptr + 8#64) .full (tail.take 25) ∗ ptsTo (ptr + 33#64) .full (tail.drop 25) := by
  have htake : (tail.take 25).length = 25 := by simp [htail]
  have hdrop : (tail.drop 25).length = 7 := by simp [htail]
  have hsplit := ptsTo_append (addr := ptr + 8#64) (dq := .full)
    (bs1 := tail.take 25) (bs2 := tail.drop 25) (by rw [htake, hdrop]; decide)
  rw [List.take_append_drop, htake, show (ptr + 8#64) + 25#64 = ptr + 33#64 by rw [BitVec.add_assoc]; rfl] at hsplit
  exact Entails.of_eq hsplit

private theorem optPolyDec_none_to_uninit (ptr : BitVec 64) (tail25 : List (BitVec 8)) (ht25 : tail25.length = 25) :
    (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail25) ⊢
      |==> (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 1) := by
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail25)
    (by rw [length_leBytes64, ht25]; decide)).symm
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length := by rw [length_leBytes64]
  have hlen : (leBytes64 vecNoneNicheWord ++ tail25).length = 33 := by rw [List.length_append, length_leBytes64, ht25]
  rw [ptsToUninit_remerge_eq (base := ptr + 16#64) (addr2 := ptr + 32#64) (m := 16) (n := 1) (outCap := 17)
        (by decide) (by rw [BitVec.add_assoc]; rfl) (by decide),
      ptsToUninit_remerge_eq (base := ptr) (addr2 := ptr + 16#64) (m := 16) (n := 17) (outCap := 33)
        (by decide) rfl (by decide)]
  rw [h8, hjoin, ← hlen]; exact ptsTo_uninit_of_full ptr _

theorem reaches_optPolyDec_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail25 : List (BitVec 8)} (ht25 : tail25.length = 25)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail25) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 1) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hsplit
    (Entails.trans (sepConj_mono_left _ (optPolyDec_none_to_uninit ptr tail25 ht25)) (bupd_frame_r _ _))) hk

@[expose] def PolyDecTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (d : PolynomialDecoder) (cap : Nat) : SepProp :=
  let pb := pbToProtoPolyDecoder d
  ∃ₛ pad : List (BitVec 8), ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 7 ∧ ptr.toNat + 24 ≤ 2 ^ 64 ∧
      pb.pts.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
    (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full pb.pts ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.pts.length * 24)) ((cap - pb.pts.length) * 24) ∗
        block bufPtr (cap * 24) else emp)) ∗
    ptsToU32 (ptr + 0x18#64) .full pb.ptsNeeded ∗ ptsToU32 (ptr + 0x1c#64) .full pb.polys ∗
    ptsToU8 (ptr + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8) ∗ ptsTo (ptr + 0x21#64) .full pad

theorem polyDec_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (d : PolynomialDecoder) :
    PolynomialDecoderPBOwn block ptr .full d ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ PolyDecTail block ptr d cap := by
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
  apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; rintro ⟨hb40, hpad⟩
  conv in SpqrNestedByteVecOwn block ptr .full _ => unfold SpqrNestedByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left (by omega : cap < 2 ^ 63) ?_
  rw [Carbon.sepConj_assoc]; refine sepConj_mono_right _ ?_; unfold PolyDecTail; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pad); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hb40, hpad, hb24, hle, hcap24, hbnz, hal, hbc⟩ (by sep_perm)

theorem polyDec_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (d : PolynomialDecoder) (cap : Nat) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ PolyDecTail block ptr d cap) ⊢
      PolynomialDecoderPBOwn block ptr .full d := by
  unfold PolyDecTail PolynomialDecoderPBOwn ProtoPolyDecoderOwn; dsimp only
  rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro pad
  rw [Carbon.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [Carbon.sepConj_comm]; simp only [Carbon.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb40, hpad, hb24, hle, hcap24, hbnz, hal, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left ⟨hb40, hpad⟩ ?_
  conv in SpqrNestedByteVecOwn block ptr .full _ => unfold SpqrNestedByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ cap)
  rw [Carbon.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [Carbon.sepConj_assoc]
  refine pure_sepConj_intro_left ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩ ?_
  unfold ptsToU64; sep_perm

section InnerLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.NoHeaderReceived) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
private theorem nhr_inner_tag1 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.NoHeaderReceived}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat) (ih_in : NhrInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.NoHeaderReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length) (hlt_dvk : rest_in.length < cur_in.length)
    (hwt0 : ((keyVal_in &&& 7#64) == 0#64) = true ↔ wt_in = .varint)
    (hdk_in : decodeKey cur_in = .ok ((1#32, wt_in), rest_in))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = keyVal_in &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hx23 : rb.x23 = vecNoneNicheWord)
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = 8#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX26 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x208#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        OptPolyDecoderPBOwn block msgPtr .full curM.receivingHdr ∗
        UnchunkedNoHeaderReceivedPBOwn block (msgPtr + 0x28#64) .full curU ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have ⟨hsp_al, hsp48, _, hsp10⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv210 := veneerAt_of_all oc.hven (off := 0x210); have hv34c := veneerAt_of_all oc.hven (off := 0x34c)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal_in &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := vecNoneNicheWord, x24 := 1#64,
        x25 := 8#64, x26 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_branch hwt_nz
  · have hwt_ne : wt_in ≠ .varint := fun heq => (by simpa using hwt_nz : keyVal_in &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
    have hmf_in : V1State.Unchunked.NoHeaderReceived.mergeField curU 1#32 wt_in rest_in 97 =
        .error (.unexpectedWireType .varint wt_in) := by
      simp only [V1State.Unchunked.NoHeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_ne rest_in hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
      (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
    subst hlin
    obtain ⟨hpa_in, hsa_in⟩ := hb_in
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    sym_steps to 0x34c
    have h10 : (rb0.sp - 128#64) + 9#64 + 1#64 = (rb0.sp - 128#64) + 10#64 := by rw [BitVec.add_assoc]; rfl
    rw [h10]
    sep_rw [Entails.of_eq (join_pts_8_1_1 (rb0.sp - 128#64) 0x8000000000000006#64 ((keyVal_in &&& 7#64).truncate 8) 0#8 hsp10)]
    obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [(keyVal_in &&& 7#64).truncate 8, 0#8] 6 (by simp)
    have hp_f : prostErrStepPhys ≤ pa_in := by omega
    have hs_f : prostErrStepSlots ≤ sa_in := by omega
    have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 128 := by
      dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
    sym_call (err_from_uninit_u_ok deps rfl (rb0.sp - 128#64)
      (leBytes64 0x8000000000000006#64 ++ [(keyVal_in &&& 7#64).truncate 8, 0#8]) 1 pa_in sa_in)
    sym_steps to 0x398; sym_bind_regs rb398
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre ?_
        (nhr_err398 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some curU } rb_ret.x0 (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots)
          e rb0 rb398 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb398 hcs)
          (by omega) (by omega) (by omega) (by omega)))
    sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; sep_perm
  · have hwt_eq : wt_in = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0x210
    have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps protoPrefixStep_unchunked_noHeaderReceived_mergeField
      ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (nhr_hout_split curM rest) ic.hb hb_in
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 128 :=
      stackNeedU_varint_le deps 2 5600 128 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest_in = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint rest_in with edv | ⟨v, r⟩
        · exfalso
          have hmf_c : V1State.Unchunked.NoHeaderReceived.mergeField curU 1#32 .varint rest_in 97 = .error edv := by
            simp only [V1State.Unchunked.NoHeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_c, Bind.bind, Except.bind]
          exact nomatch (innerBudgetU_err_of_none
            protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
            oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
            (inner_none_of_field_err_gen hgt_in hdk_in hmf_c) hloop_in ic.hloop_out ic.hb hb_in).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega) hdv_ok)
    rcases hdv_f : decodeVarint rest_in with edv | ⟨v, rest_in'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      have hmf_in : V1State.Unchunked.NoHeaderReceived.mergeField curU 1#32 .varint rest_in 97 = .error edv := by
        simp only [V1State.Unchunked.NoHeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_f, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
        (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      obtain ⟨hpa_in, hsa_in⟩ := hb_in
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x21c; sym_branch hcbnz
      · sym_steps to 0x398; sym_bind_regs rb398
        refine Reaches.mono_pre ?_
          (nhr_err398 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited { curM with uc := some curU } rb_ret.x1 pa' sa' e rb0 rb398 hcode oc.hven hmm
            oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb398 hcs) (by omega) (by omega) (by omega) (by omega))
        sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; sep_perm
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf_in : V1State.Unchunked.NoHeaderReceived.mergeField curU 1#32 .varint rest_in 97 =
          .ok ({ curU with epoch := v }, rest_in') := by
        simp only [V1State.Unchunked.NoHeaderReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_ok hdv_f, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_noHeaderReceived_mergeField
        hcur_in_le hgt_in hdk_in hmf_in (costP := 0) (costS := 0) (nextF := ())
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [ucNoHeaderRecvStepCanon])
        (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_in hb_in
      sym_open_inv [UnchunkedNoHeaderReceivedPBOwn] as ⟨hb56⟩
      have h58 : (msgPtr + 0x28#64) + 0x30#64 = msgPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
      dsimp only [ptsToU64]; rw [h58]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0x198; sym_bind_regs rbNext
      refine Reaches.mono_pre ?_ (ih_in { curU with epoch := v } rest_in' pa_in sa_in rbNext
        (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
      dsimp only [UnchunkedNoHeaderReceivedPBOwn, ptsToU64]; rw [h58]; sep_frame

private theorem ucOwn_auth_some (ptr : BitVec 64) (curU : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (hb : ptr.toNat + 0x38 ≤ 2 ^ 64) :
    (ProtoAuthenticatorOwn block ptr .full a ∗ ptsToU64 (ptr + 0x30#64) .full curU.epoch) ⊢
      UnchunkedNoHeaderReceivedPBOwn block ptr .full { curU with auth := some a } :=
  pure_sepConj_intro_left hb Entails.rfl

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
private theorem nhr_inner_tag2_at1f4 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.NoHeaderReceived}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat) (ih_in : NhrInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.NoHeaderReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (hb56 : (msgPtr + 0x28#64).toNat + 0x38 ≤ 2 ^ 64)
    (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length) (hlt_dvk : rest_in.length < cur_in.length)
    (hauth_can : mode = .canon → curU.auth = none)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (hdk_in : decodeKey cur_in = .ok ((2#32, wt_in), rest_in))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = keyVal_in &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hx23 : rb.x23 = vecNoneNicheWord)
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = 8#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX26 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        OptPolyDecoderPBOwn block msgPtr .full curM.receivingHdr ∗
        AuthFlexOwn (mode == .canon, mode == .canon) block (msgPtr + 0x28#64) (curU.auth.getD default) ∗
        ptsToU64 ((msgPtr + 0x28#64) + 0x30#64) .full curU.epoch ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv1fc := veneerAt_of_all oc.hven (off := 0x1fc)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hin_err : ∀ es, mergeMessage ProtoAuthenticator.mergeField wt_in (curU.auth.getD default) rest_in 97 = .error es →
      V1State.Unchunked.NoHeaderReceived.mergeField curU 2#32 wt_in rest_in 97 = .error es := by
    intro es he
    simp only [V1State.Unchunked.NoHeaderReceived.mergeField, show (2#32 == 1#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_err he, Bind.bind, Except.bind]
  have hin_ok : ∀ a' r', mergeMessage ProtoAuthenticator.mergeField wt_in (curU.auth.getD default) rest_in 97 = .ok (a', r') →
      ∃ nextU, V1State.Unchunked.NoHeaderReceived.mergeField curU 2#32 wt_in rest_in 97 = .ok (nextU, r') := by
    intro a' r' hok
    exact ⟨{ curU with auth := some a' }, by
      simp only [V1State.Unchunked.NoHeaderReceived.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
  have ⟨hp_auth, hs_auth, hauth_sub_can, hcan_eq⟩ := innerBudgetU_sub_msg_budget
    (subSc := authStepCanon) (subF0 := (mode == .canon, mode == .canon)) (nextF := ())
    protoPrefixStep_unchunked_noHeaderReceived_mergeField
    (by decide : 1 ≤ 3) ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in hdk_in
    (nhr_hout_err curM rest) (nhr_hout_split curM rest) hin_err hin_ok
    (fun hcan f' p s hsc => by
      have hnone := hauth_can hcan
      subst hcan
      simp only [ucNoHeaderRecvStepCanon, show (2#32 == 1#32) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, hnone, Option.isNone_none, ↓reduceIte] at hsc
      rw [hnone]; dsimp only [Option.getD]
      rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) default rest_in 97 with _ | ⟨rf, p0, s0⟩
      · simp [hmc] at hsc
      · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, by simpa using hmc⟩)
    hloop_in ic.hb hb_in
  have hneed_auth : deps.stackNeedU 0 5360 ≤ deps.stackNeedU 2 5600 - 128 :=
    stackNeedU_sub_le deps 0 2 5360 5600 128 (by omega) (by omega) (by omega)
  have htr_wt := hwt_tr8.symm; have hlen_lt62 : rest_in.length < 2 ^ 62 := by omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal_in &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := vecNoneNicheWord, x24 := 1#64,
        x25 := 8#64, x26 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x1fc
  generalize ha0 : curU.auth.getD default = a0 at hp_auth hs_auth hauth_sub_can hcan_eq ⊢
  sym_call (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps (msgPtr + 0x28#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest_in.length)) dq (mode == .canon, mode == .canon) a0 rest_in
    pa_in sa_in wt_in (by omega) hauth_sub_can oc.hcode_auth oc.h_ro oc.hven_auth))
  rcases hma0 : mergeMessage ProtoAuthenticator.mergeField wt_in a0 rest_in 97 with ea | ⟨a', rest_in'⟩ <;>
    (have hma := ha0 ▸ hma0; dsimp only)
  · sym_open_inv as ⟨aErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    have hmf_in : V1State.Unchunked.NoHeaderReceived.mergeField curU 2#32 wt_in rest_in 97 = .error ea :=
      hin_err ea hma
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
      (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
    subst hlin
    obtain ⟨hpa_in, hsa_in⟩ := hb_in
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
    unfold mergePhysNeed at hpa_sub; rw [hma0] at hpa_sub; dsimp only at hpa_sub
    unfold mergeSlotsNeed mergePhysNeed at hsa_sub; rw [hma0] at hsa_sub; dsimp only at hsa_sub
    have hmul_p : deps.stepPhys * (innerRest0.length - cur_in.length) + deps.stepPhys * rest_in.length ≤ deps.stepPhys * rest.length := by
      rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left deps.stepPhys (by omega)
    have hmul_s : deps.stepSlots * (innerRest0.length - cur_in.length) + deps.stepSlots * rest_in.length ≤ deps.stepSlots * rest.length := by
      rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left deps.stepSlots (by omega)
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x398; sym_bind_regs rb398
      refine Reaches.mono_pre ?_
        (nhr_err398 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some { curU with auth := some aErr } } rb_ret.x0 pa' sa' e
          rb0 rb398 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb398 hcs)
          (by omega) (by omega) (by omega) (by omega))
      sep_rw [ucOwn_auth_some (block := block) (msgPtr + 0x28#64) curU aErr hb56]
      sep_rw [nhrOwn_of_some_uc block msgPtr curM { curU with auth := some aErr } ic.hb96]; sep_perm
  · sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_a, _⟩ := mergeMessage_suffix hma0
    have hmf_in : V1State.Unchunked.NoHeaderReceived.mergeField curU 2#32 wt_in rest_in 97 =
        .ok ({ curU with auth := some a' }, rest_in') := by
      simp only [V1State.Unchunked.NoHeaderReceived.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hma, Bind.bind, Except.bind]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_noHeaderReceived_mergeField
      hcur_in_le hgt_in hdk_in hmf_in (nextF := ())
      (costP := msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
      (costS := msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
      (fun hlin => by
        subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU]
        unfold mergeSlotsNeed mergePhysNeed; rw [hma0]; dsimp only
        exact ⟨Nat.mul_le_mul_left deps.stepPhys (by omega), Nat.mul_le_mul_left deps.stepSlots (by omega)⟩)
      hcan_eq hpa_sub hsa_sub hloop_in hb_in
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x198; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_
      (ih_in { curU with auth := some a' } rest_in' pa' sa' rbNext
        (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    sep_rw [ucOwn_auth_some (block := block) (msgPtr + 0x28#64) curU a' hb56]; sep_perm

set_option linter.unusedSectionVars false in
private theorem nhr_inner_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.NoHeaderReceived}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat) (ih_in : NhrInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.NoHeaderReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length) (hlt_dvk : rest_in.length < cur_in.length)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (hwt0 : ((keyVal_in &&& 7#64) == 0#64) = true ↔ wt_in = .varint)
    (hdk_in : decodeKey cur_in = .ok (((keyVal_in.truncate 32) >>> 3, wt_in), rest_in))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = keyVal_in &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal_in.truncate 32) >>> 3)))
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hx23 : rb.x23 = vecNoneNicheWord)
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = 8#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX26 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x1cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        OptPolyDecoderPBOwn block msgPtr .full curM.receivingHdr ∗
        UnchunkedNoHeaderReceivedPBOwn block (msgPtr + 0x28#64) .full curU ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv18c := veneerAt_of_all oc.hven (off := 0x18c); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal_in &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal_in.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr, x22 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x23 := vecNoneNicheWord, x24 := 1#64, x25 := 8#64,
        x26 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x1d0; sym_branch htag1
  · have ht1 : (keyVal_in.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    rw [ht1] at hdk_in; sym_bind_regs rb208
    exact Reaches.mono_pre (by sep_perm)
      (nhr_inner_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
        fuel_in ih_in curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb208
        hfuel_in hcur_in_le hgt_in hlt_dvk hwt0 hdk_in rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hcs0.of_step rb208) hloop_in hb_in)
  · have ht1_ne : (keyVal_in.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    sym_steps to 0x1d8; sym_branch htag2_ne
    · have ht2_ne : (keyVal_in.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
      have hlin := innerBudgetU_step_not_canon hgt_in hdk_in (by simp [ucNoHeaderRecvStepCanon, ht1_ne, ht2_ne]) hb_in
      subst hlin
      have ⟨hbp, hbs⟩ := ic.hb; have ⟨hpa_in, hsa_in⟩ := hb_in
      have hc_p := inner_has_step_lin protoPrefixStep_unchunked_noHeaderReceived_mergeField
        ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (nhr_hout_split curM rest) hbp hpa_in
      have hc_s := inner_has_step_lin protoPrefixStep_unchunked_noHeaderReceived_mergeField
        ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (nhr_hout_split curM rest) hbs hsa_in
      sym_steps to 0x18c; have htr_wt := hwt_tr8.symm; have htr_tag := w_lsr3_trunc_eq keyVal_in
      have hsk_p : deps.skipPhys ≤ pa_in := by omega
      have hsk_s : deps.skipSlots ≤ sa_in := by omega
      have hneed_sk : deps.skipStack ≤ deps.stackNeedU 2 5600 - 128 := by
        dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      sym_call (sub_skip_field_u_ok deps rfl wt_in ((keyVal_in.truncate 32) >>> 3) 97
        bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega))
      rcases hsk : skipField wt_in ((keyVal_in.truncate 32) >>> 3) rest_in 97 with esk | rest_in'
      · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
        sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 2)]
        have hmf_in : V1State.Unchunked.NoHeaderReceived.mergeField curU
            ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .error esk := by
          simp only [V1State.Unchunked.NoHeaderReceived.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
        obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
          protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
          oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
          (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
        have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        sym_steps to 0x194; sym_branch hcbnz
        · sym_bind_regs rb2b8
          refine Reaches.mono_pre ?_
            (nhr_err2b8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
              .lengthDelimited { curM with uc := some curU } pa' sa' e rb0 rb2b8 hcode oc.hven hmm oc.hsp0
              oc.hsp_bound rfl (hcs0.of_sym_call rb2b8 hcs) (by omega) (by omega) (by omega) (by omega))
          sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; sep_perm
        · exfalso; exact hbox_ne (by simpa using hcbnz)
      · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
        have hmf_in : V1State.Unchunked.NoHeaderReceived.mergeField curU
            ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .ok (curU, rest_in') := by
          simp only [V1State.Unchunked.NoHeaderReceived.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok (mode := .linear)
          protoPrefixStep_unchunked_noHeaderReceived_mergeField hcur_in_le hgt_in hdk_in hmf_in
          (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
          (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_in hb_in
        conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
        sym_steps to 0x198; sym_bind_regs rbNext
        exact Reaches.mono_pre (by sep_perm)
          (ih_in curU rest_in' pa_in sa_in rbNext (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    · have ht2 : (keyVal_in.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
      rw [ht2] at hdk_in; sym_open_inv [UnchunkedNoHeaderReceivedPBOwn] as ⟨hb56⟩
      rcases hauth : curU.auth with _ | a
      · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail40, hb48, ht40⟩; sym_steps to 0x1e8
        refine reaches_optAuth_to_uninit (msgPtr + 0x28#64) ht40 (by sep_frame; exact Entails.rfl) ?_
        have h38 : (msgPtr + 0x28#64) + 16#64 = msgPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
        have h48 : (msgPtr + 0x28#64) + 32#64 = msgPtr + 0x48#64 := by rw [BitVec.add_assoc]; rfl
        rw [h38, h48]; sym_steps to 0x1f4; sym_bind_regs rb1f4
        have hdef_a : curU.auth.getD default = default := by rw [hauth]; rfl
        refine Reaches.mono_pre ?_
          (nhr_inner_tag2_at1f4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
            fuel_in ih_in curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb1f4 hb56
            hfuel_in hcur_in_le hgt_in hlt_dvk (fun _ => hauth) hwt_tr8 hdk_in rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (hcs0.of_step rb1f4) hloop_in hb_in)
        rw [hdef_a, ← h38, ← h48]
        sep_rw [authFlexOwn_default_of_stps (mode == .canon) block (msgPtr + 0x28#64) hb48]; sep_perm
      · have hlin := innerBudgetU_step_not_canon hgt_in hdk_in (by simp [ucNoHeaderRecvStepCanon, hauth]) hb_in
        subst hlin
        dsimp only [OptProtoAuthenticatorOwn]
        sep_rw [protoAuth_open block (msgPtr + 0x28#64) a]; sym_open_inv as ⟨cap, hcap63⟩
        sym_steps to 0x1e4; sym_branch hcmn1
        · sym_bind_regs rb1f4; have hdef_a : curU.auth.getD default = a := by rw [hauth]; rfl
          refine Reaches.mono_pre ?_
            (nhr_inner_tag2_at1f4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
              fuel_in ih_in curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb1f4 hb56
              hfuel_in hcur_in_le hgt_in hlt_dvk (fun h => nomatch h) hwt_tr8 hdk_in rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (hcs0.of_step rb1f4) hloop_in hb_in)
          rw [hdef_a, show AuthFlexOwn (BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x28#64) a =
            ProtoAuthenticatorOwn block (msgPtr + 0x28#64) .full a from rfl]
          sep_rw [protoAuth_close block (msgPtr + 0x28#64) a cap hcap63]; sep_perm
        · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)

set_option linter.unusedSectionVars false in
private theorem nhr_inner_key_checks {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.NoHeaderReceived}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat) (ih_in : NhrInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.NoHeaderReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (pa_in sa_in : Nat) (rb : MachineRegs)
    (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hdv_k : decodeVarint cur_in = .ok (keyVal_in, rest_in))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = 0#64) (hx1 : rb.x1 = keyVal_in)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hx23 : rb.x23 = vecNoneNicheWord)
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = 8#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX26 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x1b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        OptPolyDecoderPBOwn block msgPtr .full curM.receivingHdr ∗
        UnchunkedNoHeaderReceivedPBOwn block (msgPtr + 0x28#64) .full curU ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have ⟨_, _, hsp16, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_dvin := decodeVarint_length_lt ic.hdv_in; have hlt_dvk := decodeVarint_length_lt hdv_k
  have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
  have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := 0#64, x1 := keyVal_in, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := vecNoneNicheWord, x24 := 1#64,
        x25 := 8#64, x26 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x1b4; sym_branch hhi32
  · have hdk_err := decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
      (inner_none_of_dk_err_gen hgt_in hdk_err) hloop_in ic.hloop_out ic.hb hb_in
    subst hlin
    obtain ⟨hpa_in, hsa_in⟩ := hb_in
    sym_steps to 0x2ac
    sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 128#64) 0x8000000000000004#64 keyVal_in hsp16),
            Entails.of_eq (uninit_8_8_eq (rb0.sp - 128#64) 0x8000000000000004#64 keyVal_in)]; sym_bind_regs rb2ac
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre ?_
        (nhr_err2ac deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some curU } (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal_in)
          pa_in sa_in e rb0 rb2ac hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb2ac)
          (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal_in) 4 (by rw [length_leBytes64]; decide))
          (by omega) (by omega) (by omega) (by omega)))
    sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; sep_perm
  · have hhi_eq : keyVal_in >>> 32 = 0#64 := by simpa using hhi32
    sym_steps to 0x1c0; sym_branch hwt6
    · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
        (inner_none_of_dk_err_gen hgt_in hdk_err) hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      obtain ⟨hpa_in, hsa_in⟩ := hb_in
      sym_steps to 0x2ac
      sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 128#64) 0x8000000000000003#64 (keyVal_in &&& 7#64) hsp16),
              Entails.of_eq (uninit_8_8_eq (rb0.sp - 128#64) 0x8000000000000003#64 (keyVal_in &&& 7#64))]; sym_bind_regs rb2ac
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre ?_
          (nhr_err2ac deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited { curM with uc := some curU } (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal_in &&& 7#64))
            pa_in sa_in e rb0 rb2ac hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb2ac)
            (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal_in &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
            (by omega) (by omega) (by omega) (by omega)))
      sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; sep_perm
    · have hwt_lt : (keyVal_in &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      sym_steps to 0x1c8; sym_branch htag0
      · have ht0 : (keyVal_in.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
          protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
          oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
          (inner_none_of_dk_err_gen hgt_in hdk_err) hloop_in ic.hloop_out ic.hb hb_in
        subst hlin
        obtain ⟨hpa_in, hsa_in⟩ := hb_in
        sym_steps to 0x2ac; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 128#64) 0x8000000000000005#64)]; sym_bind_regs rb2ac
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre ?_
            (nhr_err2ac deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
              .lengthDelimited { curM with uc := some curU } (leBytes64 0x8000000000000005#64) pa_in sa_in e rb0 rb2ac
              hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb2ac)
              (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega) (by omega) (by omega)))
        sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; sep_perm
      · have htag_ne0 : (keyVal_in.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨wt_in, hwt_tr8, hwt0, _hwt2, hdk_in⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        sym_bind_regs rb1cc
        exact Reaches.mono_pre (by sep_perm)
          (nhr_inner_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
            fuel_in ih_in curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb1cc hfuel_in hcur_in_le hgt_in hlt_dvk
            hwt_tr8 hwt0 hdk_in rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (hcs0.of_step rb1cc) hloop_in hb_in)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
private theorem nhr_inner_step {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0)
    {curM : V1State.Chunked.NoHeaderReceived} {cur rest innerRest0 : List (BitVec 8)}
    {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat)
    (ih_in : NhrInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.NoHeaderReceived) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat) (rb : MachineRegs)
    (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr)
    (hx21 : rb.x21 = slicePtr) (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat))
    (hx23 : rb.x23 = vecNoneNicheWord) (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = 8#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX26 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.NoHeaderReceived.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id + 0x1a4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X26 (rb0.sp - 128#64) rb0 ∗
        OptPolyDecoderPBOwn block msgPtr .full curM.receivingHdr ∗
        UnchunkedNoHeaderReceivedPBOwn block (msgPtr + 0x28#64) .full curU ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (nhrPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv1a8 := veneerAt_of_all oc.hven (off := 0x1a8); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps protoPrefixStep_unchunked_noHeaderReceived_mergeField
    ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (nhr_hout_split curM rest) ic.hb hb_in
  conv in regsOwn _ => rw [regs_x26_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26]
  sym_steps to 0x1a8
  have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 128 :=
    stackNeedU_varint_le deps 2 5600 128 (by omega) (by omega)
  have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur_in = .ok (v, r) := by
    cases mode
    · exact Or.inl rfl
    · rcases hdv_c : decodeVarint cur_in with edv | ⟨kv, r⟩
      · exfalso
        exact nomatch (innerBudgetU_err_of_none
          protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
          oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]))
          hloop_in ic.hloop_out ic.hb hb_in).1
      · exact Or.inr ⟨kv, r, rfl⟩
  sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur_in pa_in sa_in (by omega) hdv_ok)
  rcases hdv_k : decodeVarint cur_in with edv | ⟨keyVal_in, rest_in⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
      (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]))
      hloop_in ic.hloop_out ic.hb hb_in
    subst hlin
    obtain ⟨hpa_in, hsa_in⟩ := hb_in
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
    sym_steps to 0x2b8; sym_bind_regs rb2b8
    refine Reaches.mono_pre ?_
      (nhr_err2b8 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited { curM with uc := some curU } pa' sa' e rb0 rb2b8 hcode oc.hven hmm oc.hsp0 oc.hsp_bound
        rfl (hcs0.of_sym_call rb2b8 hcs) (by omega) (by omega) (by omega) (by omega))
    sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; dsimp only [rb2b8]; sep_perm
  · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
    conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
    sym_steps to 0x1b0; sym_bind_regs rb1b0
    exact Reaches.mono_pre (by sep_perm)
      (nhr_inner_key_checks deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
        fuel_in ih_in curU cur_in rest_in keyVal_in pa_in sa_in rb1b0 hfuel_in hcur_in_le hgt_in hdv_k
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rb1b0 hcs) hloop_in hb_in)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
theorem nhr_inner_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel_out : Nat)
    (ih_out : NhrOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel_out)
    {curM : V1State.Chunked.NoHeaderReceived} {cur rest innerRest0 : List (BitVec 8)}
    {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (hfuel_out : cur.length - (rest0.length - len.toNat) ≤ fuel_out + 1) (fuel_in : Nat) :
    NhrInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in := by
  refine Nat.strongRecOn fuel_in (fun fuel_in ih_in_strong curU cur_in pa_in sa_in rb
    hfuel_in hcur_in_le hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hcs0 hloop_in hb_in => ?_)
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hvec_cur := ic.hvec_cur
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hcur_lt64 : cur_in.length < 2 ^ 64 := by omega
  have hlim_lt64 : innerRest0.length - innerLen.toNat < 2 ^ 64 := by omega
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨h1a, h1b, hcur_sub, h2a, h2b, h2c⟩
  conv in regsOwn _ => rw [regs_x26_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26]
  sym_steps to 0x1a0; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur_in ⟨h1a, h1b, hcur_sub⟩ ⟨h2a, h2b, h2c⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur_in.length ≤ innerRest0.length - innerLen.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur_in.length ≠ innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (nhr_hout_err curM rest)
        (inner_none_of_eof_gen hle_lim hne_lim) hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      obtain ⟨hpa_in, hsa_in⟩ := hb_in
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      sym_steps to 0x2ac; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 128#64) 0x8000000000000008#64)]; sym_bind_regs rb2ac
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre ?_
          (nhr_err2ac deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited { curM with uc := some curU } (leBytes64 0x8000000000000008#64) pa_in sa_in e
            rb0 rb2ac hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb2ac)
            (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega) (by omega) (by omega)))
      sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; sep_perm
    · have heq_lim : cur_in.length = innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have hmf_ok := inner_exit_ok_field ic.hdv_in ic.hir_sub ic.hir_le hcur_sub ic.hlen_in heq_lim hloop_in
      have ⟨hloop_out', hb'⟩ := innerBudgetU_exit_loopU
        (nextFOut := ()) protoPrefixStep_chunked_noHeaderReceived_mergeField
        ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in heq_lim hmf_ok
        (nhr_hcan_sc ic.huc_can) ic.hloop_out ic.hb hb_in
      sym_steps to 0xa8; sym_bind_regs rbOut
      refine Reaches.mono_pre ?_
        (ih_out { curM with uc := some curU } cur_in pa_in sa_in rbOut
          (by omega) (by omega) (by dsimp only [chunkedNoHeaderReceivedMaxVecLen] at *; omega)
          rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rbOut) hloop_out' hb')
      sep_rw [nhrOwn_of_some_uc block msgPtr curM curU ic.hb96]; sep_perm
  · have hgt_in : innerRest0.length - innerLen.toNat < cur_in.length := by
      have : ¬ (cur_in.length ≤ innerRest0.length - innerLen.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    sym_bind_regs rb1a4
    exact Reaches.mono_pre (by sep_perm)
      (nhr_inner_step deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
        (fuel_in - 1) (fun u' c' p' s' r' hf => ih_in_strong (fuel_in - 1) (by omega) u' c' p' s' r' hf)
        curU cur_in pa_in sa_in rb1a4 (by omega) hcur_in_le hgt_in
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rb1a4) hloop_in hb_in)

end InnerLoop

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedNHRInner
