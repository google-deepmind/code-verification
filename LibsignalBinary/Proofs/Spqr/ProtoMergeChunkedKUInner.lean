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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit

/-!
# SPQR v1.6.0 `Chunked::KeysUnsampled` Inlined Inner Loop (`ProtoMergeChunkedKUInner`)

Proves `0-sorry` correctness of the inlined `V1State.Unchunked.KeysUnsampled` inner loop (`0x158`)
inside `prost::encoding::message::merge<V1State.Chunked.KeysUnsampled>` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUInner

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  pure_sepConj_intro_left length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_unchunked_keysUnsampled_mergeField
  protoPrefixStep_chunked_keysUnsampled_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn ChunkedKeysUnsampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeChunkedKeysUnsampledAtom
  skipField_suffix mergeMessage_suffix decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6
  decodeKey_err_of_zero_tag decodeKey_ok_of_checks ProstSubCursorOwn prostErrStepPhys
  prostErrStepSlots prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame128X25
  regs_x25_norm regs_with_x0 regs_with_x0_x1 ofNat_le_iff ofNat_lt_iff ofNat_eq_iff
  wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero
  reaches_forget_sub_cursor refold_sub_cursor join_pts_8_8 join_pts_8_1_1
  uninit_8_eq uninit_8_8_eq nonown_init_8 nonown_init_append spFrame_align16
  cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUBase (reaches_optAuth_to_uninit
  protoAuth_open protoAuth_close inner_exit_ok_field ku_hout_err ku_hout_split ku_hcan_sc
  kuPost OuterCtx InnerCtx KuOuterIH KuInnerIH ku_err268 ku_err25c ku_err334)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU AuthFlexOwn SpqrProtoCodecDepsU
  err_from_uninit_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_varint_le stackNeedU_sub_le authStepCanon ucKeysUnsampledStepCanon chunkedKUStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (authFlexOwn_default_of_stps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU
  inner_none_of_field_err_gen inner_none_of_dk_err_gen inner_none_of_eof_gen
  inner_has_step_lin innerBudgetU_varint_le innerBudgetU_err_of_none
  innerBudgetU_step_not_canon innerBudgetU_step_ok
  innerBudgetU_sub_msg_budget innerBudgetU_exit_loopU)

section InnerLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.KeysUnsampled) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
private theorem ku_inner_tag1 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.KeysUnsampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat) (ih_in : KuInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.KeysUnsampled) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length) (hlt_dvk : rest_in.length < cur_in.length)
    (hwt0 : ((keyVal_in &&& 7#64) == 0#64) = true ↔ wt_in = .varint)
    (hdk_in : decodeKey cur_in = .ok ((1#32, wt_in), rest_in))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = keyVal_in &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hx23 : rb.x23 = vecNoneNicheWord)
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX25 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.KeysUnsampled.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.KeysUnsampled.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.KeysUnsampled.mergeField ucKeysUnsampledStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id + 0x1c8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X25 (rb0.sp - 128#64) rb0 ∗
        UnchunkedKeysUnsampledPBOwn block msgPtr .full curU ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (kuPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have ⟨hsp_al, hsp48, _, hsp10⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv1d0 := veneerAt_of_all oc.hven (off := 0x1d0); have hv2e8 := veneerAt_of_all oc.hven (off := 0x2e8)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal_in &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := vecNoneNicheWord, x24 := 1#64,
        x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_branch hwt_nz
  · have hwt_ne : wt_in ≠ .varint := fun heq => (by simpa using hwt_nz : keyVal_in &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
    have hmf_in : V1State.Unchunked.KeysUnsampled.mergeField curU 1#32 wt_in rest_in 97 =
        .error (.unexpectedWireType .varint wt_in) := by
      simp only [V1State.Unchunked.KeysUnsampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_ne rest_in hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
      (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
    subst hlin
    obtain ⟨hbp, hbs⟩ := ic.hb; obtain ⟨hpa_in, hsa_in⟩ := hb_in
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    sym_steps to 0x2e8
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
    sym_steps to 0x334; sym_bind_regs rb334
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
        (ku_err334 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { uc := some curU } rb_ret.x0 (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots)
          e rb0 rb334 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb334 hcs)
          (by omega) (by omega) (by omega) (by omega)))
  · have hwt_eq : wt_in = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0x1d0
    have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps protoPrefixStep_unchunked_keysUnsampled_mergeField
      ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (ku_hout_split curM rest) ic.hb hb_in
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 128 :=
      stackNeedU_varint_le deps 2 5600 128 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest_in = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint rest_in with edv | ⟨v, r⟩
        · exfalso
          have hmf_c : V1State.Unchunked.KeysUnsampled.mergeField curU 1#32 .varint rest_in 97 = .error edv := by
            simp only [V1State.Unchunked.KeysUnsampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_c, Bind.bind, Except.bind]
          exact nomatch (innerBudgetU_err_of_none
            protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
            oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
            (inner_none_of_field_err_gen hgt_in hdk_in hmf_c) hloop_in ic.hloop_out ic.hb hb_in).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega) hdv_ok)
    rcases hdv_f : decodeVarint rest_in with edv | ⟨v, rest_in'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      have hmf_in : V1State.Unchunked.KeysUnsampled.mergeField curU 1#32 .varint rest_in 97 = .error edv := by
        simp only [V1State.Unchunked.KeysUnsampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_f, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
        (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      obtain ⟨hpa_in, hsa_in⟩ := hb_in
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x1dc; sym_branch hcbnz
      · sym_steps to 0x334; sym_bind_regs rb334
        exact Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
          (ku_err334 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited { uc := some curU } rb_ret.x1 pa' sa' e rb0 rb334 hcode oc.hven hmm
            oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb334 hcs) (by omega) (by omega) (by omega) (by omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf_in : V1State.Unchunked.KeysUnsampled.mergeField curU 1#32 .varint rest_in 97 =
          .ok ({ curU with epoch := v }, rest_in') := by
        simp only [V1State.Unchunked.KeysUnsampled.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_ok hdv_f, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_keysUnsampled_mergeField
        hcur_in_le hgt_in hdk_in hmf_in (costP := 0) (costS := 0) (nextF := ())
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [ucKeysUnsampledStepCanon])
        (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_in hb_in
      sym_open_inv [UnchunkedKeysUnsampledPBOwn] as ⟨hb56⟩
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0x158; sym_bind_regs rbNext
      refine Reaches.mono_pre ?_ (ih_in { curU with epoch := v } rest_in' pa_in sa_in rbNext
        (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
      dsimp only [UnchunkedKeysUnsampledPBOwn]; sep_frame

private theorem ucOwn_auth_some (curU : V1State.Unchunked.KeysUnsampled) (a : ProtoAuthenticator)
    (hb : msgPtr.toNat + 0x38 ≤ 2 ^ 64) :
    (ProtoAuthenticatorOwn block msgPtr .full a ∗ ptsToU64 (msgPtr + 0x30#64) .full curU.epoch) ⊢
      UnchunkedKeysUnsampledPBOwn block msgPtr .full { curU with auth := some a } :=
  pure_sepConj_intro_left hb Entails.rfl

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
private theorem ku_inner_tag2_at1b4 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.KeysUnsampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat) (ih_in : KuInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.KeysUnsampled) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (hb56 : msgPtr.toNat + 0x38 ≤ 2 ^ 64)
    (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length) (hlt_dvk : rest_in.length < cur_in.length)
    (hauth_can : mode = .canon → curU.auth = none)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (hdk_in : decodeKey cur_in = .ok ((2#32, wt_in), rest_in))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = keyVal_in &&& 7#64)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hx23 : rb.x23 = vecNoneNicheWord)
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX25 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.KeysUnsampled.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.KeysUnsampled.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.KeysUnsampled.mergeField ucKeysUnsampledStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id + 0x1b4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X25 (rb0.sp - 128#64) rb0 ∗
        AuthFlexOwn (mode == .canon, mode == .canon) block msgPtr (curU.auth.getD default) ∗
        ptsToU64 (msgPtr + 0x30#64) .full curU.epoch ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (kuPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv1bc := veneerAt_of_all oc.hven (off := 0x1bc)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hin_err : ∀ es, mergeMessage ProtoAuthenticator.mergeField wt_in (curU.auth.getD default) rest_in 97 = .error es →
      V1State.Unchunked.KeysUnsampled.mergeField curU 2#32 wt_in rest_in 97 = .error es := by
    intro es he
    simp only [V1State.Unchunked.KeysUnsampled.mergeField, show (2#32 == 1#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_err he, Bind.bind, Except.bind]
  have hin_ok : ∀ a' r', mergeMessage ProtoAuthenticator.mergeField wt_in (curU.auth.getD default) rest_in 97 = .ok (a', r') →
      ∃ nextU, V1State.Unchunked.KeysUnsampled.mergeField curU 2#32 wt_in rest_in 97 = .ok (nextU, r') := by
    intro a' r' hok
    exact ⟨{ curU with auth := some a' }, by
      simp only [V1State.Unchunked.KeysUnsampled.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
  have ⟨hp_auth, hs_auth, hauth_sub_can, hcan_eq⟩ := innerBudgetU_sub_msg_budget
    (subSc := authStepCanon) (subF0 := (mode == .canon, mode == .canon)) (nextF := ())
    protoPrefixStep_unchunked_keysUnsampled_mergeField
    (by decide : 1 ≤ 3) ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in hdk_in
    (ku_hout_err curM rest) (ku_hout_split curM rest) hin_err hin_ok
    (fun hcan f' p s hsc => by
      have hnone := hauth_can hcan
      subst hcan
      simp only [ucKeysUnsampledStepCanon, show (2#32 == 1#32) = false from rfl, beq_self_eq_true,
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
        x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x1bc
  generalize ha0 : curU.auth.getD default = a0 at hp_auth hs_auth hauth_sub_can hcan_eq ⊢
  sym_call (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps msgPtr bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest_in.length)) dq (mode == .canon, mode == .canon) a0 rest_in
    pa_in sa_in wt_in (by omega) hauth_sub_can oc.hcode_auth oc.h_ro oc.hven_auth))
  rcases hma0 : mergeMessage ProtoAuthenticator.mergeField wt_in a0 rest_in 97 with ea | ⟨a', rest_in'⟩ <;>
    (have hma := ha0 ▸ hma0; dsimp only)
  · sym_open_inv as ⟨aErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    have hmf_in : V1State.Unchunked.KeysUnsampled.mergeField curU 2#32 wt_in rest_in 97 = .error ea :=
      hin_err ea hma
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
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
    · sym_steps to 0x334; sym_bind_regs rb334
      refine Reaches.mono_pre ?_
        (ku_err334 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { uc := some { curU with auth := some aErr } } rb_ret.x0 pa' sa' e
          rb0 rb334 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb334 hcs)
          (by omega) (by omega) (by omega) (by omega))
      sep_rw [ucOwn_auth_some (block := block) msgPtr curU aErr hb56]
      dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm
  · sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_a, _⟩ := mergeMessage_suffix hma0
    have hmf_in : V1State.Unchunked.KeysUnsampled.mergeField curU 2#32 wt_in rest_in 97 =
        .ok ({ curU with auth := some a' }, rest_in') := by
      simp only [V1State.Unchunked.KeysUnsampled.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hma, Bind.bind, Except.bind]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_keysUnsampled_mergeField
      hcur_in_le hgt_in hdk_in hmf_in (nextF := ())
      (costP := msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
      (costS := msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
      (fun hlin => by
        subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU]
        unfold mergeSlotsNeed mergePhysNeed; rw [hma0]; dsimp only
        exact ⟨Nat.mul_le_mul_left deps.stepPhys (by omega), Nat.mul_le_mul_left deps.stepSlots (by omega)⟩)
      hcan_eq hpa_sub hsa_sub hloop_in hb_in
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x158; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_
      (ih_in { curU with auth := some a' } rest_in' pa' sa' rbNext
        (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    sep_rw [ucOwn_auth_some (block := block) msgPtr curU a' hb56]; sep_perm

set_option linter.unusedSectionVars false in
private theorem ku_inner_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.KeysUnsampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat) (ih_in : KuInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.KeysUnsampled) (cur_in rest_in : List (BitVec 8))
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
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX25 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.KeysUnsampled.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.KeysUnsampled.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.KeysUnsampled.mergeField ucKeysUnsampledStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id + 0x18c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X25 (rb0.sp - 128#64) rb0 ∗
        UnchunkedKeysUnsampledPBOwn block msgPtr .full curU ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (kuPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv14c := veneerAt_of_all oc.hven (off := 0x14c); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal_in &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal_in.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr, x22 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x23 := vecNoneNicheWord, x24 := 1#64, x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x190; sym_branch htag1
  · have ht1 : (keyVal_in.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    rw [ht1] at hdk_in; sym_bind_regs rb1c8
    exact Reaches.mono_pre (by sep_perm)
      (ku_inner_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
        fuel_in ih_in curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb1c8
        hfuel_in hcur_in_le hgt_in hlt_dvk hwt0 hdk_in rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (hcs0.of_step rb1c8) hloop_in hb_in)
  · have ht1_ne : (keyVal_in.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    sym_steps to 0x198; sym_branch htag2_ne
    · have ht2_ne : (keyVal_in.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
      have hlin := innerBudgetU_step_not_canon hgt_in hdk_in (by simp [ucKeysUnsampledStepCanon, ht1_ne, ht2_ne]) hb_in
      subst hlin
      have ⟨hbp, hbs⟩ := ic.hb; have ⟨hpa_in, hsa_in⟩ := hb_in
      have hc_p := inner_has_step_lin protoPrefixStep_unchunked_keysUnsampled_mergeField
        ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (ku_hout_split curM rest) hbp hpa_in
      have hc_s := inner_has_step_lin protoPrefixStep_unchunked_keysUnsampled_mergeField
        ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (ku_hout_split curM rest) hbs hsa_in
      sym_steps to 0x14c; have htr_wt := hwt_tr8.symm; have htr_tag := w_lsr3_trunc_eq keyVal_in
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
        have hmf_in : V1State.Unchunked.KeysUnsampled.mergeField curU
            ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .error esk := by
          simp only [V1State.Unchunked.KeysUnsampled.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
        obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
          protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
          oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
          (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
        have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        sym_steps to 0x154; sym_branch hcbnz
        · sym_bind_regs rb268
          exact Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
            (ku_err268 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
              .lengthDelimited { uc := some curU } pa' sa' e rb0 rb268 hcode oc.hven hmm oc.hsp0
              oc.hsp_bound rfl (hcs0.of_sym_call rb268 hcs) (by omega) (by omega) (by omega) (by omega))
        · exfalso; exact hbox_ne (by simpa using hcbnz)
      · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
        have hmf_in : V1State.Unchunked.KeysUnsampled.mergeField curU
            ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .ok (curU, rest_in') := by
          simp only [V1State.Unchunked.KeysUnsampled.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok (mode := .linear)
          protoPrefixStep_unchunked_keysUnsampled_mergeField hcur_in_le hgt_in hdk_in hmf_in
          (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
          (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_in hb_in
        conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
        sym_steps to 0x158; sym_bind_regs rbNext
        exact Reaches.mono_pre (by sep_perm)
          (ih_in curU rest_in' pa_in sa_in rbNext (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    · have ht2 : (keyVal_in.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
      rw [ht2] at hdk_in; sym_open_inv [UnchunkedKeysUnsampledPBOwn] as ⟨hb56⟩
      rcases hauth : curU.auth with _ | a
      · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail40, hb48, ht40⟩; sym_steps to 0x1a8
        refine reaches_optAuth_to_uninit msgPtr ht40 (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x1b4; sym_bind_regs rb1b4
        have hdef_a : curU.auth.getD default = default := by rw [hauth]; rfl
        refine Reaches.mono_pre ?_
          (ku_inner_tag2_at1b4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
            fuel_in ih_in curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb1b4 hb56
            hfuel_in hcur_in_le hgt_in hlt_dvk (fun _ => hauth) hwt_tr8 hdk_in rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (hcs0.of_step rb1b4) hloop_in hb_in)
        rw [hdef_a]
        have h32 : msgPtr + 16#64 + 16#64 = msgPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
        rw [h32]; sep_rw [authFlexOwn_default_of_stps (mode == .canon) block msgPtr hb48]; sep_perm
      · have hlin := innerBudgetU_step_not_canon hgt_in hdk_in (by simp [ucKeysUnsampledStepCanon, hauth]) hb_in
        subst hlin
        dsimp only [OptProtoAuthenticatorOwn]
        sep_rw [protoAuth_open block msgPtr a]; sym_open_inv as ⟨cap, hcap63⟩
        sym_steps to 0x1a4; sym_branch hcmn1
        · sym_bind_regs rb1b4; have hdef_a : curU.auth.getD default = a := by rw [hauth]; rfl
          refine Reaches.mono_pre ?_
            (ku_inner_tag2_at1b4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
              fuel_in ih_in curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb1b4 hb56
              hfuel_in hcur_in_le hgt_in hlt_dvk (fun h => nomatch h) hwt_tr8 hdk_in rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (hcs0.of_step rb1b4) hloop_in hb_in)
          rw [hdef_a, show AuthFlexOwn (BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon) block msgPtr a =
            ProtoAuthenticatorOwn block msgPtr .full a from rfl]
          sep_rw [protoAuth_close block msgPtr a cap hcap63]; sep_perm
        · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)

set_option linter.unusedSectionVars false in
private theorem ku_inner_key_checks {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.KeysUnsampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (fuel_in : Nat) (ih_in : KuInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in)
    (curU : V1State.Unchunked.KeysUnsampled) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (pa_in sa_in : Nat) (rb : MachineRegs)
    (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hdv_k : decodeVarint cur_in = .ok (keyVal_in, rest_in))
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = 0#64) (hx1 : rb.x1 = keyVal_in)
    (hx19 : rb.x19 = bufPtrPtr) (hx20 : rb.x20 = msgPtr) (hx21 : rb.x21 = slicePtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (hx23 : rb.x23 = vecNoneNicheWord)
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs0 : CsAboveX25 rb0 rb)
    (hloop_in : mergeLoopBin V1State.Unchunked.KeysUnsampled.mergeField
        (innerRest0.length - (innerRest0.length - innerLen.toNat))
        (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin V1State.Unchunked.KeysUnsampled.mergeField
        (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97)
    (hb_in : InnerBudgetU mode V1State.Unchunked.KeysUnsampled.mergeField ucKeysUnsampledStepCanon
      deps.stepPhys deps.stepSlots curPhys curSlots () (curM.uc.getD default) innerRest0
      (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysUnsampledAtom.id + 0x16c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 48 ∗ SavedFrame128X25 (rb0.sp - 128#64) rb0 ∗
        UnchunkedKeysUnsampledPBOwn block msgPtr .full curU ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
      (kuPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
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
        x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x174; sym_branch hhi32
  · have hdk_err := decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
      (inner_none_of_dk_err_gen hgt_in hdk_err) hloop_in ic.hloop_out ic.hb hb_in
    subst hlin
    obtain ⟨hpa_in, hsa_in⟩ := hb_in
    sym_steps to 0x25c
    sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 128#64) 0x8000000000000004#64 keyVal_in hsp16),
            Entails.of_eq (uninit_8_8_eq (rb0.sp - 128#64) 0x8000000000000004#64 keyVal_in)]; sym_bind_regs rb25c
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
      (Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
        (ku_err25c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { uc := some curU } (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal_in)
          pa_in sa_in e rb0 rb25c hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb25c)
          (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal_in) 4 (by rw [length_leBytes64]; decide))
          (by omega) (by omega) (by omega) (by omega)))
  · have hhi_eq : keyVal_in >>> 32 = 0#64 := by simpa using hhi32
    sym_steps to 0x180; sym_branch hwt6
    · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
        (inner_none_of_dk_err_gen hgt_in hdk_err) hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      obtain ⟨hpa_in, hsa_in⟩ := hb_in
      sym_steps to 0x25c
      sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 128#64) 0x8000000000000003#64 (keyVal_in &&& 7#64) hsp16),
              Entails.of_eq (uninit_8_8_eq (rb0.sp - 128#64) 0x8000000000000003#64 (keyVal_in &&& 7#64))]; sym_bind_regs rb25c
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
          (ku_err25c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited { uc := some curU } (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal_in &&& 7#64))
            pa_in sa_in e rb0 rb25c hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb25c)
            (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal_in &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
            (by omega) (by omega) (by omega) (by omega)))
    · have hwt_lt : (keyVal_in &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      sym_steps to 0x188; sym_branch htag0
      · have ht0 : (keyVal_in.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
          protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
          oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
          (inner_none_of_dk_err_gen hgt_in hdk_err) hloop_in ic.hloop_out ic.hb hb_in
        subst hlin
        obtain ⟨hpa_in, hsa_in⟩ := hb_in
        sym_steps to 0x25c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 128#64) 0x8000000000000005#64)]; sym_bind_regs rb25c
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
            (ku_err25c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
              .lengthDelimited { uc := some curU } (leBytes64 0x8000000000000005#64) pa_in sa_in e rb0 rb25c
              hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb25c)
              (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega) (by omega) (by omega)))
      · have htag_ne0 : (keyVal_in.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨wt_in, hwt_tr8, hwt0, _hwt2, hdk_in⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        sym_bind_regs rb18c
        exact Reaches.mono_pre (by sep_perm)
          (ku_inner_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
            fuel_in ih_in curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb18c hfuel_in hcur_in_le hgt_in hlt_dvk
            hwt_tr8 hwt0 hdk_in rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (hcs0.of_step rb18c) hloop_in hb_in)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
theorem ku_inner_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel_out : Nat)
    (ih_out : KuOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel_out)
    {curM : V1State.Chunked.KeysUnsampled} {cur rest innerRest0 : List (BitVec 8)}
    {innerLen : BitVec 64} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen curPhys curSlots)
    (hfuel_out : cur.length - (rest0.length - len.toNat) ≤ fuel_out + 1) (fuel_in : Nat) :
    KuInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen curPhys curSlots rb0 fuel_in := by
  refine Nat.strongRecOn fuel_in (fun fuel_in ih_in_strong curU cur_in pa_in sa_in rb
    hfuel_in hcur_in_le hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hcs0 hloop_in hb_in => ?_)
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, _, _⟩ := spFrame_align16 128 oc.hsp0 oc.hsp_bound
  have hv168 := veneerAt_of_all oc.hven (off := 0x168); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hcur_lt64 : cur_in.length < 2 ^ 64 := by omega
  have hlim_lt64 : innerRest0.length - innerLen.toNat < 2 ^ 64 := by omega
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨h1a, h1b, hcur_sub, h2a, h2b, h2c⟩
  conv in regsOwn _ => rw [regs_x25_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25]
  sym_steps to 0x160; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur_in ⟨h1a, h1b, hcur_sub⟩ ⟨h2a, h2b, h2c⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur_in.length ≤ innerRest0.length - innerLen.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur_in.length ≠ innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
        (inner_none_of_eof_gen hle_lim hne_lim) hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      obtain ⟨hpa_in, hsa_in⟩ := hb_in
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      sym_steps to 0x25c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 128#64) 0x8000000000000008#64)]; sym_bind_regs rb25c
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
          (ku_err25c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited { uc := some curU } (leBytes64 0x8000000000000008#64) pa_in sa_in e
            rb0 rb25c hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb25c)
            (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega) (by omega) (by omega)))
    · have heq_lim : cur_in.length = innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have hmf_ok := inner_exit_ok_field ic.hdv_in ic.hir_sub ic.hir_le hcur_sub ic.hlen_in heq_lim hloop_in
      have ⟨hloop_out', hb'⟩ := innerBudgetU_exit_loopU
        (nextFOut := ()) protoPrefixStep_chunked_keysUnsampled_mergeField
        ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in heq_lim hmf_ok
        (ku_hcan_sc ic.huc_can) ic.hloop_out ic.hb hb_in
      sym_steps to 0xbc; sym_bind_regs rbOut
      exact Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn]; sep_perm)
        (ih_out { uc := some curU } cur_in pa_in sa_in rbOut
          (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rbOut) hloop_out' hb')
  · have hgt_in : innerRest0.length - innerLen.toNat < cur_in.length := by
      have : ¬ (cur_in.length ≤ innerRest0.length - innerLen.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps protoPrefixStep_unchunked_keysUnsampled_mergeField
      ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (ku_hout_split curM rest) ic.hb hb_in
    sym_steps to 0x168
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 128 :=
      stackNeedU_varint_le deps 2 5600 128 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur_in = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint cur_in with edv | ⟨kv, r⟩
        · exfalso
          exact nomatch (innerBudgetU_err_of_none
            protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
            oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
            (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]))
            hloop_in ic.hloop_out ic.hb hb_in).1
        · exact Or.inr ⟨kv, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur_in pa_in sa_in (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur_in with edv | ⟨keyVal_in, rest_in⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ku_hout_err curM rest)
        (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]))
        hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      obtain ⟨hpa_in, hsa_in⟩ := hb_in
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x268; sym_bind_regs rb268
      exact Reaches.mono_pre (by dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn, rb268]; sep_perm)
        (ku_err268 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { uc := some curU } pa' sa' e rb0 rb268 hcode oc.hven hmm oc.hsp0 oc.hsp_bound
          rfl (hcs0.of_sym_call rb268 hcs) (by omega) (by omega) (by omega) (by omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rb16c
      exact Reaches.mono_pre (by sep_perm)
        (ku_inner_key_checks deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
          (fuel_in - 1) (fun u' c' p' s' r' hf => ih_in_strong (fuel_in - 1) (by omega) u' c' p' s' r' hf)
          curU cur_in rest_in keyVal_in pa_in sa_in rb16c (by omega) hcur_in_le hgt_in hdv_k
          rfl hx0_ret hx1_ret rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rb16c hcs) hloop_in hb_in)

end InnerLoop

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKUInner
