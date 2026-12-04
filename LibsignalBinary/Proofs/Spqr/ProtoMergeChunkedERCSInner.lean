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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSInnerTags
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit

/-!
# SPQR v1.6.0 `Chunked::EkReceivedCt1Sampled` Inlined Inner Loop (`ProtoMergeChunkedERCSInner`)

Proves `0-sorry` correctness of the inlined `V1State.Unchunked.Ct1SentEkReceived` inner loop (`0x1a0`)
inside `prost::encoding::message::merge<V1State.Chunked.EkReceivedCt1Sampled>` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSInner

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 regsOwn Reaches length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType decodeVarint decodeKey skipField)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
  protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (skipField_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostDecodeErrOwn_mono)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 regs_x25_norm regs_with_x0
  ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq
  err_ptr_ne_zero reaches_forget_sub_cursor refold_sub_cursor join_pts_8_8
  uninit_8_eq uninit_8_8_eq nonown_init_8 nonown_init_append cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSBase (spFrame144_bounds
  reaches_optAuth_to_uninit protoAuth_open protoAuth_close inner_exit_ok_field
  ercs_hout_err ercs_hout_split ercs_hcan_sc
  OuterCtx InnerCtx ErcsOuterIH ErcsInnerIH ercs_err334 ercs_err328)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSInnerTags (ercsOwn_of_uc
  InnerStep ercsInnerAt ercs_inner_tag1 ercs_inner_tag2_at230 ercs_inner_tag3
  ercs_inner_tag4 ercs_inner_tag5)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode AuthFlexOwn
  SpqrProtoCodecDepsU sub_decode_varint_u_ok sub_skip_field_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (stackNeedU_varint_le
  UcCt1SentEkRecvFlexOwn ucCt1SentEkRecvFlexOwn_to_own ucCt1SentEkRecvStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (authFlexOwn_default_of_stps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (inner_has_step_lin
  inner_none_of_eof_gen inner_none_of_dk_err_gen inner_none_of_field_err_gen
  innerBudgetU_err_of_none innerBudgetU_varint_le innerBudgetU_step_not_canon
  innerBudgetU_step_ok innerBudgetU_exit_loopU)

section InnerLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.EkReceivedCt1Sampled) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

set_option linter.unusedSectionVars false in
private theorem ercs_inner_skip_at290 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (fuel_in : Nat) (ih_in : ErcsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    (curF : Bool × Bool × Bool) (curU : V1State.Unchunked.Ct1SentEkReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (st : InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb)
    (hlt_dvk : rest_in.length < cur_in.length)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (ht1_ne : (keyVal_in.truncate 32) >>> 3 ≠ 1#32) (ht2_ne : (keyVal_in.truncate 32) >>> 3 ≠ 2#32)
    (ht3_ne : (keyVal_in.truncate 32) >>> 3 ≠ 3#32) (ht4_ne : (keyVal_in.truncate 32) >>> 3 ≠ 4#32)
    (ht5_ne : (keyVal_in.truncate 32) >>> 3 ≠ 5#32)
    (hdk_in : decodeKey cur_in = .ok (((keyVal_in.truncate 32) >>> 3, wt_in), rest_in))
    (hx0 : rb.x0 = keyVal_in &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal_in.truncate 32) >>> 3))) :
    ercsInnerAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x290#64 rb0 rb
      (UcCt1SentEkRecvFlexOwn curF block msgPtr curU) curM rest_in pa_in sa_in := by
  unfold ercsInnerAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := st.hcur_in_le; have hfuel_in := st.hfuel_in
  have ⟨hsp_al, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv298 := veneerAt_of_all oc.hven (off := 0x298); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hlin : mode = .linear := innerBudgetU_step_not_canon st.hgt_in hdk_in
    (by simp [ucCt1SentEkRecvStepCanon, ht1_ne, ht2_ne, ht3_ne, ht4_ne, ht5_ne]) st.hb_in
  subst hlin
  have ⟨hbp, hbs⟩ := ic.hb
  have ⟨hpa_in, hsa_in⟩ := st.hb_in
  have hc_p := inner_has_step_lin protoPrefixStep_unchunked_ct1SentEkReceived_mergeField ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in st.hcur_in_le st.hgt_in (ercs_hout_split curM rest) hbp hpa_in
  have hc_s := inner_has_step_lin protoPrefixStep_unchunked_ct1SentEkReceived_mergeField ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in st.hcur_in_le st.hgt_in (ercs_hout_split curM rest) hbs hsa_in
  conv in regsOwn _ => rw [st.rb_x0_x1_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0 hx1]
  sym_steps to 0x298; have htr_wt := hwt_tr8.symm; have htr_tag := w_lsr3_trunc_eq keyVal_in
  have hsk_p : deps.skipPhys ≤ pa_in := by omega
  have hsk_s : deps.skipSlots ≤ sa_in := by omega
  have hneed_sk : deps.skipStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  sym_call (sub_skip_field_u_ok deps rfl wt_in ((keyVal_in.truncate 32) >>> 3) 97
    bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega))
  rcases hsk : skipField wt_in ((keyVal_in.truncate 32) >>> 3) rest_in 97 with esk | rest_in'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 2)]
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU
        ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .error esk := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_iff_eq,
        ht1_ne, ht2_ne, ht3_ne, ht4_ne, ht5_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
    obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
      (inner_none_of_field_err_gen st.hgt_in hdk_in hmf_in) st.hloop_in ic.hloop_out ic.hb st.hb_in
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    sym_steps to 0x288; sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x334; sym_bind_regs rb334
      refine Reaches.mono_pre ?_ (ercs_err334 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited { curM with uc := some curU } pa' sa' e rb0 rb334 hcode oc.hven hmm oc.hsp0
        oc.hsp_bound rfl (st.hcs0.of_sym_call rb334 hcs) (by omega) (by omega) (by omega) (by omega))
      sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU,
        ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU
        ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .ok (curU, rest_in') := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_iff_eq,
        ht1_ne, ht2_ne, ht3_ne, ht4_ne, ht5_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok (mode := .linear) protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      st.hcur_in_le st.hgt_in hdk_in hmf_in (costP := 0) (costS := 0) (nextF := curF)
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h)
      (Nat.sub_le _ _) (Nat.sub_le _ _) st.hloop_in st.hb_in
    conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
    sym_steps to 0x1a0; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm)
      (ih_in curF curU rest_in' pa_in sa_in rbNext (by omega) (by omega)
        rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ercs_inner_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (fuel_in : Nat) (ih_in : ErcsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    (curF : Bool × Bool × Bool) (curU : V1State.Unchunked.Ct1SentEkReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (st : InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb)
    (hlt_dvk : rest_in.length < cur_in.length)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (hwt0 : ((keyVal_in &&& 7#64) == 0#64) = true ↔ wt_in = .varint)
    (hdk_in : decodeKey cur_in = .ok (((keyVal_in.truncate 32) >>> 3, wt_in), rest_in))
    (hx0 : rb.x0 = keyVal_in &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal_in.truncate 32) >>> 3))) :
    ercsInnerAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x1d4#64 rb0 rb
      (UcCt1SentEkRecvFlexOwn curF block msgPtr curU) curM rest_in pa_in sa_in := by
  unfold ercsInnerAt
  have hcode := oc.hcode; have ⟨hsp_al, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  conv in regsOwn _ => rw [st.rb_x0_x1_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0 hx1]
  sym_steps to 0x1d8; sym_branch hle2
  · have ht3_ne : (keyVal_in.truncate 32) >>> 3 ≠ 3#32 := by intro h; simp only [w_lsr3_trunc_eq, h] at hle2; revert hle2; decide
    have ht4_ne : (keyVal_in.truncate 32) >>> 3 ≠ 4#32 := by intro h; simp only [w_lsr3_trunc_eq, h] at hle2; revert hle2; decide
    have ht5_ne : (keyVal_in.truncate 32) >>> 3 ≠ 5#32 := by intro h; simp only [w_lsr3_trunc_eq, h] at hle2; revert hle2; decide
    sym_steps to 0x20c; sym_branch htag1
    · have ht1 : (keyVal_in.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
      rw [ht1] at hdk_in; sym_bind_regs rb26c
      exact Reaches.mono_pre (by sep_perm)
        (ercs_inner_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
          fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb26c
          (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb26c rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb26c))
          hlt_dvk hwt0 hdk_in rfl)
    · have ht1_ne : (keyVal_in.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
      sym_steps to 0x214; sym_branch htag2_ne
      · have ht2_ne : (keyVal_in.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
        sym_bind_regs rb290
        exact Reaches.mono_pre (by sep_perm)
          (ercs_inner_skip_at290 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
            fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb290
            (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb290 rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb290))
            hlt_dvk hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne ht5_ne hdk_in rfl rfl)
      · have ht2 : (keyVal_in.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
        rw [ht2] at hdk_in; sym_open_inv [UcCt1SentEkRecvFlexOwn] as ⟨hb128⟩
        rcases hauth : curU.auth with _ | a
        · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail40, hb48, ht40⟩; sym_steps to 0x224
          refine reaches_optAuth_to_uninit (msgPtr + 0x48#64) ht40 (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x230; sym_bind_regs rb230
          have hdef_a : curU.auth.getD default = default := by rw [hauth]; rfl
          have h32' : ((msgPtr + 0x48#64) + 16#64) + 16#64 = (msgPtr + 0x48#64) + 32#64 := by rw [BitVec.add_assoc]; rfl
          refine Reaches.mono_pre ?_
            (ercs_inner_tag2_at230 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
              fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb230
              (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb230 rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb230))
              hb128 (fun _ => hauth) hlt_dvk hwt_tr8 hdk_in rfl)
          rw [hdef_a, h32']; sep_rw [authFlexOwn_default_of_stps (mode == .canon) block (msgPtr + 0x48#64) hb48]; sep_perm
        · have hlin : mode = .linear := innerBudgetU_step_not_canon st.hgt_in hdk_in
            (by simp [ucCt1SentEkRecvStepCanon, hauth]) st.hb_in
          subst hlin
          dsimp only [OptProtoAuthenticatorOwn]
          sep_rw [protoAuth_open block (msgPtr + 0x48#64) a]; sym_open_inv as ⟨cap, hcap63, hb48⟩
          sym_steps to 0x220; sym_branch hcmn1
          · sym_bind_regs rb230; have hdef_a : curU.auth.getD default = a := by rw [hauth]; rfl
            refine Reaches.mono_pre ?_
              (ercs_inner_tag2_at230 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
                fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb230
                (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb230 rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb230))
                hb128 (fun h => nomatch h) hlt_dvk hwt_tr8 hdk_in rfl)
            rw [hdef_a, show AuthFlexOwn (BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x48#64) a =
              ProtoAuthenticatorOwn block (msgPtr + 0x48#64) .full a from rfl]
            sep_rw [protoAuth_close block (msgPtr + 0x48#64) a cap hcap63 hb48]; sep_perm
          · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)
  · have ht1_ne : (keyVal_in.truncate 32) >>> 3 ≠ 1#32 := by intro h; simp only [w_lsr3_trunc_eq, h] at hle2; revert hle2; decide
    have ht2_ne : (keyVal_in.truncate 32) >>> 3 ≠ 2#32 := by intro h; simp only [w_lsr3_trunc_eq, h] at hle2; revert hle2; decide
    sym_steps to 0x1e0; sym_branch htag3
    · have ht3 : (keyVal_in.truncate 32) >>> 3 = 3#32 := by rw [← w_lsr3_eq]; simpa using htag3
      rw [ht3] at hdk_in; sym_bind_regs rb244
      exact Reaches.mono_pre (by sep_perm)
        (ercs_inner_tag3 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
          fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb244
          (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb244 rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb244))
          hlt_dvk hwt_tr8 hdk_in rfl)
    · have ht3_ne : (keyVal_in.truncate 32) >>> 3 ≠ 3#32 := by rw [← w_lsr3_eq]; simpa using htag3
      sym_steps to 0x1e8; sym_branch htag4
      · have ht4 : (keyVal_in.truncate 32) >>> 3 = 4#32 := by rw [← w_lsr3_eq]; simpa using htag4
        rw [ht4] at hdk_in; sym_bind_regs rb258
        exact Reaches.mono_pre (by sep_perm)
          (ercs_inner_tag4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
            fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb258
            (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb258 rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb258))
            hlt_dvk hwt_tr8 hdk_in rfl)
      · have ht4_ne : (keyVal_in.truncate 32) >>> 3 ≠ 4#32 := by rw [← w_lsr3_eq]; simpa using htag4
        sym_steps to 0x1f0; sym_branch htag5_ne
        · have ht5_ne : (keyVal_in.truncate 32) >>> 3 ≠ 5#32 := by rw [← w_lsr3_eq]; simpa using htag5_ne
          sym_bind_regs rb290
          exact Reaches.mono_pre (by sep_perm)
            (ercs_inner_skip_at290 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
              fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb290
              (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb290 rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb290))
              hlt_dvk hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne ht5_ne hdk_in rfl rfl)
        · have ht5 : (keyVal_in.truncate 32) >>> 3 = 5#32 := by rw [← w_lsr3_eq]; simpa using htag5_ne
          rw [ht5] at hdk_in; sym_bind_regs rb1f4
          exact Reaches.mono_pre (by sep_perm)
            (ercs_inner_tag5 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
              fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb1f4
              (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb1f4 rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb1f4))
              hlt_dvk hwt_tr8 hdk_in rfl)

set_option linter.unusedSectionVars false in
private theorem ercs_inner_key_checks {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (fuel_in : Nat) (ih_in : ErcsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    (curF : Bool × Bool × Bool) (curU : V1State.Unchunked.Ct1SentEkReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (pa_in sa_in : Nat) (rb : MachineRegs)
    (st : InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb)
    (hdv_k : decodeVarint cur_in = .ok (keyVal_in, rest_in)) (hx0 : rb.x0 = 0#64) (hx1 : rb.x1 = keyVal_in) :
    ercsInnerAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x1b4#64 rb0 rb
      (UcCt1SentEkRecvFlexOwn curF block msgPtr curU) curM rest_in pa_in sa_in := by
  unfold ercsInnerAt
  have hcode := oc.hcode; have ⟨_, _, _, _, herr16, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hcur_in_le := st.hcur_in_le; have hgt_in := st.hgt_in
  have hlt_dvin := decodeVarint_length_lt ic.hdv_in; have hlt_dvk := decodeVarint_length_lt hdv_k
  have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
  have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
  conv in regsOwn _ => rw [st.rb_x0_x1_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0 hx1]
  sym_steps to 0x1bc; sym_branch hhi32
  · have hdk_err := decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
      (inner_none_of_dk_err_gen st.hgt_in hdk_err) st.hloop_in ic.hloop_out ic.hb st.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := st.hb_in
    sym_steps to 0x328
    sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal_in herr16),
            Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal_in)]; sym_bind_regs rb328
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
      (ercs_err328 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited { curM with uc := some curU } (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal_in)
        pa_in sa_in e rb0 rb328 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (st.hcs0.of_step rb328)
        (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal_in) 4 (by rw [length_leBytes64]; decide))
        (by omega) (by omega) (by omega) (by omega)))
    sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU,
      ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
  · have hhi_eq : keyVal_in >>> 32 = 0#64 := by simpa using hhi32
    sym_steps to 0x1c8; sym_branch hwt6
    · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
        (inner_none_of_dk_err_gen st.hgt_in hdk_err) st.hloop_in ic.hloop_out ic.hb st.hb_in
      subst hlin
      have ⟨hpa_in, hsa_in⟩ := st.hb_in
      sym_steps to 0x328
      sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal_in &&& 7#64) herr16),
              Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal_in &&& 7#64))]; sym_bind_regs rb328
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
        (ercs_err328 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some curU } (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal_in &&& 7#64))
          pa_in sa_in e rb0 rb328 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (st.hcs0.of_step rb328)
          (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal_in &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
          (by omega) (by omega) (by omega) (by omega)))
      sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU,
        ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
    · have hwt_lt : (keyVal_in &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      sym_steps to 0x1d0; sym_branch htag0
      · have ht0 : (keyVal_in.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
          protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
          oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
          (inner_none_of_dk_err_gen st.hgt_in hdk_err) st.hloop_in ic.hloop_out ic.hb st.hb_in
        subst hlin
        have ⟨hpa_in, hsa_in⟩ := st.hb_in
        sym_steps to 0x328
        sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000005#64)]; sym_bind_regs rb328
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
          (ercs_err328 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited { curM with uc := some curU } (leBytes64 0x8000000000000005#64) pa_in sa_in e rb0 rb328
            hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (st.hcs0.of_step rb328)
            (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega) (by omega) (by omega)))
        sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU,
          ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
      · have htag_ne0 : (keyVal_in.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨wt_in, hwt_tr8, hwt0, _hwt2, hdk_in⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        sym_bind_regs rb1d4
        exact Reaches.mono_pre (by sep_perm)
          (ercs_inner_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
            fuel_in ih_in curF curU cur_in rest_in keyVal_in wt_in pa_in sa_in rb1d4
            (st.withRegs deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rb1d4 rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_step rb1d4))
            hlt_dvk hwt_tr8 hwt0 hdk_in rfl rfl)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 390000 in
theorem ercs_inner_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (fuel_out : Nat)
    (ih_out : ErcsOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel_out)
    {curM : V1State.Chunked.EkReceivedCt1Sampled} {cur rest innerRest0 : List (BitVec 8)}
    {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (hfuel_out : cur.length - (rest0.length - len.toNat) ≤ fuel_out + 1) (fuel_in : Nat) :
    ErcsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in := by
  refine Nat.strongRecOn fuel_in (fun fuel_in ih_in_strong curF curU cur_in pa_in sa_in rb
    hfuel_in hcur_in_le hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hcs0 hloop_in hb_in => ?_)
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv1b0 := veneerAt_of_all oc.hven (off := 0x1b0); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hcur_lt64 : cur_in.length < 2 ^ 64 := by omega
  have hlim_lt64 : innerRest0.length - innerLen.toNat < 2 ^ 64 := by omega
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨h1a, h1b, hcur_sub, h2a, h2b, h2c⟩
  conv in regsOwn _ => rw [regs_x25_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25]
  sym_steps to 0x1a8; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur_in ⟨h1a, h1b, hcur_sub⟩ ⟨h2a, h2b, h2c⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur_in.length ≤ innerRest0.length - innerLen.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur_in.length ≠ innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
        (inner_none_of_eof_gen hle_lim hne_lim) hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      have ⟨hpa_in, hsa_in⟩ := hb_in
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      sym_steps to 0x328
      sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000008#64)]; sym_bind_regs rb328
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
        (ercs_err328 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some curU } (leBytes64 0x8000000000000008#64) pa_in sa_in e
          rb0 rb328 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rb328)
          (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega) (by omega) (by omega)))
      sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU,
        ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
    · have heq_lim : cur_in.length = innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have hmf_ok := inner_exit_ok_field ic.hdv_in ic.hir_sub ic.hir_le hcur_sub ic.hlen_in heq_lim hloop_in
      have ⟨hloop_out', hb_out'⟩ := innerBudgetU_exit_loopU
        protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField
        ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in heq_lim hmf_ok (ercs_hcan_sc ic.huc_can)
        ic.hloop_out ic.hb hb_in
      have hvec_next : ProtoMergeChunkedERCSBase.chunkedEkRecvCt1SampledMaxVecLen { curM with uc := some curU } + cur_in.length ≤ deps.maxVecCap := by
        have := ic.hvec_cur; unfold ProtoMergeChunkedERCSBase.chunkedEkRecvCt1SampledMaxVecLen at *; dsimp only; omega
      sym_steps to 0xb0; sym_bind_regs rbOut
      refine Reaches.mono_pre ?_
        (ih_out { curM with uc := some curU } cur_in pa_in sa_in rbOut
          (by omega) (by omega) hvec_next rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rbOut) hloop_out' hb_out')
      sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU,
        ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
  · have hgt_in : innerRest0.length - innerLen.toNat < cur_in.length := by
      have : ¬ (cur_in.length ≤ innerRest0.length - innerLen.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (ercs_hout_split curM rest) ic.hb hb_in
    sym_steps to 0x1b0
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur_in = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint cur_in with edv | ⟨v, r⟩
        · exfalso
          exact nomatch (innerBudgetU_err_of_none
            protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
            oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
            (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]))
            hloop_in ic.hloop_out ic.hb hb_in).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur_in pa_in sa_in (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur_in with edv | ⟨keyVal_in, rest_in⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
        (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]))
        hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      have ⟨hpa_in, hsa_in⟩ := hb_in
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x334; sym_bind_regs rb334
      refine Reaches.mono_pre ?_
        (ercs_err334 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some curU } pa' sa' e rb0 rb334 hcode oc.hven hmm oc.hsp0 oc.hsp_bound
          rfl (hcs0.of_sym_call rb334 hcs) (by omega) (by omega) (by omega) (by omega))
      dsimp only [rb334]
      sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU,
        ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rb1b4
      exact Reaches.mono_pre (by sep_perm)
        (ercs_inner_key_checks deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
          (fuel_in - 1) (fun f' u' c' p' s' r' hf => ih_in_strong (fuel_in - 1) (by omega) f' u' c' p' s' r' hf)
          curF curU cur_in rest_in keyVal_in pa_in sa_in rb1b4
          ⟨by omega, hcur_in_le, hgt_in, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hcs0.of_sym_call rb1b4 hcs, hloop_in, hb_in⟩
          hdv_k hx0_ret hx1_ret)

end InnerLoop

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSInner
