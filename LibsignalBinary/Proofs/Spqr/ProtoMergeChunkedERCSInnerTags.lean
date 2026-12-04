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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Chunked::EkReceivedCt1Sampled` Inner Tag Arms (`ProtoMergeChunkedERCSInnerTags`)

Proves the 5 field-tag arms (`epoch`, `auth`, `es`, `ek`, `ct1`) of the inlined
`V1State.Unchunked.Ct1SentEkReceived` inner loop in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSInnerTags

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType decodeVarint decodeKey mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt mergeLoopBin
  protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
  protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  UnchunkedCt1SentEkReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeChunkedEkRecvCt1SampledAtom
  mergeBytes_suffix mergeMessage_suffix ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame144X25
  regs_with_x0 regs_with_x0_x1 err_ptr_ne_zero reaches_forget_sub_cursor join_pts_8_1_1
  uninit_9_1_eq nonown_init_append)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSBase (q0ZeroNeg1Bytes
  errOff16_uninit_tail spFrame144_bounds ercs_hout_err ercs_hout_split
  ercsPost OuterCtx InnerCtx ErcsInnerIH ercs_err47c)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU MaybeZeroCapByteVecOwn AuthFlexOwn bytesCostP bytesCostS
  SpqrProtoCodecDepsU err_from_uninit_u_ok sub_decode_varint_u_ok
  sub_bytes_merge_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (stackNeedU_varint_le stackNeedU_bytes_le
  stackNeedU_sub_le UcCt1SentEkRecvFlexOwn ucCt1SentEkRecvFlexOwn_to_own
  authStepCanon ucCt1SentEkRecvStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU inner_none_of_field_err_gen
  innerBudgetU_err_of_none innerBudgetU_varint_le innerBudgetU_bytes_budget
  innerBudgetU_sub_msg_budget innerBudgetU_step_ok)

section InnerTags

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.EkReceivedCt1Sampled) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

theorem ercsOwn_of_uc (curM : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (hb184 : msgPtr.toNat + 0xb8 ≤ 2 ^ 64) :
    (UnchunkedCt1SentEkReceivedPBOwn block msgPtr .full u ∗
      OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full curM.sendingCt1) ⊢
      ChunkedEkReceivedCt1SampledPBOwn block msgPtr .full { curM with uc := some u } :=
  pure_sepConj_intro_left hb184 Entails.rfl

private theorem ucCt1FlexOwn_auth_some (curF : Bool × Bool × Bool)
    (curU : V1State.Unchunked.Ct1SentEkReceived)
    (a : ProtoAuthenticator) (hb128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64) :
    (MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.es ∗
      MaybeZeroCapByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek ∗
      MaybeZeroCapByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1 ∗
      ProtoAuthenticatorOwn block (msgPtr + 0x48#64) .full a ∗
      ptsToU64 (msgPtr + 0x78#64) .full curU.epoch) ⊢
      UcCt1SentEkRecvFlexOwn curF block msgPtr { curU with auth := some a } :=
  pure_sepConj_intro_left hb128 Entails.rfl

private theorem ucCt1FlexOwn_intro (curF : Bool × Bool × Bool)
    (curU : V1State.Unchunked.Ct1SentEkReceived) (hb128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64) :
    (MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.es ∗
      MaybeZeroCapByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek ∗
      MaybeZeroCapByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1 ∗
      OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) .full curU.auth ∗
      ptsToU64 (msgPtr + 0x78#64) .full curU.epoch) ⊢
      UcCt1SentEkRecvFlexOwn curF block msgPtr curU :=
  pure_sepConj_intro_left hb128 Entails.rfl

structure InnerStep {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    (_ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (fuel_in : Nat) (curF : Bool × Bool × Bool) (curU : V1State.Unchunked.Ct1SentEkReceived) (cur_in : List (BitVec 8))
    (pa_in sa_in : Nat) (rb : MachineRegs) : Prop where
  hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1
  hcur_in_le : cur_in.length ≤ innerRest0.length
  hgt_in : innerRest0.length - innerLen.toNat < cur_in.length
  hrb_sp : rb.sp = rb0.sp - 144#64
  hx19 : rb.x19 = bufPtrPtr
  hx20 : rb.x20 = msgPtr
  hx21 : rb.x21 = slicePtr
  hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hx23 : rb.x23 = 1#64
  hx24 : rb.x24 = 8#64
  hx25 : rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)
  hcs0 : CsAboveX25 rb0 rb
  hloop_in : mergeLoopBin V1State.Unchunked.Ct1SentEkReceived.mergeField
      (innerRest0.length - (innerRest0.length - innerLen.toNat))
      (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
    mergeLoopBin V1State.Unchunked.Ct1SentEkReceived.mergeField
      (cur_in.length - (innerRest0.length - innerLen.toNat))
      curU cur_in (innerRest0.length - innerLen.toNat) 97
  hb_in : InnerBudgetU mode V1State.Unchunked.Ct1SentEkReceived.mergeField ucCt1SentEkRecvStepCanon
    deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default)
    innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in

set_option linter.unusedSectionVars false in
theorem InnerStep.withRegs {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    {ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots}
    {fuel_in : Nat} {curF : Bool × Bool × Bool} {curU : V1State.Unchunked.Ct1SentEkReceived} {cur_in : List (BitVec 8)}
    {pa_in sa_in : Nat} {rb : MachineRegs}
    (st : InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb)
    (rb' : MachineRegs) (hsp : rb'.sp = rb0.sp - 144#64) (h19 : rb'.x19 = bufPtrPtr)
    (h20 : rb'.x20 = msgPtr) (h21 : rb'.x21 = slicePtr)
    (h22 : rb'.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)) (h23 : rb'.x23 = 1#64)
    (h24 : rb'.x24 = 8#64) (h25 : rb'.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))
    (hcs' : CsAboveX25 rb0 rb') :
    InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb' :=
  ⟨st.hfuel_in, st.hcur_in_le, st.hgt_in, hsp, h19, h20, h21, h22, h23, h24, h25, hcs', st.hloop_in, st.hb_in⟩

set_option linter.unusedSectionVars false in
theorem InnerStep.rb_x0_eq {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    {ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots}
    {fuel_in : Nat} {curF : Bool × Bool × Bool} {curU : V1State.Unchunked.Ct1SentEkReceived} {cur_in : List (BitVec 8)}
    {pa_in sa_in : Nat} {rb : MachineRegs} {v0 : BitVec 64}
    (st : InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb)
    (hx0 : rb.x0 = v0) :
    rb =
      { rb with
        sp := rb0.sp - 144#64, x0 := v0, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64,
        x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
  rcases st with ⟨_, _, _, hsp, h19, h20, h21, h22, h23, h24, h25, _, _, _⟩
  cases rb; subst hsp hx0 h19 h20 h21 h22 h23 h24 h25; rfl

set_option linter.unusedSectionVars false in
theorem InnerStep.rb_x0_x1_eq {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {oc : OuterCtx deps bs rest0 len rb0} {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    {ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots}
    {fuel_in : Nat} {curF : Bool × Bool × Bool} {curU : V1State.Unchunked.Ct1SentEkReceived} {cur_in : List (BitVec 8)}
    {pa_in sa_in : Nat} {rb : MachineRegs} {v0 v1 : BitVec 64}
    (st : InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb)
    (hx0 : rb.x0 = v0) (hx1 : rb.x1 = v1) :
    rb =
      { rb with
        sp := rb0.sp - 144#64, x0 := v0, x1 := v1, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64,
        x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
  rcases st with ⟨_, _, _, hsp, h19, h20, h21, h22, h23, h24, h25, _, _, _⟩
  cases rb; subst hsp hx0 hx1 h19 h20 h21 h22 h23 h24 h25; rfl

abbrev ercsInnerAt (off : BitVec 64) (rb0 rb : MachineRegs) (mid : SepProp)
    (curM : V1State.Chunked.EkReceivedCt1Sampled) (rest_in : List (BitVec 8)) (pa_in sa_in : Nat) : Prop :=
  Reaches onExit (pl.atomAddr mergeChunkedEkRecvCt1SampledAtom.id + off)
    (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
      ptsTo (rb0.sp - 144#64) .full q0ZeroNeg1Bytes ∗
      ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
      mid ∗ OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full curM.sendingCt1 ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in)
    (ercsPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
theorem ercs_inner_tag1 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (fuel_in : Nat) (ih_in : ErcsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    (curF : Bool × Bool × Bool) (curU : V1State.Unchunked.Ct1SentEkReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (st : InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb)
    (hlt_dvk : rest_in.length < cur_in.length)
    (hwt0 : ((keyVal_in &&& 7#64) == 0#64) = true ↔ wt_in = .varint)
    (hdk_in : decodeKey cur_in = .ok ((1#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    ercsInnerAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x26c#64 rb0 rb
      (UcCt1SentEkRecvFlexOwn curF block msgPtr curU) curM rest_in pa_in sa_in := by
  unfold ercsInnerAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := st.hcur_in_le; have hfuel_in := st.hfuel_in
  have ⟨hsp_al, _, herr_al, herr48, _, herr10⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv274 := veneerAt_of_all oc.hven (off := 0x274); have hv430 := veneerAt_of_all oc.hven (off := 0x430)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  conv in regsOwn _ => rw [st.rb_x0_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0]
  sym_branch hwt_nz
  · have hwt_ne : wt_in ≠ .varint := fun heq => (by simpa using hwt_nz : keyVal_in &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 1#32 wt_in rest_in 97 =
        .error (.unexpectedWireType .varint wt_in) := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_ne rest_in hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
      (inner_none_of_field_err_gen st.hgt_in hdk_in hmf_in) st.hloop_in ic.hloop_out ic.hb st.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := st.hb_in
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    sym_steps to 0x430
    have h26 : (((rb0.sp - 144#64) + 16#64 + 9#64) + 1#64) = (rb0.sp - 144#64) + 26#64 := by simp [BitVec.add_assoc]
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64
      ((keyVal_in &&& 7#64).truncate 8) 0#8 herr10)]
    rw [h26]
    obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [(keyVal_in &&& 7#64).truncate 8, 0#8] 6 (by simp)
    have hp_f : prostErrStepPhys ≤ pa_in := by omega
    have hs_f : prostErrStepSlots ≤ sa_in := by omega
    have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
    sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64)
      (leBytes64 0x8000000000000006#64 ++ [(keyVal_in &&& 7#64).truncate 8, 0#8]) 1 pa_in sa_in)
    sym_steps to 0x47c; sym_bind_regs rb47c
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
      (ercs_err47c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
        { curM with uc := some curU } rb_ret.x0 (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots)
        e rb0 rb47c hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (st.hcs0.of_sym_call rb47c hcs)
        (by omega) (by omega) (by omega) (by omega)))
    unfold ptsToU64
    sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU, ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
  · have hwt_eq : wt_in = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0x274
    have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in st.hcur_in_le st.hgt_in (ercs_hout_split curM rest) ic.hb st.hb_in
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest_in = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint rest_in with edv | ⟨v, r⟩
        · exfalso
          have hmf_c : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 1#32 .varint rest_in 97 = .error edv := by
            simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_c, Bind.bind, Except.bind]
          exact nomatch (innerBudgetU_err_of_none
            protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
            oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
            (inner_none_of_field_err_gen st.hgt_in hdk_in hmf_c) st.hloop_in ic.hloop_out ic.hb st.hb_in).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega) hdv_ok)
    rcases hdv_f : decodeVarint rest_in with edv | ⟨v, rest_in'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
      have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 1#32 .varint rest_in 97 = .error edv := by
        simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_f, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
        (inner_none_of_field_err_gen st.hgt_in hdk_in hmf_in) st.hloop_in ic.hloop_out ic.hb st.hb_in
      subst hlin
      have ⟨hpa_in, hsa_in⟩ := st.hb_in
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x280; sym_branch hcbnz
      · sym_steps to 0x47c; sym_bind_regs rb47c
        refine Reaches.mono_pre ?_ (ercs_err47c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some curU } rb_ret.x1 pa' sa' e rb0 rb47c hcode oc.hven hmm
          oc.hsp0 oc.hsp_bound rfl rfl (st.hcs0.of_sym_call rb47c hcs) (by omega) (by omega) (by omega) (by omega))
        unfold ptsToU64
        sep_rw [ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr curU, ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 1#32 .varint rest_in 97 =
          .ok ({ curU with epoch := v }, rest_in') := by
        simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_ok hdv_f, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
        st.hcur_in_le st.hgt_in hdk_in hmf_in (nextF := curF) (costP := 0) (costS := 0)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [ucCt1SentEkRecvStepCanon])
        (Nat.sub_le _ _) (Nat.sub_le _ _) st.hloop_in st.hb_in
      sym_open_inv [UcCt1SentEkRecvFlexOwn] as ⟨hb128⟩
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0x1a0; sym_bind_regs rbNext
      refine Reaches.mono_pre ?_ (ih_in curF { curU with epoch := v } rest_in' pa_in sa_in rbNext
        (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
      dsimp only [UcCt1SentEkRecvFlexOwn]; sep_frame

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
theorem ercs_inner_tag2_at230 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.EkReceivedCt1Sampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msgPtr msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (fuel_in : Nat) (ih_in : ErcsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    (curF : Bool × Bool × Bool) (curU : V1State.Unchunked.Ct1SentEkReceived) (cur_in rest_in : List (BitVec 8))
    (keyVal_in : BitVec 64) (wt_in : WireType) (pa_in sa_in : Nat) (rb : MachineRegs)
    (st : InnerStep deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail ic fuel_in curF curU cur_in pa_in sa_in rb)
    (hb128 : msgPtr.toNat + 0x80 ≤ 2 ^ 64) (hauth_can : mode = .canon → curU.auth = none)
    (hlt_dvk : rest_in.length < cur_in.length)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (hdk_in : decodeKey cur_in = .ok ((2#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    ercsInnerAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x230#64 rb0 rb
      (MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.es ∗
        MaybeZeroCapByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek ∗
        MaybeZeroCapByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1 ∗
        AuthFlexOwn (mode == .canon, mode == .canon) block (msgPtr + 0x48#64) (curU.auth.getD default) ∗
        ptsToU64 (msgPtr + 0x78#64) .full curU.epoch)
      curM rest_in pa_in sa_in := by
  unfold ercsInnerAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := st.hcur_in_le; have hfuel_in := st.hfuel_in
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, herr_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv238 := veneerAt_of_all oc.hven (off := 0x238)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have ⟨hp_auth, hs_auth, hauth_sub_can, hcan_eq⟩ := innerBudgetU_sub_msg_budget
    protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
    (subMf := ProtoAuthenticator.mergeField) (subInit := curU.auth.getD default)
    (subSc := authStepCanon) (subF0 := (mode == .canon, mode == .canon)) (nextF := curF)
    (by decide : 1 ≤ 3) ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in st.hcur_in_le st.hgt_in hdk_in
    (ercs_hout_err curM rest) (ercs_hout_split curM rest)
    (fun ec h => by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_err h, Bind.bind, Except.bind])
    (fun a' r' h => ⟨{ curU with auth := some a' }, by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok h, Bind.bind, Except.bind]⟩)
    (fun hcan f' p s hsc => by
      have hnone := hauth_can hcan
      simp only [ucCt1SentEkRecvStepCanon, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hnone, Option.isNone_none] at hsc
      rw [hnone]; dsimp only [Option.getD]
      rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) default rest_in 97 with _ | ⟨rf, p0, s0⟩
      · simp [hmc] at hsc
      · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rf, by simpa [hcan] using hmc⟩)
    st.hloop_in ic.hb st.hb_in
  have hneed_auth : deps.stackNeedU 0 5360 ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_sub_le deps 0 2 5360 5600 144 (by decide) (by decide) (by decide)
  have htr_wt := hwt_tr8.symm; have hlen_lt62 : rest_in.length < 2 ^ 62 := by omega
  conv in regsOwn _ => rw [st.rb_x0_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0]
  sym_steps to 0x238
  generalize ha0 : curU.auth.getD default = a0 at hp_auth hs_auth hauth_sub_can hcan_eq ⊢
  sym_call (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps (msgPtr + 0x48#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest_in.length)) dq (mode == .canon, mode == .canon) a0 rest_in
    pa_in sa_in wt_in (by omega) hauth_sub_can oc.hcode_auth oc.h_ro_cst8_48 oc.hven_auth))
  rcases hma0 : mergeMessage ProtoAuthenticator.mergeField wt_in a0 rest_in 97 with ea | ⟨a', rest_in'⟩ <;>
    (have hma := ha0 ▸ hma0; dsimp only)
  · sym_open_inv as ⟨aErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 2#32 wt_in rest_in 97 = .error ea := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_err hma, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
      (inner_none_of_field_err_gen st.hgt_in hdk_in hmf_in) st.hloop_in ic.hloop_out ic.hb st.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := st.hb_in
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hpa_sub hsa_sub
    rw [hma0] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have hmul_p : deps.stepPhys * (innerRest0.length - cur_in.length) + deps.stepPhys * rest_in.length ≤ deps.stepPhys * rest.length := by
      rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left deps.stepPhys (by omega)
    have hmul_s : deps.stepSlots * (innerRest0.length - cur_in.length) + deps.stepSlots * rest_in.length ≤ deps.stepSlots * rest.length := by
      rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left deps.stepSlots (by omega)
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x47c; sym_bind_regs rb47c
      refine Reaches.mono_pre ?_ (ercs_err47c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited { curM with uc := some { curU with auth := some aErr } } rb_ret.x0 pa' sa' e
        rb0 rb47c hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (st.hcs0.of_sym_call rb47c hcs)
        (by omega) (by omega) (by omega) (by omega))
      unfold ptsToU64
      sep_rw [ucCt1FlexOwn_auth_some (block := block) msgPtr curF curU aErr hb128,
        ucCt1SentEkRecvFlexOwn_to_own curF block msgPtr { curU with auth := some aErr },
        ercsOwn_of_uc (block := block) msgPtr curM { curU with auth := some aErr } ic.hb184]; sep_perm
  · sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_a, _⟩ := mergeMessage_suffix hma0
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 2#32 wt_in rest_in 97 =
        .ok ({ curU with auth := some a' }, rest_in') := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hma, Bind.bind, Except.bind]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      st.hcur_in_le st.hgt_in hdk_in hmf_in (nextF := curF)
      (costP := msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
      (costS := msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
      (fun hlin => by
        subst hlin
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]
        rw [hma0]; dsimp only
        exact ⟨Nat.mul_le_mul_left deps.stepPhys (by omega), Nat.mul_le_mul_left deps.stepSlots (by omega)⟩)
      hcan_eq hpa_sub hsa_sub st.hloop_in st.hb_in
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x1a0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih_in curF { curU with auth := some a' } rest_in' pa' sa' rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    sep_rw [ucCt1FlexOwn_auth_some (block := block) msgPtr curF curU a' hb128]; sep_perm

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
theorem ercs_inner_tag3 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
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
    (hdk_in : decodeKey cur_in = .ok ((3#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    ercsInnerAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x244#64 rb0 rb
      (UcCt1SentEkRecvFlexOwn curF block msgPtr curU) curM rest_in pa_in sa_in := by
  unfold ercsInnerAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := st.hcur_in_le; have hfuel_in := st.hfuel_in
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, herr_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv24c := veneerAt_of_all oc.hven (off := 0x24c); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := innerBudgetU_bytes_budget deps protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
    (nextF := (false, curF.2.1, curF.2.2)) curF.1 ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in st.hcur_in_le st.hgt_in hdk_in
    (ercs_hout_split curM rest) (by simp [ucCt1SentEkRecvStepCanon]) ic.hb st.hb_in
  have htr_wt := hwt_tr8.symm; have hlen_lt62 : rest_in.length < 2 ^ 62 := by omega
  have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_bytes_le deps 2 5600 144 (by omega) (by omega)
  sym_open_inv [UcCt1SentEkRecvFlexOwn] as ⟨hb128⟩
  conv in regsOwn _ => rw [st.rb_x0_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0]
  sym_steps to 0x24c
  sym_call (sub_bytes_merge_u_ok deps curF.1 wt_in msgPtr bufPtrPtr slicePtr dataPtr dq curU.es bs rest_in pa_in sa_in (by omega) hbm_can)
  rcases hmb : mergeBytes wt_in rest_in with emb | ⟨newBs, rest_in'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 3#32 wt_in rest_in 97 = .error emb := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (3#32 == 1#32) = false by decide,
        show (3#32 == 2#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hmb, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
      (inner_none_of_field_err_gen st.hgt_in hdk_in hmf_in) st.hloop_in ic.hloop_out ic.hb st.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := st.hb_in
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x47c; sym_bind_regs rb47c
      refine Reaches.mono_pre ?_ (ercs_err47c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited { curM with uc := some curU } rb_ret.x0 pa' sa' e rb0 rb47c hcode oc.hven hmm
        oc.hsp0 oc.hsp_bound rfl rfl (st.hcs0.of_sym_call rb47c hcs) (by omega) (by omega) (by omega) (by omega))
      unfold ptsToU64
      have hflex := ucCt1FlexOwn_intro (block := block) msgPtr (false, curF.2.1, curF.2.2) curU hb128
      rw [show MaybeZeroCapByteVecOwn false block msgPtr curU.es = SpqrByteVecOwn block msgPtr .full curU.es from rfl] at hflex
      sep_rw [hflex, ucCt1SentEkRecvFlexOwn_to_own (false, curF.2.1, curF.2.2) block msgPtr curU,
        ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 3#32 wt_in rest_in 97 =
        .ok ({ curU with es := newBs }, rest_in') := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (3#32 == 1#32) = false by decide,
        show (3#32 == 2#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hmb, Bind.bind, Except.bind]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      st.hcur_in_le st.hgt_in hdk_in hmf_in (nextF := (false, curF.2.1, curF.2.2))
      (costP := bytesCostP mode deps.bytesPhys wt_in rest_in)
      (costS := bytesCostS mode deps.bytesSlots wt_in rest_in)
      (fun hlin => by
        subst hlin; dsimp only [bytesCostP, bytesCostS]
        have hp := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur_in.length - rest_in'.length by omega)
        have hs := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur_in.length - rest_in'.length by omega)
        rw [Nat.mul_one] at hp hs; exact ⟨by omega, by omega⟩)
      hcan_eq hpa_sub hsa_sub st.hloop_in st.hb_in
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x1a0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih_in (false, curF.2.1, curF.2.2) { curU with es := newBs } rest_in' pa' sa' rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    dsimp only [UcCt1SentEkRecvFlexOwn]
    rw [show MaybeZeroCapByteVecOwn false block msgPtr newBs = SpqrByteVecOwn block msgPtr .full newBs from rfl]
    have hp := hb128; sep_frame

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
theorem ercs_inner_tag4 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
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
    (hdk_in : decodeKey cur_in = .ok ((4#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    ercsInnerAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x258#64 rb0 rb
      (UcCt1SentEkRecvFlexOwn curF block msgPtr curU) curM rest_in pa_in sa_in := by
  unfold ercsInnerAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := st.hcur_in_le; have hfuel_in := st.hfuel_in
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, herr_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv260 := veneerAt_of_all oc.hven (off := 0x260); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := innerBudgetU_bytes_budget deps protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
    (nextF := (curF.1, false, curF.2.2)) curF.2.1 ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in st.hcur_in_le st.hgt_in hdk_in
    (ercs_hout_split curM rest) (by simp [ucCt1SentEkRecvStepCanon]) ic.hb st.hb_in
  have htr_wt := hwt_tr8.symm; have hlen_lt62 : rest_in.length < 2 ^ 62 := by omega
  have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_bytes_le deps 2 5600 144 (by omega) (by omega)
  sym_open_inv [UcCt1SentEkRecvFlexOwn] as ⟨hb128⟩
  conv in regsOwn _ => rw [st.rb_x0_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0]
  sym_steps to 0x260
  sym_call (sub_bytes_merge_u_ok deps curF.2.1 wt_in (msgPtr + 0x18#64) bufPtrPtr slicePtr dataPtr dq curU.ek bs rest_in pa_in sa_in (by omega) hbm_can)
  rcases hmb : mergeBytes wt_in rest_in with emb | ⟨newBs, rest_in'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 4#32 wt_in rest_in 97 = .error emb := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (4#32 == 1#32) = false by decide,
        show (4#32 == 2#32) = false by decide, show (4#32 == 3#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hmb, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
      (inner_none_of_field_err_gen st.hgt_in hdk_in hmf_in) st.hloop_in ic.hloop_out ic.hb st.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := st.hb_in
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x47c; sym_bind_regs rb47c
      refine Reaches.mono_pre ?_ (ercs_err47c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited { curM with uc := some curU } rb_ret.x0 pa' sa' e rb0 rb47c hcode oc.hven hmm
        oc.hsp0 oc.hsp_bound rfl rfl (st.hcs0.of_sym_call rb47c hcs) (by omega) (by omega) (by omega) (by omega))
      unfold ptsToU64
      have hflex := ucCt1FlexOwn_intro (block := block) msgPtr (curF.1, false, curF.2.2) curU hb128
      rw [show MaybeZeroCapByteVecOwn false block (msgPtr + 0x18#64) curU.ek = SpqrByteVecOwn block (msgPtr + 0x18#64) .full curU.ek from rfl] at hflex
      sep_rw [hflex, ucCt1SentEkRecvFlexOwn_to_own (curF.1, false, curF.2.2) block msgPtr curU,
        ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 4#32 wt_in rest_in 97 =
        .ok ({ curU with ek := newBs }, rest_in') := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (4#32 == 1#32) = false by decide,
        show (4#32 == 2#32) = false by decide, show (4#32 == 3#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hmb, Bind.bind, Except.bind]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      st.hcur_in_le st.hgt_in hdk_in hmf_in (nextF := (curF.1, false, curF.2.2))
      (costP := bytesCostP mode deps.bytesPhys wt_in rest_in)
      (costS := bytesCostS mode deps.bytesSlots wt_in rest_in)
      (fun hlin => by
        subst hlin; dsimp only [bytesCostP, bytesCostS]
        have hp := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur_in.length - rest_in'.length by omega)
        have hs := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur_in.length - rest_in'.length by omega)
        rw [Nat.mul_one] at hp hs; exact ⟨by omega, by omega⟩)
      hcan_eq hpa_sub hsa_sub st.hloop_in st.hb_in
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x1a0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih_in (curF.1, false, curF.2.2) { curU with ek := newBs } rest_in' pa' sa' rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    dsimp only [UcCt1SentEkRecvFlexOwn]
    rw [show MaybeZeroCapByteVecOwn false block (msgPtr + 0x18#64) newBs = SpqrByteVecOwn block (msgPtr + 0x18#64) .full newBs from rfl]
    have hp := hb128; sep_frame

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
theorem ercs_inner_tag5 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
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
    (hdk_in : decodeKey cur_in = .ok ((5#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    ercsInnerAt deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x1f4#64 rb0 rb
      (UcCt1SentEkRecvFlexOwn curF block msgPtr curU) curM rest_in pa_in sa_in := by
  unfold ercsInnerAt
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := st.hcur_in_le; have hfuel_in := st.hfuel_in
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, herr_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv1fc := veneerAt_of_all oc.hven (off := 0x1fc); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := innerBudgetU_bytes_budget deps protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
    (nextF := (curF.1, curF.2.1, false)) curF.2.2 ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in st.hcur_in_le st.hgt_in hdk_in
    (ercs_hout_split curM rest) (by simp [ucCt1SentEkRecvStepCanon]) ic.hb st.hb_in
  have htr_wt := hwt_tr8.symm; have hlen_lt62 : rest_in.length < 2 ^ 62 := by omega
  have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_bytes_le deps 2 5600 144 (by omega) (by omega)
  sym_open_inv [UcCt1SentEkRecvFlexOwn] as ⟨hb128⟩
  conv in regsOwn _ => rw [st.rb_x0_eq deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail hx0]
  sym_steps to 0x1fc
  sym_call (sub_bytes_merge_u_ok deps curF.2.2 wt_in (msgPtr + 0x30#64) bufPtrPtr slicePtr dataPtr dq curU.ct1 bs rest_in pa_in sa_in (by omega) hbm_can)
  rcases hmb : mergeBytes wt_in rest_in with emb | ⟨newBs, rest_in'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 5#32 wt_in rest_in 97 = .error emb := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (5#32 == 1#32) = false by decide,
        show (5#32 == 2#32) = false by decide, show (5#32 == 3#32) = false by decide,
        show (5#32 == 4#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hmb, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ercs_hout_err curM rest)
      (inner_none_of_field_err_gen st.hgt_in hdk_in hmf_in) st.hloop_in ic.hloop_out ic.hb st.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := st.hb_in
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x47c; sym_bind_regs rb47c
      refine Reaches.mono_pre ?_ (ercs_err47c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        .lengthDelimited { curM with uc := some curU } rb_ret.x0 pa' sa' e rb0 rb47c hcode oc.hven hmm
        oc.hsp0 oc.hsp_bound rfl rfl (st.hcs0.of_sym_call rb47c hcs) (by omega) (by omega) (by omega) (by omega))
      unfold ptsToU64
      have hflex := ucCt1FlexOwn_intro (block := block) msgPtr (curF.1, curF.2.1, false) curU hb128
      rw [show MaybeZeroCapByteVecOwn false block (msgPtr + 0x30#64) curU.ct1 = SpqrByteVecOwn block (msgPtr + 0x30#64) .full curU.ct1 from rfl] at hflex
      sep_rw [hflex, ucCt1SentEkRecvFlexOwn_to_own (curF.1, curF.2.1, false) block msgPtr curU,
        ercsOwn_of_uc (block := block) msgPtr curM curU ic.hb184]; sep_perm
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf_in : V1State.Unchunked.Ct1SentEkReceived.mergeField curU 5#32 wt_in rest_in 97 =
        .ok ({ curU with ct1 := newBs }, rest_in') := by
      simp only [V1State.Unchunked.Ct1SentEkReceived.mergeField, show (5#32 == 1#32) = false by decide,
        show (5#32 == 2#32) = false by decide, show (5#32 == 3#32) = false by decide,
        show (5#32 == 4#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hmb, Bind.bind, Except.bind]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_ct1SentEkReceived_mergeField
      st.hcur_in_le st.hgt_in hdk_in hmf_in (nextF := (curF.1, curF.2.1, false))
      (costP := bytesCostP mode deps.bytesPhys wt_in rest_in)
      (costS := bytesCostS mode deps.bytesSlots wt_in rest_in)
      (fun hlin => by
        subst hlin; dsimp only [bytesCostP, bytesCostS]
        have hp := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur_in.length - rest_in'.length by omega)
        have hs := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur_in.length - rest_in'.length by omega)
        rw [Nat.mul_one] at hp hs; exact ⟨by omega, by omega⟩)
      hcan_eq hpa_sub hsa_sub st.hloop_in st.hb_in
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x1a0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih_in (curF.1, curF.2.1, false) { curU with ct1 := newBs } rest_in' pa' sa' rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (st.hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    dsimp only [UcCt1SentEkRecvFlexOwn]
    rw [show MaybeZeroCapByteVecOwn false block (msgPtr + 0x30#64) newBs = SpqrByteVecOwn block (msgPtr + 0x30#64) .full newBs from rfl]
    have hp := hb128; sep_frame

end InnerTags

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedERCSInnerTags
