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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit

/-!
# SPQR v1.6.0 `Chunked::KeysSampled` Inlined Inner Loop (`ProtoMergeChunkedKSInner`)

Proves `0-sorry` correctness of the inlined `V1State.Unchunked.HeaderSent` inner loop (`0x1b8`)
inside `prost::encoding::message::merge<V1State.Chunked.KeysSampled>` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKSInner

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches pure_sepConj_intro_left sepConj_mono_right length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey skipField mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt decodeKey_length_lt
  mergeLoopBin protoPrefixStep_unchunked_headerSent_mergeField protoPrefixStep_chunked_keysSampled_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn ChunkedKeysSampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeChunkedKeysSampledAtom
  skipField_suffix mergeBytes_suffix mergeMessage_suffix decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6
  decodeKey_err_of_zero_tag decodeKey_ok_of_checks ProstSubCursorOwn prostErrStepPhys
  prostErrStepSlots prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame144X25
  regs_x25_norm regs_with_x0 regs_with_x0_x1 ofNat_le_iff ofNat_lt_iff ofNat_eq_iff
  wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero reaches_forget_sub_cursor
  refold_sub_cursor join_pts_8_8 join_pts_8_1_1 uninit_8_eq uninit_8_8_eq nonown_init_8
  nonown_init_append cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKSBase (chunkedKeysSampledMaxVecLen
  spFrame144_bounds reaches_forget_sp16 reaches_optAuth_to_uninit protoAuth_open protoAuth_close
  inner_exit_ok_field ks_hout_err ks_hout_split ks_hcan_sc
  ksPost OuterCtx InnerCtx KsOuterIH KsInnerIH ks_err314 ks_err308 ks_err438)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn
  AuthFlexOwn bytesCostP bytesCostS SpqrProtoCodecDepsU
  err_from_uninit_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_sub_le
  UcHdrSentFlexOwn ucHdrSentFlexOwn_to_own authStepCanon ucHeaderSentStepCanon chunkedKSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (authFlexOwn_default_of_stps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU
  inner_none_of_field_err_gen inner_none_of_dk_err_gen inner_none_of_eof_gen
  inner_has_step_lin innerBudgetU_varint_le innerBudgetU_err_of_none
  innerBudgetU_step_not_canon innerBudgetU_step_ok innerBudgetU_bytes_budget
  innerBudgetU_sub_msg_budget innerBudgetU_exit_loopU)
open LibsignalBinary.Generated.Spqr (cst16_off30Atom)

private theorem w_tag_trunc (t : BitVec 32) : BitVec.setWidth 32 (BitVec.zeroExtend 64 t) = t := by bv_omega

section InnerLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.KeysSampled) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)

private abbrev ksNeedP : Nat := msgPhysNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99
private abbrev ksNeedS : Nat := msgSlotsNeedU mode V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99

private abbrev ksInnerFrame (rb0 rb : MachineRegs) (P : SepProp) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
    ptsTo (rb0.sp - 144#64) .full cst16_off30Atom.bytes ∗
    ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ P

private structure InnerStep {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) {curM : V1State.Chunked.KeysSampled}
    {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (_ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (fuel_in : Nat) (curF : Bool × Bool) (curU : V1State.Unchunked.HeaderSent) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat) : Prop where
  hb160 : msgPtr.toNat + 0xa0 ≤ 2 ^ 64
  hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1
  hcur_in_le : cur_in.length ≤ innerRest0.length
  hgt_in : innerRest0.length - innerLen.toNat < cur_in.length
  hloop_in : mergeLoopBin V1State.Unchunked.HeaderSent.mergeField (innerRest0.length - (innerRest0.length - innerLen.toNat))
      (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
    mergeLoopBin V1State.Unchunked.HeaderSent.mergeField (cur_in.length - (innerRest0.length - innerLen.toNat))
      curU cur_in (innerRest0.length - innerLen.toNat) 97
  hb_in : InnerBudgetU mode V1State.Unchunked.HeaderSent.mergeField ucHeaderSentStepCanon
    deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default) innerRest0
    (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in

private structure InnerRegs (rest0 : List (BitVec 8)) (len : BitVec 64)
    (innerRest0 : List (BitVec 8)) (innerLen : BitVec 64) (rb0 rb : MachineRegs) : Prop where
  hrb_sp : rb.sp = rb0.sp - 144#64
  hx19 : rb.x19 = bufPtrPtr
  hx20 : rb.x20 = msgPtr
  hx21 : rb.x21 = slicePtr
  hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hx23 : rb.x23 = 1#64
  hx24 : rb.x24 = 8#64
  hx25 : rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)
  hcs0 : CsAboveX25 rb0 rb

omit [SepPersistent ctx] in
private theorem ksOwn_some_uc (curM : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (hb160 : msgPtr.toNat + 0xa0 ≤ 2 ^ 64) :
    (UnchunkedHeaderSentPBOwn block msgPtr .full u ∗ OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr) ⊢
      ChunkedKeysSampledPBOwn block msgPtr .full { curM with uc := some u } :=
  pure_sepConj_intro_left hb160 Entails.rfl

omit [SepPersistent ctx] in
private theorem ucKS_flex_auth_some (curF : Bool × Bool) (curU : V1State.Unchunked.HeaderSent) (a : ProtoAuthenticator)
    (hb104 : msgPtr.toNat + 0x68 ≤ 2 ^ 64) :
    (MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.ek ∗ MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 0x18#64) curU.dk ∗
      ProtoAuthenticatorOwn block (msgPtr + 0x30#64) .full a ∗ ptsToU64 (msgPtr + 0x60#64) .full curU.epoch) ⊢
      UcHdrSentFlexOwn curF block msgPtr { curU with auth := some a } :=
  pure_sepConj_intro_left hb104 Entails.rfl

private theorem ks_sub_err308 (hlin : mode = .linear) {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (oc : OuterCtx deps bs rest0 len rb0) (curM : V1State.Chunked.KeysSampled)
    (curF : Bool × Bool) (curU : V1State.Unchunked.HeaderSent) (cur_s : List (BitVec 8)) {initBytes : List (BitVec 8)}
    {pa sa : Nat} {e : DecodeErr} {rb : MachineRegs} (hb160 : msgPtr.toNat + 0xa0 ≤ 2 ^ 64)
    (hmm : mergeMessage V1State.Chunked.KeysSampled.mergeField .lengthDelimited msg bs 99 = .error e)
    (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hb1 : 2 * prostErrStepPhys ≤ pa) (hb2 : 2 * prostErrStepSlots ≤ sa)
    (hb3 : physAvail - ksNeedP deps msg bs ≤ pa - 2 * prostErrStepPhys)
    (hb4 : slotsAvail - ksNeedS deps msg bs ≤ sa - 2 * prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x308#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
        ptsTo (rb0.sp - 144#64) .full cst16_off30Atom.bytes ∗ ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
        ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ UcHdrSentFlexOwn curF block msgPtr curU ∗
        OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur_s ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  refine reaches_forget_sp16 (bs16 := cst16_off30Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl)
    (reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
      (ks_err308 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hlin .lengthDelimited
        { curM with uc := some curU } initBytes pa sa e rb0 rb oc.hcode oc.hven hmm oc.hsp0 oc.hsp_bound hrb_sp hcs0 hinit hb1 hb2 hb3 hb4)))
  sep_rw [ucHdrSentFlexOwn_to_own curF block msgPtr curU, ksOwn_some_uc (block := block) msgPtr curM curU hb160]; sep_perm

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ks_inner_tag1 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : OuterCtx deps bs rest0 len rb0)
    {curM : V1State.Chunked.KeysSampled} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots) {fuel_in : Nat}
    (ih_in : KsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    {curF : Bool × Bool} {curU : V1State.Unchunked.HeaderSent} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
    (ist : InnerStep deps msgPtr msg bs physAvail slotsAvail oc ic fuel_in curF curU cur_in pa_in sa_in)
    (ir : InnerRegs msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb) (hlt_dvk : rest_in.length < cur_in.length)
    (hwt0 : ((keyVal_in &&& 7#64) == 0#64) = true ↔ wt_in = .varint) (hdk_in : decodeKey cur_in = .ok ((1#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x268#64)
      (ksInnerFrame deps rb0 rb (UcHdrSentFlexOwn curF block msgPtr curU ∗ OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := ist.hcur_in_le; have hfuel_in := ist.hfuel_in; have hb160 := ist.hb160
  have ⟨_, _, hsp_al, hsp48, _, hsp10⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv270 := veneerAt_of_all oc.hven (off := 0x270); have hv410 := veneerAt_of_all oc.hven (off := 0x410)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  rcases ir with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x0 := keyVal_in &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
                x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64, x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  dsimp only [ksInnerFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_branch hwt_nz
  · have hwt_ne : wt_in ≠ .varint := fun heq => (by simpa using hwt_nz : keyVal_in &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 1#32 wt_in rest_in 97 = .error (.unexpectedWireType .varint wt_in) := by
      simp only [V1State.Unchunked.HeaderSent.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_ne rest_in hwt_ne, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
      (inner_none_of_field_err_gen ist.hgt_in hdk_in hmf_in) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := ist.hb_in
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have ⟨hp_f, hs_f⟩ : prostErrStepPhys ≤ pa_in ∧ prostErrStepSlots ≤ sa_in := by omega
    have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa_in - prostErrStepPhys ∧ 2 * prostErrStepSlots ≤ sa_in - prostErrStepSlots := by omega
    have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ (pa_in - prostErrStepPhys) - 2 * prostErrStepPhys ∧
        slotsAvail - ksNeedS deps msg bs ≤ (sa_in - prostErrStepSlots) - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
    have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by
      dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
    sym_steps to 0x410; simp only [BitVec.add_assoc]
    rw [show (rb0.sp - 144#64) + 24#64 = ((rb0.sp - 144#64) + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.sp - 144#64) + (16#64 + 9#64) = ((rb0.sp - 144#64) + 16#64) + 9#64 by rw [BitVec.add_assoc],
        show (rb0.sp - 144#64) + (16#64 + (9#64 + 1#64)) = (rb0.sp - 144#64) + 26#64 by rfl]
    sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 ((keyVal_in &&& 7#64).truncate 8) 0#8 hsp10)]
    obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [(keyVal_in &&& 7#64).truncate 8, 0#8] 6 (by simp)
    sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) (leBytes64 0x8000000000000006#64 ++ [(keyVal_in &&& 7#64).truncate 8, 0#8]) 1 pa_in sa_in)
    sym_steps to 0x438; simp only [BitVec.add_assoc]; sym_bind_regs rb438
    refine reaches_forget_sp16 (bs16 := cst16_off30Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl)
      (reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
        (ks_err438 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited { curM with uc := some curU }
          rb_ret.x0 (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots) e rb0 rb438 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb438 hcs) hb1 hb2 hb3 hb4)))
    sep_rw [ucHdrSentFlexOwn_to_own curF block msgPtr curU, ksOwn_some_uc (block := block) msgPtr curM curU hb160]; sep_perm
  · have hwt_eq : wt_in = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0x270
    have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps protoPrefixStep_unchunked_headerSent_mergeField
      ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in ist.hcur_in_le ist.hgt_in (ks_hout_split curM rest) ic.hb ist.hb_in
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest_in = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint rest_in with edv | ⟨v, r⟩
        · exfalso
          have hmf_c : V1State.Unchunked.HeaderSent.mergeField curU 1#32 .varint rest_in 97 = .error edv := by
            simp only [V1State.Unchunked.HeaderSent.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_c, Bind.bind, Except.bind]
          exact nomatch (innerBudgetU_err_of_none
            protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
            oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
            (inner_none_of_field_err_gen ist.hgt_in hdk_in hmf_c) ist.hloop_in ic.hloop_out ic.hb ist.hb_in).1
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega) hdv_ok)
    rcases hdv_ep : decodeVarint rest_in with eep | ⟨epVal, rest_in'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ep, hpa_sub, hsa_sub⟩
      have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 1#32 .varint rest_in 97 = .error eep := by
        simp only [V1State.Unchunked.HeaderSent.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_ep, Bind.bind, Except.bind]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
        (inner_none_of_field_err_gen ist.hgt_in hdk_in hmf_in) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
      subst hlin
      have ⟨hpa_in, hsa_in⟩ := ist.hb_in
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' := by omega
      have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa' - 2 * prostErrStepPhys ∧
          slotsAvail - ksNeedS deps msg bs ≤ sa' - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
      (conv in regsOwn _ => rw [regs_with_x0 hx0_ep]); sym_steps to 0x27c; sym_branch hcbz
      · exfalso; exact hbox_ne (by simpa using hcbz)
      · sym_steps to 0x438; simp only [BitVec.add_assoc]; sym_bind_regs rb438
        refine reaches_forget_sp16 (bs16 := cst16_off30Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl)
          (Reaches.mono_pre ?_ (ks_err438 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            { curM with uc := some curU } rb_ret.x1 pa' sa' e rb0 rb438 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb438 hcs) hb1 hb2 hb3 hb4))
        sep_rw [ucHdrSentFlexOwn_to_own curF block msgPtr curU, ksOwn_some_uc (block := block) msgPtr curM curU hb160]; sep_perm
    · dsimp only; sym_open_inv as ⟨hx0_ep, hx1_ep⟩; have hlt_ep := decodeVarint_length_lt hdv_ep
      have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 1#32 .varint rest_in 97 = .ok ({ curU with epoch := epVal }, rest_in') := by
        simp only [V1State.Unchunked.HeaderSent.mergeField, beq_self_eq_true, ↓reduceIte, mergeUint64_ok hdv_ep, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_headerSent_mergeField
        ist.hcur_in_le ist.hgt_in hdk_in hmf_in (costP := 0) (costS := 0) (nextF := curF)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [ucHeaderSentStepCanon])
        (Nat.sub_le _ _) (Nat.sub_le _ _) ist.hloop_in ist.hb_in
      have ⟨hf', hcl'⟩ : rest_in'.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in ∧ rest_in'.length ≤ innerRest0.length := by omega
      sym_open_inv [UcHdrSentFlexOwn] as ⟨hb104⟩
      (conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ep hx1_ep]); sym_steps to 0x1b8; sym_bind_regs rbNext
      refine Reaches.mono_pre ?_ (ih_in curF { curU with epoch := epVal } rest_in' pa_in sa_in rbNext hf' hcl'
        rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
      dsimp only [UcHdrSentFlexOwn]; have hp := hb160; have hp2 := hb104; sep_frame

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ks_inner_tag2_at21c {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : OuterCtx deps bs rest0 len rb0)
    {curM : V1State.Chunked.KeysSampled} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots) {fuel_in : Nat}
    (ih_in : KsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    {curF : Bool × Bool} {curU : V1State.Unchunked.HeaderSent} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
    (ist : InnerStep deps msgPtr msg bs physAvail slotsAvail oc ic fuel_in curF curU cur_in pa_in sa_in)
    (ir : InnerRegs msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb) (hb104 : msgPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hlt_dvk : rest_in.length < cur_in.length) (hauth_can : mode = .canon → curU.auth = none)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (hdk_in : decodeKey cur_in = .ok ((2#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x21c#64)
      (ksInnerFrame deps rb0 rb (MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.ek ∗ MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 0x18#64) curU.dk ∗
        AuthFlexOwn (mode == .canon, mode == .canon) block (msgPtr + 0x30#64) (curU.auth.getD default) ∗
        ptsToU64 (msgPtr + 0x60#64) .full curU.epoch ∗ OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := ist.hcur_in_le; have hfuel_in := ist.hfuel_in; have hb160 := ist.hb160
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨_, _, hsp_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv224 := veneerAt_of_all oc.hven (off := 0x224)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hin_err : ∀ es, mergeMessage ProtoAuthenticator.mergeField wt_in (curU.auth.getD default) rest_in 97 = .error es →
      V1State.Unchunked.HeaderSent.mergeField curU 2#32 wt_in rest_in 97 = .error es := by
    intro es he
    simp only [V1State.Unchunked.HeaderSent.mergeField, show (2#32 == 1#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_err he, Bind.bind, Except.bind]
  have hin_ok : ∀ a' r', mergeMessage ProtoAuthenticator.mergeField wt_in (curU.auth.getD default) rest_in 97 = .ok (a', r') →
      ∃ nextU, V1State.Unchunked.HeaderSent.mergeField curU 2#32 wt_in rest_in 97 = .ok (nextU, r') := by
    intro a' r' hok
    exact ⟨{ curU with auth := some a' }, by
      simp only [V1State.Unchunked.HeaderSent.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
  have ⟨hp_auth, hs_auth, hauth_sub_can, hcan_eq⟩ := innerBudgetU_sub_msg_budget
    (subSc := authStepCanon) (subF0 := (mode == .canon, mode == .canon)) (nextF := curF)
    protoPrefixStep_unchunked_headerSent_mergeField
    (by decide : 1 ≤ 3) ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in ist.hcur_in_le ist.hgt_in hdk_in
    (ks_hout_err curM rest) (ks_hout_split curM rest) hin_err hin_ok
    (fun hcan f' p s hsc => by
      have hnone := hauth_can hcan
      subst hcan
      simp only [ucHeaderSentStepCanon, show (2#32 == 1#32) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, hnone, Option.isNone_none, ↓reduceIte] at hsc
      rw [hnone]; dsimp only [Option.getD]
      rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) default rest_in 97 with _ | ⟨rf, p0, s0⟩
      · simp [hmc] at hsc
      · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rf, by simpa using hmc⟩)
    ist.hloop_in ic.hb ist.hb_in
  have hneed_auth : deps.stackNeedU 0 5360 ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_sub_le deps 0 2 5360 5600 144 (by omega) (by omega) (by omega)
  have htr_wt := hwt_tr8.symm; have hlen_lt62 : rest_in.length < 2 ^ 62 := by omega
  rcases ir with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x0 := keyVal_in &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
                x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64,
                x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  dsimp only [ksInnerFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_steps to 0x224
  generalize ha0 : curU.auth.getD default = a0 at hp_auth hs_auth hauth_sub_can hcan_eq ⊢
  sym_call (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps (msgPtr + 0x30#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest_in.length)) dq (mode == .canon, mode == .canon) a0 rest_in pa_in sa_in wt_in (by omega) hauth_sub_can oc.hcode_auth oc.h_ro oc.hven_auth))
  rcases hma0 : mergeMessage ProtoAuthenticator.mergeField wt_in a0 rest_in 97 with ea | ⟨a', rest_in'⟩ <;> (have hma := ha0 ▸ hma0; dsimp only)
  · sym_open_inv as ⟨aErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 2#32 wt_in rest_in 97 = .error ea :=
      hin_err ea hma
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
      (inner_none_of_field_err_gen ist.hgt_in hdk_in hmf_in) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := ist.hb_in
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
    unfold ProtoMergeBase.mergePhysNeed at hpa_sub; rw [hma0] at hpa_sub; dsimp only at hpa_sub
    unfold ProtoMergeBase.mergeSlotsNeed ProtoMergeBase.mergePhysNeed at hsa_sub; rw [hma0] at hsa_sub; dsimp only at hsa_sub
    have hmul_p : deps.stepPhys * (innerRest0.length - cur_in.length) + deps.stepPhys * rest_in.length ≤ deps.stepPhys * rest.length := by
      rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left deps.stepPhys (by omega)
    have hmul_s : deps.stepSlots * (innerRest0.length - cur_in.length) + deps.stepSlots * rest_in.length ≤ deps.stepSlots * rest.length := by
      rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left deps.stepSlots (by omega)
    have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' := by omega
    have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa' - 2 * prostErrStepPhys ∧
        slotsAvail - ksNeedS deps msg bs ≤ sa' - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x438; simp only [BitVec.add_assoc]; sym_bind_regs rb438
      refine reaches_forget_sp16 (bs16 := cst16_off30Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre ?_ (ks_err438 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
          { curM with uc := some { curU with auth := some aErr } } rb_ret.x0 pa' sa' e
          rb0 rb438 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb438 hcs) hb1 hb2 hb3 hb4))
      sep_rw [ucKS_flex_auth_some (block := block) msgPtr curF curU aErr hb104,
        ucHdrSentFlexOwn_to_own curF block msgPtr { curU with auth := some aErr },
        ksOwn_some_uc (block := block) msgPtr curM { curU with auth := some aErr } hb160]; sep_perm
  · sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_a, _⟩ := mergeMessage_suffix hma0
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 2#32 wt_in rest_in 97 = .ok ({ curU with auth := some a' }, rest_in') := by
      simp only [V1State.Unchunked.HeaderSent.mergeField, show (2#32 == 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hma, Bind.bind, Except.bind]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_headerSent_mergeField
      ist.hcur_in_le ist.hgt_in hdk_in hmf_in (nextF := curF)
      (costP := msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
      (costS := msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
      (fun hlin => by
        subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU]
        unfold ProtoMergeBase.mergeSlotsNeed ProtoMergeBase.mergePhysNeed; rw [hma0]; dsimp only
        exact ⟨Nat.mul_le_mul_left deps.stepPhys (by omega), Nat.mul_le_mul_left deps.stepSlots (by omega)⟩)
      hcan_eq hpa_sub hsa_sub ist.hloop_in ist.hb_in
    have ⟨hf', hcl'⟩ : rest_in'.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in ∧ rest_in'.length ≤ innerRest0.length := by omega
    (conv in regsOwn _ => rw [regs_with_x0 hx0_ok]); sym_steps to 0x1b8; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih_in curF { curU with auth := some a' } rest_in' pa' sa' rbNext hf' hcl'
      rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    sep_rw [ucKS_flex_auth_some (block := block) msgPtr curF curU a' hb104]
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hb160 Entails.rfl)))))))

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ks_inner_tag3 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : OuterCtx deps bs rest0 len rb0)
    {curM : V1State.Chunked.KeysSampled} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots) {fuel_in : Nat}
    (ih_in : KsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    {curF : Bool × Bool} {curU : V1State.Unchunked.HeaderSent} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
    (ist : InnerStep deps msgPtr msg bs physAvail slotsAvail oc ic fuel_in curF curU cur_in pa_in sa_in)
    (ir : InnerRegs msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb) (hlt_dvk : rest_in.length < cur_in.length)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8) (hdk_in : decodeKey cur_in = .ok ((3#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x1a0#64)
      (ksInnerFrame deps rb0 rb (UcHdrSentFlexOwn curF block msgPtr curU ∗ OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := ist.hcur_in_le; have hfuel_in := ist.hfuel_in; have hb160 := ist.hb160
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨_, _, hsp_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv1a8 := veneerAt_of_all oc.hven (off := 0x1a8); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := innerBudgetU_bytes_budget deps protoPrefixStep_unchunked_headerSent_mergeField
    (nextF := (false, curF.2)) curF.1 ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in ist.hcur_in_le ist.hgt_in hdk_in
    (ks_hout_split curM rest) (by simp [ucHeaderSentStepCanon]) ic.hb ist.hb_in
  have htr_wt := hwt_tr8.symm
  have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_bytes_le deps 2 5600 144 (by omega) (by omega)
  rcases ir with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x0 := keyVal_in &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
                x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64, x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  dsimp only [ksInnerFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_open_inv [UcHdrSentFlexOwn] as ⟨hb104⟩; sym_steps to 0x1a8
  sym_call (sub_bytes_merge_u_ok deps curF.1 wt_in msgPtr bufPtrPtr slicePtr dataPtr dq curU.ek bs rest_in pa_in sa_in (by omega) hbm_can)
  rcases hmb : mergeBytes wt_in rest_in with emb | ⟨newEk, rest_in'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 3#32 wt_in rest_in 97 = .error emb := by
      simp only [V1State.Unchunked.HeaderSent.mergeField, show (3#32 == 1#32) = false by decide,
        show (3#32 == 2#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bind.bind, Except.bind, hmb]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
      (inner_none_of_field_err_gen ist.hgt_in hdk_in hmf_in) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := ist.hb_in
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' := by omega
    have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa' - 2 * prostErrStepPhys ∧
        slotsAvail - ksNeedS deps msg bs ≤ sa' - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
    sym_branch hcbnz
    · sym_steps to 0x438; simp only [BitVec.add_assoc]; sym_bind_regs rb438
      refine reaches_forget_sp16 (bs16 := cst16_off30Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre ?_ (ks_err438 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
          { curM with uc := some curU } rb_ret.x0 pa' sa' e rb0 rb438 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb438 hcs) hb1 hb2 hb3 hb4))
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.2 block (msgPtr + 0x18#64) curU.dk]
      dsimp only [ChunkedKeysSampledPBOwn, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]; have hp := hb160; have hp2 := hb104; sep_frame
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 3#32 wt_in rest_in 97 = .ok ({ curU with ek := newEk }, rest_in') := by
      simp only [V1State.Unchunked.HeaderSent.mergeField, show (3#32 == 1#32) = false by decide,
        show (3#32 == 2#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bind.bind, Except.bind, hmb]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_headerSent_mergeField
      ist.hcur_in_le ist.hgt_in hdk_in hmf_in (nextF := (false, curF.2))
      (costP := bytesCostP mode deps.bytesPhys wt_in rest_in)
      (costS := bytesCostS mode deps.bytesSlots wt_in rest_in)
      (fun hlin => by
        subst hlin; dsimp only [bytesCostP, bytesCostS]
        have h1 := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur_in.length - rest_in'.length by omega)
        have h2 := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur_in.length - rest_in'.length by omega)
        rw [Nat.mul_one] at h1 h2; exact ⟨by omega, by omega⟩)
      hcan_eq hpa_sub hsa_sub ist.hloop_in ist.hb_in
    have ⟨hf', hcl'⟩ : rest_in'.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in ∧ rest_in'.length ≤ innerRest0.length := by omega
    (conv in regsOwn _ => rw [regs_with_x0 hx0_ok]); sym_steps to 0x1b8; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih_in (false, curF.2) { curU with ek := newEk } rest_in' pa' sa' rbNext hf' hcl'
      rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    dsimp only [UcHdrSentFlexOwn]
    rw [show MaybeZeroCapByteVecOwn false block msgPtr newEk = SpqrByteVecOwn block msgPtr .full newEk from rfl]
    have hp := hb160; have hp2 := hb104; sep_frame

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ks_inner_tag4 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : OuterCtx deps bs rest0 len rb0)
    {curM : V1State.Chunked.KeysSampled} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots) {fuel_in : Nat}
    (ih_in : KsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    {curF : Bool × Bool} {curU : V1State.Unchunked.HeaderSent} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
    (ist : InnerStep deps msgPtr msg bs physAvail slotsAvail oc ic fuel_in curF curU cur_in pa_in sa_in)
    (ir : InnerRegs msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb) (hlt_dvk : rest_in.length < cur_in.length)
    (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8) (hdk_in : decodeKey cur_in = .ok ((4#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x240#64)
      (ksInnerFrame deps rb0 rb (UcHdrSentFlexOwn curF block msgPtr curU ∗ OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := ist.hcur_in_le; have hfuel_in := ist.hfuel_in; have hb160 := ist.hb160
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨_, _, hsp_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv248 := veneerAt_of_all oc.hven (off := 0x248); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := innerBudgetU_bytes_budget deps protoPrefixStep_unchunked_headerSent_mergeField
    (nextF := (curF.1, false)) curF.2 ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in ist.hcur_in_le ist.hgt_in hdk_in
    (ks_hout_split curM rest) (by simp [ucHeaderSentStepCanon]) ic.hb ist.hb_in
  have htr_wt := hwt_tr8.symm
  have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 2 5600 - 144 :=
    stackNeedU_bytes_le deps 2 5600 144 (by omega) (by omega)
  rcases ir with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x0 := keyVal_in &&& 7#64, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
                x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64, x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  dsimp only [ksInnerFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_open_inv [UcHdrSentFlexOwn] as ⟨hb104⟩; sym_steps to 0x248
  sym_call (sub_bytes_merge_u_ok deps curF.2 wt_in (msgPtr + 0x18#64) bufPtrPtr slicePtr dataPtr dq curU.dk bs rest_in pa_in sa_in (by omega) hbm_can)
  rcases hmb : mergeBytes wt_in rest_in with emb | ⟨newDk, rest_in'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 4#32 wt_in rest_in 97 = .error emb := by
      simp only [V1State.Unchunked.HeaderSent.mergeField, show (4#32 == 1#32) = false by decide,
        show (4#32 == 2#32) = false by decide, show (4#32 == 3#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bind.bind, Except.bind, hmb]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
      (inner_none_of_field_err_gen ist.hgt_in hdk_in hmf_in) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := ist.hb_in
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' := by omega
    have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa' - 2 * prostErrStepPhys ∧
        slotsAvail - ksNeedS deps msg bs ≤ sa' - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x438; simp only [BitVec.add_assoc]; sym_bind_regs rb438
      refine reaches_forget_sp16 (bs16 := cst16_off30Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre ?_ (ks_err438 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
          { curM with uc := some curU } rb_ret.x0 pa' sa' e rb0 rb438 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rb438 hcs) hb1 hb2 hb3 hb4))
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curU.ek]
      dsimp only [ChunkedKeysSampledPBOwn, OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]; have hp := hb160; have hp2 := hb104; sep_frame
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU 4#32 wt_in rest_in 97 = .ok ({ curU with dk := newDk }, rest_in') := by
      simp only [V1State.Unchunked.HeaderSent.mergeField, show (4#32 == 1#32) = false by decide,
        show (4#32 == 2#32) = false by decide, show (4#32 == 3#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bind.bind, Except.bind, hmb]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok protoPrefixStep_unchunked_headerSent_mergeField
      ist.hcur_in_le ist.hgt_in hdk_in hmf_in (nextF := (curF.1, false))
      (costP := bytesCostP mode deps.bytesPhys wt_in rest_in)
      (costS := bytesCostS mode deps.bytesSlots wt_in rest_in)
      (fun hlin => by
        subst hlin; dsimp only [bytesCostP, bytesCostS]
        have h1 := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur_in.length - rest_in'.length by omega)
        have h2 := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur_in.length - rest_in'.length by omega)
        rw [Nat.mul_one] at h1 h2; exact ⟨by omega, by omega⟩)
      hcan_eq hpa_sub hsa_sub ist.hloop_in ist.hb_in
    have ⟨hf', hcl'⟩ : rest_in'.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in ∧ rest_in'.length ≤ innerRest0.length := by omega
    (conv in regsOwn _ => rw [regs_with_x0 hx0_ok]); sym_steps to 0x1b8; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih_in (curF.1, false) { curU with dk := newDk } rest_in' pa' sa' rbNext hf' hcl'
      rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    dsimp only [UcHdrSentFlexOwn]
    rw [show MaybeZeroCapByteVecOwn false block (msgPtr + 0x18#64) newDk = SpqrByteVecOwn block (msgPtr + 0x18#64) .full newDk from rfl]
    have hp := hb160; have hp2 := hb104; sep_frame

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ks_inner_skip_at254 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : OuterCtx deps bs rest0 len rb0)
    {curM : V1State.Chunked.KeysSampled} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots) {fuel_in : Nat}
    (ih_in : KsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    {curF : Bool × Bool} {curU : V1State.Unchunked.HeaderSent} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
    (ist : InnerStep deps msgPtr msg bs physAvail slotsAvail oc ic fuel_in curF curU cur_in pa_in sa_in)
    (ir : InnerRegs msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb)
    (hlt_dvk : rest_in.length < cur_in.length) (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (ht1_ne : (keyVal_in.truncate 32) >>> 3 ≠ 1#32) (ht2_ne : (keyVal_in.truncate 32) >>> 3 ≠ 2#32)
    (ht3_ne : (keyVal_in.truncate 32) >>> 3 ≠ 3#32) (ht4_ne : (keyVal_in.truncate 32) >>> 3 ≠ 4#32)
    (hdk_in : decodeKey cur_in = .ok (((keyVal_in.truncate 32) >>> 3, wt_in), rest_in))
    (hx0 : rb.x0 = keyVal_in &&& 7#64) (hx1 : rb.x1 = BitVec.zeroExtend 64 ((keyVal_in.truncate 32) >>> 3)) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x254#64)
      (ksInnerFrame deps rb0 rb (UcHdrSentFlexOwn curF block msgPtr curU ∗ OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hcur_in_le := ist.hcur_in_le; have hfuel_in := ist.hfuel_in; have hb160 := ist.hb160
  have ⟨_, _, hsp_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv25c := veneerAt_of_all oc.hven (off := 0x25c); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hlin := innerBudgetU_step_not_canon ist.hgt_in hdk_in
    (by simp [ucHeaderSentStepCanon, ht1_ne, ht2_ne, ht3_ne, ht4_ne]) ist.hb_in
  subst hlin
  have ⟨hbp, hbs⟩ := ic.hb; have ⟨hpa_in, hsa_in⟩ := ist.hb_in
  have hc_p := inner_has_step_lin protoPrefixStep_unchunked_headerSent_mergeField
    ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in ist.hcur_in_le ist.hgt_in (ks_hout_split curM rest) hbp hpa_in
  have hc_s := inner_has_step_lin protoPrefixStep_unchunked_headerSent_mergeField
    ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in ist.hcur_in_le ist.hgt_in (ks_hout_split curM rest) hbs hsa_in
  have htr_wt := hwt_tr8.symm; have htr_tag : (BitVec.zeroExtend 64 ((keyVal_in.truncate 32) >>> 3)).truncate 32 = (keyVal_in.truncate 32) >>> 3 := w_tag_trunc _
  have ⟨hsk_p, hsk_s⟩ : deps.skipPhys ≤ pa_in ∧ deps.skipSlots ≤ sa_in := by omega
  have hneed_sk : deps.skipStack ≤ deps.stackNeedU 2 5600 - 144 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  rcases ir with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x0 := keyVal_in &&& 7#64, x1 := BitVec.zeroExtend 64 ((keyVal_in.truncate 32) >>> 3),
                x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr, x22 := BitVec.ofNat 64 (rest0.length - len.toNat),
                x23 := 1#64, x24 := 8#64, x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  dsimp only [ksInnerFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_steps to 0x25c
  sym_call (sub_skip_field_u_ok deps rfl wt_in ((keyVal_in.truncate 32) >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega))
  rcases hsk : skipField wt_in ((keyVal_in.truncate 32) >>> 3) rest_in 97 with esk | rest_in'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 2)]
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .error esk := by
      simp only [V1State.Unchunked.HeaderSent.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ht4_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
    obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
      (inner_none_of_field_err_gen ist.hgt_in hdk_in hmf_in) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
    have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
    have ⟨hb1, hb2⟩ : prostErrStepPhys ≤ pa' ∧ prostErrStepSlots ≤ sa' := by omega
    have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa' - prostErrStepPhys ∧
        slotsAvail - ksNeedS deps msg bs ≤ sa' - prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
    sym_steps to 0x1b4; sym_branch hcbnz
    · sym_bind_regs rb314
      refine reaches_forget_sp16 (bs16 := cst16_off30Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre ?_ (ks_err314 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
          { curM with uc := some curU } pa' sa' e rb0 rb314 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rb314 hcs) hb1 hb2 hb3 hb4))
      sep_rw [ucHdrSentFlexOwn_to_own curF block msgPtr curU, ksOwn_some_uc (block := block) msgPtr curM curU hb160]; sep_perm
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf_in : V1State.Unchunked.HeaderSent.mergeField curU ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .ok (curU, rest_in') := by
      simp only [V1State.Unchunked.HeaderSent.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ht4_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
    have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok (mode := .linear)
      protoPrefixStep_unchunked_headerSent_mergeField ist.hcur_in_le ist.hgt_in hdk_in hmf_in
      (costP := 0) (costS := 0) (nextF := curF) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
      (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) ist.hloop_in ist.hb_in
    have ⟨hf', hcl'⟩ : rest_in'.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in ∧ rest_in'.length ≤ innerRest0.length := by omega
    (conv in regsOwn _ => rw [regs_with_x0 hx0_sk]); sym_steps to 0x1b8; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih_in curF curU rest_in' pa_in sa_in rbNext hf' hcl'
      rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext hcs) hloop_in' hb_in')
    have hp := hb160; sep_frame

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem ks_inner_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : OuterCtx deps bs rest0 len rb0)
    {curM : V1State.Chunked.KeysSampled} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots) {fuel_in : Nat}
    (ih_in : KsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    {curF : Bool × Bool} {curU : V1State.Unchunked.HeaderSent} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
    (ist : InnerStep deps msgPtr msg bs physAvail slotsAvail oc ic fuel_in curF curU cur_in pa_in sa_in)
    (ir : InnerRegs msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb)
    (hlt_dvk : rest_in.length < cur_in.length) (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
    (hwt0 : ((keyVal_in &&& 7#64) == 0#64) = true ↔ wt_in = .varint) (hdk_in : decodeKey cur_in = .ok (((keyVal_in.truncate 32) >>> 3, wt_in), rest_in))
    (hx0 : rb.x0 = keyVal_in &&& 7#64) (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal_in.truncate 32) >>> 3))) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x1ec#64)
      (ksInnerFrame deps rb0 rb (UcHdrSentFlexOwn curF block msgPtr curU ∗ OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; rcases ir with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hcs0⟩
  have hx1' : rb.x1 = BitVec.zeroExtend 64 ((keyVal_in.truncate 32) >>> 3) := hx1.trans (congrArg (BitVec.zeroExtend 64) (w_lsr3_trunc_eq keyVal_in))
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x0 := keyVal_in &&& 7#64, x1 := BitVec.zeroExtend 64 ((keyVal_in.truncate 32) >>> 3),
                x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr, x22 := BitVec.ofNat 64 (rest0.length - len.toNat),
                x23 := 1#64, x24 := 8#64, x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx1' hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  dsimp only [ksInnerFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_steps to 0x1f0; sym_branch hgt2
  · have ht1_ne : (keyVal_in.truncate 32) >>> 3 ≠ 1#32 := fun h => by rw [h] at hgt2; revert hgt2; decide
    have ht2_ne : (keyVal_in.truncate 32) >>> 3 ≠ 2#32 := fun h => by rw [h] at hgt2; revert hgt2; decide
    sym_steps to 0x234; sym_branch htag3
    · have ht3 : (keyVal_in.truncate 32) >>> 3 = 3#32 := by simpa using htag3
      rw [ht3] at hdk_in; sym_bind_regs rb1a0
      exact Reaches.mono_pre (by dsimp only [ksInnerFrame]; sep_perm) (ks_inner_tag3 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        oc ic ih_in ist ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb1a0⟩ hlt_dvk hwt_tr8 hdk_in rfl)
    · have ht3_ne : (keyVal_in.truncate 32) >>> 3 ≠ 3#32 := by simpa using htag3
      sym_steps to 0x23c; sym_branch htag4_ne
      · have ht4_ne : (keyVal_in.truncate 32) >>> 3 ≠ 4#32 := by simpa using htag4_ne
        sym_bind_regs rb254
        exact Reaches.mono_pre (by dsimp only [ksInnerFrame]; sep_perm) (ks_inner_skip_at254 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          oc ic ih_in ist ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb254⟩ hlt_dvk hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne hdk_in rfl rfl)
      · have ht4 : (keyVal_in.truncate 32) >>> 3 = 4#32 := by simpa using htag4_ne
        rw [ht4] at hdk_in; sym_bind_regs rb240
        exact Reaches.mono_pre (by dsimp only [ksInnerFrame]; sep_perm) (ks_inner_tag4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          oc ic ih_in ist ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb240⟩ hlt_dvk hwt_tr8 hdk_in rfl)
  · have ht3_ne : (keyVal_in.truncate 32) >>> 3 ≠ 3#32 := fun h => by rw [h] at hgt2; revert hgt2; decide
    have ht4_ne : (keyVal_in.truncate 32) >>> 3 ≠ 4#32 := fun h => by rw [h] at hgt2; revert hgt2; decide
    sym_steps to 0x1f8; sym_branch htag1
    · have ht1 : (keyVal_in.truncate 32) >>> 3 = 1#32 := by simpa using htag1
      rw [ht1] at hdk_in; sym_bind_regs rb268
      exact Reaches.mono_pre (by dsimp only [ksInnerFrame]; sep_perm) (ks_inner_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        oc ic ih_in ist ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb268⟩ hlt_dvk hwt0 hdk_in rfl)
    · have ht1_ne : (keyVal_in.truncate 32) >>> 3 ≠ 1#32 := by simpa using htag1
      sym_steps to 0x200; sym_branch htag2_ne
      · have ht2_ne : (keyVal_in.truncate 32) >>> 3 ≠ 2#32 := by simpa using htag2_ne
        sym_bind_regs rb254
        exact Reaches.mono_pre (by dsimp only [ksInnerFrame]; sep_perm) (ks_inner_skip_at254 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          oc ic ih_in ist ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb254⟩ hlt_dvk hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne hdk_in rfl rfl)
      · have ht2 : (keyVal_in.truncate 32) >>> 3 = 2#32 := by simpa using htag2_ne
        rw [ht2] at hdk_in; sym_open_inv [UcHdrSentFlexOwn] as ⟨hb104⟩
        rcases hauth : curU.auth with _ | a
        · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail40, hb48, ht40⟩; sym_steps to 0x210; simp only [BitVec.add_assoc]
          refine reaches_optAuth_to_uninit (msgPtr + 0x30#64) ht40
            (by rw [show (msgPtr + 0x30#64) + 8#64 = msgPtr + 0x38#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x21c; simp only [BitVec.add_assoc]; sym_bind_regs rb21c; have hdef_a : curU.auth.getD default = default := by rw [hauth]; rfl
          refine Reaches.mono_pre ?_ (ks_inner_tag2_at21c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic ih_in ist
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb21c⟩ hb104 hlt_dvk (fun _ => hauth) hwt_tr8 hdk_in rfl)
          dsimp only [ksInnerFrame]; rw [hdef_a]
          have h_init := authFlexOwn_default_of_stps (mode == .canon) block (msgPtr + 0x30#64) hb48
          rw [show (msgPtr + 0x30#64) + 16#64 = msgPtr + 0x40#64 by rw [BitVec.add_assoc]; rfl,
              show (msgPtr + 0x30#64) + 32#64 = msgPtr + 0x50#64 by rw [BitVec.add_assoc]; rfl] at h_init
          sep_rw [h_init]; sep_perm
        · have hlin := innerBudgetU_step_not_canon ist.hgt_in hdk_in (by simp [ucHeaderSentStepCanon, hauth]) ist.hb_in
          subst hlin
          dsimp only [OptProtoAuthenticatorOwn]; sep_rw [protoAuth_open block (msgPtr + 0x30#64) a]; sym_open_inv as ⟨cap, hcap63⟩
          sym_steps to 0x20c; sym_branch hcmn1
          · sym_bind_regs rb21c; have hdef_a : curU.auth.getD default = a := by rw [hauth]; rfl
            refine Reaches.mono_pre ?_ (ks_inner_tag2_at21c deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic ih_in ist
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb21c⟩ hb104 hlt_dvk (fun h => nomatch h) hwt_tr8 hdk_in rfl)
            dsimp only [ksInnerFrame]
            rw [hdef_a, show AuthFlexOwn (BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x30#64) a =
              ProtoAuthenticatorOwn block (msgPtr + 0x30#64) .full a from rfl]
            sep_rw [protoAuth_close block (msgPtr + 0x30#64) a cap hcap63]; sep_perm
          · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hcmn1)

set_option linter.unusedSectionVars false in
private theorem ks_inner_key_checks {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : OuterCtx deps bs rest0 len rb0)
    {curM : V1State.Chunked.KeysSampled} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots) {fuel_in : Nat}
    (ih_in : KsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
    {curF : Bool × Bool} {curU : V1State.Unchunked.HeaderSent} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {pa_in sa_in : Nat} {rb : MachineRegs}
    (ist : InnerStep deps msgPtr msg bs physAvail slotsAvail oc ic fuel_in curF curU cur_in pa_in sa_in)
    (ir : InnerRegs msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb)
    (hdv_k : decodeVarint cur_in = .ok (keyVal_in, rest_in)) (hx0 : rb.x0 = 0#64) (hx1 : rb.x1 = keyVal_in) :
    Reaches onExit (pl.atomAddr mergeChunkedKeysSampledAtom.id + 0x1d0#64)
      (ksInnerFrame deps rb0 rb (UcHdrSentFlexOwn curF block msgPtr curU ∗ OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
      (ksPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := oc.hcode; have ⟨_, _, _, _, hsp16, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have hlt_dvk := decodeVarint_length_lt hdv_k; have hgt_in := ist.hgt_in
  have hcur_in_le := ist.hcur_in_le; have hb160 := ist.hb160
  have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
  have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
  rcases ir with ⟨hrb_sp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hcs0⟩
  have hrb_eq : rb =
      { rb with sp := rb0.sp - 144#64, x0 := 0#64, x1 := keyVal_in, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
                x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64,
                x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  dsimp only [ksInnerFrame]; (conv in regsOwn _ => rw [hrb_eq]); sym_steps to 0x1d4; sym_branch hhi32
  · have hdk_err := decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
      protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
      oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
      (inner_none_of_dk_err_gen hgt_in hdk_err) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
    subst hlin
    have ⟨hpa_in, hsa_in⟩ := ist.hb_in
    have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa_in ∧ 2 * prostErrStepSlots ≤ sa_in := by omega
    have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa_in - 2 * prostErrStepPhys ∧
        slotsAvail - ksNeedS deps msg bs ≤ sa_in - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
    sym_steps to 0x308
    sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal_in hsp16),
            Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal_in)]; sym_bind_regs rb308
    exact Reaches.mono_pre (by sep_perm) (ks_sub_err308 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
      oc curM curF curU rest_in hb160 hmm rfl (hcs0.of_step rb308)
      (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal_in) 4 (by rw [length_leBytes64]; decide)) hb1 hb2 hb3 hb4)
  · have hhi_eq : keyVal_in >>> 32 = 0#64 := by simpa using hhi32
    sym_steps to 0x1e0; sym_branch hwt6
    · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
        (inner_none_of_dk_err_gen hgt_in hdk_err) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
      subst hlin
      have ⟨hpa_in, hsa_in⟩ := ist.hb_in
      have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa_in ∧ 2 * prostErrStepSlots ≤ sa_in := by omega
      have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa_in - 2 * prostErrStepPhys ∧
          slotsAvail - ksNeedS deps msg bs ≤ sa_in - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
      sym_steps to 0x308
      sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal_in &&& 7#64) hsp16),
              Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal_in &&& 7#64))]; sym_bind_regs rb308
      exact Reaches.mono_pre (by sep_perm) (ks_sub_err308 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        oc curM curF curU rest_in hb160 hmm rfl (hcs0.of_step rb308)
        (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal_in &&& 7#64)) 3 (by rw [length_leBytes64]; decide)) hb1 hb2 hb3 hb4)
    · have hwt_lt : (keyVal_in &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      sym_steps to 0x1e8; sym_branch htag0
      · have ht0 : (keyVal_in.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
          protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
          oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
          (inner_none_of_dk_err_gen hgt_in hdk_err) ist.hloop_in ic.hloop_out ic.hb ist.hb_in
        subst hlin
        have ⟨hpa_in, hsa_in⟩ := ist.hb_in
        have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa_in ∧ 2 * prostErrStepSlots ≤ sa_in := by omega
        have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa_in - 2 * prostErrStepPhys ∧
            slotsAvail - ksNeedS deps msg bs ≤ sa_in - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
        sym_steps to 0x308; sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000005#64)]; sym_bind_regs rb308
        exact Reaches.mono_pre (by sep_perm) (ks_sub_err308 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          oc curM curF curU rest_in hb160 hmm rfl (hcs0.of_step rb308) (nonown_init_8 0x8000000000000005#64 5) hb1 hb2 hb3 hb4)
      · have htag_ne0 : (keyVal_in.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
        obtain ⟨wt_in, hwt_tr8, hwt0, _hwt2, hdk_in⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        sym_bind_regs rb1ec
        exact Reaches.mono_pre (by dsimp only [ksInnerFrame]; sep_perm)
          (ks_inner_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic ih_in ist
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rb1ec⟩ hlt_dvk hwt_tr8 hwt0 hdk_in rfl rfl)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
theorem ks_inner_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : OuterCtx deps bs rest0 len rb0)
    (fuel_out : Nat) (ih_out : KsOuterIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel_out)
    {curM : V1State.Chunked.KeysSampled} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : Bool × Bool} {curPhys curSlots : Nat}
    (ic : InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
    (hfuel_out : cur.length - (rest0.length - len.toNat) ≤ fuel_out + 1) (fuel_in : Nat) :
    KsInnerIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in := by
  refine Nat.strongRecOn fuel_in (fun fuel_in ih_in_strong curF curU cur_in pa_in sa_in rb
    hfuel_in hcur_in_le hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hcs0 hloop_in hb_in => ?_)
  have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
  have hvec_cur := ic.hvec_cur; have hmax_lt := deps.h_maxWireLen_lt; have ⟨_, _, hsp_al, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
  have hv1c8 := veneerAt_of_all oc.hven (off := 0x1c8); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
  have ⟨hcur_lt64, hlim_lt64⟩ : cur_in.length < 2 ^ 64 ∧ innerRest0.length - innerLen.toNat < 2 ^ 64 := by omega
  sym_open_inv as ⟨hb160⟩; sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨h1a, h1b, hcur_sub, h2a, h2b, h2c⟩
  (conv in regsOwn _ => rw [regs_x25_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25]); sym_steps to 0x1c0
  sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur_in ⟨h1a, h1b, hcur_sub⟩ ⟨h2a, h2b, h2c⟩]; sym_branch hls
  · sym_branch hne
    · have hle_lim : cur_in.length ≤ innerRest0.length - innerLen.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur_in.length ≠ innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
        (inner_none_of_eof_gen hle_lim hne_lim) hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      have ⟨hpa_in, hsa_in⟩ := hb_in
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have ⟨hb1, hb2⟩ : 2 * prostErrStepPhys ≤ pa_in ∧ 2 * prostErrStepSlots ≤ sa_in := by omega
      have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa_in - 2 * prostErrStepPhys ∧
          slotsAvail - ksNeedS deps msg bs ≤ sa_in - 2 * prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
      sym_steps to 0x308; sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000008#64)]; sym_bind_regs rb308
      exact Reaches.mono_pre (by sep_perm) (ks_sub_err308 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
        oc curM curF curU cur_in hb160 hmm rfl (hcs0.of_step rb308) (nonown_init_8 0x8000000000000008#64 8) hb1 hb2 hb3 hb4)
    · have heq_lim : cur_in.length = innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have hmf_ok := inner_exit_ok_field ic.hdv_in ic.hir_sub ic.hir_le hcur_sub ic.hlen_in heq_lim hloop_in
      have ⟨hloop_out', hb'⟩ := innerBudgetU_exit_loopU
        protoPrefixStep_chunked_keysSampled_mergeField
        ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in heq_lim hmf_ok (ks_hcan_sc ic.huc_can) ic.hloop_out ic.hb hb_in
      have ⟨hf_out', hcl_out'⟩ : cur_in.length - (rest0.length - len.toNat) ≤ fuel_out ∧ cur_in.length ≤ rest0.length := by omega
      have hvc_out' : chunkedKeysSampledMaxVecLen { curM with uc := some curU } + cur_in.length ≤ deps.maxVecCap := by
        dsimp only [chunkedKeysSampledMaxVecLen] at hvec_cur ⊢; omega
      sym_steps to 0xb0; sym_bind_regs rbOut
      refine Reaches.mono_pre ?_ (ih_out { curM with uc := some curU } cur_in pa_in sa_in rbOut hf_out' hcl_out' hvc_out'
        rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rbOut) hloop_out' hb')
      sep_rw [ucHdrSentFlexOwn_to_own curF block msgPtr curU, ksOwn_some_uc (block := block) msgPtr curM curU hb160]; sep_perm
  · have hgt_in : innerRest0.length - innerLen.toNat < cur_in.length := by
      have : ¬ (cur_in.length ≤ innerRest0.length - innerLen.toNat) := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps protoPrefixStep_unchunked_headerSent_mergeField
      ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in (ks_hout_split curM rest) ic.hb hb_in
    sym_steps to 0x1c8
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 :=
      stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur_in = .ok (v, r) := by
      cases mode
      · exact Or.inl rfl
      · rcases hdv_c : decodeVarint cur_in with edv | ⟨kv, r⟩
        · exfalso
          exact nomatch (innerBudgetU_err_of_none
            protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
            oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
            (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]))
            hloop_in ic.hloop_out ic.hb hb_in).1
        · exact Or.inr ⟨kv, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur_in pa_in sa_in (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur_in with edv | ⟨keyVal_in, rest_in⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none
        protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerSent_mergeField
        oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in (ks_hout_err curM rest)
        (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]))
        hloop_in ic.hloop_out ic.hb hb_in
      subst hlin
      have ⟨hpa_in, hsa_in⟩ := hb_in
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have ⟨hb1, hb2⟩ : prostErrStepPhys ≤ pa' ∧ prostErrStepSlots ≤ sa' := by omega
      have ⟨hb3, hb4⟩ : physAvail - ksNeedP deps msg bs ≤ pa' - prostErrStepPhys ∧
          slotsAvail - ksNeedS deps msg bs ≤ sa' - prostErrStepSlots := by dsimp only [ksNeedP, ksNeedS]; omega
      (conv in regsOwn _ => rw [regs_with_x0 hx0_ret]); sym_steps to 0x314; sym_bind_regs rb314
      refine reaches_forget_sp16 (bs16 := cst16_off30Atom.bytes) (rb0.sp - 144#64) (by decide) (by sep_frame; exact Entails.rfl)
        (Reaches.mono_pre ?_ (ks_err314 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some curU } pa' sa' e rb0 rb314 hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rb314 hcs) hb1 hb2 hb3 hb4))
      dsimp only [rb314]; sep_rw [ucHdrSentFlexOwn_to_own curF block msgPtr curU, ksOwn_some_uc (block := block) msgPtr curM curU hb160]; sep_perm
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hf_in' : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ (fuel_in - 1) + 1 := by omega
      (conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]); sym_steps to 0x1d0; sym_bind_regs rb1d0
      exact Reaches.mono_pre (by dsimp only [ksInnerFrame]; sep_perm) (ks_inner_key_checks deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
        (fun f' u' c' p' s' r' hf => ih_in_strong (fuel_in - 1) (by omega) f' u' c' p' s' r' hf) ⟨hb160, hf_in', hcur_in_le, hgt_in, hloop_in, hb_in⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_sym_call rb1d0 hcs⟩ hdv_k rfl rfl)

end InnerLoop

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedKSInner
