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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedBBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `unchunked::Ct1Sent` `message::merge` Proof (`ProtoMergeUnchunkedB`)

Proves the `0-sorry` unified `AbiCallOk` contract `merge_unchunked_ct1_sent_unified_atom_ok`
over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`) and legacy facade
`merge_unchunked_ct1_sent_atom_ok` (`depth = 98`, `maxStack = 2`, `levelStackNeed 1`) in
`LibsignalBinary` Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedB

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails bupd_mono ptsTo ptsToUninit
  sepExists_intro length_leBytes64
  MachineRegs regsOwn Reaches AbiCallOk)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType
  decodeVarint decodeKey skipField checkWireType mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  decodeVarint_length_lt mergeMessageBin
  protoPrefixStep_unchunked_ct1Sent_mergeField)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (UnchunkedCt1SentPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom
  mergeUnchunkedCt1SentAtom
  ProstSubCursorOwn prostSubCursorOwn_init
  decodeVarint_suffix skipField_suffix mergeBytes_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX23 SavedFrame112 regs112_norm
  regs_with_x0 regs_with_x0_x1 wt_ne2_of_branch wt_eq2_of_branch subs_hs_iff_le
  ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq
  err_ptr_ne_zero reaches_forget_sub_cursor reaches_forget_buf_cursor refold_sub_cursor
  join_pts_8_8 join_pts_8_1_1 uninit_8_eq uninit_8_8_eq uninit_9_1_eq
  nonown_init_8 nonown_init_append spFrame_align16)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedBBase (
  unchunkedCt1SentCallOffs ucBMf ucBPost UcBStep UcBIH UcBLoopEnv UcBFieldEnv
  ucB_err78 ucB_err6c ucB_err2c8 ucB_tag1 ucB_tag2)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU loopBudgetU_init loopBudgetU_has_step_lin loopU_step_not_canon
  loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn
  UcCt1SentFlexOwn ucCt1SentFlexOwn_to_own
  prostMessageMergeUnifiedSpec bytesCostP bytesCostS SpqrProtoCodecDepsU
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU
  stackNeedU_frame_le stackNeedU_varint_le stackNeedU_bytes_le
  need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear
  sub_len_bv_u ucCt1SentStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (bytes_step_budget_u bytes_step_ok_loopU)

section Ct1Sent

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (fr0 : Bool × Bool × Bool) (msg : V1State.Unchunked.Ct1Sent) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat)

set_option linter.unusedSectionVars false in
private theorem ucB_tag3 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcBLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : UcBIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curF : Bool × Bool × Bool} {curM : V1State.Unchunked.Ct1Sent} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : UcBFieldEnv deps msgPtr bufPtrPtr slicePtr fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel curF curM cur rest keyVal curPhys curSlots rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((3#32, wt_f), rest)) :
    UcBStep deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0x144#64 rb0 rb curF curM rest curPhys curSlots := by
  have hcode := env.hcode; have hven := env.hven; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hcs_dv := fe.hcs_dv
  have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hv14c := veneerAt_of_all hven (off := 0x14c)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have htr_wt := hwt_tr8.symm
  have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := bytes_step_budget_u deps curF.1 hgt hdk
    (nextF := (false, curF.2.1, curF.2.2)) (by simp [ucCt1SentStepCanon]) hb
  have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 1 5472 - 112 :=
    stackNeedU_bytes_le deps 1 5472 112 (by omega) (by omega)
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23; rfl
  dsimp only [UcBStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_open_inv [UcCt1SentFlexOwn] as ⟨hb_msg⟩; sym_steps to 0x14c
  sym_call (sub_bytes_merge_u_ok deps curF.1 wt_f msgPtr bufPtrPtr slicePtr dataPtr dq curM.hdr bs rest curPhys curSlots (by omega) hbm_can)
  rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    have hmf : ucBMf curM 3#32 wt_f rest 97 = .error emb := by
      simp only [ucBMf, V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb]; rfl
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    subst hlin
    have := deps.stepPhys_bounds; have := deps.stepSlots_bounds
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    sym_branch hcbnz
    · sym_steps to 0x2c8; sym_bind_regs rb2c8
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curM.es]
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curM.ct1]
      refine Reaches.mono_pre ?_
        (ucB_err2c8 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
          .lengthDelimited curM rb_ret.x0 0 pa' sa' e rb0 rb2c8 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs_dv.of_sym_call rb2c8 ‹_›) (by decide) (by omega) (by omega)
          (by dsimp only [ucBMf] at hbp_err ⊢; omega)
          (by dsimp only [ucBMf] at hbs_err ⊢; omega))
      dsimp only [UnchunkedCt1SentPBOwn]; sep_frame
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf : ucBMf curM 3#32 wt_f rest 97 = .ok ({ curM with hdr := newBs }, rest') := by
      simp only [ucBMf, V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb]; rfl
    have ⟨hloop', hb'⟩ := bytes_step_ok_loopU deps protoPrefixStep_unchunked_ct1Sent_mergeField
      hgt hlt_dv (Nat.le_of_lt hlt_mb) hdk hmf hcan_eq hpa_sub hsa_sub hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x98; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih (false, curF.2.1, curF.2.2) { curM with hdr := newBs } rest' pa' sa' rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
    dsimp only [UcCt1SentFlexOwn]
    rw [show MaybeZeroCapByteVecOwn false block msgPtr newBs = SpqrByteVecOwn block msgPtr .full newBs from rfl]
    sep_frame

set_option linter.unusedSectionVars false in
private theorem ucB_tag4 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcBLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : UcBIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curF : Bool × Bool × Bool} {curM : V1State.Unchunked.Ct1Sent} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : UcBFieldEnv deps msgPtr bufPtrPtr slicePtr fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel curF curM cur rest keyVal curPhys curSlots rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((4#32, wt_f), rest)) :
    UcBStep deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0x15c#64 rb0 rb curF curM rest curPhys curSlots := by
  have hcode := env.hcode; have hven := env.hven; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hcs_dv := fe.hcs_dv
  have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hv164 := veneerAt_of_all hven (off := 0x164)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have htr_wt := hwt_tr8.symm
  have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := bytes_step_budget_u deps curF.2.1 hgt hdk
    (nextF := (curF.1, false, curF.2.2)) (by simp [ucCt1SentStepCanon]) hb
  have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 1 5472 - 112 :=
    stackNeedU_bytes_le deps 1 5472 112 (by omega) (by omega)
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23; rfl
  dsimp only [UcBStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_open_inv [UcCt1SentFlexOwn] as ⟨hb_msg⟩; sym_steps to 0x164
  sym_call (sub_bytes_merge_u_ok deps curF.2.1 wt_f (msgPtr + 0x18#64) bufPtrPtr slicePtr dataPtr dq curM.es bs rest curPhys curSlots (by omega) hbm_can)
  rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    have hmf : ucBMf curM 4#32 wt_f rest 97 = .error emb := by
      simp only [ucBMf, V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb]; rfl
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    subst hlin
    have := deps.stepPhys_bounds; have := deps.stepSlots_bounds
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    sym_branch hcbnz
    · sym_steps to 0x2c8; sym_bind_regs rb2c8
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curM.hdr]
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curM.ct1]
      refine Reaches.mono_pre ?_
        (ucB_err2c8 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
          .lengthDelimited curM rb_ret.x0 0 pa' sa' e rb0 rb2c8 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs_dv.of_sym_call rb2c8 ‹_›) (by decide) (by omega) (by omega)
          (by dsimp only [ucBMf] at hbp_err ⊢; omega)
          (by dsimp only [ucBMf] at hbs_err ⊢; omega))
      dsimp only [UnchunkedCt1SentPBOwn]; sep_frame
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf : ucBMf curM 4#32 wt_f rest 97 = .ok ({ curM with es := newBs }, rest') := by
      simp only [ucBMf, V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb]; rfl
    have ⟨hloop', hb'⟩ := bytes_step_ok_loopU deps protoPrefixStep_unchunked_ct1Sent_mergeField
      hgt hlt_dv (Nat.le_of_lt hlt_mb) hdk hmf hcan_eq hpa_sub hsa_sub hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x98; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih (curF.1, false, curF.2.2) { curM with es := newBs } rest' pa' sa' rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
    dsimp only [UcCt1SentFlexOwn]
    rw [show MaybeZeroCapByteVecOwn false block (msgPtr + 0x18#64) newBs =
      SpqrByteVecOwn block (msgPtr + 0x18#64) .full newBs from rfl]
    sep_frame

set_option linter.unusedSectionVars false in
private theorem ucB_tag5 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcBLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : UcBIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curF : Bool × Bool × Bool} {curM : V1State.Unchunked.Ct1Sent} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : UcBFieldEnv deps msgPtr bufPtrPtr slicePtr fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel curF curM cur rest keyVal curPhys curSlots rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((5#32, wt_f), rest)) :
    UcBStep deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0xec#64 rb0 rb curF curM rest curPhys curSlots := by
  have hcode := env.hcode; have hven := env.hven; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hcs_dv := fe.hcs_dv
  have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hvf4 := veneerAt_of_all hven (off := 0xf4)
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have htr_wt := hwt_tr8.symm
  have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := bytes_step_budget_u deps curF.2.2 hgt hdk
    (nextF := (curF.1, curF.2.1, false)) (by simp [ucCt1SentStepCanon]) hb
  have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 1 5472 - 112 :=
    stackNeedU_bytes_le deps 1 5472 112 (by omega) (by omega)
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23; rfl
  dsimp only [UcBStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_open_inv [UcCt1SentFlexOwn] as ⟨hb_msg⟩; sym_steps to 0xf4
  sym_call (sub_bytes_merge_u_ok deps curF.2.2 wt_f (msgPtr + 0x30#64) bufPtrPtr slicePtr dataPtr dq curM.ct1 bs rest curPhys curSlots (by omega) hbm_can)
  rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    have hmf : ucBMf curM 5#32 wt_f rest 97 = .error emb := by
      simp only [ucBMf, V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb]; rfl
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    subst hlin
    have := deps.stepPhys_bounds; have := deps.stepSlots_bounds
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    sym_branch hcbnz
    · sym_steps to 0x2c8; sym_bind_regs rb2c8
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curM.hdr]
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curM.es]
      refine Reaches.mono_pre ?_
        (ucB_err2c8 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
          .lengthDelimited curM rb_ret.x0 0 pa' sa' e rb0 rb2c8 hcode hven hmm hsp0 hsp_bound
          rfl rfl (hcs_dv.of_sym_call rb2c8 ‹_›) (by decide) (by omega) (by omega)
          (by dsimp only [ucBMf] at hbp_err ⊢; omega)
          (by dsimp only [ucBMf] at hbs_err ⊢; omega))
      dsimp only [UnchunkedCt1SentPBOwn]; sep_frame
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf : ucBMf curM 5#32 wt_f rest 97 = .ok ({ curM with ct1 := newBs }, rest') := by
      simp only [ucBMf, V1State.Unchunked.Ct1Sent.mergeField, Bind.bind, Except.bind, hmb]; rfl
    have ⟨hloop', hb'⟩ := bytes_step_ok_loopU deps protoPrefixStep_unchunked_ct1Sent_mergeField
      hgt hlt_dv (Nat.le_of_lt hlt_mb) hdk hmf hcan_eq hpa_sub hsa_sub hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x98; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih (curF.1, curF.2.1, false) { curM with ct1 := newBs } rest' pa' sa' rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
    dsimp only [UcCt1SentFlexOwn]
    rw [show MaybeZeroCapByteVecOwn false block (msgPtr + 0x30#64) newBs =
      SpqrByteVecOwn block (msgPtr + 0x30#64) .full newBs from rfl]
    sep_frame

set_option linter.unusedSectionVars false in
private theorem ucB_skip {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcBLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : UcBIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curF : Bool × Bool × Bool} {curM : V1State.Unchunked.Ct1Sent} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : UcBFieldEnv deps msgPtr bufPtrPtr slicePtr fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel curF curM cur rest keyVal curPhys curSlots rb)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32) (ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32)
    (ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32) (ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32)
    (ht5_ne : (keyVal.truncate 32) >>> 3 ≠ 5#32)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest)) :
    UcBStep deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0x194#64 rb0 rb curF curM rest curPhys curSlots := by
  have hcode := env.hcode; have hven := env.hven; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hcs_dv := fe.hcs_dv
  have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hlin : mode = .linear :=
    loopU_step_not_canon hgt hdk
      (by simp [ucCt1SentStepCanon, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ht4_ne, ht5_ne]) hb
  have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt hlin hb
  subst hlin
  have hv19c := veneerAt_of_all hven (off := 0x19c); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have htr_wt := hwt_tr8.symm
  have hsk_p : deps.skipPhys ≤ curPhys := (by omega); have hsk_s : deps.skipSlots ≤ curSlots := (by omega)
  have hneed_sk : deps.skipStack ≤ deps.stackNeedU 1 5472 - 112 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64, x0 := keyVal &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23; rfl
  dsimp only [UcBStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x19c; have htr_tag := w_lsr3_trunc_eq keyVal
  sym_call (sub_skip_field_u_ok deps rfl wt_f ((keyVal.truncate 32) >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega))
  rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest 97 with esk | rest'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
    sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 2)]
    have hmf : ucBMf curM ((keyVal.truncate 32) >>> 3) wt_f rest 97 = .error esk := by
      simp only [ucBMf, V1State.Unchunked.Ct1Sent.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ht4_ne, ht5_ne,
        ↓reduceIte, Bind.bind, Except.bind, hsk]
    obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    sym_steps to 0x1a4; sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x78; sym_bind_regs rb78
      sep_rw [ucCt1SentFlexOwn_to_own curF block msgPtr curM]
      exact Reaches.mono_pre (by sep_perm)
        (ucB_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
          .lengthDelimited curM pa' sa' e rb0 rb78 hcode hmm hsp0 hsp_bound rfl
          (hcs_dv.of_sym_call rb78 ‹_›)
          (by dsimp only [msgPhysNeedU, ucBMf] at hbp_err ⊢; omega)
          (by dsimp only [msgSlotsNeedU, ucBMf, mergeSlotsNeed] at hbs_err ⊢; omega))
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf : ucBMf curM ((keyVal.truncate 32) >>> 3) wt_f rest 97 = .ok (curM, rest') := by
      simp only [ucBMf, V1State.Unchunked.Ct1Sent.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne, ht4_ne, ht5_ne,
        ↓reduceIte, Bind.bind, Except.bind, hsk]
    have ⟨hloop', hb'⟩ :=
      loopU_ok_of_field (mode := .linear) protoPrefixStep_unchunked_ct1Sent_mergeField hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := curF) (nextPhys := curPhys) (nextSlots := curSlots)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h)
        (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_sk]
    sym_steps to 0x98; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm) (ih curF curM rest' curPhys curSlots rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')

set_option linter.unusedSectionVars false in
private theorem ucB_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcBLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : UcBIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curF : Bool × Bool × Bool} {curM : V1State.Unchunked.Ct1Sent} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : UcBFieldEnv deps msgPtr bufPtrPtr slicePtr fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel curF curM cur rest keyVal curPhys curSlots rb)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest)) :
    UcBStep deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0xcc#64 rb0 rb curF curM rest curPhys curSlots := by
  have hcode := env.hcode
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hcs_dv := fe.hcs_dv
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64, x0 := keyVal &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx1 hx19 hx20 hx21 hx22 hx23; rfl
  dsimp only [UcBStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xd0; sym_branch hle2
  · sym_steps to 0x108; sym_branch htag1
    · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
      rw [ht1] at hdk; sym_bind_regs rb174
      exact Reaches.mono_pre (by sep_perm)
        (ucB_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
          { fe with
            hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
            hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rb174 }
          hwt0 hdk)
    · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
      sym_steps to 0x110; sym_branch htag2_ne
      · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
        have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by intro h; rw [← w_lsr3_eq] at h; simp [h] at hle2
        have ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32 := by intro h; rw [← w_lsr3_eq] at h; simp [h] at hle2
        have ht5_ne : (keyVal.truncate 32) >>> 3 ≠ 5#32 := by intro h; rw [← w_lsr3_eq] at h; simp [h] at hle2
        sym_bind_regs rb194
        exact Reaches.mono_pre (by sep_perm)
          (ucB_skip deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
            { fe with
              hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
              hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rb194 }
            rfl hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne ht5_ne hdk)
      · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
        rw [ht2] at hdk; sym_bind_regs rb114
        exact Reaches.mono_pre (by sep_perm)
          (ucB_tag2 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
            { fe with
              hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
              hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rb114 }
            hwt_tr8 hdk)
  · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by intro h; rw [← w_lsr3_eq] at h; simp [h] at hle2
    have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by intro h; rw [← w_lsr3_eq] at h; simp [h] at hle2
    sym_steps to 0xd8; sym_branch htag3
    · have ht3 : (keyVal.truncate 32) >>> 3 = 3#32 := by rw [← w_lsr3_eq]; simpa using htag3
      rw [ht3] at hdk; sym_bind_regs rb144
      exact Reaches.mono_pre (by sep_perm)
        (ucB_tag3 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
          { fe with
            hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
            hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rb144 }
          hwt_tr8 hdk)
    · have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by rw [← w_lsr3_eq]; simpa using htag3
      sym_steps to 0xe0; sym_branch htag4
      · have ht4 : (keyVal.truncate 32) >>> 3 = 4#32 := by rw [← w_lsr3_eq]; simpa using htag4
        rw [ht4] at hdk; sym_bind_regs rb15c
        exact Reaches.mono_pre (by sep_perm)
          (ucB_tag4 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
            { fe with
              hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
              hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rb15c }
            hwt_tr8 hdk)
      · have ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32 := by rw [← w_lsr3_eq]; simpa using htag4
        sym_steps to 0xe8; sym_branch htag5_ne
        · have ht5_ne : (keyVal.truncate 32) >>> 3 ≠ 5#32 := by rw [← w_lsr3_eq]; simpa using htag5_ne
          sym_bind_regs rb194
          exact Reaches.mono_pre (by sep_perm)
            (ucB_skip deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
              { fe with
                hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
                hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rb194 }
              rfl hwt_tr8 ht1_ne ht2_ne ht3_ne ht4_ne ht5_ne hdk)
        · have ht5 : (keyVal.truncate 32) >>> 3 = 5#32 := by rw [← w_lsr3_eq]; simpa using htag5_ne
          rw [ht5] at hdk; sym_bind_regs rbec
          exact Reaches.mono_pre (by sep_perm)
            (ucB_tag5 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
              { fe with
                hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
                hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rbec }
              hwt_tr8 hdk)

set_option linter.unusedSectionVars false in
private theorem ucB_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcBLoopEnv deps bs rest0 len rb0)
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length)) (fuel : Nat) :
    UcBIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong curF curM cur curPhys curSlots rb hfuel hcur_le hrb_sp hx19 hx20 hx21 hx22 hx23 hcs0 hloop_eq hb => ?_)
  have hcode := env.hcode; have hven := env.hven; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, hsp48, hsp16, _⟩ := spFrame_align16 112 hsp0 hsp_bound
  have hva8 := veneerAt_of_all hven (off := 0xa8); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := (by omega); have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := (by omega)
  dsimp only [UcBStep]
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
  conv in regsOwn _ => rw [regs112_norm hrb_sp hx19 hx20 hx21 hx22 hx23]
  sym_steps to 0xa0; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
  sym_branch hls
  · sym_branch hne
    · have hle_lim : cur.length ≤ rest0.length - len.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur.length ≠ rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
        loopU_err_of_eof protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hle_lim hne_lim hloop_eq hb
      subst hlin
      dsimp only [msgPhysNeedU, msgSlotsNeedU, ucBMf, mergeSlotsNeed] at hpa_rem hsa_rem
      sym_steps to 0x6c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 112#64) 0x8000000000000008#64)]; sym_bind_regs rb6c
      sep_rw [ucCt1SentFlexOwn_to_own curF block msgPtr curM]
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
        (ucB_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl .lengthDelimited curM
          (leBytes64 0x8000000000000008#64) curPhys curSlots e rb0 rb6c hcode hven hmm hsp0 hsp_bound rfl
          (hcs0.of_step rb6c) (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega)
          (by dsimp only [msgPhysNeedU, ucBMf]; omega) (by dsimp only [msgSlotsNeedU, ucBMf, mergeSlotsNeed]; omega)))
    · have heq_lim : cur.length = rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
      have ⟨hmm, hpa_ok, hsa_ok⟩ :=
        loopU_exit_ok protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le heq_lim hloop_eq hb
      sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim]
      sym_open_inv as ⟨_⟩; unfold ucBPost prostMessageMergeUnifiedSpec; rw [hmm]
      sep_rw [ucCt1SentFlexOwn_to_own curF block msgPtr curM]
      cases hcs0; dsimp only [SavedFrame112]; sym_steps; sym_stack_free; sym_ret
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curPhys))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curSlots))
      have hp := And.intro (rfl : 0#64 = 0#64) (And.intro hpa_ok hsa_ok); sep_frame
  · have hgt : rest0.length - len.toNat < cur.length := by
      have : ¬ (cur.length ≤ rest0.length - len.toNat) := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hneed_dv : deps.varintStack ≤ deps.stackNeedU 1 5472 - 112 :=
      stackNeedU_varint_le deps 1 5472 112 (by omega) (by omega)
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        rcases hdv_chk : decodeVarint cur with edv | ⟨v, r⟩
        · obtain ⟨hlin, _⟩ := loopU_err_of_dk protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt
            (by simp [decodeKey, hdv_chk, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
          nomatch hlin
        · exact Or.inr ⟨v, r, rfl⟩
    sym_steps to 0xa8
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
        loopU_err_of_dk protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt
          (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      subst hlin
      dsimp only [msgPhysNeedU, msgSlotsNeedU, ucBMf, mergeSlotsNeed] at hpa_rem hsa_rem
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x78; sym_bind_regs rb78
      sep_rw [ucCt1SentFlexOwn_to_own curF block msgPtr curM]
      exact Reaches.mono_pre (by sep_perm)
        (ucB_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
          .lengthDelimited curM pa' sa' e rb0 rb78 hcode hmm hsp0 hsp_bound rfl
          (hcs0.of_sym_call rb78 hcs)
          (by dsimp only [msgPhysNeedU, ucBMf]; omega) (by dsimp only [msgSlotsNeedU, ucBMf, mergeSlotsNeed]; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_dv := decodeVarint_length_lt hdv_k
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0xb4; sym_branch hhi32
      · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
          loopU_err_of_dk protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt
            (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) hloop_eq hb
        subst hlin
        dsimp only [msgPhysNeedU, msgSlotsNeedU, ucBMf, mergeSlotsNeed] at hpa_rem hsa_rem
        sym_steps to 0x6c
        sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 112#64) 0x8000000000000004#64 keyVal hsp16),
                Entails.of_eq (uninit_8_8_eq (rb0.sp - 112#64) 0x8000000000000004#64 keyVal)]; sym_bind_regs rb6c
        sep_rw [ucCt1SentFlexOwn_to_own curF block msgPtr curM]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
          (ucB_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl .lengthDelimited curM
            (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal) curPhys curSlots e rb0 rb6c hcode hven hmm hsp0 hsp_bound
            rfl (hcs0.of_sym_call rb6c hcs)
            (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
            (by omega) (by omega)
            (by dsimp only [msgPhysNeedU, ucBMf]; omega) (by dsimp only [msgSlotsNeedU, ucBMf, mergeSlotsNeed]; omega)))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to 0xc0; sym_branch hwt6
        · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
            loopU_err_of_dk protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt
              (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) hloop_eq hb
          subst hlin
          dsimp only [msgPhysNeedU, msgSlotsNeedU, ucBMf, mergeSlotsNeed] at hpa_rem hsa_rem
          sym_steps to 0x6c
          sep_rw [Entails.of_eq (join_pts_8_8 (rb0.sp - 112#64) 0x8000000000000003#64 (keyVal &&& 7#64) hsp16),
                  Entails.of_eq (uninit_8_8_eq (rb0.sp - 112#64) 0x8000000000000003#64 (keyVal &&& 7#64))]; sym_bind_regs rb6c
          sep_rw [ucCt1SentFlexOwn_to_own curF block msgPtr curM]
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
            (ucB_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl .lengthDelimited curM
              (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)) curPhys curSlots e rb0 rb6c hcode hven hmm hsp0 hsp_bound
              rfl (hcs0.of_sym_call rb6c hcs)
              (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
              (by omega) (by omega)
              (by dsimp only [msgPhysNeedU, ucBMf]; omega) (by dsimp only [msgSlotsNeedU, ucBMf, mergeSlotsNeed]; omega)))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to 0xc8; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ :=
              loopU_err_of_dk protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hgt
                (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) hloop_eq hb
            subst hlin
            dsimp only [msgPhysNeedU, msgSlotsNeedU, ucBMf, mergeSlotsNeed] at hpa_rem hsa_rem
            sym_steps to 0x6c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 112#64) 0x8000000000000005#64)]; sym_bind_regs rb6c
            sep_rw [ucCt1SentFlexOwn_to_own curF block msgPtr curM]
            refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
              (ucB_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl .lengthDelimited curM
                (leBytes64 0x8000000000000005#64) curPhys curSlots e rb0 rb6c hcode hven hmm hsp0 hsp_bound rfl
                (hcs0.of_sym_call rb6c hcs) (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega)
                (by dsimp only [msgPhysNeedU, ucBMf]; omega) (by dsimp only [msgSlotsNeedU, ucBMf, mergeSlotsNeed]; omega)))
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_f, hwt_tr8, hwt0, _hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rbcc
            exact Reaches.mono_pre (by sep_perm)
              (ucB_dispatch deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env
                (fun f' m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) f' m' c' p' s' r' hf)
                ⟨by omega, hcur_le, hgt, hlt_dv, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 hcs0.of_sym_call rbcc hcs, hloop_eq, hb⟩
                rfl hwt_tr8 hwt0 hdk)

/-- Unified `0-sorry` `AbiCallOk` contract for
`prost::encoding::message::merge<unchunked::Ct1Sent>` (`depth = 98`, `maxStack = 2`) over both
`.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
theorem merge_unchunked_ct1_sent_unified_atom_ok (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon ucBMf ucCt1SentStepCanon wt fr0 msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeUnchunkedCt1SentAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ u => UcCt1SentFlexOwn fr0 b p u)
        UnchunkedCt1SentPBOwn ucBMf
        heap block wt 98 2 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode ucBMf ucCt1SentStepCanon deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98)
        (msgSlotsNeedU mode ucBMf ucCt1SentStepCanon deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98)
        (deps.stackNeedU 1 5472)) := by
  have hv30 := veneerAt_of_all hven (off := 0x30); have hstk := deps.baseCalleeStack_bounds
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [prostMessageMergeUnifiedSpec]
  sym_open_inv as ⟨hx0_wt, hx1_msg, hx2_buf, _hdepth, hbs_lt62, hphys, hslots⟩
  have hrb0 : rb0 =
      { rb0 with
        x1 := msgPtr, x2 := bufPtrPtr } := by cases rb0; subst hx1_msg hx2_buf; rfl
  have hneed112 : 112 ≤ deps.stackNeedU 1 5472 := stackNeedU_frame_le deps 1 5472 112 (by omega) (by omega)
  conv in regsOwn _ => rw [hrb0]
  sym_stack_alloc 112; have ⟨hsp_al, hsp48, _, hsp10⟩ := spFrame_align16 112 hsp0 hsp_bound; sym_steps to 0x20
  have h72 : rb0.sp - 112#64 + 64#64 + 8#64 = rb0.sp - 112#64 + 72#64 := by rw [BitVec.add_assoc]; rfl
  have h96 : rb0.sp - 112#64 + 80#64 + 16#64 = rb0.sp - 112#64 + 96#64 := by rw [BitVec.add_assoc]; rfl
  try rw [h72]
  try rw [h96]
  sym_branch hwt_ne2
  · have hwt_ne := wt_ne2_of_branch hx0_wt hwt_ne2
    have hlin := entry_err_wt_is_linear hwt_ne hcan
    subst hlin
    have hmm : mergeMessage ucBMf wt msg bs 98 = .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
    unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
    unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
    sym_steps to 0x6c
    sep_rw [Entails.of_eq (join_pts_8_1_1 (rb0.sp - 112#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8 hsp10),
            Entails.of_eq (uninit_9_1_eq (rb0.sp - 112#64) 0x8000000000000006#64 (rb0.x0.truncate 8) 2#8)]
    sym_bind_regs rb6c
    sep_rw [ucCt1SentFlexOwn_to_own fr0 block msgPtr msg]
    refine reaches_forget_buf_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [SavedFrame112]; sep_perm)
      (ucB_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl wt msg
        (leBytes64 0x8000000000000006#64 ++ [rb0.x0.truncate 8, 2#8]) physAvail slotsAvail _ rb0 rb6c
        hcode hven hmm hsp0 hsp_bound rfl ((CsAboveX23.refl rb0).of_step rb6c)
        (nonown_init_append 0x8000000000000006#64 [rb0.x0.truncate 8, 2#8] 6 (by simp)) (by omega) (by omega)
        (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
        (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))
  · have hwt2 := wt_eq2_of_branch hx0_wt hwt_ne2; subst hwt2
    sep_rw [prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs]; sym_steps to 0x30
    have ⟨hp_dv0, hs_dv0⟩ := need_ge_varint_u deps (by omega) hphys hslots
    have hneed_dv0 : deps.varintStack ≤ deps.stackNeedU 1 5472 - 112 :=
      stackNeedU_varint_le deps 1 5472 112 (by omega) (by omega)
    have hdv_ok0 := entry_dv_ok_or_lin hcan
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max hdv_ok0)
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin := entry_err_dv_is_linear hdv0 hcan
      subst hlin
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      have hmm : mergeMessage ucBMf .lengthDelimited msg bs 98 = .error edv := by
        simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
      dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
      unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
      unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x78; sym_bind_regs rb78
      sep_rw [ucCt1SentFlexOwn_to_own fr0 block msgPtr msg]
      exact Reaches.mono_pre (by dsimp only [SavedFrame112, rb78]; sep_perm)
        (ucB_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl .lengthDelimited msg pa' sa' edv
          rb0 rb78 hcode hmm hsp0 hsp_bound rfl ((CsAboveX23.refl rb0).of_sym_call rb78 hcs)
          (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
          (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x44; sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs rest0 ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]
      sym_branch hhs
      · have hlen_le : len.toNat ≤ rest0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        have hb0 := loopBudgetU_init protoPrefixStep_unchunked_ct1Sent_mergeField hdv0 hlen_le hcan hphys hslots
        sym_steps to 0x98; sym_bind_regs rb98
        exact Reaches.mono_pre (by dsimp only [SavedFrame112]; sep_perm)
          (ucB_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail
            ⟨hcode, hcode_auth, h_ro_cst8_48, hven, hven_auth, hsp0, hsp_bound, hbs_max, hdv0,
             Nat.le_of_lt hlt0, hlen_le⟩
            hr0_sub (rest0.length - (rest0.length - len.toNat)) fr0 msg rest0 physAvail slotsAvail rb98
            (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl (sub_len_bv_u hr0_lt64 hlen_le) rfl
            ((CsAboveX23.refl rb0).of_sym_call rb98 hcs) rfl hb0)
      · have hlt_len : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun hle => by have := (subs_hs_iff_le hr0_lt64).mpr hle; simp [this] at hhs
          omega
        have hlin := entry_err_len_is_linear hdv0 hlt_len hcan
        subst hlin
        obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_unchunked_ct1Sent_mergeField
          (show mergeMessageBin ucBMf .lengthDelimited msg bs 97 = none by
            unfold mergeMessageBin; simp [hdv0, Except.toOption, hlt_len])
        dsimp only [msgPhysNeedU, msgSlotsNeedU] at hphys hslots
        unfold mergePhysNeed at hphys; rw [hmm] at hphys; dsimp only at hphys
        unfold mergeSlotsNeed mergePhysNeed at hslots; rw [hmm] at hslots; dsimp only at hslots
        sym_steps to 0x6c; sep_rw [Entails.of_eq (uninit_8_eq (rb0.sp - 112#64) 0x8000000000000007#64)]; sym_bind_regs rb6c
        sep_rw [ucCt1SentFlexOwn_to_own fr0 block msgPtr msg]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by dsimp only [SavedFrame112]; sep_perm)
          (ucB_err6c deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl .lengthDelimited msg
            (leBytes64 0x8000000000000007#64) physAvail slotsAvail e rb0 rb6c hcode hven hmm hsp0 hsp_bound rfl
            ((CsAboveX23.refl rb0).of_sym_call rb6c hcs) (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega)
            (by dsimp only [msgPhysNeedU]; unfold mergePhysNeed; rw [hmm]; dsimp only; omega)
            (by dsimp only [msgSlotsNeedU]; unfold mergeSlotsNeed mergePhysNeed; rw [hmm]; dsimp only; omega)))

end Ct1Sent

/-- Verified `0-sorry` `AbiCallOk` contract for
`prost::encoding::message::merge<unchunked::Ct1Sent>` (`depth = 98`, `maxStack = 2`). -/
theorem merge_unchunked_ct1_sent_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State.Unchunked.Ct1Sent) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeUnchunkedCt1SentAtom.id) ctx
      (prostMessageMergeSpec UnchunkedCt1SentPBOwn
        V1State.Unchunked.Ct1Sent.mergeField
        m.Heap m.Block wt 98 2 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed V1State.Unchunked.Ct1Sent.mergeField deps.stepPhys deps.errPhys 2 wt msg bs 98)
        (mergeSlotsNeed V1State.Unchunked.Ct1Sent.mergeField deps.stepSlots deps.errSlots 2 wt msg bs 98)
        (deps.levelStackNeed 1)) :=
  merge_unchunked_ct1_sent_unified_atom_ok (spqrProtoCodecDepsToU deps)
    msgPtr bufPtrPtr slicePtr dataPtr dq (false, false, false) msg bs physAvail slotsAvail wt hbs_max
    (fun h => nomatch h) hcode hcode_auth h_ro_cst8_48 hven hven_auth

end LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedB
