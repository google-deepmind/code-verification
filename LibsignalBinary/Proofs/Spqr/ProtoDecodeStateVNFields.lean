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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf

/-!
# SPQR v1.6.0 `spqr::decode_state` Tag 1 (`VersionNegotiation`) Field Branches (`ProtoDecodeStateVNFields`)

Per-tag field decode theorems (`vn_tag1`, `vn_tag2`, `vn_tag3`, `vn_tag4`) and normalized register
helpers for the inlined `VersionNegotiationPB::merge` loop (`depth = 99`) inside `spqr::decode_state`
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNFields

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches regsOwn
  StackBelow ptsTo ptsToU32 ptsToU64 ptsToUninit length_leBytes32 length_leBytes64
  writeSlice_zero_exact)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey mergeBytes mergeInt32 mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt mergeLoopBin
  protoPrefixStep_versionNegotiationPB_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn
  VersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptPqRatchetInnerPBOwn
  PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom ChainParamsPBOwn
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  mergePhysNeed mergeSlotsNeed mergeBytes_suffix mergeMessage_suffix)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (regs_with_x0 regs_with_x0_x1
  err_ptr_ne_zero reaches_forget_sub_cursor join_pts_8_1_1 nonown_init_append)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeInt32_ne mergeInt32_err mergeInt32_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf (merge_chain_params_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU loopU_err_of_field loopU_step_not_canon
  loopU_step_canon_info loopU_ok_of_field MaybeZeroCapByteVecOwn
  maybeZeroCapByteVec_to_spqrByteVecOwn bytesCostP bytesCostS
  err_from_uninit_u_ok sub_decode_varint_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (loopBudgetU_varint_le
  chainParamsStepCanon vnStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU
  bytes_step_budget_u bytes_step_ok_loopU)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU TopLoopBudgetU
  DecodeStateCoreRegs pqMaxVecLen pqChainLinksLen)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase (VnCoreRegs x29_sub_8_eq ds_sp_bounds
  split_uninit_8_40 split_uninit_8_1_1 vnOwn_intro VersionNegotiationFlexOwn vnFlexOwn_intro
  vnFlexOwn_to_vnOwn optChainParams_none_prep chainParams_default_of_d8 top_step_budget_bounds
  VnErrCont vn_err944)

theorem vnRegs_norm {rb0 rb : MachineRegs} {sretPtr : BitVec 64} (h : VnCoreRegs rb0 rb sretPtr) :
    rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x19 := sretPtr,
        x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := vecNoneNicheWord, x24 := (rb0.sp - 0x580#64) + 0x1e0#64,
        x25 := 8#64, x26 := nicheMinus2Word, x28 := 1#64 } := by
  rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩, hx25⟩
  cases rb; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 hx25; rfl

theorem vnCore_step {rb0 rb1 : MachineRegs} {sretPtr : BitVec 64}
    (h : VnCoreRegs rb0 rb1 sretPtr) (rb2 : MachineRegs)
    (hsp : rb2.sp = rb0.sp - 0x580#64 := by rfl)
    (hx29 : rb2.x29 = rb0.sp - 0x60#64 := by rfl)
    (hx19 : rb2.x19 = sretPtr := by rfl)
    (hx21 : rb2.x21 = 0x8000000000000006#64 := by rfl)
    (hx22 : rb2.x22 = (rb0.sp - 0x580#64) + 0x160#64 := by rfl)
    (hx23 : rb2.x23 = vecNoneNicheWord := by rfl)
    (hx24 : rb2.x24 = (rb0.sp - 0x580#64) + 0x1e0#64 := by rfl)
    (hx25 : rb2.x25 = 8#64 := by rfl)
    (hx26 : rb2.x26 = nicheMinus2Word := by rfl)
    (hx28 : rb2.x28 = 1#64 := by rfl)
    (hv8 : rb2.simd.v8.truncate 64 = rb1.simd.v8.truncate 64 := by rfl)
    (hv9 : rb2.simd.v9.truncate 64 = rb1.simd.v9.truncate 64 := by rfl)
    (hv10 : rb2.simd.v10.truncate 64 = rb1.simd.v10.truncate 64 := by rfl)
    (hv11 : rb2.simd.v11.truncate 64 = rb1.simd.v11.truncate 64 := by rfl)
    (hv12 : rb2.simd.v12.truncate 64 = rb1.simd.v12.truncate 64 := by rfl)
    (hv13 : rb2.simd.v13.truncate 64 = rb1.simd.v13.truncate 64 := by rfl)
    (hv14 : rb2.simd.v14.truncate 64 = rb1.simd.v14.truncate 64 := by rfl)
    (hv15 : rb2.simd.v15.truncate 64 = rb1.simd.v15.truncate 64 := by rfl) :
    VnCoreRegs rb0 rb2 sretPtr := by
  rcases h with ⟨⟨_, _, _, _, _, _, _, _, _, h10, d9, d10, d11, d12, d13, d14, d15⟩, _⟩
  exact ⟨⟨hsp, hx29, hx19, hx21, hx22, hx23, hx24, hx26, hx28,
    hv8.trans h10, hv9.trans d9, hv10.trans d10, hv11.trans d11,
    hv12.trans d12, hv13.trans d13, hv14.trans d14, hv15.trans d15⟩, hx25⟩

theorem vnCore_call {rb0 rb1 rb_call rb_ret : MachineRegs} {sretPtr : BitVec 64}
    (h : VnCoreRegs rb0 rb1 sretPtr) (rbCur : MachineRegs)
    (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hsp : rbCur.sp = rb0.sp - 0x580#64 := by rfl)
    (hx29 : rbCur.x29 = rb0.sp - 0x60#64 := by rfl)
    (hx19 : rbCur.x19 = sretPtr := by rfl)
    (hx21 : rbCur.x21 = 0x8000000000000006#64 := by rfl)
    (hx22 : rbCur.x22 = (rb0.sp - 0x580#64) + 0x160#64 := by rfl)
    (hx23 : rbCur.x23 = vecNoneNicheWord := by rfl)
    (hx24 : rbCur.x24 = (rb0.sp - 0x580#64) + 0x1e0#64 := by rfl)
    (hx25 : rbCur.x25 = 8#64 := by rfl)
    (hx26 : rbCur.x26 = nicheMinus2Word := by rfl)
    (hx28 : rbCur.x28 = 1#64 := by rfl)
    (hc8 : rb_call.simd.v8.truncate 64 = rb1.simd.v8.truncate 64 := by rfl)
    (hc9 : rb_call.simd.v9.truncate 64 = rb1.simd.v9.truncate 64 := by rfl)
    (hc10 : rb_call.simd.v10.truncate 64 = rb1.simd.v10.truncate 64 := by rfl)
    (hc11 : rb_call.simd.v11.truncate 64 = rb1.simd.v11.truncate 64 := by rfl)
    (hc12 : rb_call.simd.v12.truncate 64 = rb1.simd.v12.truncate 64 := by rfl)
    (hc13 : rb_call.simd.v13.truncate 64 = rb1.simd.v13.truncate 64 := by rfl)
    (hc14 : rb_call.simd.v14.truncate 64 = rb1.simd.v14.truncate 64 := by rfl)
    (hc15 : rb_call.simd.v15.truncate 64 = rb1.simd.v15.truncate 64 := by rfl)
    (hr8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hr9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hr10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hr11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hr12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hr13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hr14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hr15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    VnCoreRegs rb0 rbCur sretPtr :=
  vnCore_step h rbCur hsp hx29 hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx28
    ((congrArg (BitVec.truncate 64) hr8).trans (hcs.d8_eq.trans hc8))
    ((congrArg (BitVec.truncate 64) hr9).trans (hcs.d9_eq.trans hc9))
    ((congrArg (BitVec.truncate 64) hr10).trans (hcs.d10_eq.trans hc10))
    ((congrArg (BitVec.truncate 64) hr11).trans (hcs.d11_eq.trans hc11))
    ((congrArg (BitVec.truncate 64) hr12).trans (hcs.d12_eq.trans hc12))
    ((congrArg (BitVec.truncate 64) hr13).trans (hcs.d13_eq.trans hc13))
    ((congrArg (BitVec.truncate 64) hr14).trans (hcs.d14_eq.trans hc14))
    ((congrArg (BitVec.truncate 64) hr15).trans (hcs.d15_eq.trans hc15))

section Fields

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
  (bs cur rest : List (BitVec 8)) (wt : WireType) (curM : PqRatchetState)
  (physAvail slotsAvail curPhys curSlots : Nat)
  (R : SepProp) (post : BitVec 64 → SepProp)

abbrev VnOkCont (rb0 : MachineRegs) : Prop :=
  let sp := rb0.sp - 0x580#64
  ∀ (nextM : PqRatchetState) (rest' : List (BitVec 8)) (pa' sa' : Nat) (rb' : MachineRegs),
    PqRatchetState.mergeField curM 1#32 wt rest RECURSION_LIMIT = .ok (nextM, rest') →
    rest'.length ≤ rest.length →
    rest' = rest.drop (rest.length - rest'.length) →
    pqMaxVecLen nextM = pqMaxVecLen curM →
    pqChainLinksLen nextM = pqChainLinksLen curM →
    DecodeStateCoreRegs rb0 rb' sretPtr →
    rb'.x25 = 8#64 →
    rb'.x20 = BitVec.ofNat 64 rest'.length →
    TopLoopBudgetU deps bs physAvail slotsAvail nextM rest' pa' sa' →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x644#64)
      (ctx ∗ regsOwn rb' ∗ StackBelow sp deps.calleeStackU ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full nextM ∗
        ptsToUninit (sp + 0x2c0#64) 0x160 ∗
        heap pa' sa' ∗ R)
      post

structure VnLoopEnv (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) : Prop where
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_b : 0x580 ≤ rb0.sp.toNat
  hbs_max : bs.length ≤ deps.codec.maxWireLen
  hrest_lt : rest.length < cur.length
  hcur_le : cur.length ≤ bs.length
  hdk_top : decodeKey cur = .ok ((1#32, .lengthDelimited), rest)
  hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots
  hdv0 : decodeVarint rest = .ok (len, rest0)
  hr0_sub : rest0 = bs.drop (bs.length - rest0.length)
  hr0_le : rest0.length ≤ rest.length
  hlen_le : len.toNat ≤ rest0.length
  hok_cont : VnOkCont deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post rb0
  herr_cont : VnErrCont deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post rb0

abbrev VnStep (off : BitVec 64) (rb0 rb : MachineRegs) (fr : Bool)
    (vnCur : VersionNegotiationPB) (curIn : List (BitVec 8)) (paIn saIn : Nat) : Prop :=
  Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + off)
    (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
      ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs curIn ∗
      ptsTo dataPtr dq bs ∗
      VersionNegotiationFlexOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur ∗
      OptChainPBOwn block (((rb0.sp - 0x580#64) + 0x160#64) + 0x30#64) .full curM.chain ∗
      OptPqRatchetInnerPBOwn block (((rb0.sp - 0x580#64) + 0x160#64) + 0x80#64) .full curM.inner ∗
      ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 48 ∗
      ptsToUninit ((rb0.sp - 0x580#64) + 0x2f0#64) 304 ∗
      heap paIn saIn ∗ R)
    post

abbrev VnIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (fr : Bool) (vnCur : VersionNegotiationPB) (curIn : List (BitVec 8)) (paIn saIn : Nat) (rb : MachineRegs),
    curIn.length - (rest0.length - len.toNat) ≤ fuel →
    curIn.length ≤ rest0.length →
    VnCoreRegs rb0 rb sretPtr →
    rb.x20 = BitVec.ofNat 64 (rest0.length - len.toNat) →
    mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 →
    LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
      deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
      curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
      fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn →
    VnStep deps dataPtr dq bs curM R post 0x500#64 rb0 rb fr vnCur curIn paIn saIn

structure VnFieldEnv (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs)
    (fuel : Nat) (fr : Bool) (vnCur : VersionNegotiationPB) (curIn restIn : List (BitVec 8))
    (keyVal : BitVec 64) (paIn saIn : Nat) (rb : MachineRegs) : Prop where
  hfuel : curIn.length - (rest0.length - len.toNat) ≤ fuel + 1
  hcur_le : curIn.length ≤ rest0.length
  hgt : rest0.length - len.toNat < curIn.length
  hlt_dv : restIn.length < curIn.length
  hcore : VnCoreRegs rb0 rb sretPtr
  hx0 : rb.x0 = keyVal &&& 7#64
  hx20 : rb.x20 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hloop_eq :
    mergeLoopBin VersionNegotiationPB.mergeField
        (rest0.length - (rest0.length - len.toNat)) (curM.versionNegotiation.getD default)
        rest0 (rest0.length - len.toNat) 99 =
      mergeLoopBin VersionNegotiationPB.mergeField
        (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99
  hbud : LoopBudgetU mode VersionNegotiationPB.mergeField vnStepCanon
    deps.codec.stepPhys deps.codec.errPhys deps.codec.stepSlots deps.codec.errSlots 3
    curPhys curSlots (mode == .canon) (curM.versionNegotiation.getD default) rest 100
    fr vnCur curIn (rest0.length - len.toNat) 99 paIn saIn

set_option linter.unusedSectionVars false in
theorem vnFieldRegs_norm {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    {fuel : Nat} {fr : Bool} {vnCur : VersionNegotiationPB} {curIn restIn : List (BitVec 8)}
    {keyVal : BitVec 64} {paIn saIn : Nat} {rb : MachineRegs}
    (fe : VnFieldEnv deps sretPtr rest curM curPhys curSlots rest0 len rb0 fuel fr vnCur curIn restIn keyVal paIn saIn rb) :
    rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x0 := keyVal &&& 7#64,
        x19 := sretPtr, x20 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := vecNoneNicheWord, x24 := (rb0.sp - 0x580#64) + 0x1e0#64,
        x25 := 8#64, x26 := nicheMinus2Word, x28 := 1#64 } := by
  have hc := vnRegs_norm fe.hcore; have hx0 := fe.hx0; have hx20 := fe.hx20
  conv_lhs => rw [hc]
  cases rb; subst hx0 hx20; rfl

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 300000 in
theorem vn_tag1 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : VnLoopEnv deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post rest0 len rb0)
    {fuel : Nat} (ih : VnIH deps sretPtr dataPtr dq bs rest curM curPhys curSlots R post rest0 len rb0 fuel)
    {fr : Bool} {vnCur : VersionNegotiationPB} {curIn restIn : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {paIn saIn : Nat} {rb : MachineRegs}
    (fe : VnFieldEnv deps sretPtr rest curM curPhys curSlots rest0 len rb0 fuel fr vnCur curIn restIn keyVal paIn saIn rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey curIn = .ok ((1#32, wt_f), restIn)) :
    VnStep deps dataPtr dq bs curM R post 0x5a0#64 rb0 rb fr vnCur restIn paIn saIn := by
  have _hcode := deps.h_code_ds; have hv5a8 := veneerAt_of_all deps.h_ven_ds (off := 0x5a8)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, _, h160_30, _, _⟩ := ds_sp_bounds env.hsp0 env.hsp_b
  have ⟨hbm_p, hbm_s, hcan_bm, hsc_bm⟩ :=
    bytes_step_budget_u deps.codec fr (nextF := false) fe.hgt hdk (by simp [vnStepCanon]) fe.hbud
  have hneed_bm : deps.codec.bytesStack ≤ deps.calleeStackU := hstk.2.2.2.1
  have htr_wt := hwt_tr8.symm; have hmax_lt := deps.codec.h_maxWireLen_lt
  have hcur_max : restIn.length ≤ deps.codec.maxWireLen := by
    have := env.hbs_max; have := env.hcur_le; have := env.hrest_lt; have := env.hr0_le
    have := fe.hcur_le; have := fe.hlt_dv; omega
  dsimp only [VnStep]; conv in regsOwn _ => rw [vnFieldRegs_norm deps sretPtr rest curM curPhys curSlots fe]
  sym_open_inv [VersionNegotiationFlexOwn] as ⟨pad, _, hpad4⟩
  sym_steps to 0x5a8; conv in regsOwn _ => rw [x29_sub_8_eq rb0.sp]
  sym_call (sub_bytes_merge_u_ok deps.codec fr wt_f ((rb0.sp - 0x580#64) + 0x160#64)
    ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
    dataPtr dq vnCur.authKey bs restIn paIn saIn hcur_max hcan_bm)
  rcases hmb : mergeBytes wt_f restIn with emb | ⟨newBs, rest'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]
    sym_open_inv as ⟨hbox_ne⟩
    have hmf : VersionNegotiationPB.mergeField vnCur 1#32 wt_f restIn 99 = .error emb := by
      simp only [VersionNegotiationPB.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
        Bind.bind, Except.bind, hmb]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
        env.hdv0 env.hlen_le fe.hgt hdk hmf fe.hloop_eq fe.hbud
    subst hlin
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
    have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
    have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
    have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hbp_err hbs_err
    rw [hmm] at hbp_err hbs_err; dsimp only at hbp_err hbs_err
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
      sym_steps to 0x944; sym_bind_regs rb944
      have hcore944 : VnCoreRegs rb0 rb944 sretPtr := vnCore_call fe.hcore rb944 hcs
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 1)]
      sep_rw [vnOwn_intro block ((rb0.sp - 0x580#64) + 0x160#64) vnCur pad h160_30 hpad4]
      exact Reaches.mono_pre (by unfold ptsToU64; sep_perm)
        (vn_err944 deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
          rb0 rb944 vnCur rb_ret.x0 e pa' sa' rfl env.herr_cont env.hsp0 env.hsp_b hcore944 rfl hmm
          (by omega) (by omega)
          (hp_err_b (pa' - 2 * prostErrStepPhys) (by omega))
          (hs_err_b (sa' - 2 * prostErrStepSlots) (by omega)))
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hmf : VersionNegotiationPB.mergeField vnCur 1#32 wt_f restIn 99 =
        .ok ({ vnCur with authKey := newBs }, rest') := by
      simp only [VersionNegotiationPB.mergeField, show (1#32 == 1#32) = true from rfl, ↓reduceIte,
        Bind.bind, Except.bind, hmb]
    have ⟨hloop', hbud'⟩ :=
      bytes_step_ok_loopU deps.codec protoPrefixStep_versionNegotiationPB_mergeField
        fe.hgt fe.hlt_dv (Nat.le_of_lt hlt_mb) hdk hmf hsc_bm hpa_sub hsa_sub fe.hloop_eq fe.hbud
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x500; sym_bind_regs rbNext
    have hcoreN : VnCoreRegs rb0 rbNext sretPtr := vnCore_call fe.hcore rbNext hcs
    have hvn_f := vnOwn_intro block ((rb0.sp - 0x580#64) + 0x160#64) { vnCur with authKey := newBs } pad h160_30 hpad4
    rw [← ProtoDecodeStateVNBase.vnFlexOwn_false] at hvn_f
    sep_rw [hvn_f]
    have := fe.hfuel; have := fe.hcur_le; have := fe.hlt_dv
    exact Reaches.mono_pre (by sep_perm)
      (ih false { vnCur with authKey := newBs } rest' pa' sa' rbNext
        (by omega) (by omega) hcoreN rfl hloop' hbud')

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
theorem vn_tag2 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : VnLoopEnv deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post rest0 len rb0)
    {fuel : Nat} (ih : VnIH deps sretPtr dataPtr dq bs rest curM curPhys curSlots R post rest0 len rb0 fuel)
    {fr : Bool} {vnCur : VersionNegotiationPB} {curIn restIn : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {paIn saIn : Nat} {rb : MachineRegs}
    (fe : VnFieldEnv deps sretPtr rest curM curPhys curSlots rest0 len rb0 fuel fr vnCur curIn restIn keyVal paIn saIn rb)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey curIn = .ok ((2#32, wt_f), restIn)) :
    VnStep deps dataPtr dq bs curM R post 0x54c#64 rb0 rb fr vnCur restIn paIn saIn := by
  have _hcode := deps.h_code_ds
  have hv554 := veneerAt_of_all deps.h_ven_ds (off := 0x554)
  have hv8bc := veneerAt_of_all deps.h_ven_ds (off := 0x8bc)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, he48, _, he10, _, h160_30, _, _⟩ := ds_sp_bounds env.hsp0 env.hsp_b
  have hcur_max : restIn.length ≤ deps.codec.maxWireLen := by
    have := env.hbs_max; have := env.hcur_le; have := env.hrest_lt; have := env.hr0_le
    have := fe.hcur_le; have := fe.hlt_dv; omega
  dsimp only [VnStep]; conv in regsOwn _ => rw [vnFieldRegs_norm deps sretPtr rest curM curPhys curSlots fe]
  sym_branch hwt_nz
  · have hwt_ne : wt_f ≠ .varint := fun heq =>
      (by simpa using hwt_nz : keyVal &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
    have hmf : VersionNegotiationPB.mergeField vnCur 2#32 wt_f restIn 99 =
        .error (.unexpectedWireType .varint wt_f) := by
      simp only [VersionNegotiationPB.mergeField, show (2#32 == 1#32) = false from rfl,
        show (2#32 == 2#32) = true from rfl, ↓reduceIte, mergeInt32_ne restIn hwt_ne,
        Bind.bind, Except.bind]; rfl
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
        env.hdv0 env.hlen_le fe.hgt hdk hmf fe.hloop_eq fe.hbud
    subst hlin
    have hbstk := deps.codec.baseCalleeStack_bounds
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
    have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
    have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hbp_err hbs_err
    rw [hmm] at hbp_err hbs_err; dsimp only at hbp_err hbs_err
    sep_rw [Entails.of_eq (split_uninit_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64))]
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 10#64 = (rb0.sp - 0x580#64) + 0x2ca#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x8bc
    let b0 : BitVec 8 := BitVec.truncate 8 (keyVal &&& 7#64)
    have hj := join_pts_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000006#64 b0 0#8 he10
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at hj
    sep_rw [Entails.of_eq hj]
    obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [b0, 0#8] 6 (by simp)
    have hp_f : prostErrStepPhys ≤ paIn := by omega
    have hs_f : prostErrStepSlots ≤ saIn := by omega
    have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU :=
      Nat.le_trans hbstk.2.2.2.2.1 (hstk.2.2.2.2.2.2.1 rfl)
    sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64)
      (leBytes64 0x8000000000000006#64 ++ [b0, 0#8]) 1 paIn saIn)
    sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
    sym_steps to 0x944; sym_bind_regs rb944
    have hcore944 : VnCoreRegs rb0 rb944 sretPtr := vnCore_call fe.hcore rb944 hcs
    sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by unfold ptsToU64; sep_perm)
      (vn_err944 deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
        rb0 rb944 vnCur rb_ret.x0 e (paIn - prostErrStepPhys) (saIn - prostErrStepSlots) rfl
        env.herr_cont env.hsp0 env.hsp_b hcore944 rfl hmm (by omega) (by omega)
        (hp_err_b (paIn - prostErrStepPhys - 2 * prostErrStepPhys) (by omega))
        (hs_err_b (saIn - prostErrStepSlots - 2 * prostErrStepSlots) (by omega)))
  · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps.codec fe.hgt fe.hbud
    have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := hstk.2.2.1
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint restIn = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        right
        obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info fe.hgt hdk fe.hbud
        rcases hdv : decodeVarint restIn with _ | ⟨v, r⟩
        · simp [VersionNegotiationPB.mergeField, mergeInt32_err hdv, Bind.bind, Except.bind] at hmf_ok
        · exact ⟨v, r, rfl⟩
    sym_steps to 0x554; conv in regsOwn _ => rw [x29_sub_8_eq rb0.sp]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs restIn paIn saIn hcur_max hdv_ok)
    rcases hdv_f : decodeVarint restIn with edv | ⟨v, rest'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]
      sym_open_inv as ⟨hbox_ne⟩
      have hmf : VersionNegotiationPB.mergeField vnCur 2#32 .varint restIn 99 = .error edv := by
        simp only [VersionNegotiationPB.mergeField, show (2#32 == 1#32) = false from rfl,
          show (2#32 == 2#32) = true from rfl, ↓reduceIte, mergeInt32_err hdv_f,
          Bind.bind, Except.bind]; rfl
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
          env.hdv0 env.hlen_le fe.hgt hdk hmf fe.hloop_eq fe.hbud
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
      have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
      have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
      dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hbp_err hbs_err
      rw [hmm] at hbp_err hbs_err; dsimp only at hbp_err hbs_err
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x560; sym_branch hcbz
      · exfalso; exact hbox_ne (by simpa using hcbz)
      · sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
        sym_steps to 0x944; sym_bind_regs rb944
        have hcore944 : VnCoreRegs rb0 rb944 sretPtr := vnCore_call fe.hcore rb944 hcs
        sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
        sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
        exact Reaches.mono_pre (by unfold ptsToU64; sep_perm)
          (vn_err944 deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
            rb0 rb944 vnCur rb_ret.x1 e pa' sa' rfl env.herr_cont env.hsp0 env.hsp_b hcore944 rfl hmm
            (by omega) (by omega)
            (hp_err_b (pa' - 2 * prostErrStepPhys) (by omega))
            (hs_err_b (sa' - 2 * prostErrStepSlots) (by omega)))
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩
      have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : VersionNegotiationPB.mergeField vnCur 2#32 .varint restIn 99 =
          .ok ({ vnCur with direction := v.truncate 32 }, rest') := by
        simp only [VersionNegotiationPB.mergeField, show (2#32 == 1#32) = false from rfl,
          show (2#32 == 2#32) = true from rfl, ↓reduceIte, mergeInt32_ok hdv_f,
          Bind.bind, Except.bind]; rfl
      have ⟨hloop', hbud'⟩ :=
        loopU_ok_of_field protoPrefixStep_versionNegotiationPB_mergeField fe.hgt hdk hmf
          (costP := 0) (costS := 0) (nextF := fr) (nextPhys := paIn) (nextSlots := saIn)
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => rfl)
          (Nat.sub_le _ _) (Nat.sub_le _ _) fe.hloop_eq fe.hbud
      sym_open_inv [VersionNegotiationFlexOwn] as ⟨pad, _, hpad4⟩
      rw [show ((rb0.sp - 0x580#64) + 0x160#64) + 0x24#64 = (rb0.sp - 0x580#64) + 0x184#64 by rw [BitVec.add_assoc]; rfl]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0x500; sym_bind_regs rbNext
      have hcoreN : VnCoreRegs rb0 rbNext sretPtr := vnCore_call fe.hcore rbNext hcs
      rw [show (rb0.sp - 0x580#64) + 0x184#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x24#64 by rw [BitVec.add_assoc]; rfl]
      sep_rw [vnFlexOwn_intro fr block ((rb0.sp - 0x580#64) + 0x160#64) { vnCur with direction := v.truncate 32 } pad h160_30 hpad4]
      have := fe.hfuel; have := fe.hcur_le; have := fe.hlt_dv
      exact Reaches.mono_pre (by sep_perm)
        (ih fr { vnCur with direction := v.truncate 32 } rest' paIn saIn rbNext
          (by omega) (by omega) hcoreN rfl hloop' hbud')

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
theorem vn_tag3 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : VnLoopEnv deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post rest0 len rb0)
    {fuel : Nat} (ih : VnIH deps sretPtr dataPtr dq bs rest curM curPhys curSlots R post rest0 len rb0 fuel)
    {fr : Bool} {vnCur : VersionNegotiationPB} {curIn restIn : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {paIn saIn : Nat} {rb : MachineRegs}
    (fe : VnFieldEnv deps sretPtr rest curM curPhys curSlots rest0 len rb0 fuel fr vnCur curIn restIn keyVal paIn saIn rb)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey curIn = .ok ((3#32, wt_f), restIn)) :
    VnStep deps dataPtr dq bs curM R post 0x5b4#64 rb0 rb fr vnCur restIn paIn saIn := by
  have _hcode := deps.h_code_ds
  have hv5bc := veneerAt_of_all deps.h_ven_ds (off := 0x5bc)
  have hv8f8 := veneerAt_of_all deps.h_ven_ds (off := 0x8f8)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, he48, _, he10, _, h160_30, _, _⟩ := ds_sp_bounds env.hsp0 env.hsp_b
  have hcur_max : restIn.length ≤ deps.codec.maxWireLen := by
    have := env.hbs_max; have := env.hcur_le; have := env.hrest_lt; have := env.hr0_le
    have := fe.hcur_le; have := fe.hlt_dv; omega
  dsimp only [VnStep]; conv in regsOwn _ => rw [vnFieldRegs_norm deps sretPtr rest curM curPhys curSlots fe]
  sym_branch hwt_nz
  · have hwt_ne : wt_f ≠ .varint := fun heq =>
      (by simpa using hwt_nz : keyVal &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
    have hmf : VersionNegotiationPB.mergeField vnCur 3#32 wt_f restIn 99 =
        .error (.unexpectedWireType .varint wt_f) := by
      simp only [VersionNegotiationPB.mergeField, show (3#32 == 1#32) = false from rfl,
        show (3#32 == 2#32) = false from rfl, show (3#32 == 3#32) = true from rfl, ↓reduceIte,
        mergeInt32_ne restIn hwt_ne, Bind.bind, Except.bind]; rfl
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
        env.hdv0 env.hlen_le fe.hgt hdk hmf fe.hloop_eq fe.hbud
    subst hlin
    have hbstk := deps.codec.baseCalleeStack_bounds
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
    have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
    have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hbp_err hbs_err
    rw [hmm] at hbp_err hbs_err; dsimp only at hbp_err hbs_err
    sep_rw [Entails.of_eq (split_uninit_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64))]
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 10#64 = (rb0.sp - 0x580#64) + 0x2ca#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x8f8
    let b0 : BitVec 8 := BitVec.truncate 8 (keyVal &&& 7#64)
    have hj := join_pts_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000006#64 b0 0#8 he10
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at hj
    sep_rw [Entails.of_eq hj]
    obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [b0, 0#8] 6 (by simp)
    have hp_f : prostErrStepPhys ≤ paIn := by omega
    have hs_f : prostErrStepSlots ≤ saIn := by omega
    have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU :=
      Nat.le_trans hbstk.2.2.2.2.1 (hstk.2.2.2.2.2.2.1 rfl)
    sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64)
      (leBytes64 0x8000000000000006#64 ++ [b0, 0#8]) 1 paIn saIn)
    sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
    sym_steps to 0x944; sym_bind_regs rb944
    have hcore944 : VnCoreRegs rb0 rb944 sretPtr := vnCore_call fe.hcore rb944 hcs
    sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by unfold ptsToU64; sep_perm)
      (vn_err944 deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
        rb0 rb944 vnCur rb_ret.x0 e (paIn - prostErrStepPhys) (saIn - prostErrStepSlots) rfl
        env.herr_cont env.hsp0 env.hsp_b hcore944 rfl hmm (by omega) (by omega)
        (hp_err_b (paIn - prostErrStepPhys - 2 * prostErrStepPhys) (by omega))
        (hs_err_b (saIn - prostErrStepSlots - 2 * prostErrStepSlots) (by omega)))
  · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps.codec fe.hgt fe.hbud
    have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := hstk.2.2.1
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint restIn = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        right
        obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info fe.hgt hdk fe.hbud
        rcases hdv : decodeVarint restIn with _ | ⟨v, r⟩
        · simp [VersionNegotiationPB.mergeField, mergeInt32_err hdv, Bind.bind, Except.bind] at hmf_ok
        · exact ⟨v, r, rfl⟩
    sym_steps to 0x5bc; conv in regsOwn _ => rw [x29_sub_8_eq rb0.sp]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs restIn paIn saIn hcur_max hdv_ok)
    rcases hdv_f : decodeVarint restIn with edv | ⟨v, rest'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]
      sym_open_inv as ⟨hbox_ne⟩
      have hmf : VersionNegotiationPB.mergeField vnCur 3#32 .varint restIn 99 = .error edv := by
        simp only [VersionNegotiationPB.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, show (3#32 == 3#32) = true from rfl, ↓reduceIte,
          mergeInt32_err hdv_f, Bind.bind, Except.bind]; rfl
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
          env.hdv0 env.hlen_le fe.hgt hdk hmf fe.hloop_eq fe.hbud
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
      have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
      have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
      dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hbp_err hbs_err
      rw [hmm] at hbp_err hbs_err; dsimp only at hbp_err hbs_err
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x5c8; sym_branch hcbz
      · exfalso; exact hbox_ne (by simpa using hcbz)
      · sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
        sym_steps to 0x944; sym_bind_regs rb944
        have hcore944 : VnCoreRegs rb0 rb944 sretPtr := vnCore_call fe.hcore rb944 hcs
        sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 1)]
        sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
        exact Reaches.mono_pre (by unfold ptsToU64; sep_perm)
          (vn_err944 deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
            rb0 rb944 vnCur rb_ret.x1 e pa' sa' rfl env.herr_cont env.hsp0 env.hsp_b hcore944 rfl hmm
            (by omega) (by omega)
            (hp_err_b (pa' - 2 * prostErrStepPhys) (by omega))
            (hs_err_b (sa' - 2 * prostErrStepSlots) (by omega)))
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩
      have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : VersionNegotiationPB.mergeField vnCur 3#32 .varint restIn 99 =
          .ok ({ vnCur with minVersion := v.truncate 32 }, rest') := by
        simp only [VersionNegotiationPB.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, show (3#32 == 3#32) = true from rfl, ↓reduceIte,
          mergeInt32_ok hdv_f, Bind.bind, Except.bind]; rfl
      have ⟨hloop', hbud'⟩ :=
        loopU_ok_of_field protoPrefixStep_versionNegotiationPB_mergeField fe.hgt hdk hmf
          (costP := 0) (costS := 0) (nextF := fr) (nextPhys := paIn) (nextSlots := saIn)
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => rfl)
          (Nat.sub_le _ _) (Nat.sub_le _ _) fe.hloop_eq fe.hbud
      sym_open_inv [VersionNegotiationFlexOwn] as ⟨pad, _, hpad4⟩
      rw [show ((rb0.sp - 0x580#64) + 0x160#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x188#64 by rw [BitVec.add_assoc]; rfl]
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0x500; sym_bind_regs rbNext
      have hcoreN : VnCoreRegs rb0 rbNext sretPtr := vnCore_call fe.hcore rbNext hcs
      rw [show (rb0.sp - 0x580#64) + 0x188#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x28#64 by rw [BitVec.add_assoc]; rfl]
      sep_rw [vnFlexOwn_intro fr block ((rb0.sp - 0x580#64) + 0x160#64) { vnCur with minVersion := v.truncate 32 } pad h160_30 hpad4]
      have := fe.hfuel; have := fe.hcur_le; have := fe.hlt_dv
      exact Reaches.mono_pre (by sep_perm)
        (ih fr { vnCur with minVersion := v.truncate 32 } rest' paIn saIn rbNext
          (by omega) (by omega) hcoreN rfl hloop' hbud')

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 350000 in
private theorem vn_tag4_call {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : VnLoopEnv deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post rest0 len rb0)
    {fuel : Nat} (ih : VnIH deps sretPtr dataPtr dq bs rest curM curPhys curSlots R post rest0 len rb0 fuel)
    {fr : Bool} {vnCur : VersionNegotiationPB} {cpInit : ChainParamsPB} {pad : List (BitVec 8)}
    {curIn restIn : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType}
    {paIn saIn : Nat} {rb : MachineRegs}
    (fe : VnFieldEnv deps sretPtr rest curM curPhys curSlots rest0 len rb0 fuel fr vnCur curIn restIn keyVal paIn saIn rb)
    (hpad4 : pad.length = 4) (hcp_init : cpInit = vnCur.chainParams.getD default)
    (hcp_none : mode = .canon → vnCur.chainParams = none)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey curIn = .ok ((4#32, wt_f), restIn)) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x4e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs restIn ∗
        ptsTo dataPtr dq bs ∗
        MaybeZeroCapByteVecOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur.authKey ∗
        ptsToU32 ((rb0.sp - 0x580#64) + 0x178#64) .full 1#32 ∗
        ChainParamsPBOwn block ((rb0.sp - 0x580#64) + 0x17c#64) .full cpInit ∗
        ptsToU32 (((rb0.sp - 0x580#64) + 0x160#64) + 0x24#64) .full vnCur.direction ∗
        ptsToU32 (((rb0.sp - 0x580#64) + 0x160#64) + 0x28#64) .full vnCur.minVersion ∗
        ptsTo (((rb0.sp - 0x580#64) + 0x160#64) + 0x2c#64) .full pad ∗
        OptChainPBOwn block (((rb0.sp - 0x580#64) + 0x160#64) + 0x30#64) .full curM.chain ∗
        OptPqRatchetInnerPBOwn block (((rb0.sp - 0x580#64) + 0x160#64) + 0x80#64) .full curM.inner ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 48 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2f0#64) 304 ∗
        heap paIn saIn ∗ R)
      post := by
  have _hcode := deps.h_code_ds; have hv4f0 := veneerAt_of_all deps.h_ven_ds (off := 0x4f0)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, _, _, h160_30, h178, _⟩ := ds_sp_bounds env.hsp0 env.hsp_b
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hcur_max : restIn.length ≤ deps.codec.maxWireLen := by
    have := env.hbs_max; have := env.hcur_le; have := env.hrest_lt; have := env.hr0_le
    have := fe.hcur_le; have := fe.hlt_dv; omega
  have hrest_lt62 : restIn.length < 2 ^ 62 := by omega
  have hdepth99 : (99 : Nat) ≤ RECURSION_LIMIT := by decide
  have hneed_sub : deps.codec.stackNeedU 0 5136 ≤ deps.calleeStackU := hstk.1
  have herr_imp : ∀ e, mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 = .error e →
      VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 = .error e := by
    intro e hsub; subst hcp_init
    simp only [VersionNegotiationPB.mergeField,
      show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
      show (4#32 == 3#32) = false from rfl, show (4#32 == 4#32) = true from rfl, ↓reduceIte,
      mergeOptMessage_err hsub, Bind.bind, Except.bind]; rfl
  have hok_imp : ∀ s' rest', mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 = .ok (s', rest') →
      ∃ nextM, VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 = .ok (nextM, rest') := by
    intro s' rest' hsub; refine ⟨{ vnCur with chainParams := some s' }, ?_⟩; subst hcp_init
    simp only [VersionNegotiationPB.mergeField,
      show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
      show (4#32 == 3#32) = false from rfl, show (4#32 == 4#32) = true from rfl, ↓reduceIte,
      mergeOptMessage_ok hsub, Bind.bind, Except.bind]; rfl
  obtain ⟨hsub_p, hsub_s, hcan_cp, hsc_cp⟩ :=
    sub_msg_need_le_u (subMf := ChainParamsPB.mergeField) (subSc := chainParamsStepCanon)
      (subF0 := ()) (nextF := fr) (by decide : 1 ≤ 3) fe.hgt fe.hlt_dv hdk
      herr_imp hok_imp (fun hc f' p s hsc => by
        have hnone := hcp_none hc
        have hdef : cpInit = default := by rw [hcp_init, hnone]; rfl
        subst hdef
        unfold vnStepCanon at hsc
        simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
          show (4#32 == 3#32) = false from rfl, beq_self_eq_true, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, hnone, Option.isNone_none, Bool.and_self] at hsc
        rcases hmc : mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () default restIn 99 with
          _ | ⟨u, cp, cs⟩
        · simp [hmc] at hsc
        · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, u, rfl⟩)
      fe.hbud
  have htr_wt := hwt_tr8.symm
  conv in regsOwn _ => rw [vnFieldRegs_norm deps sretPtr rest curM curPhys curSlots fe]
  sym_steps to 0x4f0
  conv in regsOwn _ => rw [x29_sub_8_eq rb0.sp]
  sym_call (sub_message_merge_u_ok
    (merge_chain_params_unified_atom_ok deps.codec ((rb0.sp - 0x580#64) + 0x17c#64)
      ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      (dataPtr + BitVec.ofNat 64 (bs.length - restIn.length)) dq cpInit restIn
      paIn saIn wt_f hcur_max hcan_cp deps.h_code_cp deps.h_ven_cp))
  have foldOptCp : ∀ (cpVal : ChainParamsPB),
      (ptsToU32 ((rb0.sp - 0x580#64) + 0x178#64) .full 1#32 ∗
       ChainParamsPBOwn block ((rb0.sp - 0x580#64) + 0x17c#64) .full cpVal) ⊢
        OptChainParamsPBOwn (((rb0.sp - 0x580#64) + 0x160#64) + 0x18#64) .full (some cpVal) := by
    intro cpVal
    unfold OptChainParamsPBOwn ChainParamsPBOwn; dsimp only
    rw [show ((rb0.sp - 0x580#64) + 0x160#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x178#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x178#64) + 4#64 = (rb0.sp - 0x580#64) + 0x17c#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x178#64) + 8#64 = ((rb0.sp - 0x580#64) + 0x17c#64) + 4#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    sym_open_inv as ⟨_⟩; have hp178 : ((rb0.sp - 0x580#64) + 0x178#64).toNat + 12 ≤ 2 ^ 64 := h178; sep_frame
  rcases hsub : mergeMessage ChainParamsPB.mergeField wt_f cpInit restIn 99 with esub | ⟨cp', rest'⟩
  · dsimp only; sym_open_inv as ⟨cpErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]
    sym_open_inv as ⟨hbox_ne⟩
    have hmf := herr_imp esub hsub
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
        env.hdv0 env.hlen_le fe.hgt hdk hmf fe.hloop_eq fe.hbud
    subst hlin
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
    have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
    have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hpa_sub hsa_sub hbp_err hbs_err
    rw [hsub] at hpa_sub hsa_sub; rw [hmm] at hbp_err hbs_err
    dsimp only at hpa_sub hsa_sub hbp_err hbs_err
    sym_branch hcbnz
    · sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
      sym_steps to 0x944; sym_bind_regs rb944
      have hcore944 : VnCoreRegs rb0 rb944 sretPtr := vnCore_call fe.hcore rb944 hcs
      sep_rw [foldOptCp cpErr]
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur.authKey]
      sep_rw [vnOwn_intro block ((rb0.sp - 0x580#64) + 0x160#64) { vnCur with chainParams := some cpErr } pad h160_30 hpad4]
      exact Reaches.mono_pre (by unfold ptsToU64; sep_perm)
        (vn_err944 deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
          rb0 rb944 { vnCur with chainParams := some cpErr } rb_ret.x0 e pa' sa' rfl
          env.herr_cont env.hsp0 env.hsp_b hcore944 rfl hmm (by omega) (by omega)
          (hp_err_b (pa' - 2 * prostErrStepPhys) (by omega))
          (hs_err_b (sa' - 2 * prostErrStepSlots) (by omega)))
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    have ⟨_, _⟩ := mergeMessage_suffix hsub
    have hmf : VersionNegotiationPB.mergeField vnCur 4#32 wt_f restIn 99 =
        .ok ({ vnCur with chainParams := some cp' }, rest') := by
      subst hcp_init
      simp only [VersionNegotiationPB.mergeField,
        show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
        show (4#32 == 3#32) = false from rfl, show (4#32 == 4#32) = true from rfl, ↓reduceIte,
        mergeOptMessage_ok hsub, Bind.bind, Except.bind]; rfl
    have ⟨hloop', hbud'⟩ :=
      sub_msg_ok_loopU protoPrefixStep_versionNegotiationPB_mergeField
        fe.hgt fe.hlt_dv hdk hsub hmf hsc_cp hpa_sub hsa_sub fe.hloop_eq fe.hbud
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x500; sym_bind_regs rbNext
    have hcoreN : VnCoreRegs rb0 rbNext sretPtr := vnCore_call fe.hcore rbNext hcs
    sep_rw [foldOptCp cp']
    sep_rw [vnFlexOwn_intro fr block ((rb0.sp - 0x580#64) + 0x160#64) { vnCur with chainParams := some cp' } pad h160_30 hpad4]
    have := fe.hfuel; have := fe.hcur_le; have := fe.hlt_dv
    exact Reaches.mono_pre (by sep_perm)
      (ih fr { vnCur with chainParams := some cp' } rest' pa' sa' rbNext
        (by omega) (by omega) hcoreN rfl hloop' hbud')

set_option linter.unusedSectionVars false in
theorem vn_tag4 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : VnLoopEnv deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post rest0 len rb0)
    {fuel : Nat} (ih : VnIH deps sretPtr dataPtr dq bs rest curM curPhys curSlots R post rest0 len rb0 fuel)
    {fr : Bool} {vnCur : VersionNegotiationPB} {curIn restIn : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {paIn saIn : Nat} {rb : MachineRegs}
    (fe : VnFieldEnv deps sretPtr rest curM curPhys curSlots rest0 len rb0 fuel fr vnCur curIn restIn keyVal paIn saIn rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey curIn = .ok ((4#32, wt_f), restIn)) :
    VnStep deps dataPtr dq bs curM R post 0x578#64 rb0 rb fr vnCur restIn paIn saIn := by
  have _hcode := deps.h_code_ds
  have ⟨_, _, _, _, _, _, h178, h17c⟩ := ds_sp_bounds env.hsp0 env.hsp_b
  have hd8 := fe.hcore.1.2.2.2.2.2.2.2.2.2.1
  dsimp only [VnStep]; conv in regsOwn _ => rw [vnFieldRegs_norm deps sretPtr rest curM curPhys curSlots fe]
  sym_open_inv [VersionNegotiationFlexOwn] as ⟨pad, _, hpad4⟩
  rw [show ((rb0.sp - 0x580#64) + 0x160#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x178#64 by rw [BitVec.add_assoc]; rfl]
  rcases hcp : vnCur.chainParams with _ | cp
  · dsimp only [OptChainParamsPBOwn]; sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0x580
    sep_rw [Entails.of_eq (optChainParams_none_prep ((rb0.sp - 0x580#64) + 0x178#64) tail h178 htail)]
    rw [show ((rb0.sp - 0x580#64) + 0x178#64) + 8#64 = (rb0.sp - 0x580#64) + 0x180#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x4e8; sym_bind_regs rb4e8
    have hcore4e8 : VnCoreRegs rb0 rb4e8 sretPtr := vnCore_step fe.hcore rb4e8
    change Reaches onExit _ _ _
    have hl_t4 : (List.take 4 tail).length = (leBytes32 0#32).length := by
      rw [List.length_take_of_le (by omega), length_leBytes32]
    have hl_d4 : (List.drop 4 tail).length = (leBytes32 0#32).length := by
      rw [List.length_drop, htail, length_leBytes32]
    rw [show BitVec.truncate 64 rb.simd.v8 = 1#64 from hd8,
        show Carbon.Pure.readSlice (leBytes64 1#64) 0 4 = leBytes32 1#32 from rfl,
        show Carbon.Pure.readSlice (leBytes64 1#64) 4 4 = leBytes32 0#32 from rfl,
        show BitVec.truncate 32 0#64 = 0#32 from rfl]
    try rw [writeSlice_zero_exact (show (leBytes32 0#32).length = (leBytes32 1#32).length from rfl)]
    rw [writeSlice_zero_exact hl_d4,
        writeSlice_zero_exact hl_t4,
        show leBytes32 1#32 ++ leBytes32 0#32 = leBytes64 1#64 from rfl,
        show (rb0.sp - 0x580#64) + 0x180#64 = ((rb0.sp - 0x580#64) + 0x178#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    have hcDef := chainParams_default_of_d8 block ((rb0.sp - 0x580#64) + 0x178#64) h178
    unfold ptsToU32 at hcDef
    sep_rw [hcDef]
    rw [show ((rb0.sp - 0x580#64) + 0x178#64) + 4#64 = (rb0.sp - 0x580#64) + 0x17c#64 by rw [BitVec.add_assoc]; rfl]
    exact Reaches.mono_pre (by unfold ptsToU32; sep_perm)
      (vn_tag4_call deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
        env ih (cpInit := default) { fe with hcore := hcore4e8, hx0 := rfl, hx20 := rfl }
        hpad4 (by rw [hcp]; rfl) (fun _ => hcp) hwt_tr8 hdk)
  · have hlin : mode = .linear :=
      loopU_step_not_canon fe.hgt hdk (by simp [vnStepCanon, hcp]) fe.hbud
    dsimp only [OptChainParamsPBOwn]; sym_open_inv as ⟨_⟩
    sym_steps to 0x4e8; sym_bind_regs rb4e8
    have hcore4e8 : VnCoreRegs rb0 rb4e8 sretPtr := vnCore_step fe.hcore rb4e8
    have hcpOwn : (ptsToU32 (((rb0.sp - 0x580#64) + 0x178#64) + 4#64) .full cp.maxJump ∗
        ptsToU32 (((rb0.sp - 0x580#64) + 0x178#64) + 8#64) .full cp.maxOooKeys) ⊢
        ChainParamsPBOwn block ((rb0.sp - 0x580#64) + 0x17c#64) .full cp := by
      unfold ChainParamsPBOwn
      rw [show ((rb0.sp - 0x580#64) + 0x178#64) + 4#64 = (rb0.sp - 0x580#64) + 0x17c#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x178#64) + 8#64 = ((rb0.sp - 0x580#64) + 0x17c#64) + 4#64 by
            rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
      have hp17c : ((rb0.sp - 0x580#64) + 0x17c#64).toNat + 8 ≤ 2 ^ 64 := h17c; sep_frame
    sep_rw [hcpOwn]
    exact Reaches.mono_pre (by sep_perm)
      (vn_tag4_call deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
        env ih (cpInit := cp) { fe with hcore := hcore4e8, hx0 := rfl, hx20 := rfl }
        hpad4 (by rw [hcp]; rfl) (fun hc => nomatch hlin.symm.trans hc) hwt_tr8 hdk)

end Fields

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNFields
