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
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNFields

/-!
# SPQR v1.6.0 `spqr::decode_state` Tag 1 (`VersionNegotiation`) Step Proof (`ProtoDecodeStateVN`)

Proves `decode_state_vn_step_ok`, verifying the inlined `VersionNegotiationPB::merge` loop
(`depth = 99`, `PqRatchetState.mergeField curM 1#32 wt rest 100`) inside
`_RNvCs9vWyNfiRYgx_4spqr12decode_state` from `0xc0` to `.ok` continuation `0x644` and `.error`
continuation `0x974` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs Reaches regsOwn StackBelow
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append length_leBytes32 length_leBytes64
  writeSlice_zero_exact)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (VersionNegotiationPB PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  checkWireType decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt mergeLoopBin
  protoPrefixStep_versionNegotiationPB_mergeField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  mergePhysNeed mergeSlotsNeed mergePhysNeed_le_linear skipField_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (regs_with_x0 regs_with_x0_x1
  subs_hs_iff_le ofNat_le_iff ofNat_lt_iff ofNat_eq_iff
  wt_not_lt6 wt_lt6 w_lsr3_eq err_ptr_ne_zero reaches_forget_sub_cursor refold_sub_cursor
  join_pts_8_8 join_pts_8_1_1 nonown_init_8 nonown_init_append
  cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_ok sub_len_bv)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU msgCanon_entry_props loopBudgetU_init loopBudgetU_has_step_lin
  loopBudgetU_decode_varint_ok_or_lin loopU_exit_ok loopU_err_of_eof loopU_err_of_dk
  loopU_err_of_field loopU_step_not_canon loopU_ok_of_field
  sub_decode_varint_u_ok sub_skip_field_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (loopBudgetU_varint_le
  entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear vnStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU TopLoopBudgetU
  DecodeStateCoreRegs pqMaxVecLen pqChainLinksLen)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase (VnCoreRegs x29_sub_8_eq ds_sp_bounds
  split_uninit_2c0 split_uninit_8_40 split_uninit_8_1_1 split_uninit_8_8
  vn_niche40_split vnOwn_open_cap vnOwn_close_cap
  VersionNegotiationFlexOwn vnFlexOwn_to_vnOwn vnFlexOwn_default_of_strs
  top_step_budget_bounds loopBudget_err4 top_vn_canon_peel top_vn_exit_u
  VnErrCont vn_err94c vn_err6fc)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNFields (vnRegs_norm vnCore_step vnCore_call
  VnOkCont VnLoopEnv VnStep VnIH VnFieldEnv vnFieldRegs_norm
  vn_tag1 vn_tag2 vn_tag3 vn_tag4)

private theorem takeExact_err_of_lt :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length < n →
      CryptoVerification.LibsignalSpqrV1.Proto.takeExact n bs = .error .bufferUnderflow
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => rfl
  | n + 1, _ :: tl, h => by
    rw [CryptoVerification.LibsignalSpqrV1.Proto.takeExact,
      takeExact_err_of_lt n tl (Nat.lt_of_succ_lt_succ h)]; rfl

section VersionNegotiationStep

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
  (bs cur rest : List (BitVec 8)) (wt : WireType) (curM : PqRatchetState)
  (physAvail slotsAvail curPhys curSlots : Nat)
  (R : SepProp) (post : BitVec 64 → SepProp)

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 300000 in
private theorem vn_skip {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : VnLoopEnv deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post rest0 len rb0)
    {fuel : Nat} (ih : VnIH deps sretPtr dataPtr dq bs rest curM curPhys curSlots R post rest0 len rb0 fuel)
    {fr : Bool} {vnCur : VersionNegotiationPB} {curIn restIn : List (BitVec 8)}
    {keyVal : BitVec 64} {tag : BitVec 32} {wt_f : WireType} {paIn saIn : Nat} {rb : MachineRegs}
    (fe : VnFieldEnv deps sretPtr rest curM curPhys curSlots rest0 len rb0 fuel fr vnCur curIn restIn keyVal paIn saIn rb)
    (hx1_tag : rb.x1.truncate 32 = tag)
    (ht1 : tag ≠ 1#32) (ht2 : tag ≠ 2#32) (ht3 : tag ≠ 3#32) (ht4 : tag ≠ 4#32)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey curIn = .ok ((tag, wt_f), restIn)) :
    VnStep deps dataPtr dq bs curM R post 0x58c#64 rb0 rb fr vnCur restIn paIn saIn := by
  have ht1b : (tag == 1#32) = false := beq_false_of_ne ht1
  have ht2b : (tag == 2#32) = false := beq_false_of_ne ht2
  have ht3b : (tag == 3#32) = false := beq_false_of_ne ht3
  have ht4b : (tag == 4#32) = false := beq_false_of_ne ht4
  have hlin : mode = .linear :=
    loopU_step_not_canon fe.hgt hdk
      (by simp [vnStepCanon, ht1b, ht2b, ht3b, ht4b]) fe.hbud
  subst hlin
  have _hcode := deps.h_code_ds; have hv594 := veneerAt_of_all deps.h_ven_ds (off := 0x594)
  have hstk := deps.calleeStackU_bounds; have hbstk := deps.codec.baseCalleeStack_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _⟩ := ds_sp_bounds env.hsp0 env.hsp_b
  have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
  have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
  have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
  have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin fe.hgt rfl fe.hbud
  have hsk_p : deps.codec.skipPhys ≤ paIn := by omega
  have hsk_s : deps.codec.skipSlots ≤ saIn := by omega
  have hneed_sk : deps.codec.skipStack ≤ deps.calleeStackU :=
    Nat.le_trans hbstk.2.1 (hstk.2.2.2.2.2.2.1 rfl)
  have htr_wt := hwt_tr8.symm
  have hcur_max : restIn.length ≤ deps.codec.maxWireLen := by
    have := env.hbs_max; have := env.hcur_le; have := env.hrest_lt; have := env.hr0_le
    have := fe.hcur_le; have := fe.hlt_dv; omega
  let x1v := rb.x1; have htr_tag : x1v.truncate 32 = tag := hx1_tag
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x0 := keyVal &&& 7#64, x1 := x1v,
        x19 := sretPtr, x20 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord,
        x24 := (rb0.sp - 0x580#64) + 0x1e0#64, x25 := 8#64,
        x26 := LibsignalBinary.Proofs.Spqr.ProtoPBDefs.nicheMinus2Word, x28 := 1#64 } := by
    have hn := vnFieldRegs_norm deps sretPtr rest curM curPhys curSlots fe
    conv_lhs => rw [hn]; rfl
  dsimp only [VnStep]; conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x594; conv in regsOwn _ => rw [x29_sub_8_eq rb0.sp]
  sym_call (sub_skip_field_u_ok deps.codec rfl wt_f tag 99 ((rb0.sp - 0x580#64) + 0x518#64)
    ((rb0.sp - 0x580#64) + 0x150#64) dataPtr dq bs restIn paIn saIn hcur_max)
  rcases hsk : skipField wt_f tag restIn 99 with esk | rest'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]
    sym_open_inv as ⟨hbox_ne⟩
    have hmf : VersionNegotiationPB.mergeField vnCur tag wt_f restIn 99 = .error esk := by
      simp only [VersionNegotiationPB.mergeField, ht1b, ht2b, ht3b, ht4b, Bool.false_eq_true,
        ↓reduceIte, Bind.bind, Except.bind, hsk]
    obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_versionNegotiationPB_mergeField
        env.hdv0 env.hlen_le fe.hgt hdk hmf fe.hloop_eq fe.hbud
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hbp_err hbs_err
    rw [hmm] at hbp_err hbs_err; dsimp only at hbp_err hbs_err
    sym_steps to 0x4fc; sym_branch hcbnz
    · sym_bind_regs rb94c
      have hcore94c : VnCoreRegs rb0 rb94c sretPtr := vnCore_call fe.hcore rb94c hcs
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 2)]
      sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
      exact Reaches.mono_pre (by sep_perm)
        (vn_err94c deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
          rb0 rb94c vnCur e pa' sa' rfl env.herr_cont env.hsp0 env.hsp_b hcore94c hmm
          (by omega) (by omega)
          (hp_err_b (pa' - prostErrStepPhys) (by omega))
          (hs_err_b (sa' - prostErrStepSlots) (by omega)))
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨hx0_ok⟩
    have ⟨_, _⟩ := skipField_suffix hsk
    have hmf : VersionNegotiationPB.mergeField vnCur tag wt_f restIn 99 = .ok (vnCur, rest') := by
      simp only [VersionNegotiationPB.mergeField, ht1b, ht2b, ht3b, ht4b, Bool.false_eq_true,
        ↓reduceIte, Bind.bind, Except.bind, hsk]
    have ⟨hloop', hbud'⟩ :=
      loopU_ok_of_field (mode := .linear) protoPrefixStep_versionNegotiationPB_mergeField fe.hgt hdk hmf
        (costP := 0) (costS := 0) (nextF := fr) (nextPhys := paIn) (nextSlots := saIn)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h)
        (Nat.sub_le _ _) (Nat.sub_le _ _) fe.hloop_eq fe.hbud
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x500; sym_bind_regs rbNext
    have hcoreN : VnCoreRegs rb0 rbNext sretPtr := vnCore_call fe.hcore rbNext hcs
    have := fe.hfuel; have := fe.hcur_le; have := fe.hlt_dv
    exact Reaches.mono_pre (by sep_perm)
      (ih fr vnCur rest' paIn saIn rbNext (by omega) (by omega) hcoreN rfl hloop' hbud')

set_option linter.unusedSectionVars false in
private theorem vn_dispatch {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : VnLoopEnv deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post rest0 len rb0)
    {fuel : Nat} (ih : VnIH deps sretPtr dataPtr dq bs rest curM curPhys curSlots R post rest0 len rb0 fuel)
    {fr : Bool} {vnCur : VersionNegotiationPB} {curIn restIn : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {paIn saIn : Nat} {rb : MachineRegs}
    (fe : VnFieldEnv deps sretPtr rest curM curPhys curSlots rest0 len rb0 fuel fr vnCur curIn restIn keyVal paIn saIn rb)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey curIn = .ok (((keyVal.truncate 32) >>> 3, wt_f), restIn)) :
    VnStep deps dataPtr dq bs curM R post 0x534#64 rb0 rb fr vnCur restIn paIn saIn := by
  have _hcode := deps.h_code_ds
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x0 := keyVal &&& 7#64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)),
        x19 := sretPtr, x20 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord,
        x24 := (rb0.sp - 0x580#64) + 0x1e0#64, x25 := 8#64,
        x26 := LibsignalBinary.Proofs.Spqr.ProtoPBDefs.nicheMinus2Word, x28 := 1#64 } := by
    have hn := vnFieldRegs_norm deps sretPtr rest curM curPhys curSlots fe
    conv_lhs => rw [hn]
    cases rb; subst hx1; rfl
  dsimp only [VnStep]; conv in regsOwn _ => rw [hrb_eq]
  have hw1 := w_lsr3_eq keyVal
  sym_steps to 0x538; sym_branch hgt2
  · sym_steps to 0x56c; sym_branch htag3
    · have ht3 : (keyVal.truncate 32) >>> 3 = 3#32 := by rw [← hw1]; simpa using htag3
      rw [ht3] at hdk; sym_bind_regs rb3
      exact vn_tag3 deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
        env ih { fe with hcore := vnCore_step fe.hcore rb3, hx0 := rfl, hx20 := rfl } hwt0 hdk
    · have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by rw [← hw1]; simpa using htag3
      sym_steps to 0x574; sym_branch htag4_ne
      · have ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32 := by rw [← hw1]; simpa using htag4_ne
        have hgt' : BitVec.slt 2#32 ((keyVal.truncate 32) >>> 3) = true := by
          rw [← hw1]; simpa using hgt2
        have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by intro h; rw [h] at hgt'; revert hgt'; decide
        have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by intro h; rw [h] at hgt'; revert hgt'; decide
        sym_bind_regs rbSk
        have hx1_sk : rbSk.x1.truncate 32 = (keyVal.truncate 32) >>> 3 := by
          change (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3))).truncate 32 = _
          simpa using hw1
        exact vn_skip deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
          env ih { fe with hcore := vnCore_step fe.hcore rbSk, hx0 := rfl, hx20 := rfl }
          hx1_sk ht1_ne ht2_ne ht3_ne ht4_ne hwt_tr8 hdk
      · have ht4 : (keyVal.truncate 32) >>> 3 = 4#32 := by rw [← hw1]; simpa using htag4_ne
        rw [ht4] at hdk; sym_bind_regs rb4
        exact vn_tag4 deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
          env ih { fe with hcore := vnCore_step fe.hcore rb4, hx0 := rfl, hx20 := rfl } hwt_tr8 hdk
  · sym_steps to 0x540; sym_branch htag1
    · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← hw1]; simpa using htag1
      rw [ht1] at hdk; sym_bind_regs rb1
      exact vn_tag1 deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
        env ih { fe with hcore := vnCore_step fe.hcore rb1, hx0 := rfl, hx20 := rfl } hwt_tr8 hdk
    · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← hw1]; simpa using htag1
      sym_steps to 0x548; sym_branch htag2_ne
      · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← hw1]; simpa using htag2_ne
        have hle' : BitVec.slt 2#32 ((keyVal.truncate 32) >>> 3) = false := by
          rw [← hw1]; simpa using hgt2
        have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by intro h; rw [h] at hle'; revert hle'; decide
        have ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32 := by intro h; rw [h] at hle'; revert hle'; decide
        sym_bind_regs rbSk
        have hx1_sk : rbSk.x1.truncate 32 = (keyVal.truncate 32) >>> 3 := by
          change (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3))).truncate 32 = _
          simpa using hw1
        exact vn_skip deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
          env ih { fe with hcore := vnCore_step fe.hcore rbSk, hx0 := rfl, hx20 := rfl }
          hx1_sk ht1_ne ht2_ne ht3_ne ht4_ne hwt_tr8 hdk
      · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← hw1]; simpa using htag2_ne
        rw [ht2] at hdk; sym_bind_regs rb2
        exact vn_tag2 deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
          env ih { fe with hcore := vnCore_step fe.hcore rb2, hx0 := rfl, hx20 := rfl } hwt0 hdk

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 380000 in
private theorem vn_loop {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : VnLoopEnv deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post rest0 len rb0)
    (fuel : Nat) :
    VnIH deps sretPtr dataPtr dq bs rest curM curPhys curSlots R post rest0 len rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong fr vnCur curIn paIn saIn rb hfuel hcur_le hcore hx20 hloop_eq hbud => ?_)
  have _hcode := deps.h_code_ds; have hv510 := veneerAt_of_all deps.h_ven_ds (off := 0x510)
  have hstk := deps.calleeStackU_bounds
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have ⟨hsp_al, _, he16, _, h160, _, _, _⟩ := ds_sp_bounds env.hsp0 env.hsp_b
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by have := env.hrest_lt; omega)
  have hcur_lt64 : curIn.length < 2 ^ 64 := by
    have := env.hbs_max; have := env.hcur_le; have := env.hrest_lt; have := env.hr0_le; omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by
    have := env.hbs_max; have := env.hcur_le; have := env.hrest_lt; have := env.hr0_le; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x19 := sretPtr,
        x20 := BitVec.ofNat 64 (rest0.length - len.toNat),
        x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord,
        x24 := (rb0.sp - 0x580#64) + 0x1e0#64, x25 := 8#64,
        x26 := LibsignalBinary.Proofs.Spqr.ProtoPBDefs.nicheMinus2Word, x28 := 1#64 } := by
    have hn := vnRegs_norm hcore
    conv_lhs => rw [hn]
    cases rb; subst hx20; rfl
  dsimp only [VnStep]
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨hcur_bs_le, hdptr_b, hcur_sub, hbuf_b, hsl_b, hcur_ptr_b⟩
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x508
  sep_rw [refold_sub_cursor ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs curIn
    ⟨hcur_bs_le, hdptr_b, hcur_sub⟩ ⟨hbuf_b, hsl_b, hcur_ptr_b⟩]
  sym_branch hls
  · sym_branch heq
    · have heq_lim : curIn.length = rest0.length - len.toNat := by
        simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using heq
      have ⟨hmm, hpa_ok, hsa_ok⟩ :=
        loopU_exit_ok protoPrefixStep_versionNegotiationPB_mergeField
          env.hdv0 env.hlen_le heq_lim hloop_eq hbud
      have hcur_eq_drop : rest0.drop len.toNat = curIn := by
        have hr0_bs : rest0.length ≤ bs.length := by
          have := env.hr0_le; have := env.hrest_lt; have := env.hcur_le; omega
        have hlen_le := env.hlen_le
        rw [env.hr0_sub, List.drop_drop, hcur_sub]; congr 1; omega
      rw [hcur_eq_drop] at hmm
      obtain ⟨hc_le_rest, hcur_sub_rest⟩ := mergeMessage_suffix hmm
      have hmf : PqRatchetState.mergeField curM 1#32 .lengthDelimited rest RECURSION_LIMIT =
          .ok ({ curM with versionNegotiation := some vnCur }, curIn) := by
        simp only [PqRatchetState.mergeField, RECURSION_LIMIT, show (1#32 == 1#32) = true from rfl,
          ↓reduceIte, mergeOptMessage_ok hmm, Bind.bind, Except.bind]
      have hbud_next := top_vn_exit_u hcur_ne env.hdk_top env.hrest_lt env.hcur_le
        (Nat.le_of_lt hc_le_rest) hmm env.hbud_top hpa_ok hsa_ok
      sym_bind_regs rb644
      have hcore644 : VnCoreRegs rb0 rb644 sretPtr := vnCore_step hcore rb644
      have hx20_644 : rb644.x20 = BitVec.ofNat 64 curIn.length := by
        change BitVec.ofNat 64 (rest0.length - len.toNat) = _; rw [heq_lim]
      sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
      refine Reaches.mono_pre ?_
        (env.hok_cont { curM with versionNegotiation := some vnCur } curIn paIn saIn rb644
          hmf (Nat.le_of_lt hc_le_rest) hcur_sub_rest rfl rfl hcore644.1 hcore644.2 hx20_644
          hbud_next)
      rw [split_uninit_2c0 (rb0.sp - 0x580#64)]
      dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]; sep_frame
    · have hle_lim : curIn.length ≤ rest0.length - len.toNat := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : curIn.length ≠ rest0.length - len.toNat := by
        simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using heq
      obtain ⟨hlin, e, hmm, _, _, _, _⟩ :=
        loopU_err_of_eof protoPrefixStep_versionNegotiationPB_mergeField
          env.hdv0 env.hlen_le hle_lim hne_lim hloop_eq hbud
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
      have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
      have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
      have hnone : mergeLoopBin VersionNegotiationPB.mergeField
          (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 = none := by
        rw [mergeLoopBin.eq_def]; simp [hle_lim, beq_false_of_ne hne_lim]
      have ⟨hp4, hpa_rem⟩ := loopBudget_err4 hnone hbud.1
      have ⟨hs4, hsa_rem⟩ := loopBudget_err4 hnone hbud.2
      unfold mergePhysNeed at hpa_rem; rw [hmm] at hpa_rem; dsimp only at hpa_rem
      unfold mergePhysNeed at hsa_rem; rw [hmm] at hsa_rem; dsimp only at hsa_rem
      sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
      sym_steps to 0x6fc; sym_bind_regs rb6fc
      have hcore6fc : VnCoreRegs rb0 rb6fc sretPtr := vnCore_step hcore rb6fc
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 =
            ((rb0.sp - 0x580#64) + 0x2c0#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000008#64).length by
            rw [length_leBytes64]]
      sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by rw [length_leBytes64]; sep_perm)
        (vn_err6fc deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
          rb0 rb6fc vnCur (leBytes64 0x8000000000000008#64) e paIn saIn rfl
          env.herr_cont env.hsp0 env.hsp_b hcore6fc hmm
          (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega)
          (hp_err_b (paIn - 2 * prostErrStepPhys) (by omega))
          (hs_err_b (saIn - 2 * prostErrStepSlots) (by omega)))
  · have hgt : rest0.length - len.toNat < curIn.length := by
      have : ¬ (curIn.length ≤ rest0.length - len.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps.codec hgt hbud
    have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := hstk.2.2.1
    have hcur_max : curIn.length ≤ deps.codec.maxWireLen := by
      have := env.hbs_max; have := env.hcur_le; have := env.hrest_lt; have := env.hr0_le; omega
    sym_steps to 0x510; conv in regsOwn _ => rw [x29_sub_8_eq rb0.sp]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64)
      ((rb0.sp - 0x580#64) + 0x150#64) dataPtr dq bs curIn paIn saIn hcur_max
      (loopBudgetU_decode_varint_ok_or_lin hgt hbud))
    have hdk_budget : ∀ (hdk_err : (decodeKey curIn).toOption = none),
        mode = .linear ∧
        ∃ e, mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
            (curM.versionNegotiation.getD default) rest 100 = .error e ∧
          4 * deps.codec.errPhys ≤ paIn ∧
          curPhys - (deps.codec.stepPhys * rest.length + 4 * deps.codec.errPhys) ≤ paIn - 4 * deps.codec.errPhys ∧
          4 * deps.codec.errSlots ≤ saIn ∧
          curSlots - (deps.codec.stepSlots * rest.length + 4 * deps.codec.errSlots) ≤ saIn - 4 * deps.codec.errSlots := by
      intro hdk_err
      obtain ⟨hlin, e, hmm, _, _, _, _⟩ :=
        loopU_err_of_dk protoPrefixStep_versionNegotiationPB_mergeField
          env.hdv0 env.hlen_le hgt hdk_err hloop_eq hbud
      subst hlin
      have hnone : mergeLoopBin VersionNegotiationPB.mergeField
          (curIn.length - (rest0.length - len.toNat)) vnCur curIn (rest0.length - len.toNat) 99 = none := by
        obtain ⟨f', hf'⟩ : ∃ f', curIn.length - (rest0.length - len.toNat) = f' + 1 :=
          ⟨curIn.length - (rest0.length - len.toNat) - 1, by omega⟩
        rw [hf', mergeLoopBin.eq_def]
        simp [show ¬ (curIn.length ≤ rest0.length - len.toNat) by omega, hdk_err]
      have ⟨hp4, hpa_rem⟩ := loopBudget_err4 hnone hbud.1
      have ⟨hs4, hsa_rem⟩ := loopBudget_err4 hnone hbud.2
      unfold mergePhysNeed at hpa_rem; rw [hmm] at hpa_rem; dsimp only at hpa_rem
      unfold mergePhysNeed at hsa_rem; rw [hmm] at hsa_rem; dsimp only at hsa_rem
      exact ⟨rfl, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩
    rcases hdv_k : decodeVarint curIn with edv | ⟨keyVal, restIn⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ :=
        hdk_budget (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption])
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
      have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
      have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x94c; sym_bind_regs rb94c
      have hcore94c : VnCoreRegs rb0 rb94c sretPtr := vnCore_call hcore rb94c hcs
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
      sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
      exact Reaches.mono_pre (by sep_perm)
        (vn_err94c deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
          rb0 rb94c vnCur e pa' sa' rfl env.herr_cont env.hsp0 env.hsp_b hcore94c hmm
          (by omega) (by omega)
          (hp_err_b (pa' - prostErrStepPhys) (by omega))
          (hs_err_b (sa' - prostErrStepSlots) (by omega)))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
      have hlt_dv := decodeVarint_length_lt hdv_k
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x51c; sym_branch hhi32
      · obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ :=
          hdk_budget (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32))
        subst hlin
        have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
        have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
        have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
        have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
        sep_rw [Entails.of_eq (split_uninit_8_8 ((rb0.sp - 0x580#64) + 0x2c0#64))]
        rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2c0#64) + 16#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl]
        sym_steps to 0x6fc; sym_bind_regs rb6fc
        have hcore6fc : VnCoreRegs rb0 rb6fc sretPtr := vnCore_call hcore rb6fc hcs
        have hj := join_pts_8_8 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000004#64 keyVal he16
        rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl] at hj
        sep_rw [Entails.of_eq hj]
        rw [show (rb0.sp - 0x580#64) + 0x2d0#64 =
          ((rb0.sp - 0x580#64) + 0x2c0#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal).length by
          rw [List.length_append, length_leBytes64, length_leBytes64, BitVec.add_assoc]; rfl]
        sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by rw [List.length_append, length_leBytes64, length_leBytes64]; sep_perm)
          (vn_err6fc deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
            rb0 rb6fc vnCur (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal) e paIn saIn rfl
            env.herr_cont env.hsp0 env.hsp_b hcore6fc hmm
            (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
            (by omega) (by omega)
            (hp_err_b (paIn - 2 * prostErrStepPhys) (by omega))
            (hs_err_b (saIn - 2 * prostErrStepSlots) (by omega)))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to 0x528; sym_branch hwt6
        · obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ :=
            hdk_budget (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6)))
          subst hlin
          have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
          have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
          have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
          have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
          sep_rw [Entails.of_eq (split_uninit_8_8 ((rb0.sp - 0x580#64) + 0x2c0#64))]
          rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
              show ((rb0.sp - 0x580#64) + 0x2c0#64) + 16#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl]
          sym_steps to 0x6fc; sym_bind_regs rb6fc
          have hcore6fc : VnCoreRegs rb0 rb6fc sretPtr := vnCore_call hcore rb6fc hcs
          have hj := join_pts_8_8 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000003#64 (keyVal &&& 7#64) he16
          rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl] at hj
          sep_rw [Entails.of_eq hj]
          rw [show (rb0.sp - 0x580#64) + 0x2d0#64 =
            ((rb0.sp - 0x580#64) + 0x2c0#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)).length by
            rw [List.length_append, length_leBytes64, length_leBytes64, BitVec.add_assoc]; rfl]
          sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by rw [List.length_append, length_leBytes64, length_leBytes64]; sep_perm)
            (vn_err6fc deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
              rb0 rb6fc vnCur (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)) e paIn saIn rfl
              env.herr_cont env.hsp0 env.hsp_b hcore6fc hmm
              (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
              (by omega) (by omega)
              (hp_err_b (paIn - 2 * prostErrStepPhys) (by omega))
              (hs_err_b (saIn - 2 * prostErrStepSlots) (by omega)))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to 0x530; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨hlin, e, hmm, hp4, hpa_rem, hs4, hsa_rem⟩ :=
              hdk_budget (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0)
            subst hlin
            have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
            have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := env.hbud_top
            have ⟨_, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hp_need hp_cur
            have ⟨_, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) env.hrest_lt env.hcur_le hs_need hs_cur
            sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
            sym_steps to 0x6fc; sym_bind_regs rb6fc
            have hcore6fc : VnCoreRegs rb0 rb6fc sretPtr := vnCore_call hcore rb6fc hcs
            rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 =
                  ((rb0.sp - 0x580#64) + 0x2c0#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000005#64).length by
                  rw [length_leBytes64]]
            sep_rw [vnFlexOwn_to_vnOwn fr block ((rb0.sp - 0x580#64) + 0x160#64) vnCur]
            refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre (by rw [length_leBytes64]; sep_perm)
              (vn_err6fc deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
                rb0 rb6fc vnCur (leBytes64 0x8000000000000005#64) e paIn saIn rfl
                env.herr_cont env.hsp0 env.hsp_b hcore6fc hmm
                (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega)
                (hp_err_b (paIn - 2 * prostErrStepPhys) (by omega))
                (hs_err_b (saIn - 2 * prostErrStepSlots) (by omega)))
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_f, hwt_tr8, hwt0, _hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rb534
            have hcore534 : VnCoreRegs rb0 rb534 sretPtr := vnCore_call hcore rb534 hcs
            exact Reaches.mono_pre (by sep_perm)
              (vn_dispatch deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
                env (fun fr' m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) fr' m' c' p' s' r' hf)
                ⟨by omega, hcur_le, hgt, hlt_dv, hcore534, rfl, rfl, hloop_eq, hbud⟩
                rfl hwt_tr8 hwt0 hdk)

private theorem vn_entry_e0 (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length)
    (hdk_top : decodeKey cur = .ok ((1#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hcore : VnCoreRegs rb0 rb sretPtr)
    (hx0 : rb.x0 = wt.toU32.setWidth 64)
    (hok_cont : VnOkCont deps sretPtr dataPtr dq bs rest wt curM physAvail slotsAvail R post rb0)
    (herr_cont : VnErrCont deps sretPtr dataPtr dq bs rest wt curM physAvail slotsAvail R post rb0) :
    VnStep deps dataPtr dq bs curM R post 0xe0#64 rb0 rb (mode == .canon)
      (curM.versionNegotiation.getD default) rest curPhys curSlots := by
  have _hcode := deps.h_code_ds; have hvec := veneerAt_of_all deps.h_ven_ds (off := 0xec)
  have hstk := deps.calleeStackU_bounds
  have ⟨hsp_al, _, _, he10, _, _, _, _⟩ := ds_sp_bounds hsp0 hsp_b
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x0 := wt.toU32.setWidth 64,
        x19 := sretPtr, x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord,
        x24 := (rb0.sp - 0x580#64) + 0x1e0#64, x25 := 8#64,
        x26 := LibsignalBinary.Proofs.Spqr.ProtoPBDefs.nicheMinus2Word, x28 := 1#64 } := by
    have hn := vnRegs_norm hcore
    conv_lhs => rw [hn]
    cases rb; subst hx0; rfl
  dsimp only [VnStep]; conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xe4; sym_branch hwt_ne2
  · have hwt_ne : wt ≠ .lengthDelimited := by
      intro h; subst h; simp [WireType.toU32] at hwt_ne2
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmc, _⟩ := top_vn_canon_peel hcur_ne hdk_top hbud_top
        exact absurd (msgCanon_entry_props (by rw [hmc]; rfl)).1 hwt_ne
    subst hlin
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := hbud_top
    have ⟨hp_init, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
    have ⟨hs_init, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
    have hmm : mergeMessage VersionNegotiationPB.mergeField wt (curM.versionNegotiation.getD default) rest 100 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    sep_rw [Entails.of_eq (split_uninit_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64))]
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 10#64 = (rb0.sp - 0x580#64) + 0x2ca#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x6fc; sym_bind_regs rb6fc
    have hcore6fc : VnCoreRegs rb0 rb6fc sretPtr := vnCore_step hcore rb6fc
    let b0 : BitVec 8 := BitVec.truncate 8 (wt.toU32.setWidth 64)
    have hj := join_pts_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000006#64 b0 2#8 he10
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at hj
    sep_rw [Entails.of_eq hj]
    rw [show (rb0.sp - 0x580#64) + 0x2ca#64 =
      ((rb0.sp - 0x580#64) + 0x2c0#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000006#64 ++ [b0, 2#8]).length by
      rw [List.length_append, length_leBytes64, BitVec.add_assoc]; rfl]
    sep_rw [vnFlexOwn_to_vnOwn false block ((rb0.sp - 0x580#64) + 0x160#64) (curM.versionNegotiation.getD default)]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by rw [List.length_append, length_leBytes64]; sep_perm)
      (vn_err6fc deps sretPtr dataPtr dq bs rest wt curM physAvail slotsAvail R post
        rb0 rb6fc (curM.versionNegotiation.getD default)
        (leBytes64 0x8000000000000006#64 ++ [b0, 2#8]) _ curPhys curSlots rfl
        herr_cont hsp0 hsp_b hcore6fc hmm
        (nonown_init_append 0x8000000000000006#64 [b0, 2#8] 6 (by simp)) (by omega) (by omega)
        (hp_err_b (curPhys - 2 * prostErrStepPhys) (by omega))
        (hs_err_b (curSlots - 2 * prostErrStepSlots) (by omega)))
  · have hwt2 : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toU32] at hwt_ne2)
    subst hwt2
    have hcan_vn : mode = .canon →
        (mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon .lengthDelimited
          (mode == .canon) (curM.versionNegotiation.getD default) rest 100).isSome = true := by
      intro hc; subst hc
      obtain ⟨hvn0, _, _, _, _, _, _, _, _, _, _, hmc, _⟩ := top_vn_canon_peel hcur_ne hdk_top hbud_top
      rw [hvn0, Option.getD_none, show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc]; rfl
    have ⟨hdv_p, hdv_s⟩ : deps.codec.varintPhys ≤ curPhys ∧ deps.codec.varintSlots ≤ curSlots := by
      cases mode with
      | canon => have ⟨h0, h1⟩ := deps.codec.h_canon_varint rfl; omega
      | linear =>
        have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
        have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := hbud_top
        have ⟨hp_init, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨hs_init, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        exact ⟨by omega, by omega⟩
    have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := hstk.2.2.1
    sym_steps to 0xec; conv in regsOwn _ => rw [x29_sub_8_eq rb0.sp]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64)
      ((rb0.sp - 0x580#64) + 0x150#64) dataPtr dq bs rest curPhys curSlots hrest_max
      (entry_dv_ok_or_lin hcan_vn))
    rcases hdv0 : decodeVarint rest with edv | ⟨len, rest0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin := entry_err_dv_is_linear hdv0 hcan_vn
      subst hlin
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := hbud_top
      have ⟨hp_init, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
      have ⟨hs_init, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]
      sym_open_inv as ⟨hbox_ne⟩
      have hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
          (curM.versionNegotiation.getD default) rest 100 = .error edv := by
        unfold mergeMessage; simp [checkWireType, hdv0, Bind.bind, Except.bind]
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0xf4; sym_branch hcbz
      · exfalso; exact hbox_ne (by simpa using hcbz)
      · sym_steps to 0x94c; sym_bind_regs rb94c
        have hcore94c : VnCoreRegs rb0 rb94c sretPtr := vnCore_call hcore rb94c hcs
        sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 2)]
        sep_rw [vnFlexOwn_to_vnOwn false block ((rb0.sp - 0x580#64) + 0x160#64) (curM.versionNegotiation.getD default)]
        exact Reaches.mono_pre (by sep_perm)
          (vn_err94c deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
            rb0 rb94c (curM.versionNegotiation.getD default) edv pa' sa' rfl
            herr_cont hsp0 hsp_b hcore94c hmm (by omega) (by omega)
            (hp_err_b (pa' - prostErrStepPhys) (by omega))
            (hs_err_b (sa' - prostErrStepSlots) (by omega)))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
      have hlt0 := decodeVarint_length_lt hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨hr0_bs_le, hdptr_b, hr0_sub, hbuf_b, hsl_b, hr0_ptr_b⟩
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x4e0
      sep_rw [refold_sub_cursor ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest0
        ⟨hr0_bs_le, hdptr_b, hr0_sub⟩ ⟨hbuf_b, hsl_b, hr0_ptr_b⟩]
      sym_branch hhs
      · have hlen_le : len.toNat ≤ rest0.length :=
          (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        have ⟨hneed_p, hneed_s⟩ :
            msgPhysNeedU mode VersionNegotiationPB.mergeField vnStepCanon
              deps.codec.stepPhys deps.codec.errPhys 3 .lengthDelimited (mode == .canon)
              (curM.versionNegotiation.getD default) rest 100 ≤ curPhys ∧
            msgSlotsNeedU mode VersionNegotiationPB.mergeField vnStepCanon
              deps.codec.stepSlots deps.codec.errSlots 3 .lengthDelimited (mode == .canon)
              (curM.versionNegotiation.getD default) rest 100 ≤ curSlots := by
          cases mode with
          | linear =>
            have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := hbud_top
            have ⟨hp_init, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
            have ⟨hs_init, _, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
            exact ⟨Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) hp_init,
              Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) hs_init⟩
          | canon =>
            obtain ⟨hvn0, _, _, subP, subS, rp, rs, _, _, _, _, hmc, _, _, _, _, hcp, hcs⟩ :=
              top_vn_canon_peel hcur_ne hdk_top hbud_top
            rw [hvn0, Option.getD_none]; dsimp only [msgPhysNeedU, msgSlotsNeedU]
            rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc]; dsimp only
            exact ⟨by omega, by omega⟩
        have hbud0 := loopBudgetU_init protoPrefixStep_versionNegotiationPB_mergeField
          hdv0 hlen_le hcan_vn hneed_p hneed_s
        sym_bind_regs rb500
        have hcore500 : VnCoreRegs rb0 rb500 sretPtr := vnCore_call hcore rb500 hcs
        have hx20_500 : rb500.x20 = BitVec.ofNat 64 (rest0.length - len.toNat) :=
          sub_len_bv hr0_lt64 hlen_le
        exact Reaches.mono_pre (by sep_perm)
          (vn_loop deps sretPtr dataPtr dq bs cur rest curM physAvail slotsAvail curPhys curSlots R post
            ⟨hsp0, hsp_b, hbs_max, hrest_lt, hcur_le, hdk_top, hbud_top,
             hdv0, hr0_sub, by omega, hlen_le, hok_cont, herr_cont⟩
            (rest0.length - (rest0.length - len.toNat))
            (mode == .canon) (curM.versionNegotiation.getD default) rest0 curPhys curSlots rb500
            (Nat.le_refl _) (Nat.le_refl _) hcore500 hx20_500 rfl hbud0)
      · have hlen_gt : rest0.length < len.toNat := by
          have : ¬ (len.toNat ≤ rest0.length) := fun h =>
            (by simpa using hhs : ¬ (len ≤ BitVec.ofNat 64 rest0.length)) ((subs_hs_iff_le hr0_lt64).mpr h)
          omega
        have hlin := entry_err_len_is_linear hdv0 hlen_gt hcan_vn
        subst hlin
        have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
        have ⟨hp_need, hs_need, hp_cur, hs_cur⟩ := hbud_top
        have ⟨hp_init, hp_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
        have ⟨hs_init, hs_err_b, _⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
        have hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
            (curM.versionNegotiation.getD default) rest 100 = .error .bufferUnderflow := by
          unfold mergeMessage
          rw [show checkWireType .lengthDelimited .lengthDelimited = .ok () from rfl]
          dsimp only [Bind.bind, Except.bind]
          rw [hdv0]; dsimp only [Except.bind]
          rw [takeExact_err_of_lt len.toNat rest0 hlen_gt]
        sep_rw [Entails.of_eq (split_uninit_8_40 ((rb0.sp - 0x580#64) + 0x2c0#64))]
        sym_steps to 0x6fc; sym_bind_regs rb6fc
        have hcore6fc : VnCoreRegs rb0 rb6fc sretPtr := vnCore_call hcore rb6fc hcs
        rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 =
              ((rb0.sp - 0x580#64) + 0x2c0#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000007#64).length by
              rw [length_leBytes64]]
        sep_rw [vnFlexOwn_to_vnOwn false block ((rb0.sp - 0x580#64) + 0x160#64) (curM.versionNegotiation.getD default)]
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by rw [length_leBytes64]; sep_perm)
          (vn_err6fc deps sretPtr dataPtr dq bs rest .lengthDelimited curM physAvail slotsAvail R post
            rb0 rb6fc (curM.versionNegotiation.getD default)
            (leBytes64 0x8000000000000007#64) _ curPhys curSlots rfl
            herr_cont hsp0 hsp_b hcore6fc hmm
            (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega)
            (hp_err_b (curPhys - 2 * prostErrStepPhys) (by omega))
            (hs_err_b (curSlots - 2 * prostErrStepSlots) (by omega)))

/-- Verified `0-sorry` unified step theorem for Tag 1 (`PqRatchetState.mergeField curM 1#32 wt rest 100`,
inlined `VersionNegotiationPB::merge` at `depth = 99`) inside `spqr::decode_state`, stepping from
`pc = atom + 0xc0#64` to `.ok` continuation `hok_cont` (`pc = atom + 0x644#64`) and `.error`
continuation `herr_cont` (`pc = atom + 0x974#64`). -/
theorem decode_state_vn_step_ok (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length)
    (hdk_top : decodeKey cur = .ok ((1#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx25 : rb.x25 = 8#64)
    (hx0 : rb.x0 = wt.toU32.setWidth 64)
    (hok_cont :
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
          post)
    (herr_cont :
      let sp := rb0.sp - 0x580#64
      mode = .linear →
      ∀ (stErr : PqRatchetState) (e : DecodeErr) (pa' sa' : Nat) (rb' : MachineRegs),
        PqRatchetState.mergeField curM 1#32 wt rest RECURSION_LIMIT = .error e →
        DecodeStateCoreRegs rb0 rb' sretPtr →
        rb'.x25 = 8#64 →
        physAvail - deps.physNeedU bs ≤ pa' →
        slotsAvail - deps.slotsNeedU bs ≤ sa' →
        Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x974#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp deps.calleeStackU ∗
            ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
            ptsToUninit (sp + 0x150#64) 16 ∗
            ptsTo dataPtr dq bs ∗
            PqRatchetStatePBOwn block (sp + 0x160#64) .full stErr ∗
            ptsToUninit (sp + 0x2c0#64) 0x160 ∗
            ProstDecodeErrOwn block rb'.x20 3 ∗
            heap pa' sa' ∗ R)
          post) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xc0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full curM ∗
        ptsToUninit (sp + 0x2c0#64) 0x160 ∗
        heap curPhys curSlots ∗ R)
      post := by
  intro sp
  have _hcode := deps.h_code_ds
  have hvc : VnCoreRegs rb0 rb sretPtr := ⟨hcore, hx25⟩
  have ⟨_, _, _, _, _, h160_30, _, _⟩ := ds_sp_bounds hsp0 hsp_b
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x0 := wt.toU32.setWidth 64,
        x19 := sretPtr, x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord,
        x24 := (rb0.sp - 0x580#64) + 0x1e0#64, x25 := 8#64,
        x26 := LibsignalBinary.Proofs.Spqr.ProtoPBDefs.nicheMinus2Word, x28 := 1#64 } := by
    have hn := vnRegs_norm hvc
    conv_lhs => rw [hn]
    cases rb; subst hx0; rfl
  dsimp only [sp]
  conv in regsOwn _ => rw [hrb_eq]
  rw [split_uninit_2c0 (rb0.sp - 0x580#64)]
  sym_open_inv [PqRatchetStatePBOwn] as ⟨_⟩
  rcases hvn : curM.versionNegotiation with _ | vn
  · dsimp only [OptVersionNegotiationPBOwn]
    sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0xcc
    sep_rw [Entails.of_eq (vn_niche40_split ((rb0.sp - 0x580#64) + 0x160#64) tail h160_30 htail)]
    have hj16 : (ptsToU64 ((rb0.sp - 0x580#64) + 0x160#64) .full vecNoneNicheWord ∗
        ptsTo (((rb0.sp - 0x580#64) + 0x160#64) + 8#64) .full (tail.take 8)) =
        ptsTo ((rb0.sp - 0x580#64) + 0x160#64) .full (leBytes64 vecNoneNicheWord ++ tail.take 8) := by
      unfold ptsToU64
      have h := (ptsTo_append (addr := (rb0.sp - 0x580#64) + 0x160#64) (dq := .full)
        (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail.take 8)
        (by rw [length_leBytes64, List.length_take_of_le (by omega)]; omega)).symm
      rw [length_leBytes64] at h; exact h
    sep_rw [Entails.of_eq hj16]
    rw [show ((rb0.sp - 0x580#64) + 0x160#64) + 0x10#64 = (rb0.sp - 0x580#64) + 0x170#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x160#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x178#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x160#64) + 0x1c#64 = (rb0.sp - 0x580#64) + 0x17c#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x160#64) + 0x24#64 = (rb0.sp - 0x580#64) + 0x184#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x160#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x188#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x160#64) + 0x2c#64 = (rb0.sp - 0x580#64) + 0x18c#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0xe0; sym_bind_regs rbe0
    have hce0 : VnCoreRegs rb0 rbe0 sretPtr := vnCore_step hvc rbe0
    change Reaches onExit _ _ _
    have hl16 : (leBytes64 vecNoneNicheWord ++ tail.take 8).length = (leBytes64 0#64 ++ leBytes64 1#64).length := by
      rw [List.length_append, List.length_append, length_leBytes64, length_leBytes64, length_leBytes64, List.length_take_of_le (by omega)]
    have hl1 : (tail.take 8).length = (leBytes64 1#64).length := by rw [List.length_take_of_le (by omega), length_leBytes64]
    have hl2 : ((tail.drop 8).take 8).length = (leBytes64 0#64).length := by rw [List.length_take_of_le (by rw [List.length_drop]; omega), length_leBytes64]
    have hl3 : ((tail.drop 32).take 4).length = (leBytes32 0#32).length := by rw [List.length_take_of_le (by rw [List.length_drop]; omega), length_leBytes32]
    have hl4 : ((tail.drop 16).take 4).length = (leBytes32 0#32).length := by rw [List.length_take_of_le (by rw [List.length_drop]; omega), length_leBytes32]
    have hl5 : ((tail.drop 28).take 4).length = (leBytes32 0#32).length := by rw [List.length_take_of_le (by rw [List.length_drop]; omega), length_leBytes32]
    try rw [show BitVec.truncate 32 0#64 = 0#32 from rfl]
    try rw [writeSlice_zero_exact hl16]
    try rw [writeSlice_zero_exact (show (leBytes64 vecNoneNicheWord).length = (leBytes64 0#64).length from rfl)]
    try rw [writeSlice_zero_exact hl1]
    rw [writeSlice_zero_exact hl2, writeSlice_zero_exact hl3, writeSlice_zero_exact hl4, writeSlice_zero_exact hl5,
        show (rb0.sp - 0x580#64) + 0x170#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x10#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.sp - 0x580#64) + 0x178#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x18#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.sp - 0x580#64) + 0x17c#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x1c#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.sp - 0x580#64) + 0x184#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x24#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.sp - 0x580#64) + 0x188#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x28#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.sp - 0x580#64) + 0x18c#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x2c#64 by rw [BitVec.add_assoc]; rfl]
    have hsp16 := ptsTo_append (addr := (rb0.sp - 0x580#64) + 0x160#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by rw [length_leBytes64, length_leBytes64]; omega)
    rw [length_leBytes64] at hsp16; sep_rw [Entails.of_eq hsp16]
    have hcp_len : ((tail.drop 20).take 8).length = 8 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    have hpad_len : (tail.drop 36).length = 4 := by rw [List.length_drop]; omega
    have hdef := vnFlexOwn_default_of_strs (mode == .canon) block ((rb0.sp - 0x580#64) + 0x160#64)
      ((tail.drop 20).take 8) (tail.drop 36) h160_30 hcp_len hpad_len
    unfold ptsToU64 ptsToU32 at hdef
    sep_rw [hdef]
    have hvn_def : curM.versionNegotiation.getD default = default := by rw [hvn]; rfl
    refine Reaches.mono_pre ?_
      (vn_entry_e0 deps sretPtr dataPtr dq bs cur rest wt curM physAvail slotsAvail curPhys curSlots
        R post rb0 rbe0 hsp0 hsp_b hbs_max hrest_lt hcur_le hdk_top hbud_top
        hce0 rfl hok_cont herr_cont)
    rw [hvn_def]; sep_perm
  · have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hnone := (top_vn_canon_peel hcur_ne hdk_top hbud_top).1
        rw [hvn] at hnone; nomatch hnone
    subst hlin
    dsimp only [OptVersionNegotiationPBOwn]
    sep_rw [vnOwn_open_cap block ((rb0.sp - 0x580#64) + 0x160#64) vn]
    sym_open_inv as ⟨cap, bufPtr, pad, hcap_lt⟩
    sym_steps to 0xc8; sym_branch hne
    · sym_bind_regs rbe0
      have hce0 : VnCoreRegs rb0 rbe0 sretPtr := vnCore_step hvc rbe0
      sep_rw [vnOwn_close_cap block ((rb0.sp - 0x580#64) + 0x160#64) vn cap bufPtr pad hcap_lt]
      have hvn_some : curM.versionNegotiation.getD default = vn := by rw [hvn]; rfl
      refine Reaches.mono_pre ?_
        (vn_entry_e0 deps sretPtr dataPtr dq bs cur rest wt curM physAvail slotsAvail curPhys curSlots
          R post rb0 rbe0 hsp0 hsp_b hbs_max hrest_lt hcur_le hdk_top hbud_top
          hce0 rfl hok_cont herr_cont)
      rw [hvn_some, show (BudgetMode.linear == BudgetMode.canon) = false from rfl,
        ProtoDecodeStateVNBase.vnFlexOwn_false]; sep_perm
    · exfalso; exact cap_add_one_ne_zero hcap_lt (by simpa using hne)

end VersionNegotiationStep

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN
