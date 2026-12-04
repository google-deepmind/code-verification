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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Inlined `ChainEpochPB::merge` Field Dispatch (`ProtoDecodeStateChainEpochStep`)

Proves `0-sorry` field-dispatch theorem `ep_dispatch` (`0x418..0x4a8`, `0x3d0..0x3e0`) for inlined
`ChainEpochPB::merge` at `depth = 98` inside `_RNvCs9vWyNfiRYgx_4spqr12decode_state`, for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochStep

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  pure_sepConj_intro_left ptsToUninit_merge_step)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (EpochDirectionPB ChainEpochPB ChainPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr checkWireType takeExact
  decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord EpochDirectionPBOwn
  OptEpochDirectionPBOwn ChainEpochPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom
  skipField_suffix mergeMessage_suffix ProstSubCursorOwn prostDecodeErrOwn_mono
  prostErrStepPhys prostErrStepSlots mergePhysNeed mergeSlotsNeed mergePhysNeed_le_linear)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch (merge_epoch_direction_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode EpochDirFlexOwn epochDirFlexOwn_false
  msgPhysNeedU msgSlotsNeedU sub_skip_field_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (epochDirStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (regs_ds_norm decodeCore_step
  fp_sub_offsets ds_sp_bounds top_linear_slack protoPrefixStep_chainEpochPB_mergeField
  reaches_optEpochDirection_none_prep epochDirectionFlex_default_of_writes
  ChainFlexOwn chainFlexOwn_to_own EpLoopBudgetU epLoopBudgetU_lin_of_skip
  epLoopBudgetU_lin_of_field_err epLoopBudgetU_ed_step epLoopBudgetU_ed_advance)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop (decodeCore_of_call ChainErr85cAt
  ep_drop798 ep_err_b84)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush (mergeMessage_err_of_field
  mergeLoopBin_step_ok epochDirection_expose_cap)

theorem mergeMessage_err_of_wt {M : Type}
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    {wt : WireType} (m0 : M) (bs0 : List (BitVec 8)) (d : Nat) (h : wt ≠ .lengthDelimited) :
    mergeMessage mf wt m0 bs0 d = .error (.unexpectedWireType .lengthDelimited wt) := by
  have hne : (WireType.lengthDelimited != wt) = true := by cases wt <;> simp_all
  simp [mergeMessage, checkWireType, hne, Bind.bind, Except.bind]

theorem mergeMessage_err_of_dv {M : Type}
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (m0 : M) {bs0 : List (BitVec 8)} (depth' : Nat) {e : DecodeErr} (hdv : decodeVarint bs0 = .error e) :
    mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error e := by
  simp [mergeMessage, checkWireType, hdv, Bind.bind, Except.bind]

private theorem takeExact_err_of_gt : ∀ {n : Nat} {bs : List (BitVec 8)},
    bs.length < n → takeExact n bs = .error .bufferUnderflow
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, h => by
    simp [takeExact, takeExact_err_of_gt (Nat.lt_of_succ_lt_succ h), Bind.bind, Except.bind]

theorem mergeMessage_err_of_underflow {M : Type}
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (m0 : M) {bs0 rest0 : List (BitVec 8)} {len : BitVec 64} (depth' : Nat)
    (hdv : decodeVarint bs0 = .ok (len, rest0)) (hlt : rest0.length < len.toNat) :
    mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error .bufferUnderflow := by
  simp [mergeMessage, checkWireType, hdv, takeExact_err_of_gt hlt, Bind.bind, Except.bind]

section ChainEpochDispatch

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (R_ch : SepProp) (post : BitVec 64 → SepProp)

abbrev EpIH (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB) (rest_f rest_ep0 : List (BitVec 8))
    (len_ep limit_ch : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curEp : ChainEpochPB) (cur_ep : List (BitVec 8)) (pa_ep sa_ep : Nat) (rb : MachineRegs),
    cur_ep.length - (rest_ep0.length - len_ep.toNat) ≤ fuel →
    cur_ep.length ≤ rest_ep0.length →
    DecodeStateCoreRegs rb0 rb sretPtr →
    rb.x20 = limit_ch →
    rb.x25 = BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat) →
    rb.x27 = (rb0.sp - 0x580#64) + 0x2c0#64 →
    mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98 →
    EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x3e4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs cur_ep ∗
        ptsTo dataPtr dq bs ∗
        ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full curEp ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa_ep sa_ep ∗ R_ch)
      post

set_option maxHeartbeats 400000 in
private theorem ep_send_merge494 (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f rest_ep0 : List (BitVec 8))
    (len_ep limit_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hrf_lt_bs : rest_f.length < bs.length)
    (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hr0_lt : rest_ep0.length < rest_f.length)
    (hlen_le : len_ep.toNat ≤ rest_ep0.length)
    (herr85c : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0)
    (fuel : Nat) (ih : EpIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0 fuel)
    (sendOpt recvOpt : Option EpochDirectionPB) (ed0 : EpochDirectionPB)
    (cur_ep rest_e : List (BitVec 8))
    (keyVal : BitVec 64) (wt_e : WireType) (pa_ep sa_ep : Nat) (rb494 : MachineRegs)
    (hed0 : ed0 = sendOpt.getD default)
    (hfuel : cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1 ≤ fuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length)
    (htr_wt : (keyVal &&& 7#64).truncate 8 = wt_e.toU32.truncate 8)
    (hdk1 : decodeKey cur_ep = .ok ((1#32, wt_e), rest_e))
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        ⟨sendOpt, recvOpt⟩ cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh ⟨sendOpt, recvOpt⟩ cur_ep pa_ep sa_ep)
    (hc494 : DecodeStateCoreRegs rb0 rb494 sretPtr)
    (hx0_494 : rb494.x0 = keyVal &&& 7#64) (hx20_494 : rb494.x20 = limit_ch)
    (hx25_494 : rb494.x25 = BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat))
    (hx27_494 : rb494.x27 = (rb0.sp - 0x580#64) + 0x2c0#64) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x494#64)
      (EpochDirFlexOwn (mode == .canon, mode == .canon) block ((rb0.sp - 0x580#64) + 0x2c0#64) ed0 ∗
       ctx ∗ regsOwn rb494 ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
       ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_e ∗
       ptsTo dataPtr dq bs ∗ ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
       OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2f8#64) .full recvOpt ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ heap pa_ep sa_ep ∗ R_ch) post := by
  have _hcode := deps.h_code_ds; have hv49c := veneerAt_of_all deps.h_ven_ds (off := 0x49c)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb2c0 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 0x70 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  have hfp := fp_sub_offsets rb0.sp
  have hneed_ed : deps.codec.stackNeedU 0 5360 ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.1
  have ⟨hp_need, hs_need, hcan_ed⟩ :=
    epLoopBudgetU_ed_step (isSend := true) hed0 hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk1 hbud
  have hre_max : rest_e.length ≤ deps.codec.maxWireLen := by
    clear hloop_eq ih herr85c hdk1 hdv0 hbud hp_need hs_need hcan_ed; omega
  have hcan_ed' : mode = .canon →
      (AutoArm64W1S3Base.mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e
        (mode == .canon, mode == .canon) ed0 rest_e 98).isSome = true := by
    intro hm; subst hm
    rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl]
    exact (hcan_ed rfl).2
  conv in regsOwn _ => rw [regs_ds_norm hc494, hx0_494, hx25_494, hx27_494, hx20_494]
  sym_steps to 0x49c; rw [hfp.1]
  sym_call (sub_message_merge_u_ok (merge_epoch_direction_unified_atom_ok deps.codec
    ((rb0.sp - 0x580#64) + 0x2c0#64) ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
    (dataPtr + BitVec.ofNat 64 (bs.length - rest_e.length)) dq (mode == .canon, mode == .canon) ed0 rest_e pa_ep sa_ep
    wt_e hre_max hcan_ed' deps.h_code_ed deps.h_ven_ed))
  have hc_ret := decodeCore_of_call hc494 hcs
  rcases hm_ed : mergeMessage EpochDirectionPB.mergeField wt_e ed0 rest_e 98 with e_ed | ⟨ed', rest_e'⟩
  · dsimp only; sym_open_inv as ⟨edErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    have hm_ed' := hm_ed; rw [hed0] at hm_ed'
    have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ 1#32 wt_e rest_e 98 = .error e_ed := by
      simp only [ChainEpochPB.mergeField, show (1#32 == 1#32) = true by decide, ↓reduceIte,
        mergeOptMessage_err hm_ed', Bind.bind, Except.bind]
    have hlin : mode = .linear := epLoopBudgetU_lin_of_field_err hgt hdk1 hmf hbud
    subst hlin
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk1 hmf hloop_eq
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hslack_p : physAvail - deps.physNeedU bs + deps.codec.stepPhys * rest_e.length +
        3 * deps.codec.stepPhys + 6 * deps.codec.errPhys ≤ pa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hphys_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys] at h0 hpa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + rest_e.length + 3 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left deps.codec.stepPhys h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ deps.growEpochPhys)); omega
    have hslack_s : slotsAvail - deps.slotsNeedU bs + deps.codec.stepSlots * rest_e.length +
        3 * deps.codec.stepSlots + 6 * deps.codec.errSlots ≤ sa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hslots_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots] at h0 hsa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + rest_e.length + 3 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left deps.codec.stepSlots h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ deps.growEpochSlots)); omega
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hm_ed] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have ⟨hp3, hs3, hpa_rem, hsa_rem⟩ :
        3 * prostErrStepPhys ≤ pa' ∧ 3 * prostErrStepSlots ≤ sa' ∧
        physAvail - deps.physNeedU bs ≤ pa' - 3 * prostErrStepPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ sa' - 3 * prostErrStepSlots := by
      clear hm_ed hm_ed' hmf hem hloop_eq ih herr85c hdk1 hdv0 hp_need hs_need hcan_ed hcan_ed'
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hep_fold : (EpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full edErr ∗
        OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2f8#64) .full recvOpt) ⊢
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full ⟨some edErr, recvOpt⟩ := by
      unfold ChainEpochPBOwn
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
      exact pure_sepConj_intro_left hb2c0 Entails.rfl
    have hsplit428_box : ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 =
        (ptsToUninit ((rb0.sp - 0x60#64) + (-0xf8#64 : BitVec 64)) 8 ∗
         ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64 + 8#64) 40) := by
      rw [hfp.2.2.1]; exact (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64) (m := 8) (n := 40) (by decide)).symm
    sep_rw [hep_fold, Entails.of_eq hsplit428_box,
            chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
    let boxPtr := rb_ret.x0
    conv in regsOwn _ => rw [regs_ds_norm hc_ret]
    sym_branch hcbnz
    · sym_steps to 0xb84; sym_bind_regs rbb84
      have hback : ptsTo ((rb0.sp - 0x60#64) + (-0xf8#64 : BitVec 64)) .full (leBytes64 boxPtr) =
          ptsToU64 ((rb0.sp - 0x580#64) + 0x428#64) .full boxPtr := by rw [hfp.2.2.1]; rfl
      rw [hback]
      exact Reaches.mono_pre (by sep_perm)
        (ep_err_b84 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh ⟨some edErr, recvOpt⟩
          boxPtr pa' sa' rb0 rbb84 rfl hsp0 hsp_bound (decodeCore_step hc_ret rbb84)
          hp3 hs3 hpa_rem hsa_rem (herr85c em hem))
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    have ⟨hlt_ed, _⟩ := mergeMessage_suffix hm_ed
    have hm_ed' := hm_ed; rw [hed0] at hm_ed'
    have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ 1#32 wt_e rest_e 98 = .ok (⟨some ed', recvOpt⟩, rest_e') := by
      simp only [ChainEpochPB.mergeField, show (1#32 == 1#32) = true by decide, ↓reduceIte,
        mergeOptMessage_ok hm_ed', Bind.bind, Except.bind]
    have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainEpochPB_mergeField hgt hdk1 hmf hloop_eq
    have hbud' := epLoopBudgetU_ed_advance (isSend := true) hed0 hcur_le hgt hlt_dv (Nat.le_of_lt hlt_ed)
      hdk1 hm_ed hpa_sub hsa_sub hbud
    have ⟨hfuel', hle'⟩ :
        rest_e'.length - (rest_ep0.length - len_ep.toNat) ≤ fuel ∧ rest_e'.length ≤ rest_ep0.length := by
      clear hm_ed hm_ed' hmf hloop_eq hloop' hbud hbud' ih herr85c hdk1 hdv0 hp_need hs_need hcan_ed hcan_ed'
      exact ⟨by omega, by omega⟩
    have hep_fold : (EpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full ed' ∗
        OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2f8#64) .full recvOpt) ⊢
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full ⟨some ed', recvOpt⟩ := by
      unfold ChainEpochPBOwn
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
      exact pure_sepConj_intro_left hb2c0 Entails.rfl
    sep_rw [hep_fold]
    conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ok]
    sym_steps to 0x3e4; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm)
      (ih ⟨some ed', recvOpt⟩ rest_e' pa' sa' rbNext hfuel' hle'
        (decodeCore_step hc_ret rbNext) rfl rfl rfl hloop' hbud')

set_option maxHeartbeats 400000 in
private theorem ep_recv_merge454 (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f rest_ep0 : List (BitVec 8))
    (len_ep limit_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hrf_lt_bs : rest_f.length < bs.length)
    (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hr0_lt : rest_ep0.length < rest_f.length)
    (hlen_le : len_ep.toNat ≤ rest_ep0.length)
    (herr85c : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0)
    (fuel : Nat) (ih : EpIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0 fuel)
    (sendOpt recvOpt : Option EpochDirectionPB) (ed0 : EpochDirectionPB)
    (cur_ep rest_e : List (BitVec 8))
    (keyVal : BitVec 64) (wt_e : WireType) (pa_ep sa_ep : Nat) (rb454 : MachineRegs)
    (hed0 : ed0 = recvOpt.getD default)
    (hfuel : cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1 ≤ fuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length)
    (htr_wt : (keyVal &&& 7#64).truncate 8 = wt_e.toU32.truncate 8)
    (hdk2 : decodeKey cur_ep = .ok ((2#32, wt_e), rest_e))
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        ⟨sendOpt, recvOpt⟩ cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh ⟨sendOpt, recvOpt⟩ cur_ep pa_ep sa_ep)
    (hc454 : DecodeStateCoreRegs rb0 rb454 sretPtr)
    (hx0_454 : rb454.x0 = keyVal &&& 7#64) (hx20_454 : rb454.x20 = limit_ch)
    (hx25_454 : rb454.x25 = BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat))
    (hx27_454 : rb454.x27 = (rb0.sp - 0x580#64) + 0x2c0#64) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x454#64)
      (EpochDirFlexOwn (mode == .canon, mode == .canon) block ((rb0.sp - 0x580#64) + 0x2f8#64) ed0 ∗
       ctx ∗ regsOwn rb454 ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
       ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_e ∗
       ptsTo dataPtr dq bs ∗ ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
       OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full sendOpt ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ heap pa_ep sa_ep ∗ R_ch) post := by
  have _hcode := deps.h_code_ds; have hv45c := veneerAt_of_all deps.h_ven_ds (off := 0x45c)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb2c0 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 0x70 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  have hfp := fp_sub_offsets rb0.sp
  have hneed_ed : deps.codec.stackNeedU 0 5360 ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.1
  have ⟨hp_need, hs_need, hcan_ed⟩ :=
    epLoopBudgetU_ed_step (isSend := false) hed0 hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk2 hbud
  have hre_max : rest_e.length ≤ deps.codec.maxWireLen := by
    clear hloop_eq ih herr85c hdk2 hdv0 hbud hp_need hs_need hcan_ed; omega
  have hcan_ed' : mode = .canon →
      (AutoArm64W1S3Base.mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e
        (mode == .canon, mode == .canon) ed0 rest_e 98).isSome = true := by
    intro hm; subst hm
    rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl]
    exact (hcan_ed rfl).2
  conv in regsOwn _ => rw [regs_ds_norm hc454, hx0_454, hx25_454, hx27_454, hx20_454]
  sym_steps to 0x45c
  rw [hfp.1, show BitVec.ofNat 64 (704 + 56) = 0x2f8#64 from rfl]
  sym_call (sub_message_merge_u_ok (merge_epoch_direction_unified_atom_ok deps.codec
    ((rb0.sp - 0x580#64) + 0x2f8#64) ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
    (dataPtr + BitVec.ofNat 64 (bs.length - rest_e.length)) dq (mode == .canon, mode == .canon) ed0 rest_e pa_ep sa_ep
    wt_e hre_max hcan_ed' deps.h_code_ed deps.h_ven_ed))
  have hc_ret := decodeCore_of_call hc454 hcs
  rcases hm_ed : mergeMessage EpochDirectionPB.mergeField wt_e ed0 rest_e 98 with e_ed | ⟨ed', rest_e'⟩
  · dsimp only; sym_open_inv as ⟨edErr, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    have hm_ed' := hm_ed; rw [hed0] at hm_ed'
    have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ 2#32 wt_e rest_e 98 = .error e_ed := by
      simp only [ChainEpochPB.mergeField, show (2#32 == 1#32) = false by decide,
        show (2#32 == 2#32) = true by decide, ↓reduceIte, Bool.false_eq_true,
        mergeOptMessage_err hm_ed', Bind.bind, Except.bind]
    have hlin : mode = .linear := epLoopBudgetU_lin_of_field_err hgt hdk2 hmf hbud
    subst hlin
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk2 hmf hloop_eq
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hslack_p : physAvail - deps.physNeedU bs + deps.codec.stepPhys * rest_e.length +
        3 * deps.codec.stepPhys + 6 * deps.codec.errPhys ≤ pa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hphys_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys] at h0 hpa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + rest_e.length + 3 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left deps.codec.stepPhys h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ deps.growEpochPhys)); omega
    have hslack_s : slotsAvail - deps.slotsNeedU bs + deps.codec.stepSlots * rest_e.length +
        3 * deps.codec.stepSlots + 6 * deps.codec.errSlots ≤ sa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hslots_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots] at h0 hsa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + rest_e.length + 3 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left deps.codec.stepSlots h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ deps.growEpochSlots)); omega
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hm_ed] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have ⟨hp3, hs3, hpa_rem, hsa_rem⟩ :
        3 * prostErrStepPhys ≤ pa' ∧ 3 * prostErrStepSlots ≤ sa' ∧
        physAvail - deps.physNeedU bs ≤ pa' - 3 * prostErrStepPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ sa' - 3 * prostErrStepSlots := by
      clear hm_ed hm_ed' hmf hem hloop_eq ih herr85c hdk2 hdv0 hp_need hs_need hcan_ed hcan_ed'
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hep_fold : (OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full sendOpt ∗
        EpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2f8#64) .full edErr) ⊢
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full ⟨sendOpt, some edErr⟩ := by
      unfold ChainEpochPBOwn
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
      exact pure_sepConj_intro_left hb2c0 Entails.rfl
    have hsplit428_box : ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 =
        (ptsToUninit ((rb0.sp - 0x60#64) + (-0xf8#64 : BitVec 64)) 8 ∗
         ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64 + 8#64) 40) := by
      rw [hfp.2.2.1]; exact (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64) (m := 8) (n := 40) (by decide)).symm
    sep_rw [hep_fold, Entails.of_eq hsplit428_box,
            chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
    let boxPtr := rb_ret.x0
    conv in regsOwn _ => rw [regs_ds_norm hc_ret]
    sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0xb84; sym_bind_regs rbb84
      have hback : ptsTo ((rb0.sp - 0x60#64) + (-0xf8#64 : BitVec 64)) .full (leBytes64 boxPtr) =
          ptsToU64 ((rb0.sp - 0x580#64) + 0x428#64) .full boxPtr := by rw [hfp.2.2.1]; rfl
      rw [hback]
      exact Reaches.mono_pre (by sep_perm)
        (ep_err_b84 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh ⟨sendOpt, some edErr⟩
          boxPtr pa' sa' rb0 rbb84 rfl hsp0 hsp_bound (decodeCore_step hc_ret rbb84)
          hp3 hs3 hpa_rem hsa_rem (herr85c em hem))
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    have ⟨hlt_ed, _⟩ := mergeMessage_suffix hm_ed
    have hm_ed' := hm_ed; rw [hed0] at hm_ed'
    have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ 2#32 wt_e rest_e 98 = .ok (⟨sendOpt, some ed'⟩, rest_e') := by
      simp only [ChainEpochPB.mergeField, show (2#32 == 1#32) = false by decide,
        show (2#32 == 2#32) = true by decide, ↓reduceIte, Bool.false_eq_true,
        mergeOptMessage_ok hm_ed', Bind.bind, Except.bind]
    have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainEpochPB_mergeField hgt hdk2 hmf hloop_eq
    have hbud' := epLoopBudgetU_ed_advance (isSend := false) hed0 hcur_le hgt hlt_dv (Nat.le_of_lt hlt_ed)
      hdk2 hm_ed hpa_sub hsa_sub hbud
    have ⟨hfuel', hle'⟩ :
        rest_e'.length - (rest_ep0.length - len_ep.toNat) ≤ fuel ∧ rest_e'.length ≤ rest_ep0.length := by
      clear hm_ed hm_ed' hmf hloop_eq hloop' hbud hbud' ih herr85c hdk2 hdv0 hp_need hs_need hcan_ed hcan_ed'
      exact ⟨by omega, by omega⟩
    have hep_fold : (OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full sendOpt ∗
        EpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2f8#64) .full ed') ⊢
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full ⟨sendOpt, some ed'⟩ := by
      unfold ChainEpochPBOwn
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
      exact pure_sepConj_intro_left hb2c0 Entails.rfl
    sep_rw [hep_fold]
    conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ok]
    sym_steps to 0x3e4; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm)
      (ih ⟨sendOpt, some ed'⟩ rest_e' pa' sa' rbNext hfuel' hle'
        (decodeCore_step hc_ret rbNext) rfl rfl rfl hloop' hbud')

private theorem ep_skip3d0 (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f rest_ep0 : List (BitVec 8))
    (len_ep limit_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hrf_lt_bs : rest_f.length < bs.length)
    (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hr0_lt : rest_ep0.length < rest_f.length)
    (hlen_le : len_ep.toNat ≤ rest_ep0.length)
    (herr85c : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0)
    (fuel : Nat) (ih : EpIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0 fuel)
    (curEp : ChainEpochPB) (cur_ep rest_e : List (BitVec 8))
    (keyVal : BitVec 64) (wt_e : WireType) (pa_ep sa_ep : Nat) (rb3d0 : MachineRegs)
    (hfuel : cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1 ≤ fuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length)
    (ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32) (ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32)
    (htr_wt : (keyVal &&& 7#64).truncate 8 = wt_e.toU32.truncate 8)
    (hdk : decodeKey cur_ep = .ok (((keyVal.truncate 32) >>> 3, wt_e), rest_e))
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep)
    (hc3d0 : DecodeStateCoreRegs rb0 rb3d0 sretPtr)
    (hx0_3d0 : rb3d0.x0 = keyVal &&& 7#64)
    (hx1_3d0 : rb3d0.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx20_3d0 : rb3d0.x20 = limit_ch)
    (hx25_3d0 : rb3d0.x25 = BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat))
    (hx27_3d0 : rb3d0.x27 = (rb0.sp - 0x580#64) + 0x2c0#64) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x3d0#64)
      (ctx ∗ regsOwn rb3d0 ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_e ∗
        ptsTo dataPtr dq bs ∗
        ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full curEp ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa_ep sa_ep ∗ R_ch)
      post := by
  have hlin : mode = .linear := epLoopBudgetU_lin_of_skip hgt hdk ht1_ne ht2_ne hbud
  subst hlin
  rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
  have _hcode := deps.h_code_ds; have hv3d8 := veneerAt_of_all deps.h_ven_ds (off := 0x3d8)
  have hsp_al := (ds_sp_bounds hsp0 hsp_bound).1
  have hfp := fp_sub_offsets rb0.sp
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hslack_p : physAvail - deps.physNeedU bs + deps.codec.stepPhys * rest_e.length +
      3 * deps.codec.stepPhys + 6 * deps.codec.errPhys ≤ pa_ep := by
    have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hphys_in (Nat.le_refl _)
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys] at h0 hpa_ep ⊢
    have h1 : (rest_ep0.length - cur_ep.length) + rest_e.length + 3 ≤ rest_f.length + 1 := by omega
    have h2 := Nat.mul_le_mul_left deps.codec.stepPhys h1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3] at h2
    have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ deps.growEpochPhys)); omega
  have hslack_s : slotsAvail - deps.slotsNeedU bs + deps.codec.stepSlots * rest_e.length +
      3 * deps.codec.stepSlots + 6 * deps.codec.errSlots ≤ sa_ep := by
    have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hslots_in (Nat.le_refl _)
    dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots] at h0 hsa_ep ⊢
    have h1 : (rest_ep0.length - cur_ep.length) + rest_e.length + 3 ≤ rest_f.length + 1 := by omega
    have h2 := Nat.mul_le_mul_left deps.codec.stepSlots h1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 3] at h2
    have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ deps.growEpochSlots)); omega
  have htr_tag := w_lsr3_trunc_eq keyVal
  have hsk_p : deps.codec.skipPhys ≤ pa_ep := by omega
  have hsk_s : deps.codec.skipSlots ≤ sa_ep := by omega
  have hneed_sk : deps.codec.skipStack ≤ deps.calleeStackU := by omega
  have hre_max : rest_e.length ≤ deps.codec.maxWireLen := by omega
  conv in regsOwn _ => rw [regs_ds_norm hc3d0, hx0_3d0, hx1_3d0, hx25_3d0, hx27_3d0, hx20_3d0]
  sym_steps to 0x3d8; rw [hfp.1]
  sym_call (sub_skip_field_u_ok deps.codec rfl wt_e ((keyVal.truncate 32) >>> 3) 98
    ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr dq bs rest_e pa_ep sa_ep hre_max)
  have hc_ret := decodeCore_of_call hc3d0 hcs
  rcases hsk : skipField wt_e ((keyVal.truncate 32) >>> 3) rest_e 98 with esk | rest_e'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0),
            prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 3),
            chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
    sym_open_inv as ⟨hbox_ne⟩
    have hmf : ChainEpochPB.mergeField curEp ((keyVal.truncate 32) >>> 3) wt_e rest_e 98 = .error esk := by
      simp only [ChainEpochPB.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
    have hp2 : 2 * prostErrStepPhys ≤ pa' := by omega
    have hs2 : 2 * prostErrStepSlots ≤ sa' := by omega
    have hpa_rem : physAvail - deps.physNeedU bs ≤ pa' - 2 * prostErrStepPhys := by omega
    have hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa' - 2 * prostErrStepSlots := by omega
    conv in regsOwn _ => rw [regs_ds_norm hc_ret]
    sym_steps to 0x3e0; sym_branch hcbnz
    · sym_bind_regs rb798
      exact Reaches.mono_pre (by sep_perm)
        (ep_drop798 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh curEp
          pa' sa' rb0 rb798 rfl hsp0 hsp_bound (decodeCore_step hc_ret rb798)
          hp2 hs2 hpa_rem hsa_rem (herr85c em hem))
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf : ChainEpochPB.mergeField curEp ((keyVal.truncate 32) >>> 3) wt_e rest_e 98 = .ok (curEp, rest_e') := by
      simp only [ChainEpochPB.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ↓reduceIte, Bind.bind, Except.bind, hsk]
    have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainEpochPB_mergeField hgt hdk hmf hloop_eq
    have hpa_next : physAvail - deps.topStepPhys * (bs.length - (rest_f.length + 1)) -
        deps.codec.stepPhys * (rest_ep0.length - rest_e'.length) ≤ pa_ep := by
      have := Nat.mul_le_mul_left deps.codec.stepPhys (show rest_ep0.length - cur_ep.length ≤ rest_ep0.length - rest_e'.length by omega)
      omega
    have hsa_next : slotsAvail - deps.topStepSlots * (bs.length - (rest_f.length + 1)) -
        deps.codec.stepSlots * (rest_ep0.length - rest_e'.length) ≤ sa_ep := by
      have := Nat.mul_le_mul_left deps.codec.stepSlots (show rest_ep0.length - cur_ep.length ≤ rest_ep0.length - rest_e'.length by omega)
      omega
    have hfuel' : rest_e'.length - (rest_ep0.length - len_ep.toNat) ≤ fuel := by omega
    have hle' : rest_e'.length ≤ rest_ep0.length := by omega
    conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_sk]
    sym_steps to 0x3e4; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm)
      (ih curEp rest_e' pa_ep sa_ep rbNext hfuel' hle'
        (decodeCore_step hc_ret rbNext) rfl rfl rfl hloop' ⟨hphys_in, hslots_in, hpa_next, hsa_next⟩)

theorem ep_dispatch (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f rest_ep0 : List (BitVec 8))
    (len_ep limit_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hrf_lt_bs : rest_f.length < bs.length)
    (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0))
    (hr0_lt : rest_ep0.length < rest_f.length)
    (hlen_le : len_ep.toNat ≤ rest_ep0.length)
    (herr85c : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0)
    (fuel : Nat) (ih : EpIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0 fuel)
    (curEp : ChainEpochPB) (cur_ep rest_e : List (BitVec 8)) (keyVal : BitVec 64) (wt_e : WireType)
    (pa_ep sa_ep : Nat) (rb : MachineRegs)
    (hfuel : cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1 ≤ fuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length)
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length)
    (hwt_tr8 : wt_e.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ep = .ok (((keyVal.truncate 32) >>> 3, wt_e), rest_e))
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx20 : rb.x20 = limit_ch)
    (hx25 : rb.x25 = BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat))
    (hx27 : rb.x27 = (rb0.sp - 0x580#64) + 0x2c0#64)
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x418#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_e ∗
        ptsTo dataPtr dq bs ∗
        ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full curEp ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa_ep sa_ep ∗ R_ch)
      post := by
  have _hcode := deps.h_code_ds
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hb2f8 := hsp_b.2.2.2.2.2.2.2.2.2.1
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0, hx1, hx25, hx27, hx20]
  sym_steps to 0x41c; sym_branch htag1
  · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    rw [ht1] at hdk; rcases curEp with ⟨sendOpt, recvOpt⟩
    dsimp only [ChainEpochPBOwn]; sym_open_inv as ⟨_⟩
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
    rcases sendOpt with _ | sendPb
    · conv in OptEpochDirectionPBOwn _ ((rb0.sp - 0x580#64) + 0x2c0#64) _ none => dsimp only [OptEpochDirectionPBOwn]
      sym_open_inv [ptsToU64] as ⟨tail, hb56, htail⟩
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl]
      sym_steps to 0x474
      have hback_u64 : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 vecNoneNicheWord) =
          ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full vecNoneNicheWord := rfl
      rw [hback_u64]
      refine reaches_optEpochDirection_none_prep ((rb0.sp - 0x580#64) + 0x2c0#64) hb56 htail
        (by rw [BitVec.add_assoc, show (0x2c0#64 + 8#64 : BitVec 64) = 0x2c8#64 from rfl]; sep_frame; exact Entails.rfl)
        fun pad hpad => ?_
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x10#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x2e8#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x2f0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x34#64 = (rb0.sp - 0x580#64) + 0x2f4#64 by rw [BitVec.add_assoc]; rfl]
      sym_steps to 0x494; sym_bind_regs rb494
      have hed := epochDirectionFlex_default_of_writes (mode == .canon) block ((rb0.sp - 0x580#64) + 0x2c0#64) hb56 hpad
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x10#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x2e8#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x2f0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x34#64 = (rb0.sp - 0x580#64) + 0x2f4#64 by rw [BitVec.add_assoc]; rfl] at hed
      sep_rw [hed]
      exact Reaches.mono_pre (by sep_perm)
        (ep_send_merge494 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0
          hsp0 hsp_bound hbs_max hrf_lt_bs hdv0 hr0_lt hlen_le herr85c fuel ih none recvOpt default cur_ep rest_e keyVal wt_e pa_ep sa_ep rb494
          rfl hfuel hcur_le hgt hlt_dv hwt_tr8.symm hdk hloop_eq hbud
          (decodeCore_step hcore rb494) rfl rfl rfl rfl)
    · have hlin : mode = .linear := by
        cases mode with
        | linear => rfl
        | canon =>
          have h0 := (epLoopBudgetU_ed_step (isSend := true) rfl hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk hbud).2.2 rfl
          cases h0.1
      subst hlin
      conv in OptEpochDirectionPBOwn _ ((rb0.sp - 0x580#64) + 0x2c0#64) _ (some sendPb) => dsimp only [OptEpochDirectionPBOwn]
      sep_rw [epochDirection_expose_cap block ((rb0.sp - 0x580#64) + 0x2c0#64) sendPb]
      sym_open_inv as ⟨cap1, R_ed, hcap1, hback_ed⟩
      sym_steps to 0x470; sym_branch hcmn_ne
      · sym_bind_regs rb494; sep_rw [hback_ed]
        rw [← epochDirFlexOwn_false block ((rb0.sp - 0x580#64) + 0x2c0#64) sendPb]
        exact Reaches.mono_pre (by sep_perm)
          (ep_send_merge494 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0
            hsp0 hsp_bound hbs_max hrf_lt_bs hdv0 hr0_lt hlen_le herr85c fuel ih (some sendPb) recvOpt sendPb cur_ep rest_e keyVal wt_e pa_ep sa_ep rb494
            rfl hfuel hcur_le hgt hlt_dv hwt_tr8.symm hdk hloop_eq hbud
            (decodeCore_step hcore rb494) rfl rfl rfl rfl)
      · exfalso; exact cap_add_one_ne_zero hcap1 (by simpa using hcmn_ne)
  · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
    sym_steps to 0x424; sym_branch htag2_ne
    · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
      sym_bind_regs rb3d0
      exact Reaches.mono_pre (by sep_perm)
        (ep_skip3d0 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0
          hsp0 hsp_bound hbs_max hrf_lt_bs hdv0 hr0_lt hlen_le herr85c fuel ih curEp cur_ep rest_e keyVal wt_e pa_ep sa_ep rb3d0
          hfuel hcur_le hgt hlt_dv ht1_ne ht2_ne hwt_tr8.symm hdk hloop_eq hbud
          (decodeCore_step hcore rb3d0) rfl rfl rfl rfl rfl)
    · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2_ne
      rw [ht2] at hdk; rcases curEp with ⟨sendOpt, recvOpt⟩
      dsimp only [ChainEpochPBOwn]; sym_open_inv as ⟨_⟩
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
      rcases recvOpt with _ | recvPb
      · conv in OptEpochDirectionPBOwn _ ((rb0.sp - 0x580#64) + 0x2f8#64) _ none => dsimp only [OptEpochDirectionPBOwn]
        sym_open_inv [ptsToU64] as ⟨tail, _, htail⟩
        rw [show ((rb0.sp - 0x580#64) + 0x2f8#64) + 8#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl]
        sym_steps to 0x434
        have hback_u64 : ptsTo ((rb0.sp - 0x580#64) + 0x2f8#64) .full (leBytes64 vecNoneNicheWord) =
            ptsToU64 ((rb0.sp - 0x580#64) + 0x2f8#64) .full vecNoneNicheWord := rfl
        rw [hback_u64]
        refine reaches_optEpochDirection_none_prep ((rb0.sp - 0x580#64) + 0x2f8#64) hb2f8 htail
          (by rw [BitVec.add_assoc, show (0x2f8#64 + 8#64 : BitVec 64) = 0x300#64 from rfl]; sep_frame; exact Entails.rfl)
          fun pad hpad => ?_
        rw [show ((rb0.sp - 0x580#64) + 0x2f8#64) + 8#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x10#64 = ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x48#64 by
              rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x318#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x320#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x328#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x34#64 = (rb0.sp - 0x580#64) + 0x32c#64 by rw [BitVec.add_assoc]; rfl]
        sym_steps to 0x454; sym_bind_regs rb454
        have hed := epochDirectionFlex_default_of_writes (mode == .canon) block ((rb0.sp - 0x580#64) + 0x2f8#64) hb2f8 hpad
        rw [show ((rb0.sp - 0x580#64) + 0x2f8#64) + 8#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x10#64 = ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x48#64 by
              rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x318#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x320#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x328#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x34#64 = (rb0.sp - 0x580#64) + 0x32c#64 by rw [BitVec.add_assoc]; rfl] at hed
        sep_rw [hed]
        exact Reaches.mono_pre (by sep_perm)
          (ep_recv_merge454 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0
            hsp0 hsp_bound hbs_max hrf_lt_bs hdv0 hr0_lt hlen_le herr85c fuel ih sendOpt none default cur_ep rest_e keyVal wt_e pa_ep sa_ep rb454
            rfl hfuel hcur_le hgt hlt_dv hwt_tr8.symm hdk hloop_eq hbud
            (decodeCore_step hcore rb454) rfl rfl rfl rfl)
      · have hlin : mode = .linear := by
          cases mode with
          | linear => rfl
          | canon =>
            have h0 := (epLoopBudgetU_ed_step (isSend := false) rfl hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk hbud).2.2 rfl
            cases h0.1
        subst hlin
        conv in OptEpochDirectionPBOwn _ ((rb0.sp - 0x580#64) + 0x2f8#64) _ (some recvPb) => dsimp only [OptEpochDirectionPBOwn]
        sep_rw [epochDirection_expose_cap block ((rb0.sp - 0x580#64) + 0x2f8#64) recvPb]
        sym_open_inv as ⟨cap1, R_ed, hcap1, hback_ed⟩
        sym_steps to 0x430; sym_branch hcmn_ne
        · sym_bind_regs rb454; sep_rw [hback_ed]
          rw [← epochDirFlexOwn_false block ((rb0.sp - 0x580#64) + 0x2f8#64) recvPb]
          exact Reaches.mono_pre (by sep_perm)
            (ep_recv_merge454 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0
              hsp0 hsp_bound hbs_max hrf_lt_bs hdv0 hr0_lt hlen_le herr85c fuel ih sendOpt (some recvPb) recvPb cur_ep rest_e keyVal wt_e pa_ep sa_ep rb454
              rfl hfuel hcur_le hgt hlt_dv hwt_tr8.symm hdk hloop_eq hbud
              (decodeCore_step hcore rb454) rfl rfl rfl rfl)
        · exfalso; exact cap_add_one_ne_zero hcap1 (by simpa using hcmn_ne)

end ChainEpochDispatch

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochStep
