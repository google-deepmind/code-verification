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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Inlined `ChainPB::merge` Sub-Call Leaves (`ProtoDecodeStateChainLeaves`)

Proves `0-sorry` unified sub-call leaf theorems (`ch_skip35c`, `ch_tag4_344`, `ch_tag6_30c`) and
defines `ChIH` for inlined `ChainPB::merge` at `depth = 99` inside
`_RNvCs9vWyNfiRYgx_4spqr12decode_state`, for `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainLeaves

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU32 ptsToUninit regsOwn
  sepConj_assoc sepConj_comm pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ChainPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType
  decodeVarint decodeKey skipField mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (OptChainParamsPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom
  ChainParamsPBOwn skipField_suffix mergeBytes_suffix mergeMessage_suffix
  ProstSubCursorOwn prostDecodeErrOwn_mono prostErrStepPhys prostErrStepSlots
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (w_lsr3_trunc_eq err_ptr_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf (merge_chain_params_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode msgPhysNeedU msgSlotsNeedU
  bytesCostP bytesCostS MaybeZeroCapByteVecOwn
  sub_skip_field_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chainParamsStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (regs_ds_norm decodeCore_step
  fp_sub_offsets ds_sp_bounds top_linear_slack top_linear_advance
  ChainFlexOwn chainFlexOwn_to_own ChLoopBudgetU
  chLoopBudgetU_lin_of_skip chLoopBudgetU_lin_of_field_err
  chLoopBudgetU_bytes_step chLoopBudgetU_bytes_advance
  chLoopBudgetU_params_step chLoopBudgetU_params_advance)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop (decodeCore_of_call ChainErr85cAt)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush (mergeMessage_err_of_field
  mergeLoopBin_step_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainFrame (protoPrefixStep_chainPB_mergeField
  chainFlex_lens_nextRoot)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainBase (ch_err_b10 ch_err_b34)

section ChainLeaves

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (R_ch : SepProp) (post : BitVec 64 → SepProp)

abbrev ChIH (paBase saBase : Nat) (curCh0 : ChainPB) (rest_ch0 : List (BitVec 8))
    (len_ch : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (fr : Bool) (curCh : ChainPB) (cur_ch : List (BitVec 8)) (pa_ch sa_ch : Nat) (rb : MachineRegs),
    cur_ch.length - (rest_ch0.length - len_ch.toNat) ≤ fuel →
    cur_ch.length ≤ rest_ch0.length →
    curCh.links.length + cur_ch.length ≤ deps.maxEpochCap →
    DecodeStateCoreRegs rb0 rb sretPtr →
    rb.x20 = BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat) →
    rb.x25 = 8#64 →
    mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        curCh0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99 →
    ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x204#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs cur_ch ∗
        ptsTo dataPtr dq bs ∗
        ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa_ch sa_ch ∗ R_ch)
      post

theorem ch_skip35c (paBase saBase : Nat) (curCh0 : ChainPB) (bs_ch rest_ch0 : List (BitVec 8))
    (len_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hdv0 : decodeVarint bs_ch = .ok (len_ch, rest_ch0))
    (hr0_le_bs : rest_ch0.length ≤ bs.length) (hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (herr85c : ∀ chErr e, mergeMessage ChainPB.mergeField .lengthDelimited curCh0 bs_ch 100 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post chErr rb0)
    (fuel : Nat) (ih : ChIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 rest_ch0 len_ch rb0 fuel)
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (pa_ch sa_ch : Nat) (rb : MachineRegs)
    (hfuel : cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1 ≤ fuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length)
    (hlinks_cap : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length) (hlt_dv : rest_f.length < cur_ch.length)
    (ht_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 ∧ (keyVal.truncate 32) >>> 3 ≠ 2#32 ∧
      (keyVal.truncate 32) >>> 3 ≠ 3#32 ∧ (keyVal.truncate 32) >>> 3 ≠ 4#32 ∧
      (keyVal.truncate 32) >>> 3 ≠ 5#32 ∧ (keyVal.truncate 32) >>> 3 ≠ 6#32)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ch = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest_f))
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx20 : rb.x20 = BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) (hx25 : rb.x25 = 8#64)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        curCh0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f ∗
        ptsTo dataPtr dq bs ∗ ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ heap pa_ch sa_ch ∗ R_ch) post := by
  have hlin : mode = .linear := chLoopBudgetU_lin_of_skip hgt hdk ht_ne hbud
  subst hlin
  rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
  have _hcode := deps.h_code_ds; have hv364 := veneerAt_of_all deps.h_ven_ds (off := 0x364)
  have hsp_al := (ds_sp_bounds hsp0 hsp_bound).1; have hfp := fp_sub_offsets rb0.sp
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hstp_b := deps.codec.stepPhys_bounds; have hsts_b := deps.codec.stepSlots_bounds
  have htr_wt := hwt_tr8.symm; have htr_tag := w_lsr3_trunc_eq keyVal
  have hslack_p : physAvail - deps.physNeedU bs + deps.topStepPhys * cur_ch.length + 6 * deps.codec.errPhys ≤ pa_ch :=
    top_linear_slack (sLen := cur_ch.length) (by clear hloop_eq ih herr85c hdk hdv0; omega) hphys_in hpa_ch
  have hslack_s : slotsAvail - deps.slotsNeedU bs + deps.topStepSlots * cur_ch.length + 6 * deps.codec.errSlots ≤ sa_ch :=
    top_linear_slack (sLen := cur_ch.length) (by clear hloop_eq ih herr85c hdk hdv0; omega) hslots_in hsa_ch
  have hts_p : deps.codec.stepPhys ≤ deps.topStepPhys * cur_ch.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left deps.topStepPhys (show 1 ≤ cur_ch.length by clear hloop_eq ih herr85c hdk hdv0; omega)))
  have hts_s : deps.codec.stepSlots ≤ deps.topStepSlots * cur_ch.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left deps.topStepSlots (show 1 ≤ cur_ch.length by clear hloop_eq ih herr85c hdk hdv0; omega)))
  have ⟨hsk_p, hsk_s, hneed_sk, hrf_max⟩ :
      deps.codec.skipPhys ≤ pa_ch ∧ deps.codec.skipSlots ≤ sa_ch ∧
      deps.codec.skipStack ≤ deps.calleeStackU ∧ rest_f.length ≤ deps.codec.maxWireLen := by
    clear hloop_eq ih herr85c hdk hdv0; exact ⟨by omega, by omega, by omega, by omega⟩
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0, hx1, hx20, hx25]
  sym_steps to 0x364; rw [hfp.1]
  sym_call (sub_skip_field_u_ok deps.codec rfl wt_f ((keyVal.truncate 32) >>> 3) 99
    ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr dq bs rest_f pa_ch sa_ch hrf_max)
  have hc_ret := decodeCore_of_call hcore hcs
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩ := ht_ne
  rcases hsk : skipField wt_f ((keyVal.truncate 32) >>> 3) rest_f 99 with esk | rest_f'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0),
            prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 4),
            chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
    sym_open_inv as ⟨hbox_ne⟩
    have hmf : ChainPB.mergeField curCh ((keyVal.truncate 32) >>> 3) wt_f rest_f 99 = .error esk := by
      simp only [ChainPB.mergeField, beq_iff_eq, hn1, hn2, hn3, hn4, hn5, hn6, ↓reduceIte, Bind.bind, Except.bind, hsk]
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
    have ⟨hp1, hs1, hpa_rem, hsa_rem⟩ :
        prostErrStepPhys ≤ pa' ∧ prostErrStepSlots ≤ sa' ∧
        physAvail - deps.physNeedU bs ≤ pa' - prostErrStepPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ sa' - prostErrStepSlots := by
      clear hsk hmf hem hloop_eq ih herr85c hdk hdv0; exact ⟨by omega, by omega, by omega, by omega⟩
    conv in regsOwn _ => rw [regs_ds_norm hc_ret]
    sym_steps to 0x36c; sym_branch hcbz
    · exfalso; exact hbox_ne (by simpa using hcbz)
    · sym_steps to 0x85c; sym_bind_regs rb85c
      exact Reaches.mono_pre (by sep_perm)
        (herr85c curCh em hem rfl pa' sa' rb85c (decodeCore_step hc_ret rb85c) hp1 hs1 hpa_rem hsa_rem)
  · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
    have hmf : ChainPB.mergeField curCh ((keyVal.truncate 32) >>> 3) wt_f rest_f 99 = .ok (curCh, rest_f') := by
      simp only [ChainPB.mergeField, beq_iff_eq, hn1, hn2, hn3, hn4, hn5, hn6, ↓reduceIte, Bind.bind, Except.bind, hsk]
    have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
    have ⟨hpa', hsa', hf1, hf2, hf3⟩ :
        physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa_ch ∧
        slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa_ch ∧
        rest_f'.length - (rest_ch0.length - len_ch.toNat) ≤ fuel ∧
        rest_f'.length ≤ rest_ch0.length ∧
        curCh.links.length + rest_f'.length ≤ deps.maxEpochCap := by
      clear hsk hmf hloop_eq hloop' ih herr85c hdk hdv0
      exact ⟨top_linear_advance (by omega) (by omega) (cost := 0) (by omega) hpa_ch (by omega),
        top_linear_advance (by omega) (by omega) (cost := 0) (by omega) hsa_ch (by omega),
        by omega, by omega, by omega⟩
    conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_sk]
    sym_steps to 0x204; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm)
      (ih fr curCh rest_f' pa_ch sa_ch rbNext hf1 hf2 hf3
        (decodeCore_step hc_ret rbNext) rfl rfl hloop' ⟨hphys_in, hslots_in, hpa', hsa'⟩)

theorem ch_tag4_344 (paBase saBase : Nat) (curCh0 : ChainPB) (bs_ch rest_ch0 : List (BitVec 8))
    (len_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hdv0 : decodeVarint bs_ch = .ok (len_ch, rest_ch0))
    (hr0_le_bs : rest_ch0.length ≤ bs.length) (hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (herr85c : ∀ chErr e, mergeMessage ChainPB.mergeField .lengthDelimited curCh0 bs_ch 100 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post chErr rb0)
    (fuel : Nat) (ih : ChIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 rest_ch0 len_ch rb0 fuel)
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (pa_ch sa_ch : Nat) (rb : MachineRegs)
    (hfuel : cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1 ≤ fuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length)
    (hlinks_cap : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length) (hlt_dv : rest_f.length < cur_ch.length)
    (htr_wt : (keyVal &&& 7#64).truncate 8 = wt_f.toU32.truncate 8)
    (hdk4 : decodeKey cur_ch = .ok ((4#32, wt_f), rest_f))
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) (hx25 : rb.x25 = 8#64)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        curCh0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x344#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f ∗
        ptsTo dataPtr dq bs ∗ ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ heap pa_ch sa_ch ∗ R_ch) post := by
  have _hcode := deps.h_code_ds; have hv34c := veneerAt_of_all deps.h_ven_ds (off := 0x34c)
  have hsp_al := (ds_sp_bounds hsp0 hsp_bound).1; have hfp := fp_sub_offsets rb0.sp
  have hneed_b : deps.codec.bytesStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.2.1
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  have ⟨hb_p, hb_s, hcan_b⟩ := chLoopBudgetU_bytes_step (by omega) hgt hdk4 hbud
  sep_rw [chainFlex_lens_nextRoot (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
  sym_open_inv as ⟨R_f, hset_nr⟩
  rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x1a8#64 by rw [BitVec.add_assoc]; rfl]
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0, hx20, hx25]
  sym_steps to 0x34c; rw [hfp.1]
  sym_call (sub_bytes_merge_u_ok deps.codec fr wt_f ((rb0.sp - 0x580#64) + 0x1a8#64)
    ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
    dataPtr dq curCh.nextRoot bs rest_f pa_ch sa_ch hrf_max hcan_b)
  have hc_ret := decodeCore_of_call hcore hcs
  rcases hmb : mergeBytes wt_f rest_f with emb | ⟨newBs, rest_f'⟩
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    have hmf : ChainPB.mergeField curCh 4#32 wt_f rest_f 99 = .error emb := by
      simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind]
    have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk4 hmf hbud
    subst hlin
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hstp_b := deps.codec.stepPhys_bounds; have hsts_b := deps.codec.stepSlots_bounds
    have hslack_p : physAvail - deps.physNeedU bs + deps.topStepPhys * cur_ch.length + 6 * deps.codec.errPhys ≤ pa_ch :=
      top_linear_slack (sLen := cur_ch.length) (by clear hmb hmf hloop_eq ih herr85c hdk4 hdv0; omega) hphys_in hpa_ch
    have hslack_s : slotsAvail - deps.slotsNeedU bs + deps.topStepSlots * cur_ch.length + 6 * deps.codec.errSlots ≤ sa_ch :=
      top_linear_slack (sLen := cur_ch.length) (by clear hmb hmf hloop_eq ih herr85c hdk4 hdv0; omega) hslots_in hsa_ch
    have h1_p : deps.codec.stepPhys ≤ deps.topStepPhys * cur_ch.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left deps.topStepPhys (show 1 ≤ cur_ch.length by clear hmb hmf hloop_eq ih herr85c hdk4 hdv0; omega)))
    have h1_s : deps.codec.stepSlots ≤ deps.topStepSlots * cur_ch.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left deps.topStepSlots (show 1 ≤ cur_ch.length by clear hmb hmf hloop_eq ih herr85c hdk4 hdv0; omega)))
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0),
            prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 0 ≤ 3)]
    sym_open_inv as ⟨hbox_ne⟩
    have hback_nr : (LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn block ((rb0.sp - 0x580#64) + 0x1a8#64) .full curCh.nextRoot ∗ R_f) ⊢
        ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh := by
      have h := hset_nr false curCh.nextRoot
      rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x1a8#64 by rw [BitVec.add_assoc]; rfl] at h
      exact Entails.trans h (chainFlexOwn_to_own false false block ((rb0.sp - 0x580#64) + 0x190#64) curCh)
    sep_rw [hback_nr]
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk4 hmf hloop_eq
    have ⟨hp2, hs2, hpa_rem, hsa_rem⟩ :
        2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' ∧
        physAvail - deps.physNeedU bs ≤ pa' - 2 * prostErrStepPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ sa' - 2 * prostErrStepSlots := by
      clear hmb hmf hem hloop_eq ih herr85c hdk4 hdv0 hset_nr hback_nr; exact ⟨by omega, by omega, by omega, by omega⟩
    conv in regsOwn _ => rw [regs_ds_norm hc_ret]
    sym_branch hcbnz
    · sym_bind_regs rbb10
      exact Reaches.mono_pre (by sep_perm)
        (ch_err_b10 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb_ret.x0
          pa' sa' rb0 rbb10 rfl hsp0 hsp_bound (decodeCore_step hc_ret rbb10) rfl hp2 hs2 hpa_rem hsa_rem
          (herr85c curCh em hem))
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
    have hset_new := hset_nr false newBs
    simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte] at hset_new
    rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x1a8#64 by rw [BitVec.add_assoc]; rfl] at hset_new
    sep_rw [hset_new]
    have hmf : ChainPB.mergeField curCh 4#32 wt_f rest_f 99 = .ok ({ curCh with nextRoot := newBs }, rest_f') := by
      simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind]
    have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk4 hmf hloop_eq
    have hbud' := chLoopBudgetU_bytes_advance (by omega) hgt (by omega) hdk4 hmb hpa_sub hsa_sub hbud
    have ⟨hf1, hf2, hf3⟩ :
        rest_f'.length - (rest_ch0.length - len_ch.toNat) ≤ fuel ∧
        rest_f'.length ≤ rest_ch0.length ∧
        ({ curCh with nextRoot := newBs } : ChainPB).links.length + rest_f'.length ≤ deps.maxEpochCap := by
      clear hmb hmf hloop_eq hloop' ih herr85c hdk4 hdv0 hset_nr hset_new hbud hbud'
      exact ⟨by omega, by omega, by dsimp only; omega⟩
    conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ok]
    sym_steps to 0x204; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm)
      (ih false { curCh with nextRoot := newBs } rest_f' pa' sa' rbNext hf1 hf2 hf3
        (decodeCore_step hc_ret rbNext) rfl rfl hloop' hbud')

set_option maxHeartbeats 400000 in
theorem ch_tag6_30c (paBase saBase : Nat) (curCh0 : ChainPB) (bs_ch rest_ch0 : List (BitVec 8))
    (len_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hdv0 : decodeVarint bs_ch = .ok (len_ch, rest_ch0))
    (hr0_le_bs : rest_ch0.length ≤ bs.length) (hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (herr85c : ∀ chErr e, mergeMessage ChainPB.mergeField .lengthDelimited curCh0 bs_ch 100 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post chErr rb0)
    (fuel : Nat) (ih : ChIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 rest_ch0 len_ch rb0 fuel)
    (fr : Bool) (curCh : ChainPB) (cp0 : ChainParamsPB) (R_f : SepProp)
    (hset_cp : ∀ cpOpt, (OptChainParamsPBOwn (((rb0.sp - 0x580#64) + 0x190#64) + 0x40#64) .full cpOpt ∗ R_f) ⊢
      ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) { curCh with params := cpOpt })
    (cur_ch rest_f : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (pa_ch sa_ch : Nat) (rb30c : MachineRegs)
    (hcp0 : cp0 = curCh.params.getD default)
    (hfuel : cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1 ≤ fuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length)
    (hlinks_cap : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length) (hlt_dv : rest_f.length < cur_ch.length)
    (htr_wt : (keyVal &&& 7#64).truncate 8 = wt_f.toU32.truncate 8)
    (hdk6 : decodeKey cur_ch = .ok ((6#32, wt_f), rest_f))
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        curCh0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch)
    (hc30c : DecodeStateCoreRegs rb0 rb30c sretPtr) (hx0_30c : rb30c.x0 = keyVal &&& 7#64)
    (hx20_30c : rb30c.x20 = BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) (hx25_30c : rb30c.x25 = 8#64) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x30c#64)
      (ptsToU32 ((rb0.sp - 0x580#64) + 0x1d0#64) .full 1#32 ∗
       ChainParamsPBOwn block ((rb0.sp - 0x580#64) + 0x1d4#64) .full cp0 ∗
       R_f ∗ ctx ∗ regsOwn rb30c ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
       ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f ∗
       ptsTo dataPtr dq bs ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ heap pa_ch sa_ch ∗ R_ch) post := by
  have _hcode := deps.h_code_ds; have hv314 := veneerAt_of_all deps.h_ven_ds (off := 0x314)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb1d0 := hsp_b.2.2.2.2.2.2.1; have hfp := fp_sub_offsets rb0.sp
  have hneed_cp : deps.codec.stackNeedU 0 5136 ≤ deps.calleeStackU := deps.calleeStackU_bounds.1
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  have ⟨hp_need, hs_need, hcan_cp⟩ := chLoopBudgetU_params_step hcp0 (by omega) hgt hlt_dv hdk6 hbud
  conv in regsOwn _ => rw [regs_ds_norm hc30c, hx0_30c, hx20_30c, hx25_30c]
  sym_steps to 0x314; rw [hfp.1]
  sym_call (sub_message_merge_u_ok (merge_chain_params_unified_atom_ok deps.codec
    ((rb0.sp - 0x580#64) + 0x1d4#64) ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
    (dataPtr + BitVec.ofNat 64 (bs.length - rest_f.length)) dq cp0 rest_f pa_ch sa_ch wt_f hrf_max
    (fun hm => (hcan_cp hm).2) deps.h_code_cp deps.h_ven_cp))
  have hc_ret := decodeCore_of_call hc30c hcs
  have hfold_opt : ∀ cpRes : ChainParamsPB,
      (ptsToU32 ((rb0.sp - 0x580#64) + 0x1d0#64) .full 1#32 ∗
       ChainParamsPBOwn block ((rb0.sp - 0x580#64) + 0x1d4#64) .full cpRes ∗ R_f) ⊢
      ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) { curCh with params := some cpRes } := fun cpRes => by
    have h1 : (ptsToU32 ((rb0.sp - 0x580#64) + 0x1d0#64) .full 1#32 ∗
        ChainParamsPBOwn block ((rb0.sp - 0x580#64) + 0x1d4#64) .full cpRes) ⊢
        OptChainParamsPBOwn ((rb0.sp - 0x580#64) + 0x1d0#64) .full (some cpRes) := by
      unfold ChainParamsPBOwn OptChainParamsPBOwn
      rw [sepConj_comm (ptsToU32 _ _ _)]; simp only [sepConj_assoc]
      apply pure_sepConj_elim_left; intro _
      rw [show ((rb0.sp - 0x580#64) + 0x1d0#64) + 4#64 = (rb0.sp - 0x580#64) + 0x1d4#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x1d0#64) + 8#64 = ((rb0.sp - 0x580#64) + 0x1d4#64) + 4#64 by
            rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
      exact pure_sepConj_intro_left hb1d0 (by sep_perm)
    have h2 := hset_cp (some cpRes)
    rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x40#64 = (rb0.sp - 0x580#64) + 0x1d0#64 by rw [BitVec.add_assoc]; rfl] at h2
    exact Entails.trans (by sep_perm) (Entails.trans (Carbon.sepConj_mono_left _ h1) h2)
  rcases hm_cp : mergeMessage ChainParamsPB.mergeField wt_f cp0 rest_f 99 with e_cp | ⟨cp', rest_f'⟩
  · dsimp only; sym_open_inv as ⟨cpErr, pa', sa', hpa_sub, hsa_sub⟩
    have hm_cp' := hm_cp; rw [hcp0] at hm_cp'
    have hmf : ChainPB.mergeField curCh 6#32 wt_f rest_f 99 = .error e_cp := by
      simp only [ChainPB.mergeField, show (6#32 == 1#32) = false by decide,
        show (6#32 == 2#32) = false by decide, show (6#32 == 3#32) = false by decide,
        show (6#32 == 4#32) = false by decide, show (6#32 == 5#32) = false by decide,
        show (6#32 == 6#32) = true by decide, ↓reduceIte, Bool.false_eq_true,
        mergeOptMessage_err hm_cp', Bind.bind, Except.bind]
    have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk6 hmf hbud
    subst hlin
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hslack_p : physAvail - deps.physNeedU bs + deps.topStepPhys * cur_ch.length + 6 * deps.codec.errPhys ≤ pa_ch :=
      top_linear_slack (sLen := cur_ch.length) (by clear hm_cp hm_cp' hmf hloop_eq ih herr85c hdk6 hdv0 hset_cp hfold_opt; omega) hphys_in hpa_ch
    have hslack_s : slotsAvail - deps.slotsNeedU bs + deps.topStepSlots * cur_ch.length + 6 * deps.codec.errSlots ≤ sa_ch :=
      top_linear_slack (sLen := cur_ch.length) (by clear hm_cp hm_cp' hmf hloop_eq ih herr85c hdk6 hdv0 hset_cp hfold_opt; omega) hslots_in hsa_ch
    have hp_mul : deps.codec.stepPhys * rest_f.length + deps.codec.stepPhys ≤ deps.topStepPhys * cur_ch.length := by
      have := Nat.mul_le_mul_left deps.codec.stepPhys (show rest_f.length + 1 ≤ cur_ch.length by clear hm_cp hm_cp' hmf hloop_eq ih herr85c hdk6 hdv0 hset_cp hfold_opt; omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact Nat.le_trans this (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have hs_mul : deps.codec.stepSlots * rest_f.length + deps.codec.stepSlots ≤ deps.topStepSlots * cur_ch.length := by
      have := Nat.mul_le_mul_left deps.codec.stepSlots (show rest_f.length + 1 ≤ cur_ch.length by clear hm_cp hm_cp' hmf hloop_eq ih herr85c hdk6 hdv0 hset_cp hfold_opt; omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact Nat.le_trans this (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1),
            prostDecodeErrOwn_mono block rb_ret.x0 (by decide : 1 ≤ 3)]
    sym_open_inv as ⟨hbox_ne⟩
    sep_rw [hfold_opt cpErr,
            chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) { curCh with params := some cpErr }]
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk6 hmf hloop_eq
    dsimp only [msgPhysNeedU, mergePhysNeed] at hpa_sub; rw [hm_cp] at hpa_sub; dsimp only at hpa_sub
    dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_sub; rw [hm_cp] at hsa_sub; dsimp only at hsa_sub
    have ⟨hp2, hs2, hpa_rem, hsa_rem⟩ :
        2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' ∧
        physAvail - deps.physNeedU bs ≤ pa' - 2 * prostErrStepPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ sa' - 2 * prostErrStepSlots := by
      clear hm_cp hm_cp' hmf hem hloop_eq ih herr85c hdk6 hdv0 hset_cp hfold_opt hp_need hs_need hcan_cp
      exact ⟨by omega, by omega, by omega, by omega⟩
    conv in regsOwn _ => rw [regs_ds_norm hc_ret]
    sym_branch hcbnz
    · sym_bind_regs rbb34
      exact Reaches.mono_pre (by sep_perm)
        (ch_err_b34 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post
          { curCh with params := some cpErr } rb_ret.x0 pa' sa' rb0 rbb34 rfl hsp0 hsp_bound
          (decodeCore_step hc_ret rbb34) rfl hp2 hs2 hpa_rem hsa_rem (herr85c _ em hem))
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩
    have ⟨hlt_cp, _⟩ := mergeMessage_suffix hm_cp
    sep_rw [hfold_opt cp']
    have hm_cp' := hm_cp; rw [hcp0] at hm_cp'
    have hmf : ChainPB.mergeField curCh 6#32 wt_f rest_f 99 = .ok ({ curCh with params := some cp' }, rest_f') := by
      simp only [ChainPB.mergeField, show (6#32 == 1#32) = false by decide,
        show (6#32 == 2#32) = false by decide, show (6#32 == 3#32) = false by decide,
        show (6#32 == 4#32) = false by decide, show (6#32 == 5#32) = false by decide,
        show (6#32 == 6#32) = true by decide, ↓reduceIte, Bool.false_eq_true,
        mergeOptMessage_ok hm_cp', Bind.bind, Except.bind]
    have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk6 hmf hloop_eq
    have hbud' := chLoopBudgetU_params_advance hcp0 (by omega) hgt hlt_dv (Nat.le_of_lt hlt_cp)
      hdk6 hm_cp hpa_sub hsa_sub hbud
    have ⟨hf1, hf2, hf3⟩ :
        rest_f'.length - (rest_ch0.length - len_ch.toNat) ≤ fuel ∧
        rest_f'.length ≤ rest_ch0.length ∧
        ({ curCh with params := some cp' } : ChainPB).links.length + rest_f'.length ≤ deps.maxEpochCap := by
      clear hm_cp hm_cp' hmf hloop_eq hloop' ih herr85c hdk6 hdv0 hset_cp hfold_opt hp_need hs_need hcan_cp hbud hbud'
      exact ⟨by omega, by omega, by dsimp only; omega⟩
    conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ok]
    sym_steps to 0x204; sym_bind_regs rbNext
    exact Reaches.mono_pre (by sep_perm)
      (ih fr { curCh with params := some cp' } rest_f' pa' sa' rbNext hf1 hf2 hf3
        (decodeCore_step hc_ret rbNext) rfl rfl hloop' hbud')

end ChainLeaves

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainLeaves
