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
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainLeaves -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Inlined `ChainPB::merge` Field Dispatch (`ProtoDecodeStateChainStep`)

Proves `0-sorry` unified varint field leaves (`ch_tag5_394`, `ch_tag1_324`, `ch_tag2_374`) and field
dispatcher `ch_dispatch` (`0x238..0x3bc`, `0x4ac..0x4c0`) for inlined `ChainPB::merge` at
`depth = 99` inside `_RNvCs9vWyNfiRYgx_4spqr12decode_state`, for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainStep

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU32 ptsToUninit regsOwn pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ChainPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType
  decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (OptChainParamsPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom ChainParamsPBOwn
  ProstSubCursorOwn prostDecodeErrOwn_mono prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (w_lsr3_eq w_lsr3_trunc_eq err_ptr_ne_zero reaches_forget_sub_cursor)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeInt32_ne mergeInt32_err mergeInt32_ok
  mergeUint64_ne mergeUint64_err mergeUint64_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode sub_decode_varint_u_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (regs_ds_norm decodeCore_step
  fp_sub_offsets ds_sp_bounds top_linear_slack
  ChainFlexOwn chainFlexOwn_to_own ChLoopBudgetU
  chLoopBudgetU_lin_of_field_err chLoopBudgetU_varint_field_has_dv
  chLoopBudgetU_varint_advance chLoopBudgetU_links_enter)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop (decodeCore_of_call ChainErr85cAt)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush (mergeMessage_err_of_field
  mergeLoopBin_step_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch (chain_links_step_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainFrame (protoPrefixStep_chainPB_mergeField
  chainFlex_lens_direction chainFlex_lens_currentEpoch chainFlex_lens_sendEpoch
  chainFlex_lens_params reaches_optChainParams_none_prep chainParams_init_of_d8_wzr)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainBase (ch_err_a60 ch_err_a9c ch_err_aec
  ch_err_a48 ch_err_a84 ch_err_ad4)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainLeaves (ChIH ch_skip35c ch_tag4_344 ch_tag6_30c)

section ChainDispatch

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (R_ch : SepProp) (post : BitVec 64 → SepProp)

private theorem ch_tag5_394 (paBase saBase : Nat) (curCh0 : ChainPB) (bs_ch rest_ch0 : List (BitVec 8))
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
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk5 : decodeKey cur_ch = .ok ((5#32, wt_f), rest_f))
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) (hx25 : rb.x25 = 8#64)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        curCh0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x394#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f ∗
        ptsTo dataPtr dq bs ∗ ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ heap pa_ch sa_ch ∗ R_ch) post := by
  have _hcode := deps.h_code_ds; have hv39c := veneerAt_of_all deps.h_ven_ds (off := 0x39c)
  have hsp_al := (ds_sp_bounds hsp0 hsp_bound).1; have hfp := fp_sub_offsets rb0.sp
  have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.1
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0, hx20, hx25]
  sym_branch hwt_nz
  · have hwt_ne : wt_f ≠ .varint := by
      intro h; have hz : (keyVal &&& 7#64) = 0#64 := eq_of_beq (hwt0.mpr h)
      rw [hz] at hwt_nz; simp at hwt_nz
    have hmf : ChainPB.mergeField curCh 5#32 wt_f rest_f 99 = .error (.unexpectedWireType .varint wt_f) := by
      simp [ChainPB.mergeField, mergeUint64_ne rest_f hwt_ne, Bind.bind, Except.bind]
    have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk5 hmf hbud
    subst hlin
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hslack_p := top_linear_slack (sLen := cur_ch.length) (by clear hmf hloop_eq ih herr85c hdk5 hdv0; omega) hphys_in hpa_ch
    have hslack_s := top_linear_slack (sLen := cur_ch.length) (by clear hmf hloop_eq ih herr85c hdk5 hdv0; omega) hslots_in hsa_ch
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk5 hmf hloop_eq
    sym_bind_regs rba48
    sep_rw [chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (ch_err_a48 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh
        (wt_f.toU32.truncate 8) pa_ch sa_ch rb0 rba48 rfl hsp0 hsp_bound (decodeCore_step hcore rba48) htr_wt
        (by omega) (by omega) (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega) (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega) (herr85c curCh em hem))
  · have hwt_eq : wt_f = .varint := hwt0.mp (by simp at hwt_nz; simp [hwt_nz])
    subst hwt_eq
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := chLoopBudgetU_varint_field_has_dv (by omega) hgt
      (Or.inr (Or.inr rfl)) hdk5 hbud
    sym_steps to 0x39c; rw [hfp.1]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs rest_f pa_ch sa_ch hrf_max hdv_ok)
    have hc_ret := decodeCore_of_call hcore hcs
    rcases hdv_f : decodeVarint rest_f with edv | ⟨v64, rest_f'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hmf : ChainPB.mergeField curCh 5#32 .varint rest_f 99 = .error edv := by
        simp [ChainPB.mergeField, mergeUint64_err hdv_f, Bind.bind, Except.bind]
      have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk5 hmf hbud
      subst hlin
      rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have hslack_p := top_linear_slack (sLen := cur_ch.length) (by clear hdv_f hmf hloop_eq ih herr85c hdk5 hdv0; omega) hphys_in hpa_ch
      have hslack_s := top_linear_slack (sLen := cur_ch.length) (by clear hdv_f hmf hloop_eq ih herr85c hdk5 hdv0; omega) hslots_in hsa_ch
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0),
              prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3),
              chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_open_inv as ⟨hbox_ne⟩
      obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk5 hmf hloop_eq
      have ⟨hp2, hs2, hpa_rem, hsa_rem⟩ :
          2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' ∧
          physAvail - deps.physNeedU bs ≤ pa' - 2 * prostErrStepPhys ∧
          slotsAvail - deps.slotsNeedU bs ≤ sa' - 2 * prostErrStepSlots := by
        dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU]
        clear hdv_f hmf hem hloop_eq ih herr85c hdk5 hdv0; exact ⟨by omega, by omega, by omega, by omega⟩
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret]
      sym_steps to 0x3a8; sym_branch hcbnz
      · sym_bind_regs rba60
        exact Reaches.mono_pre (by sep_perm)
          (ch_err_a60 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb_ret.x1
            pa' sa' rb0 rba60 rfl hsp0 hsp_bound (decodeCore_step hc_ret rba60) rfl
            hp2 hs2 hpa_rem hsa_rem (herr85c curCh em hem))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : ChainPB.mergeField curCh 5#32 .varint rest_f 99 = .ok ({ curCh with sendEpoch := v64 }, rest_f') := by
        simp [ChainPB.mergeField, mergeUint64_ok hdv_f, Bind.bind, Except.bind]
      have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk5 hmf hloop_eq
      have hbud' := chLoopBudgetU_varint_advance (by omega) hgt (by omega)
        (Or.inr (Or.inr rfl)) hdk5 hmf hbud
      have ⟨hf1, hf2, hf3⟩ :
          rest_f'.length - (rest_ch0.length - len_ch.toNat) ≤ fuel ∧
          rest_f'.length ≤ rest_ch0.length ∧
          ({ curCh with sendEpoch := v64 } : ChainPB).links.length + rest_f'.length ≤ deps.maxEpochCap := by
        clear hdv_f hmf hloop_eq hloop' ih herr85c hdk5 hdv0 hbud hbud'
        exact ⟨by omega, by omega, by dsimp only; omega⟩
      sep_rw [chainFlex_lens_sendEpoch (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_open_inv as ⟨R_f, hset_se⟩
      rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x1c8#64 by rw [BitVec.add_assoc]; rfl]
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret, hx1_ret]
      sym_steps to 0x204; sym_bind_regs rbNext
      have hset_new := hset_se v64
      rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x1c8#64 by rw [BitVec.add_assoc]; rfl] at hset_new
      sep_rw [hset_new]
      exact Reaches.mono_pre (by sep_perm)
        (ih fr { curCh with sendEpoch := v64 } rest_f' pa_ch sa_ch rbNext hf1 hf2 hf3
          (decodeCore_step hc_ret rbNext) rfl rfl hloop' hbud')

private theorem ch_tag1_324 (paBase saBase : Nat) (curCh0 : ChainPB) (bs_ch rest_ch0 : List (BitVec 8))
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
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk1 : decodeKey cur_ch = .ok ((1#32, wt_f), rest_f))
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) (hx25 : rb.x25 = 8#64)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        curCh0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x324#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f ∗
        ptsTo dataPtr dq bs ∗ ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ heap pa_ch sa_ch ∗ R_ch) post := by
  have _hcode := deps.h_code_ds; have hv32c := veneerAt_of_all deps.h_ven_ds (off := 0x32c)
  have hsp_al := (ds_sp_bounds hsp0 hsp_bound).1; have hfp := fp_sub_offsets rb0.sp
  have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.1
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0, hx20, hx25]
  sym_branch hwt_nz
  · have hwt_ne : wt_f ≠ .varint := by
      intro h; have hz : (keyVal &&& 7#64) = 0#64 := eq_of_beq (hwt0.mpr h)
      rw [hz] at hwt_nz; simp at hwt_nz
    have hmf : ChainPB.mergeField curCh 1#32 wt_f rest_f 99 = .error (.unexpectedWireType .varint wt_f) := by
      simp [ChainPB.mergeField, mergeInt32_ne rest_f hwt_ne, Bind.bind, Except.bind]
    have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk1 hmf hbud
    subst hlin
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hslack_p := top_linear_slack (sLen := cur_ch.length) (by clear hmf hloop_eq ih herr85c hdk1 hdv0; omega) hphys_in hpa_ch
    have hslack_s := top_linear_slack (sLen := cur_ch.length) (by clear hmf hloop_eq ih herr85c hdk1 hdv0; omega) hslots_in hsa_ch
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk1 hmf hloop_eq
    sym_bind_regs rba84
    sep_rw [chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (ch_err_a84 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh
        (wt_f.toU32.truncate 8) pa_ch sa_ch rb0 rba84 rfl hsp0 hsp_bound (decodeCore_step hcore rba84) htr_wt
        (by omega) (by omega) (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega) (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega) (herr85c curCh em hem))
  · have hwt_eq : wt_f = .varint := hwt0.mp (by simp at hwt_nz; simp [hwt_nz])
    subst hwt_eq
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := chLoopBudgetU_varint_field_has_dv (by omega) hgt
      (Or.inl rfl) hdk1 hbud
    sym_steps to 0x32c; rw [hfp.1]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs rest_f pa_ch sa_ch hrf_max hdv_ok)
    have hc_ret := decodeCore_of_call hcore hcs
    rcases hdv_f : decodeVarint rest_f with edv | ⟨v64, rest_f'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hmf : ChainPB.mergeField curCh 1#32 .varint rest_f 99 = .error edv := by
        simp [ChainPB.mergeField, mergeInt32_err hdv_f, Bind.bind, Except.bind]
      have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk1 hmf hbud
      subst hlin
      rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have hslack_p := top_linear_slack (sLen := cur_ch.length) (by clear hdv_f hmf hloop_eq ih herr85c hdk1 hdv0; omega) hphys_in hpa_ch
      have hslack_s := top_linear_slack (sLen := cur_ch.length) (by clear hdv_f hmf hloop_eq ih herr85c hdk1 hdv0; omega) hslots_in hsa_ch
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0),
              prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3),
              chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_open_inv as ⟨hbox_ne⟩
      obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk1 hmf hloop_eq
      have ⟨hp2, hs2, hpa_rem, hsa_rem⟩ :
          2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' ∧
          physAvail - deps.physNeedU bs ≤ pa' - 2 * prostErrStepPhys ∧
          slotsAvail - deps.slotsNeedU bs ≤ sa' - 2 * prostErrStepSlots := by
        dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU]
        clear hdv_f hmf hem hloop_eq ih herr85c hdk1 hdv0; exact ⟨by omega, by omega, by omega, by omega⟩
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret]
      sym_steps to 0x338; sym_branch hcbnz
      · sym_bind_regs rba9c
        exact Reaches.mono_pre (by sep_perm)
          (ch_err_a9c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb_ret.x1
            pa' sa' rb0 rba9c rfl hsp0 hsp_bound (decodeCore_step hc_ret rba9c) rfl
            hp2 hs2 hpa_rem hsa_rem (herr85c curCh em hem))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : ChainPB.mergeField curCh 1#32 .varint rest_f 99 = .ok ({ curCh with direction := v64.truncate 32 }, rest_f') := by
        simp [ChainPB.mergeField, mergeInt32_ok hdv_f, Bind.bind, Except.bind]
      have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk1 hmf hloop_eq
      have hbud' := chLoopBudgetU_varint_advance (by omega) hgt (by omega)
        (Or.inl rfl) hdk1 hmf hbud
      have ⟨hf1, hf2, hf3⟩ :
          rest_f'.length - (rest_ch0.length - len_ch.toNat) ≤ fuel ∧
          rest_f'.length ≤ rest_ch0.length ∧
          ({ curCh with direction := v64.truncate 32 } : ChainPB).links.length + rest_f'.length ≤ deps.maxEpochCap := by
        clear hdv_f hmf hloop_eq hloop' ih herr85c hdk1 hdv0 hbud hbud'
        exact ⟨by omega, by omega, by dsimp only; omega⟩
      sep_rw [chainFlex_lens_direction (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_open_inv as ⟨R_f, hset_dir⟩
      rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x4c#64 = (rb0.sp - 0x580#64) + 0x1dc#64 by rw [BitVec.add_assoc]; rfl]
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret, hx1_ret]
      sym_steps to 0x204; sym_bind_regs rbNext
      have hset_new := hset_dir (v64.truncate 32)
      rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x4c#64 = (rb0.sp - 0x580#64) + 0x1dc#64 by rw [BitVec.add_assoc]; rfl] at hset_new
      sep_rw [hset_new]
      exact Reaches.mono_pre (by sep_perm)
        (ih fr { curCh with direction := v64.truncate 32 } rest_f' pa_ch sa_ch rbNext hf1 hf2 hf3
          (decodeCore_step hc_ret rbNext) rfl rfl hloop' hbud')

private theorem ch_tag2_374 (paBase saBase : Nat) (curCh0 : ChainPB) (bs_ch rest_ch0 : List (BitVec 8))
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
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk2 : decodeKey cur_ch = .ok ((2#32, wt_f), rest_f))
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx20 : rb.x20 = BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) (hx25 : rb.x25 = 8#64)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        curCh0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x374#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f ∗
        ptsTo dataPtr dq bs ∗ ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ heap pa_ch sa_ch ∗ R_ch) post := by
  have _hcode := deps.h_code_ds; have hv37c := veneerAt_of_all deps.h_ven_ds (off := 0x37c)
  have hsp_al := (ds_sp_bounds hsp0 hsp_bound).1; have hfp := fp_sub_offsets rb0.sp
  have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.1
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0, hx20, hx25]
  sym_branch hwt_nz
  · have hwt_ne : wt_f ≠ .varint := by
      intro h; have hz : (keyVal &&& 7#64) = 0#64 := eq_of_beq (hwt0.mpr h)
      rw [hz] at hwt_nz; simp at hwt_nz
    have hmf : ChainPB.mergeField curCh 2#32 wt_f rest_f 99 = .error (.unexpectedWireType .varint wt_f) := by
      simp [ChainPB.mergeField, mergeUint64_ne rest_f hwt_ne, Bind.bind, Except.bind]
    have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk2 hmf hbud
    subst hlin
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hslack_p := top_linear_slack (sLen := cur_ch.length) (by clear hmf hloop_eq ih herr85c hdk2 hdv0; omega) hphys_in hpa_ch
    have hslack_s := top_linear_slack (sLen := cur_ch.length) (by clear hmf hloop_eq ih herr85c hdk2 hdv0; omega) hslots_in hsa_ch
    obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk2 hmf hloop_eq
    sym_bind_regs rbad4
    sep_rw [chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (ch_err_ad4 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh
        (wt_f.toU32.truncate 8) pa_ch sa_ch rb0 rbad4 rfl hsp0 hsp_bound (decodeCore_step hcore rbad4) htr_wt
        (by omega) (by omega) (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega) (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega) (herr85c curCh em hem))
  · have hwt_eq : wt_f = .varint := hwt0.mp (by simp at hwt_nz; simp [hwt_nz])
    subst hwt_eq
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := chLoopBudgetU_varint_field_has_dv (by omega) hgt
      (Or.inr (Or.inl rfl)) hdk2 hbud
    sym_steps to 0x37c; rw [hfp.1]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs rest_f pa_ch sa_ch hrf_max hdv_ok)
    have hc_ret := decodeCore_of_call hcore hcs
    rcases hdv_f : decodeVarint rest_f with edv | ⟨v64, rest_f'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hmf : ChainPB.mergeField curCh 2#32 .varint rest_f 99 = .error edv := by
        simp [ChainPB.mergeField, mergeUint64_err hdv_f, Bind.bind, Except.bind]
      have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk2 hmf hbud
      subst hlin
      rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have hslack_p := top_linear_slack (sLen := cur_ch.length) (by clear hdv_f hmf hloop_eq ih herr85c hdk2 hdv0; omega) hphys_in hpa_ch
      have hslack_s := top_linear_slack (sLen := cur_ch.length) (by clear hdv_f hmf hloop_eq ih herr85c hdk2 hdv0; omega) hslots_in hsa_ch
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0),
              prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3),
              chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_open_inv as ⟨hbox_ne⟩
      obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk2 hmf hloop_eq
      have ⟨hp2, hs2, hpa_rem, hsa_rem⟩ :
          2 * prostErrStepPhys ≤ pa' ∧ 2 * prostErrStepSlots ≤ sa' ∧
          physAvail - deps.physNeedU bs ≤ pa' - 2 * prostErrStepPhys ∧
          slotsAvail - deps.slotsNeedU bs ≤ sa' - 2 * prostErrStepSlots := by
        dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU]
        clear hdv_f hmf hem hloop_eq ih herr85c hdk2 hdv0; exact ⟨by omega, by omega, by omega, by omega⟩
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret]
      sym_steps to 0x388; sym_branch hcbnz
      · sym_bind_regs rbaec
        exact Reaches.mono_pre (by sep_perm)
          (ch_err_aec deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb_ret.x1
            pa' sa' rb0 rbaec rfl hsp0 hsp_bound (decodeCore_step hc_ret rbaec) rfl
            hp2 hs2 hpa_rem hsa_rem (herr85c curCh em hem))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : ChainPB.mergeField curCh 2#32 .varint rest_f 99 = .ok ({ curCh with currentEpoch := v64 }, rest_f') := by
        simp [ChainPB.mergeField, mergeUint64_ok hdv_f, Bind.bind, Except.bind]
      have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk2 hmf hloop_eq
      have hbud' := chLoopBudgetU_varint_advance (by omega) hgt (by omega)
        (Or.inr (Or.inl rfl)) hdk2 hmf hbud
      have ⟨hf1, hf2, hf3⟩ :
          rest_f'.length - (rest_ch0.length - len_ch.toNat) ≤ fuel ∧
          rest_f'.length ≤ rest_ch0.length ∧
          ({ curCh with currentEpoch := v64 } : ChainPB).links.length + rest_f'.length ≤ deps.maxEpochCap := by
        clear hdv_f hmf hloop_eq hloop' ih herr85c hdk2 hdv0 hbud hbud'
        exact ⟨by omega, by omega, by dsimp only; omega⟩
      sep_rw [chainFlex_lens_currentEpoch (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_open_inv as ⟨R_f, hset_ce⟩
      rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x1c0#64 by rw [BitVec.add_assoc]; rfl]
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret, hx1_ret]
      sym_steps to 0x204; sym_bind_regs rbNext
      have hset_new := hset_ce v64
      rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x1c0#64 by rw [BitVec.add_assoc]; rfl] at hset_new
      sep_rw [hset_new]
      exact Reaches.mono_pre (by sep_perm)
        (ih fr { curCh with currentEpoch := v64 } rest_f' pa_ch sa_ch rbNext hf1 hf2 hf3
          (decodeCore_step hc_ret rbNext) rfl rfl hloop' hbud')

set_option maxHeartbeats 400000 in
theorem ch_dispatch (paBase saBase : Nat) (curCh0 : ChainPB) (bs_ch rest_ch0 : List (BitVec 8))
    (len_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hdv0 : decodeVarint bs_ch = .ok (len_ch, rest_ch0))
    (hr0_le_bs : rest_ch0.length ≤ bs.length)
    (hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (herr85c : ∀ chErr e, mergeMessage ChainPB.mergeField .lengthDelimited curCh0 bs_ch 100 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post chErr rb0)
    (fuel : Nat) (ih : ChIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 rest_ch0 len_ch rb0 fuel)
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType)
    (pa_ch sa_ch : Nat) (rb : MachineRegs)
    (hfuel : cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1 ≤ fuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length)
    (hlinks_cap : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey cur_ch = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest_f))
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx0 : rb.x0 = keyVal &&& 7#64)
    (hx1 : rb.x1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (keyVal.truncate 32) >>> 3)))
    (hx20 : rb.x20 = BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat))
    (hx25 : rb.x25 = 8#64)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        curCh0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x238#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f ∗
        ptsTo dataPtr dq bs ∗
        ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa_ch sa_ch ∗ R_ch)
      post := by
  have _hcode := deps.h_code_ds
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hb1d4 := hsp_b.2.2.2.2.2.2.2.1
  have htr_wt := hwt_tr8.symm
  have ⟨hrf_lt_bs, hlinks_le⟩ : rest_f.length < bs.length ∧ curCh.links.length ≤ deps.maxEpochCap := by
    clear hloop_eq ih herr85c hdk hdv0 hbud; exact ⟨by omega, by omega⟩
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0, hx1, hx20, hx25]
  sym_steps to 0x23c; sym_branch hgt3
  · sym_steps to 0x2e8; sym_branch htag4
    · have ht4 : (keyVal.truncate 32) >>> 3 = 4#32 := by rw [← w_lsr3_eq]; simpa using htag4
      rw [ht4] at hdk; sym_bind_regs rb344
      exact Reaches.mono_pre (by sep_perm)
        (ch_tag4_344 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
          len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c fuel ih
          fr curCh cur_ch rest_f keyVal wt_f pa_ch sa_ch rb344 hfuel hcur_le hlinks_cap hgt hlt_dv htr_wt hdk
          (decodeCore_step hcore rb344) rfl rfl rfl hloop_eq hbud)
    · have ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32 := by rw [← w_lsr3_eq]; simpa using htag4
      sym_steps to 0x2f0; sym_branch htag5
      · have ht5 : (keyVal.truncate 32) >>> 3 = 5#32 := by rw [← w_lsr3_eq]; simpa using htag5
        rw [ht5] at hdk; sym_bind_regs rb394
        exact Reaches.mono_pre (by sep_perm)
          (ch_tag5_394 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
            len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c fuel ih
            fr curCh cur_ch rest_f keyVal wt_f pa_ch sa_ch rb394 hfuel hcur_le hlinks_cap hgt hlt_dv htr_wt hwt0 hdk
            (decodeCore_step hcore rb394) rfl rfl rfl hloop_eq hbud)
      · have ht5_ne : (keyVal.truncate 32) >>> 3 ≠ 5#32 := by rw [← w_lsr3_eq]; simpa using htag5
        sym_steps to 0x2f8; sym_branch htag6_ne
        · have ht6_ne : (keyVal.truncate 32) >>> 3 ≠ 6#32 := by rw [← w_lsr3_eq]; simpa using htag6_ne
          rw [w_lsr3_trunc_eq] at hgt3
          have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by intro h; rw [h] at hgt3; simp [BitVec.slt] at hgt3
          have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by intro h; rw [h] at hgt3; simp [BitVec.slt] at hgt3
          have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by intro h; rw [h] at hgt3; simp [BitVec.slt] at hgt3
          sym_bind_regs rb35c
          exact Reaches.mono_pre (by sep_perm)
            (ch_skip35c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
              len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c fuel ih
              fr curCh cur_ch rest_f keyVal wt_f pa_ch sa_ch rb35c hfuel hcur_le hlinks_cap hgt hlt_dv
              ⟨ht1_ne, ht2_ne, ht3_ne, ht4_ne, ht5_ne, ht6_ne⟩ hwt_tr8 hdk
              (decodeCore_step hcore rb35c) rfl rfl rfl rfl hloop_eq hbud)
        · have ht6 : (keyVal.truncate 32) >>> 3 = 6#32 := by rw [← w_lsr3_eq]; simpa using htag6_ne
          rw [ht6] at hdk
          sep_rw [chainFlex_lens_params (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
          sym_open_inv as ⟨R_f, hset_cp⟩
          rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x40#64 = (rb0.sp - 0x580#64) + 0x1d0#64 by rw [BitVec.add_assoc]; rfl]
          rcases hcp_opt : curCh.params with _ | cpPb
          · conv in OptChainParamsPBOwn _ _ none => dsimp only [OptChainParamsPBOwn]
            sym_open_inv [ptsToU32] as ⟨tail8, _, htail8⟩
            rw [show ((rb0.sp - 0x580#64) + 0x1d0#64) + 4#64 = (rb0.sp - 0x580#64) + 0x1d4#64 by rw [BitVec.add_assoc]; rfl]
            sym_steps to 0x304
            have hback_u32 : ptsTo ((rb0.sp - 0x580#64) + 0x1d0#64) .full (leBytes32 0#32) =
                ptsToU32 ((rb0.sp - 0x580#64) + 0x1d0#64) .full 0#32 := rfl
            rw [hback_u32]
            refine reaches_optChainParams_none_prep ((rb0.sp - 0x580#64) + 0x1d0#64) htail8
              (by rw [BitVec.add_assoc, show (0x1d0#64 + 4#64 : BitVec 64) = 0x1d4#64 from rfl]; sep_frame; exact Entails.rfl) ?_
            rw [show ((rb0.sp - 0x580#64) + 0x1d0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x1d8#64 by rw [BitVec.add_assoc]; rfl]
            sym_steps to 0x30c; sym_bind_regs rb30c
            rw [hcore.2.2.2.2.2.2.2.2.2.1]
            have hcp_init := chainParams_init_of_d8_wzr block ((rb0.sp - 0x580#64) + 0x1d0#64)
              (by rw [BitVec.add_assoc, show (0x1d0#64 + 4#64 : BitVec 64) = 0x1d4#64 from rfl]; exact hb1d4)
            rw [show ((rb0.sp - 0x580#64) + 0x1d0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x1d8#64 by rw [BitVec.add_assoc]; rfl,
                show ((rb0.sp - 0x580#64) + 0x1d0#64) + 4#64 = (rb0.sp - 0x580#64) + 0x1d4#64 by rw [BitVec.add_assoc]; rfl] at hcp_init
            sep_rw [hcp_init]
            exact Reaches.mono_pre (by sep_perm)
              (ch_tag6_30c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
                len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c fuel ih
                fr curCh default R_f hset_cp cur_ch rest_f keyVal wt_f pa_ch sa_ch rb30c
                (by simp [hcp_opt]) hfuel hcur_le hlinks_cap hgt hlt_dv htr_wt hdk hloop_eq hbud
                (decodeCore_step hcore rb30c) rfl rfl rfl)
          · conv in OptChainParamsPBOwn _ _ (some cpPb) => dsimp only [OptChainParamsPBOwn]
            sym_open_inv as ⟨_⟩
            conv in ptsToU32 ((rb0.sp - 0x580#64) + 0x1d0#64) .full 1#32 => dsimp only [ptsToU32]
            sym_steps to 0x30c; sym_bind_regs rb30c
            have hback_u32 : ptsTo ((rb0.sp - 0x580#64) + 0x1d0#64) .full (leBytes32 1#32) =
                ptsToU32 ((rb0.sp - 0x580#64) + 0x1d0#64) .full 1#32 := rfl
            rw [hback_u32]
            have hcp_some : (ptsToU32 (((rb0.sp - 0x580#64) + 0x1d0#64) + 4#64) .full cpPb.maxJump ∗
                ptsToU32 (((rb0.sp - 0x580#64) + 0x1d0#64) + 8#64) .full cpPb.maxOooKeys) ⊢
                ChainParamsPBOwn block ((rb0.sp - 0x580#64) + 0x1d4#64) .full cpPb := by
              unfold ChainParamsPBOwn
              rw [show ((rb0.sp - 0x580#64) + 0x1d0#64) + 4#64 = (rb0.sp - 0x580#64) + 0x1d4#64 by rw [BitVec.add_assoc]; rfl,
                  show ((rb0.sp - 0x580#64) + 0x1d0#64) + 8#64 = ((rb0.sp - 0x580#64) + 0x1d4#64) + 4#64 by
                    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
              exact pure_sepConj_intro_left hb1d4 Entails.rfl
            sep_rw [hcp_some]
            exact Reaches.mono_pre (by sep_perm)
              (ch_tag6_30c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
                len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c fuel ih
                fr curCh cpPb R_f hset_cp cur_ch rest_f keyVal wt_f pa_ch sa_ch rb30c
                (by simp [hcp_opt]) hfuel hcur_le hlinks_cap hgt hlt_dv htr_wt hdk hloop_eq hbud
                (decodeCore_step hcore rb30c) rfl rfl rfl)
  · sym_steps to 0x244; sym_branch htag1
    · have ht1 : (keyVal.truncate 32) >>> 3 = 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
      rw [ht1] at hdk; sym_bind_regs rb324
      exact Reaches.mono_pre (by sep_perm)
        (ch_tag1_324 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
          len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c fuel ih
          fr curCh cur_ch rest_f keyVal wt_f pa_ch sa_ch rb324 hfuel hcur_le hlinks_cap hgt hlt_dv htr_wt hwt0 hdk
          (decodeCore_step hcore rb324) rfl rfl rfl hloop_eq hbud)
    · have ht1_ne : (keyVal.truncate 32) >>> 3 ≠ 1#32 := by rw [← w_lsr3_eq]; simpa using htag1
      sym_steps to 0x24c; sym_branch htag2
      · have ht2 : (keyVal.truncate 32) >>> 3 = 2#32 := by rw [← w_lsr3_eq]; simpa using htag2
        rw [ht2] at hdk; sym_bind_regs rb374
        exact Reaches.mono_pre (by sep_perm)
          (ch_tag2_374 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
            len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c fuel ih
            fr curCh cur_ch rest_f keyVal wt_f pa_ch sa_ch rb374 hfuel hcur_le hlinks_cap hgt hlt_dv htr_wt hwt0 hdk
            (decodeCore_step hcore rb374) rfl rfl rfl hloop_eq hbud)
      · have ht2_ne : (keyVal.truncate 32) >>> 3 ≠ 2#32 := by rw [← w_lsr3_eq]; simpa using htag2
        sym_steps to 0x254; sym_branch htag3_ne
        · have ht3_ne : (keyVal.truncate 32) >>> 3 ≠ 3#32 := by rw [← w_lsr3_eq]; simpa using htag3_ne
          rw [w_lsr3_trunc_eq] at hgt3
          have ht4_ne : (keyVal.truncate 32) >>> 3 ≠ 4#32 := by intro h; rw [h] at hgt3; simp [BitVec.slt] at hgt3
          have ht5_ne : (keyVal.truncate 32) >>> 3 ≠ 5#32 := by intro h; rw [h] at hgt3; simp [BitVec.slt] at hgt3
          have ht6_ne : (keyVal.truncate 32) >>> 3 ≠ 6#32 := by intro h; rw [h] at hgt3; simp [BitVec.slt] at hgt3
          sym_bind_regs rb35c
          exact Reaches.mono_pre (by sep_perm)
            (ch_skip35c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
              len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c fuel ih
              fr curCh cur_ch rest_f keyVal wt_f pa_ch sa_ch rb35c hfuel hcur_le hlinks_cap hgt hlt_dv
              ⟨ht1_ne, ht2_ne, ht3_ne, ht4_ne, ht5_ne, ht6_ne⟩ hwt_tr8 hdk
              (decodeCore_step hcore rb35c) rfl rfl rfl rfl hloop_eq hbud)
        · have ht3 : (keyVal.truncate 32) >>> 3 = 3#32 := by rw [← w_lsr3_eq]; simpa using htag3_ne
          rw [ht3] at hdk; sym_bind_regs rb258
          obtain ⟨epBaseP, epBaseS, hlinks_bud, hlinks_back⟩ :=
            chLoopBudgetU_links_enter (by omega) hgt hlt_dv hdk hbud
          exact Reaches.mono_pre (by sep_perm)
            (chain_links_step_ok deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post
              epBaseP epBaseS fr curCh wt_f rest_f (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat))
              pa_ch sa_ch rb0 rb258
              hsp0 hsp_bound hbs_max hrf_lt_bs hlinks_le hlinks_bud
              (decodeCore_step hcore rb258) htr_wt (by dsimp [rb258]; rw [BitVec.and_assoc]; rfl) rfl
              (fun hwt2 ep rest_f' pa' sa' rb204 hmf_ok hlt_rf hlin_b hcan_b hc204 hx20' hx25' => by
                subst hwt2
                have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf_ok hloop_eq
                have hbud' := hlinks_back ep rest_f' pa' sa' hmf_ok hlin_b hcan_b
                have ⟨hf1, hf2, hf3⟩ :
                    rest_f'.length - (rest_ch0.length - len_ch.toNat) ≤ fuel ∧
                    rest_f'.length ≤ rest_ch0.length ∧
                    ({ curCh with links := curCh.links ++ [ep] } : ChainPB).links.length + rest_f'.length ≤ deps.maxEpochCap := by
                  clear hmf_ok hloop_eq hloop' ih herr85c hdk hdv0 rb258 hbud hbud' hlinks_bud hlinks_back
                  exact ⟨by omega, by omega, by dsimp only; simp only [List.length_append, List.length_singleton]; omega⟩
                exact ih fr { curCh with links := curCh.links ++ [ep] } rest_f' pa' sa' rb204
                  hf1 hf2 hf3 hc204 hx20' hx25' hloop' hbud')
              (fun e3 hmf3 => by
                obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf3 hloop_eq
                exact herr85c curCh em hem))

end ChainDispatch

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainStep
