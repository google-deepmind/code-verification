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
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainLeaves -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainStep -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Inlined `ChainPB::merge` Loop & Tag 2 Step (`ProtoDecodeStateChain`)

Proves `0-sorry` unified theorem `decode_state_chain_step_ok` (`0xfc..0x13c`, `0x1f8..0x3bc`,
`0x654..0x65c`, `0x70c..0x73c`, `0x848..0x87c`) for Tag 2
(`PqRatchetState.mergeField curM 2#32 wt rest 100`, inlined `ChainPB::merge` at `depth = 99` +
inlined `ChainEpochPB::merge` at `depth = 98`) inside `_RNvCs9vWyNfiRYgx_4spqr12decode_state`,
for `LibsignalBinary` Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_assoc pure_sepConj_intro_left ptsToUninit_merge_step length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ChainPB PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ChainPBOwn OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom decodeVarint_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostDecodeErrOwn_mono prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (wt_u64_eq_two_iff subs_hs_iff_le
  ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq
  err_ptr_ne_zero cap_add_one_ne_zero reaches_forget_sub_cursor
  nonown_init_8 nonown_init_append)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode msgCanon_entry_props sub_decode_varint_u_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (pqChainLinksLen SpqrDecodeStateDepsU
  TopLoopBudgetU DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (regs_ds_norm decodeCore_step
  fp_sub_offsets ds_sp_bounds top_linear_slack sub_len_bv
  ChainFlexOwn chainFlexOwn_to_own chainPBOwn_to_flex_false top_chain_canon_peel
  ChLoopBudgetU chLoopBudgetU_enter chLoopBudgetU_exit chLoopBudgetU_lin_of_eof
  chLoopBudgetU_has_varint chLoopBudgetU_lin_of_dk_err)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop (decodeCore_of_call ChainErr85cAt)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush (mergeMessage_err_of_eof
  mergeMessage_ok_of_exit mergeMessage_err_of_dk)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochStep (mergeMessage_err_of_wt
  mergeMessage_err_of_dv mergeMessage_err_of_underflow)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch (subCursor_expose_len sub_cursor_eq_drop)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainFrame (protoPrefixStep_chainPB_mergeField
  reaches_optChain_none_prep chainFlex_default_of_writes chainPB_expose_cap)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainBase (ChainErr974Cont ch_err85c ch_err84c ch_err72c)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainLeaves (ChIH)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainStep (ch_dispatch)

section ChainTop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (R : SepProp) (post : BitVec 64 → SepProp)

abbrev ChainOk644Cont (curM : PqRatchetState) (wt : WireType) (rest : List (BitVec 8))
    (rb0 : MachineRegs) : Prop :=
  ∀ (ch' : ChainPB) (rest' : List (BitVec 8)) (nextPhys nextSlots : Nat) (rb' : MachineRegs),
    PqRatchetState.mergeField curM 2#32 wt rest RECURSION_LIMIT =
      .ok ({ curM with chain := some ch' }, rest') →
    rest'.length ≤ rest.length →
    pqChainLinksLen { curM with chain := some ch' } + rest'.length ≤ deps.maxEpochCap →
    TopLoopBudgetU deps bs physAvail slotsAvail { curM with chain := some ch' } rest' nextPhys nextSlots →
    DecodeStateCoreRegs rb0 rb' sretPtr →
    rb'.x25 = 8#64 →
    rb'.x20 = BitVec.ofNat 64 rest'.length →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x644#64)
      (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full { curM with chain := some ch' } ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap nextPhys nextSlots ∗ R)
      post

private theorem split2c0_nil (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x160 =
      (ptsToUninit (sp + 0x2c0#64) 8 ∗ ptsTo (sp + 0x2c8#64) .full [] ∗
       ptsToUninit (sp + 0x2c8#64 + BitVec.ofNat 64 ([] : List (BitVec 8)).length) 40 ∗
       ptsToUninit (sp + 0x2f0#64) 0x130) := by
  simp only [Carbon.ptsTo_nil, emp_sepConj, List.length_nil]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have m0 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 48) (n := 0x130) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 48) = 0x2f0#64 from rfl] at m0
  have m1 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 8) (n := 40) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 8) = 0x2c8#64 from rfl] at m1
  rw [m0, m1]; simp only [sepConj_assoc]

private theorem split2c0_16 (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x160 =
      (ptsToUninit (sp + 0x2c0#64) 8 ∗ ptsToUninit (sp + 0x2c8#64) 8 ∗
       ptsToUninit (sp + 0x2c8#64 + 8#64) 32 ∗
       ptsToUninit (sp + 0x2f0#64) 0x130) := by
  have m0 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 48) (n := 0x130) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 48) = 0x2f0#64 from rfl] at m0
  have m1 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 8) (n := 40) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 8) = 0x2c8#64 from rfl] at m1
  have m2 := (ptsToUninit_merge_step (base := sp + 0x2c8#64) (m := 8) (n := 32) (by decide)).symm
  rw [m0, m1, m2]; simp only [sepConj_assoc]

set_option maxHeartbeats 400000 in
private theorem ch_loop (paBase saBase : Nat) (curCh0 : ChainPB) (bs_ch rest_ch0 : List (BitVec 8))
    (len_ch : BitVec 64) (rb0 : MachineRegs) (R_ch : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hdv0 : decodeVarint bs_ch = .ok (len_ch, rest_ch0))
    (hr0_sub : rest_ch0 = bs.drop (bs.length - rest_ch0.length))
    (hr0_le_bs : rest_ch0.length ≤ bs.length)
    (hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (hok644 : ∀ (fr : Bool) (ch' : ChainPB) (pa_ch sa_ch : Nat) (rb644 : MachineRegs),
      mergeMessage ChainPB.mergeField .lengthDelimited curCh0 bs_ch 100 = .ok (ch', rest_ch0.drop len_ch.toNat) →
      ch'.links.length + (rest_ch0.drop len_ch.toNat).length ≤ deps.maxEpochCap →
      (mode = .linear →
        physAvail - deps.topStepPhys * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ pa_ch ∧
        slotsAvail - deps.topStepSlots * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ sa_ch) →
      (mode = .canon → paBase ≤ pa_ch ∧ saBase ≤ sa_ch) →
      DecodeStateCoreRegs rb0 rb644 sretPtr →
      rb644.x25 = 8#64 →
      rb644.x20 = BitVec.ofNat 64 (rest_ch0.drop len_ch.toNat).length →
      Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x644#64)
        (ctx ∗ regsOwn rb644 ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
          ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs (rest_ch0.drop len_ch.toNat) ∗
          ptsTo dataPtr dq bs ∗
          ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) ch' ∗
          ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
          ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
          heap pa_ch sa_ch ∗ R_ch) post)
    (herr85c : ∀ chErr e, mergeMessage ChainPB.mergeField .lengthDelimited curCh0 bs_ch 100 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post chErr rb0)
    (fuel : Nat) :
    ChIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 rest_ch0 len_ch rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong fr curCh cur_ch pa_ch sa_ch rb
      hfuel hcur_le hlinks_cap hcore hx20 hx25 hloop_eq hbud => ?_)
  have _hcode := deps.h_code_ds
  have hv214 := veneerAt_of_all deps.h_ven_ds (off := 0x214)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hfp := fp_sub_offsets rb0.sp
  have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.1
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have ⟨hcur_lt64, hlim_lt64, hcur_max⟩ :
      cur_ch.length < 2 ^ 64 ∧ rest_ch0.length - len_ch.toNat < 2 ^ 64 ∧
      cur_ch.length ≤ deps.codec.maxWireLen := by
    clear hloop_eq ih_strong hok644 herr85c hdv0 hr0_sub hbud
    exact ⟨by omega, by omega, by omega⟩
  have hlin_err_bud : mode = .linear →
      2 * prostErrStepPhys ≤ pa_ch ∧ 2 * prostErrStepSlots ≤ sa_ch ∧
      physAvail - deps.physNeedU bs ≤ pa_ch - 2 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ch - 2 * prostErrStepSlots ∧
      prostErrStepPhys + deps.codec.varintPhys ≤ pa_ch ∧
      prostErrStepSlots + deps.codec.varintSlots ≤ sa_ch ∧
      physAvail - deps.physNeedU bs ≤ pa_ch - deps.codec.varintPhys - prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ch - deps.codec.varintSlots - prostErrStepSlots := by
    intro hm; subst hm
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hsl_p := top_linear_slack (sLen := cur_ch.length) (by omega) hphys_in hpa_ch
    have hsl_s := top_linear_slack (sLen := cur_ch.length) (by omega) hslots_in hsa_ch
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  sep_rw [subCursor_expose_len ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs cur_ch]
  sym_open_inv as ⟨R_cur, hcur_sub, hback_cur⟩
  rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by rw [BitVec.add_assoc]; rfl]
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx20, hx25]
  sym_steps to 0x20c
  rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by rw [BitVec.add_assoc]; rfl] at hback_cur
  sep_rw [hback_cur]
  sym_branch hls
  · sym_branch heq
    · have heq_lim : cur_ch.length = rest_ch0.length - len_ch.toNat := by
        simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using heq
      have hmm := mergeMessage_ok_of_exit protoPrefixStep_chainPB_mergeField hdv0 hlen_le heq_lim hloop_eq
      have hdrop_len : (rest_ch0.drop len_ch.toNat).length = cur_ch.length := by
        clear hloop_eq ih_strong hok644 herr85c hdv0 hr0_sub hcur_sub hmm hls heq hbud hlin_err_bud
        rw [List.length_drop]; omega
      have hlinks_out : curCh.links.length + (rest_ch0.drop len_ch.toNat).length ≤ deps.maxEpochCap := by
        rwa [hdrop_len]
      have ⟨hlin_out, hcan_out⟩ := chLoopBudgetU_exit hlen_le heq_lim hbud
      have hcur_drop := sub_cursor_eq_drop hcur_sub hr0_sub hr0_le_bs hlen_le heq_lim
      conv in ProstSubCursorOwn _ _ _ _ cur_ch => rw [hcur_drop]
      sym_bind_regs rb644
      have hx20_644 : rb644.x20 = BitVec.ofNat 64 (rest_ch0.drop len_ch.toNat).length := by
        change BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat) = _
        rw [hdrop_len, heq_lim]
      exact Reaches.mono_pre (by sep_perm)
        (hok644 fr curCh pa_ch sa_ch rb644 hmm hlinks_out hlin_out hcan_out
          (decodeCore_step hcore rb644) rfl hx20_644)
    · have hle_lim : cur_ch.length ≤ rest_ch0.length - len_ch.toNat := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur_ch.length ≠ rest_ch0.length - len_ch.toNat := by
        simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using heq
      have hlin : mode = .linear := chLoopBudgetU_lin_of_eof hle_lim hne_lim hbud
      subst hlin
      have ⟨hp2_ch, hs2_ch, hpa_rem2_ch, hsa_rem2_ch, _⟩ := hlin_err_bud rfl
      obtain ⟨em, hem⟩ := mergeMessage_err_of_eof protoPrefixStep_chainPB_mergeField hdv0 hlen_le hle_lim hne_lim hloop_eq
      sep_rw [Entails.of_eq (split2c0_nil (rb0.sp - 0x580#64)),
              chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_steps to 0x84c; sym_bind_regs rb84c
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_perm)
        (ch_err84c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh []
          pa_ch sa_ch rb0 rb84c rfl hsp0 hsp_bound (decodeCore_step hcore rb84c)
          (by simpa using nonown_init_8 0x8000000000000008#64 8)
          hp2_ch hs2_ch hpa_rem2_ch hsa_rem2_ch (herr85c curCh em hem))
  · have hgt : rest_ch0.length - len_ch.toNat < cur_ch.length := by
      have : ¬ (cur_ch.length ≤ rest_ch0.length - len_ch.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := chLoopBudgetU_has_varint (by omega) hgt hbud
    sym_steps to 0x214; rw [hfp.1]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs cur_ch pa_ch sa_ch hcur_max hdv_ok)
    have hc_ret := decodeCore_of_call hcore hcs
    rcases hdv_k : decodeVarint cur_ch with edv | ⟨keyVal, rest_f⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hdk_err : (decodeKey cur_ch).toOption = none := by
        simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]
      have hlin : mode = .linear := chLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
      subst hlin
      have ⟨_, _, _, _, hp_v, hs_v, hpa_v, hsa_v⟩ := hlin_err_bud rfl
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 4),
              chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret]
      sym_steps to 0x85c; sym_bind_regs rb85c
      exact Reaches.mono_pre (by sep_perm)
        (herr85c curCh em hem rfl pa' sa' rb85c (decodeCore_step hc_ret rb85c)
          (by omega) (by omega) (by omega) (by omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_dv := decodeVarint_length_lt hdv_k
      have ⟨hfuel_lt, hfuel_sub⟩ :
          fuel - 1 < fuel ∧ cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1 ≤ fuel - 1 := by
        clear hloop_eq ih_strong hok644 herr85c hdv0 hr0_sub hdv_k hls hbud hlin_err_bud
        exact ⟨by omega, by omega⟩
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret, hx1_ret]
      sym_steps to 0x220; sym_branch hhi32
      · have hdk_err := decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)
        have hlin : mode = .linear := chLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
        subst hlin
        have ⟨hp2_ch, hs2_ch, hpa_rem2_ch, hsa_rem2_ch, _⟩ := hlin_err_bud rfl
        obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
        sep_rw [Entails.of_eq (split2c0_16 (rb0.sp - 0x580#64)),
                chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
        sym_steps to 0x84c; sym_bind_regs rb84c
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
        have hlen8 : BitVec.ofNat 64 (leBytes64 keyVal).length = 8#64 := by rw [length_leBytes64]
        have hsub8 : 40 - (leBytes64 keyVal).length = 32 := by rw [length_leBytes64]
        exact Reaches.mono_pre (by rw [hlen8, hsub8]; sep_perm)
          (ch_err84c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh (leBytes64 keyVal)
            pa_ch sa_ch rb0 rb84c rfl hsp0 hsp_bound (decodeCore_step hc_ret rb84c)
            (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
            hp2_ch hs2_ch hpa_rem2_ch hsa_rem2_ch (herr85c curCh em hem))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to 0x22c; sym_branch hwt6
        · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
          have hlin : mode = .linear := chLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
          subst hlin
          have ⟨hp2_ch, hs2_ch, hpa_rem2_ch, hsa_rem2_ch, _⟩ := hlin_err_bud rfl
          obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
          sep_rw [Entails.of_eq (split2c0_16 (rb0.sp - 0x580#64)),
                  chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
          sym_steps to 0x84c; sym_bind_regs rb84c
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
          have hlen8 : BitVec.ofNat 64 (leBytes64 (keyVal &&& 7#64)).length = 8#64 := by rw [length_leBytes64]
          have hsub8 : 40 - (leBytes64 (keyVal &&& 7#64)).length = 32 := by rw [length_leBytes64]
          exact Reaches.mono_pre (by rw [hlen8, hsub8]; sep_perm)
            (ch_err84c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh (leBytes64 (keyVal &&& 7#64))
              pa_ch sa_ch rb0 rb84c rfl hsp0 hsp_bound (decodeCore_step hc_ret rb84c)
              (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
              hp2_ch hs2_ch hpa_rem2_ch hsa_rem2_ch (herr85c curCh em hem))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to 0x234; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0
            have hlin : mode = .linear := chLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
            subst hlin
            have ⟨hp2_ch, hs2_ch, hpa_rem2_ch, hsa_rem2_ch, _⟩ := hlin_err_bud rfl
            obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
            sep_rw [Entails.of_eq (split2c0_nil (rb0.sp - 0x580#64)),
                    chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
            sym_steps to 0x84c; sym_bind_regs rb84c
            refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre (by sep_perm)
              (ch_err84c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh []
                pa_ch sa_ch rb0 rb84c rfl hsp0 hsp_bound (decodeCore_step hc_ret rb84c)
                (by simpa using nonown_init_8 0x8000000000000005#64 5)
                hp2_ch hs2_ch hpa_rem2_ch hsa_rem2_ch (herr85c curCh em hem))
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_f, hwt_tr8, hwt0, _hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rb238
            exact Reaches.mono_pre (by sep_perm)
              (ch_dispatch deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post paBase saBase curCh0 bs_ch rest_ch0
                len_ch rb0 hsp0 hsp_bound hbs_max hdv0 hr0_le_bs hlen_le herr85c
                (fuel - 1) (fun f' c' r' p' s' rb' hf => ih_strong (fuel - 1) hfuel_lt f' c' r' p' s' rb' hf)
                fr curCh cur_ch rest_f keyVal wt_f pa_ch sa_ch rb238 hfuel_sub hcur_le hlinks_cap hgt hlt_dv
                hwt_tr8 hwt0 hdk (decodeCore_step hc_ret rb238) rfl rfl rfl rfl hloop_eq hbud)

private theorem ch_after_init124 (curM : PqRatchetState) (ch0 : ChainPB) (wt : WireType)
    (cur rest : List (BitVec 8)) (curPhys curSlots : Nat) (rb0 rb124 : MachineRegs)
    (hch0 : ch0 = curM.chain.getD default)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hr_lt_cur : rest.length < cur.length) (hcur_le_bs : cur.length ≤ bs.length)
    (hlinks_cap : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hdk_top : decodeKey cur = .ok ((2#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hc124 : DecodeStateCoreRegs rb0 rb124 sretPtr)
    (hx0_124 : rb124.x0 = wt.toU32.setWidth 64)
    (hx25_124 : rb124.x25 = 8#64)
    (hok_cont : ChainOk644Cont deps sretPtr dataPtr dq bs physAvail slotsAvail R post curM wt rest rb0)
    (herr_cont : ChainErr974Cont deps sretPtr dataPtr dq bs physAvail slotsAvail R post curM wt rest rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x124#64)
      (ChainFlexOwn (mode == .canon) (mode == .canon) block ((rb0.sp - 0x580#64) + 0x190#64) ch0 ∗
        OptVersionNegotiationPBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full curM.versionNegotiation ∗
        OptPqRatchetInnerPBOwn block ((rb0.sp - 0x580#64) + 0x1e0#64) .full curM.inner ∗
        ctx ∗ regsOwn rb124 ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap curPhys curSlots ∗ R)
      post := by
  have _hcode := deps.h_code_ds
  have hv130 := veneerAt_of_all deps.h_ven_ds (off := 0x130)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb160 := hsp_b.2.2.2.1; have hfp := fp_sub_offsets rb0.sp
  have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.1
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlin_of_mm_err : ∀ e, mergeMessage ChainPB.mergeField wt ch0 rest 100 = .error e → mode = .linear := by
    intro e hmm
    cases mode with
    | linear => rfl
    | canon =>
      obtain ⟨hch_none, _, _, _, _, _, _, _, _, _, _, _, hmm1, _⟩ := top_chain_canon_peel hcur_ne hdk_top hbud_top
      have hdef : ch0 = default := by rw [hch0, hch_none]; rfl
      rw [hdef] at hmm; rw [hmm] at hmm1; cases hmm1
  have hlin_err_bud : mode = .linear →
      2 * prostErrStepPhys ≤ curPhys ∧ 2 * prostErrStepSlots ≤ curSlots ∧
      physAvail - deps.physNeedU bs ≤ curPhys - 2 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ curSlots - 2 * prostErrStepSlots ∧
      prostErrStepPhys + deps.codec.varintPhys ≤ curPhys ∧
      prostErrStepSlots + deps.codec.varintSlots ≤ curSlots ∧
      physAvail - deps.physNeedU bs ≤ curPhys - deps.codec.varintPhys - prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ curSlots - deps.codec.varintSlots - prostErrStepSlots := by
    intro hm; subst hm
    rcases hbud_top with ⟨hphys_in, hslots_in, hpa_cur, hsa_cur⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hsl_p := top_linear_slack (sLen := cur.length) hcur_le_bs hphys_in hpa_cur
    have hsl_s := top_linear_slack (sLen := cur.length) hcur_le_bs hslots_in hsa_cur
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hch0_links : ch0.links.length = pqChainLinksLen curM := by
    unfold pqChainLinksLen; rw [hch0]; rcases curM.chain with _ | c <;> rfl
  let R_ch :=
    OptVersionNegotiationPBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full curM.versionNegotiation ∗
    OptPqRatchetInnerPBOwn block ((rb0.sp - 0x580#64) + 0x1e0#64) .full curM.inner ∗ R
  have herr_of_mm : ∀ chErr e, mergeMessage ChainPB.mergeField wt ch0 rest 100 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post chErr rb0 := by
    intro chErr e hmm
    have hmm' := hmm; rw [hch0] at hmm'
    have hmf_err : PqRatchetState.mergeField curM 2#32 wt rest RECURSION_LIMIT = .error e := by
      simp only [PqRatchetState.mergeField, show (2#32 == 1#32) = false by decide,
        show (2#32 == 2#32) = true by decide, ↓reduceIte, Bool.false_eq_true,
        RECURSION_LIMIT, mergeOptMessage_err hmm', Bind.bind, Except.bind]
    exact ch_err85c deps sretPtr dataPtr dq bs physAvail slotsAvail R post curM wt rest chErr e rb0
      hsp0 hsp_bound hmf_err herr_cont
  conv in regsOwn _ => rw [regs_ds_norm hc124, hx0_124, hx25_124]
  sym_steps to 0x128; sym_branch hwt_ne2
  · have hnot2 : wt.toU32.setWidth 64 ≠ 2#64 := by simpa using hwt_ne2
    have hwt_ne : wt ≠ .lengthDelimited := fun h =>
      hnot2 ((wt_u64_eq_two_iff wt).mpr h)
    have hmm := mergeMessage_err_of_wt ChainPB.mergeField ch0 rest 100 hwt_ne
    have hlin : mode = .linear := hlin_of_mm_err _ hmm
    subst hlin
    have ⟨hp2, hs2, hpa_rem2, hsa_rem2, _⟩ := hlin_err_bud rfl
    have htr8 : (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl
    sym_bind_regs rb72c
    sep_rw [chainFlexOwn_to_own false false block ((rb0.sp - 0x580#64) + 0x190#64) ch0]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [R_ch]; sep_perm)
      (ch_err72c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post ch0
        (wt.toU32.truncate 8) curPhys curSlots rb0 rb72c rfl hsp0 hsp_bound
        (decodeCore_step hc124 rb72c) htr8 hp2 hs2 hpa_rem2 hsa_rem2 (herr_of_mm ch0 _ hmm))
  · have hwt2 : wt = .lengthDelimited := (wt_u64_eq_two_iff wt).mp (by simpa using hwt_ne2)
    subst hwt2
    have ⟨hdv_p, hdv_s, hdv_ok⟩ :
        deps.codec.varintPhys ≤ curPhys ∧ deps.codec.varintSlots ≤ curSlots ∧
        (mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r)) := by
      cases mode with
      | linear =>
        have ⟨_, _, _, _, hp_v, hs_v, _, _⟩ := hlin_err_bud rfl
        exact ⟨by omega, by omega, Or.inl rfl⟩
      | canon =>
        have ⟨hvp, hvs⟩ := deps.codec.h_canon_varint rfl
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmc, _⟩ := top_chain_canon_peel hcur_ne hdk_top hbud_top
        obtain ⟨_, len', r0', _, _, _, hdv', _, _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
        exact ⟨by omega, by omega, Or.inr ⟨len', r0', hdv'⟩⟩
    sym_steps to 0x130; rw [hfp.1]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs rest curPhys curSlots hrest_max hdv_ok)
    have hc_ret := decodeCore_of_call hc124 hcs
    rcases hdv0 : decodeVarint rest with edv | ⟨len_ch, rest_ch0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hmm := mergeMessage_err_of_dv ChainPB.mergeField ch0 99 hdv0
      have hlin : mode = .linear := hlin_of_mm_err _ hmm
      subst hlin
      have ⟨_, _, _, _, hp_v, hs_v, hpa_v, hsa_v⟩ := hlin_err_bud rfl
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0),
              prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 4),
              chainFlexOwn_to_own false false block ((rb0.sp - 0x580#64) + 0x190#64) ch0]
      sym_open_inv as ⟨hbox_ne⟩
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret]
      sym_steps to 0x138; sym_branch hcbz
      · exfalso; exact hbox_ne (by simpa using hcbz)
      · sym_steps to 0x85c; sym_bind_regs rb85c
        exact Reaches.mono_pre (by dsimp only [R_ch]; sep_perm)
          (herr_of_mm ch0 edv hmm rfl pa' sa' rb85c (decodeCore_step hc_ret rb85c)
            (by omega) (by omega) (by omega) (by omega))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
      have ⟨hr0_lt, _⟩ := decodeVarint_suffix hdv0
      have ⟨hr0_lt64, hr0_le_bs, hlinks_r0⟩ :
          rest_ch0.length < 2 ^ 64 ∧ rest_ch0.length ≤ bs.length ∧
          ch0.links.length + rest_ch0.length ≤ deps.maxEpochCap := by
        clear hok_cont herr_cont herr_of_mm hdv0 hbud_top hlin_err_bud hlin_of_mm_err
        exact ⟨by omega, by omega, by rw [hch0_links]; omega⟩
      sep_rw [subCursor_expose_len ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_ch0]
      sym_open_inv as ⟨R_cur, hr0_sub, hback_cur⟩
      rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by rw [BitVec.add_assoc]; rfl]
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret, hx1_ret]
      sym_steps to 0x200
      rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by rw [BitVec.add_assoc]; rfl] at hback_cur
      sep_rw [hback_cur]
      sym_branch hlo
      · have hnot_le : ¬ (len_ch ≤ BitVec.ofNat 64 rest_ch0.length) := by simpa using hlo
        have hlen_gt : rest_ch0.length < len_ch.toNat := by
          have : ¬ (len_ch.toNat ≤ rest_ch0.length) := fun hle =>
            hnot_le ((subs_hs_iff_le hr0_lt64).mpr hle)
          omega
        have hmm := mergeMessage_err_of_underflow ChainPB.mergeField ch0 99 hdv0 hlen_gt
        have hlin : mode = .linear := hlin_of_mm_err _ hmm
        subst hlin
        have ⟨hp2, hs2, hpa_rem2, hsa_rem2, _⟩ := hlin_err_bud rfl
        sep_rw [Entails.of_eq (split2c0_nil (rb0.sp - 0x580#64)),
                chainFlexOwn_to_own false false block ((rb0.sp - 0x580#64) + 0x190#64) ch0]
        sym_steps to 0x84c; sym_bind_regs rb84c
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by dsimp only [R_ch]; sep_perm)
          (ch_err84c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post ch0 []
            curPhys curSlots rb0 rb84c rfl hsp0 hsp_bound (decodeCore_step hc_ret rb84c)
            (by simpa using nonown_init_8 0x8000000000000007#64 7)
            hp2 hs2 hpa_rem2 hsa_rem2 (herr_of_mm ch0 _ hmm))
      · have hlen_le : len_ch.toNat ≤ rest_ch0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hlo)
        obtain ⟨paBase, saBase, hbud0, hbud_exit⟩ :=
          chLoopBudgetU_enter hch0 hcur_ne hdk_top hr_lt_cur hdv0 hr0_lt hlen_le hbud_top
        sym_bind_regs rb204
        exact Reaches.mono_pre (by dsimp only [R_ch]; sep_perm)
          (ch_loop deps sretPtr dataPtr dq bs physAvail slotsAvail post paBase saBase ch0 rest rest_ch0 len_ch rb0 R_ch
            hsp0 hsp_bound hbs_max hdv0 hr0_sub hr0_le_bs hlen_le
            (fun fr ch' pa_ch sa_ch rb644 hmm hlinks_out hlin_out hcan_out hc644 hx25_644 hx20_644 => by
              have hmm' := hmm; rw [hch0] at hmm'
              have hmf_ok : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest RECURSION_LIMIT =
                  .ok ({ curM with chain := some ch' }, rest_ch0.drop len_ch.toNat) := by
                simp only [PqRatchetState.mergeField, show (2#32 == 1#32) = false by decide,
                  show (2#32 == 2#32) = true by decide, ↓reduceIte, Bool.false_eq_true,
                  RECURSION_LIMIT, mergeOptMessage_ok hmm', Bind.bind, Except.bind]
              have hdrop_le : (rest_ch0.drop len_ch.toNat).length ≤ rest.length := by
                clear hok_cont herr_cont herr_of_mm hdv0 hmm hmm' rb204 hbud_top hbud0 hbud_exit hlin_err_bud hlin_of_mm_err
                rw [List.length_drop]; omega
              have htop' := hbud_exit ch' pa_ch sa_ch hmm hlin_out hcan_out
              have hpq_fold : (OptVersionNegotiationPBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full curM.versionNegotiation ∗
                  ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full ch' ∗
                  OptPqRatchetInnerPBOwn block ((rb0.sp - 0x580#64) + 0x1e0#64) .full curM.inner) ⊢
                  PqRatchetStatePBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full { curM with chain := some ch' } := by
                unfold PqRatchetStatePBOwn OptChainPBOwn; dsimp only
                rw [show ((rb0.sp - 0x580#64) + 0x160#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x190#64 by rw [BitVec.add_assoc]; rfl,
                    show ((rb0.sp - 0x580#64) + 0x160#64) + 0x80#64 = (rb0.sp - 0x580#64) + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
                exact pure_sepConj_intro_left hb160 Entails.rfl
              dsimp only [R_ch]
              sep_rw [chainFlexOwn_to_own (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) ch', hpq_fold]
              exact Reaches.mono_pre (by sep_perm)
                (hok_cont ch' (rest_ch0.drop len_ch.toNat) pa_ch sa_ch rb644 hmf_ok hdrop_le
                  hlinks_out htop' hc644 hx25_644 hx20_644))
            herr_of_mm
            (rest_ch0.length - (rest_ch0.length - len_ch.toNat)) (mode == .canon) ch0 rest_ch0 curPhys curSlots rb204
            (Nat.le_refl _) (Nat.le_refl _) hlinks_r0 (decodeCore_step hc_ret rb204)
            (sub_len_bv hr0_lt64 hlen_le) rfl rfl hbud0)

/-- Verified unified step theorem for Tag 2 (`PqRatchetState.mergeField curM 2#32 wt rest 100`) at
`_RNvCs9vWyNfiRYgx_4spqr12decode_state + 0xfc`. -/
theorem decode_state_chain_step_ok (curM : PqRatchetState) (wt : WireType)
    (cur rest : List (BitVec 8)) (curPhys curSlots : Nat) (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hr_lt_cur : rest.length < cur.length) (hcur_le_bs : cur.length ≤ bs.length)
    (hlinks_cap : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hdk_top : decodeKey cur = .ok ((2#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx25 : rb.x25 = 8#64)
    (hx0 : rb.x0 = wt.toU32.setWidth 64)
    (hok_cont : ChainOk644Cont deps sretPtr dataPtr dq bs physAvail slotsAvail R post curM wt rest rb0)
    (herr_cont : ChainErr974Cont deps sretPtr dataPtr dq bs physAvail slotsAvail R post curM wt rest rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xfc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full curM ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap curPhys curSlots ∗ R)
      post := by
  have _hcode := deps.h_code_ds
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hb190 := hsp_b.2.2.2.2.1
  dsimp only [PqRatchetStatePBOwn]; sym_open_inv as ⟨_⟩
  rw [show ((rb0.sp - 0x580#64) + 0x160#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x190#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x160#64) + 0x80#64 = (rb0.sp - 0x580#64) + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0, hx25]
  rcases hch_opt : curM.chain with _ | ch0
  · dsimp only [OptChainPBOwn]; sym_open_inv [ptsToU64] as ⟨tail, _, htail⟩
    rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 8#64 = (rb0.sp - 0x580#64) + 0x198#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x108
    have hback_u64 : ptsTo ((rb0.sp - 0x580#64) + 0x190#64) .full (leBytes64 vecNoneNicheWord) =
        ptsToU64 ((rb0.sp - 0x580#64) + 0x190#64) .full vecNoneNicheWord := rfl
    rw [hback_u64]
    refine reaches_optChain_none_prep ((rb0.sp - 0x580#64) + 0x190#64) hb190 htail
      (by rw [BitVec.add_assoc, show (0x190#64 + 8#64 : BitVec 64) = 0x198#64 from rfl]; sep_frame; exact Entails.rfl)
      fun tail8 htail8 => ?_
    rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x10#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x40#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x1b0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x28#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x58#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x30#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x60#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x40#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x70#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x4c#64 = (rb0.sp - 0x580#64) + 0x1dc#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x124; sym_bind_regs rb124
    have hdef := chainFlex_default_of_writes (mode == .canon) (mode == .canon) block ((rb0.sp - 0x580#64) + 0x190#64) hb190 htail8
    rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 0x10#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x40#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x1b0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x28#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x58#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x30#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x60#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x40#64 = ((rb0.sp - 0x580#64) + 0x160#64) + 0x70#64 by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x4c#64 = (rb0.sp - 0x580#64) + 0x1dc#64 by rw [BitVec.add_assoc]; rfl] at hdef
    sep_rw [hdef]
    exact Reaches.mono_pre (by sep_perm)
      (ch_after_init124 deps sretPtr dataPtr dq bs physAvail slotsAvail R post curM default wt
        cur rest curPhys curSlots rb0 rb124 (by simp [hch_opt]) hsp0 hsp_bound hbs_max hr_lt_cur hcur_le_bs
        hlinks_cap hdk_top hbud_top (decodeCore_step hcore rb124) rfl rfl hok_cont herr_cont)
  · have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hnone := (top_chain_canon_peel hcur_ne hdk_top hbud_top).1
        rw [hch_opt] at hnone; nomatch hnone
    subst hlin
    dsimp only [OptChainPBOwn]
    sep_rw [chainPB_expose_cap block ((rb0.sp - 0x580#64) + 0x190#64) ch0]
    sym_open_inv as ⟨cap1, R_c, hcap1, hback_ch⟩
    sym_steps to 0x104; sym_branch hcmn_ne
    · sym_bind_regs rb124
      sep_rw [hback_ch, chainPBOwn_to_flex_false block ((rb0.sp - 0x580#64) + 0x190#64) ch0]
      exact Reaches.mono_pre (by rw [show (BudgetMode.linear == BudgetMode.canon) = false from rfl]; sep_perm)
        (ch_after_init124 deps sretPtr dataPtr dq bs physAvail slotsAvail R post curM ch0 wt
          cur rest curPhys curSlots rb0 rb124 (by simp [hch_opt]) hsp0 hsp_bound hbs_max hr_lt_cur hcur_le_bs
          hlinks_cap hdk_top hbud_top (decodeCore_step hcore rb124) rfl rfl hok_cont herr_cont)
    · exfalso; exact cap_add_one_ne_zero hcap1 (by simpa using hcmn_ne)

end ChainTop

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain
