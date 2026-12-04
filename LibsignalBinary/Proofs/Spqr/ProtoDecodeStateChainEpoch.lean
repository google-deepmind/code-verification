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
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochStep -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Inlined `ChainEpochPB::merge` Loop & Tag 3 `links` (`ProtoDecodeStateChainEpoch`)

Proves `0-sorry` theorem `chain_links_step_ok` (`0x258..0x2e0`, `0x3c0..0x4d4`) for Tag 3
(`links: Vec<ChainEpoch>`) inside Tag 2 (`ChainPB`) of `_RNvCs9vWyNfiRYgx_4spqr12decode_state`,
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_emp sepConj_mono_right sepExists_intro
  pure_intro pure_sepConj_intro_left pure_sepConj_elim_left
  ptsToUninit_merge_step length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ChainEpochPB ChainPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey mergeMessage mergeRepeatedMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom decodeVarint_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostDecodeErrOwn_mono prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (subs_hs_iff_le
  ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq
  err_ptr_ne_zero reaches_forget_sub_cursor nonown_init_8 nonown_init_append)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode sub_decode_varint_u_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (regs_ds_norm decodeCore_step
  fp_sub_offsets ds_sp_bounds top_linear_slack protoPrefixStep_chainEpochPB_mergeField
  sub_len_bv reaches_chainEpoch_init_default ChainFlexOwn chainFlexOwn_to_own
  LinksEntryBudgetU EpLoopBudgetU linksEntryBudgetU_lin_of_wt linksEntryBudgetU_has_dv
  linksEntryBudgetU_lin_of_dv_err linksEntryBudgetU_lin_of_underflow linksEntryBudgetU_to_epLoop
  epLoopBudgetU_exit epLoopBudgetU_lin_of_eof epLoopBudgetU_has_varint epLoopBudgetU_lin_of_dk_err)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop (decodeCore_of_call ChainErr85cAt
  ep_err_ab4 ep_drop798 ep_err788)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush (mergeMessage_err_of_eof
  mergeMessage_ok_of_exit mergeMessage_err_of_dk ChainOk204At ep_push27c)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochStep (mergeMessage_err_of_wt
  mergeMessage_err_of_dv mergeMessage_err_of_underflow EpIH ep_dispatch)

theorem subCursor_expose_len (bufPtrPtr slicePtr basePtr : BitVec 64)
    (baseBs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ⊢
      ∃ₛ R_cur : SepProp,
        ⌜cur = baseBs.drop (baseBs.length - cur.length)⌝ ∗
        ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗ R_cur ∗
        ⌜(ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗ R_cur) ⊢
          ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur⌝ := by
  unfold ProstSubCursorOwn ProstBufCursorOwn
  apply pure_sepConj_elim_left; intro h1
  apply pure_sepConj_elim_left; intro h2
  let R_cur :=
    ptsToU64 bufPtrPtr .full slicePtr ∗
    ptsToU64 slicePtr .full (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length))
  have hback : (ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗ R_cur) ⊢
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur := by
    unfold ProstSubCursorOwn ProstBufCursorOwn
    refine pure_sepConj_intro_left h1 (pure_sepConj_intro_left h2 ?_)
    dsimp only [R_cur, ptsToU64]; sep_perm
  refine Entails.trans ?_ (sepExists_intro _ R_cur)
  refine pure_sepConj_intro_left h1.2.2 ?_
  refine Entails.trans (by dsimp only [R_cur, ptsToU64]; sep_perm :
    _ ⊢ ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗ R_cur) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (sepConj_mono_right _ (pure_intro hback)))

theorem sub_cursor_eq_drop {baseBs rest0 cur : List (BitVec 8)} {len : Nat}
    (hcur : cur = baseBs.drop (baseBs.length - cur.length))
    (hr0 : rest0 = baseBs.drop (baseBs.length - rest0.length))
    (hr0_le : rest0.length ≤ baseBs.length) (hlen_le : len ≤ rest0.length)
    (hcur_len : cur.length = rest0.length - len) :
    cur = rest0.drop len := by
  rw [hcur, hr0, List.drop_drop]; congr 1; omega

private theorem and7_eq2_iff_truncate8 (x : BitVec 64) :
    (x &&& 7#64) = 2#64 ↔ (x &&& 7#64).truncate 8 = 2#8 :=
  ⟨fun h => by rw [h]; rfl, fun h => by
    have hmask : ∀ j : Fin 64, ((7#64)[j.val] = false ∧ (2#64)[j.val] = false) ∨ j.val < 8 := by decide
    ext i hi
    by_cases hi8 : i < 8
    · have heq := congrArg (fun b : BitVec 8 => b[i]'hi8) h
      (rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at heq ⊢); all_goals exact heq
    · rcases hmask ⟨i, hi⟩ with ⟨hm7, hm2⟩ | hlt
      · simp [hm7, hm2]
      · exact absurd hlt hi8⟩

section ChainEpochLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (R_ch : SepProp) (post : BitVec 64 → SepProp)

set_option maxHeartbeats 400000 in
private theorem ep_loop (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f rest_ep0 : List (BitVec 8))
    (len_ep limit_ch : BitVec 64) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hrf_lt_bs : rest_f.length < bs.length)
    (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0))
    (hr0_sub : rest_ep0 = bs.drop (bs.length - rest_ep0.length))
    (hr0_lt : rest_ep0.length < rest_f.length)
    (hlen_le : len_ep.toNat ≤ rest_ep0.length)
    (hok204 : ChainOk204At deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f limit_ch rb0)
    (herr85c : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0)
    (fuel : Nat) :
    EpIH deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch rb0 fuel := by
  refine Nat.strongRecOn fuel (fun fuel ih_strong curEp cur_ep pa_ep sa_ep rb
      hfuel hcur_le hcore hx20 hx25 hx27 hloop_eq hbud => ?_)
  have _hcode := deps.h_code_ds
  have hv3f4 := veneerAt_of_all deps.h_ven_ds (off := 0x3f4)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hfp := fp_sub_offsets rb0.sp
  have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.1
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have ⟨hcur_lt64, hlim_lt64, hcur_max, hr0_le_bs⟩ :
      cur_ep.length < 2 ^ 64 ∧ rest_ep0.length - len_ep.toNat < 2 ^ 64 ∧
      cur_ep.length ≤ deps.codec.maxWireLen ∧ rest_ep0.length ≤ bs.length := by
    clear hloop_eq ih_strong hok204 herr85c hdv0 hr0_sub hbud
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hlin_err_bud : mode = .linear →
      3 * prostErrStepPhys ≤ pa_ep ∧ 3 * prostErrStepSlots ≤ sa_ep ∧
      physAvail - deps.physNeedU bs ≤ pa_ep - 3 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ep - 3 * prostErrStepSlots ∧
      2 * prostErrStepPhys + deps.codec.varintPhys ≤ pa_ep ∧
      2 * prostErrStepSlots + deps.codec.varintSlots ≤ sa_ep ∧
      physAvail - deps.physNeedU bs ≤ pa_ep - deps.codec.varintPhys - 2 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ep - deps.codec.varintSlots - 2 * prostErrStepSlots := by
    intro hm; subst hm
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hstp_b := deps.codec.stepPhys_bounds; have hsts_b := deps.codec.stepSlots_bounds
    have hsl_p : physAvail - deps.physNeedU bs + deps.codec.stepPhys * cur_ep.length +
        2 * deps.codec.stepPhys + 6 * deps.codec.errPhys ≤ pa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hphys_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.topStepPhys] at h0 hpa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + cur_ep.length + 2 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left deps.codec.stepPhys h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 2] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ deps.growEpochPhys)); omega
    have hsl_s : slotsAvail - deps.slotsNeedU bs + deps.codec.stepSlots * cur_ep.length +
        2 * deps.codec.stepSlots + 6 * deps.codec.errSlots ≤ sa_ep := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hslots_in (Nat.le_refl _)
      dsimp only [SpqrDecodeStateDepsU.slotsNeedU, SpqrDecodeStateDepsU.topStepSlots] at h0 hsa_ep ⊢
      have h1 : (rest_ep0.length - cur_ep.length) + cur_ep.length + 2 ≤ rest_f.length + 1 := by omega
      have h2 := Nat.mul_le_mul_left deps.codec.stepSlots h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ 2] at h2
      have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ deps.growEpochSlots)); omega
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hsplit428_nil : ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 =
      (ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 8 ∗ ptsTo ((rb0.sp - 0x580#64) + 0x428#64 + 8#64) .full [] ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64 + 8#64 + BitVec.ofNat 64 ([] : List (BitVec 8)).length) 40) := by
    simp only [Carbon.ptsTo_nil, emp_sepConj, List.length_nil]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64) (m := 8) (n := 40) (by decide)).symm
  have hsplit428_16 : ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 =
      (ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 8 ∗
       ptsToUninit ((rb0.sp - 0x60#64) + (-0xf0#64 : BitVec 64)) 8 ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64 + 8#64 + 8#64) 32) := by
    have m0 := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64) (m := 8) (n := 40) (by decide)).symm
    have m1 := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64 + 8#64) (m := 8) (n := 32) (by decide)).symm
    rw [hfp.2.2.2.1]; rw [m0, m1]
  sep_rw [subCursor_expose_len ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs cur_ep]
  sym_open_inv as ⟨R_cur, hcur_sub, hback_cur⟩
  rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by rw [BitVec.add_assoc]; rfl]
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx25, hx27, hx20]
  sym_steps to 0x3ec
  rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by rw [BitVec.add_assoc]; rfl] at hback_cur
  sep_rw [hback_cur]
  sym_branch hls
  · sym_branch heq
    · have heq_lim : cur_ep.length = rest_ep0.length - len_ep.toNat := by
        simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using heq
      have hmm := mergeMessage_ok_of_exit protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le heq_lim hloop_eq
      have hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
          .ok ({ curCh with links := curCh.links ++ [curEp] }, rest_ep0.drop len_ep.toNat) := by
        simp only [ChainPB.mergeField, show (3#32 == 1#32) = false by decide,
          show (3#32 == 2#32) = false by decide, show (3#32 == 3#32) = true by decide,
          ↓reduceIte, Bool.false_eq_true, mergeRepeatedMessage, hmm, Bind.bind, Except.bind]
      have hlt_rf : (rest_ep0.drop len_ep.toNat).length < rest_f.length := by rw [List.length_drop]; omega
      have ⟨hlin_push, hcan_push⟩ := epLoopBudgetU_exit hrf_lt_bs hr0_lt hlen_le heq_lim hbud
      have hcur_drop := sub_cursor_eq_drop hcur_sub hr0_sub hr0_le_bs hlen_le heq_lim
      conv in ProstSubCursorOwn _ _ _ _ cur_ep => rw [hcur_drop]
      sym_bind_regs rb27c
      exact Reaches.mono_pre (by sep_perm)
        (ep_push27c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr
          curCh curEp rest_f (rest_ep0.drop len_ep.toNat) limit_ch pa_ep sa_ep rb0 rb27c hsp0 hsp_bound
          (decodeCore_step hcore rb27c) rfl hmf hlt_rf hmax_cap hlin_push hcan_push hok204)
    · have hle_lim : cur_ep.length ≤ rest_ep0.length - len_ep.toNat := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
      have hne_lim : cur_ep.length ≠ rest_ep0.length - len_ep.toNat := by
        simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using heq
      have hlin : mode = .linear := epLoopBudgetU_lin_of_eof hle_lim hne_lim hbud
      subst hlin
      have ⟨hp3_ep, hs3_ep, hpa_rem3_ep, hsa_rem3_ep, _⟩ := hlin_err_bud rfl
      obtain ⟨em, hem⟩ := mergeMessage_err_of_eof protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hle_lim hne_lim hloop_eq
      sep_rw [Entails.of_eq hsplit428_nil,
              chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_steps to 0x788; sym_bind_regs rb788
      refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_perm)
        (ep_err788 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh curEp []
          pa_ep sa_ep rb0 rb788 rfl hsp0 hsp_bound (decodeCore_step hcore rb788)
          (by simpa using nonown_init_8 0x8000000000000008#64 8) hp3_ep hs3_ep hpa_rem3_ep hsa_rem3_ep (herr85c em hem))
  · have hgt : rest_ep0.length - len_ep.toNat < cur_ep.length := by
      have : ¬ (cur_ep.length ≤ rest_ep0.length - len_ep.toNat) := by
        simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
      omega
    have ⟨hdv_p, hdv_s, hok_dv⟩ := epLoopBudgetU_has_varint hrf_lt_bs hr0_lt hcur_le hgt hbud
    sym_steps to 0x3f4; rw [hfp.1]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs cur_ep pa_ep sa_ep hcur_max hok_dv)
    have hc_ret := decodeCore_of_call hcore hcs
    rcases hdv_k : decodeVarint cur_ep with edv | ⟨keyVal, rest_e⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hdk_none : (decodeKey cur_ep).toOption = none := by
        simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]
      have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_none hbud
      subst hlin
      have ⟨_, _, _, _, hp_dv, hs_dv, hpr_dv, hsr_dv⟩ := hlin_err_bud rfl
      sep_rw [prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3),
              chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_none hloop_eq
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret]
      sym_steps to 0x798; sym_bind_regs rb798
      exact Reaches.mono_pre (by sep_perm)
        (ep_drop798 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh curEp
          pa' sa' rb0 rb798 rfl hsp0 hsp_bound (decodeCore_step hc_ret rb798)
          (by omega) (by omega) (by omega) (by omega) (herr85c em hem))
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hlt_dv := decodeVarint_length_lt hdv_k
      have ⟨hfuel_lt, hfuel_sub⟩ :
          fuel - 1 < fuel ∧ cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1 ≤ fuel - 1 := by
        clear hloop_eq ih_strong hok204 herr85c hdv0 hr0_sub hdv_k hls hbud; exact ⟨by omega, by omega⟩
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret, hx1_ret]
      sym_steps to 0x400; sym_branch hhi32
      · have hdk_err := decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)
        have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
        subst hlin
        have ⟨hp3_ep, hs3_ep, hpa_rem3_ep, hsa_rem3_ep, _⟩ := hlin_err_bud rfl
        obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
        sep_rw [Entails.of_eq hsplit428_16,
                chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
        sym_steps to 0x788; rw [hfp.2.2.2.1]; sym_bind_regs rb788
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
        have hlen8 : BitVec.ofNat 64 (leBytes64 keyVal).length = 8#64 := by rw [length_leBytes64]
        have hsub8 : 40 - (leBytes64 keyVal).length = 32 := by rw [length_leBytes64]
        exact Reaches.mono_pre (by rw [hlen8, hsub8]; sep_perm)
          (ep_err788 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh curEp
            (leBytes64 keyVal) pa_ep sa_ep rb0 rb788 rfl hsp0 hsp_bound (decodeCore_step hc_ret rb788)
            (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide))
            hp3_ep hs3_ep hpa_rem3_ep hsa_rem3_ep (herr85c em hem))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to 0x40c; sym_branch hwt6
        · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
          have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
          subst hlin
          have ⟨hp3_ep, hs3_ep, hpa_rem3_ep, hsa_rem3_ep, _⟩ := hlin_err_bud rfl
          obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
          sep_rw [Entails.of_eq hsplit428_16,
                  chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
          sym_steps to 0x788; rw [hfp.2.2.2.1]; sym_bind_regs rb788
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
          have hlen8 : BitVec.ofNat 64 (leBytes64 (keyVal &&& 7#64)).length = 8#64 := by rw [length_leBytes64]
          have hsub8 : 40 - (leBytes64 (keyVal &&& 7#64)).length = 32 := by rw [length_leBytes64]
          exact Reaches.mono_pre (by rw [hlen8, hsub8]; sep_perm)
            (ep_err788 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh curEp
              (leBytes64 (keyVal &&& 7#64)) pa_ep sa_ep rb0 rb788 rfl hsp0 hsp_bound (decodeCore_step hc_ret rb788)
              (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide))
              hp3_ep hs3_ep hpa_rem3_ep hsa_rem3_ep (herr85c em hem))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to 0x414; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0
            have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
            subst hlin
            have ⟨hp3_ep, hs3_ep, hpa_rem3_ep, hsa_rem3_ep, _⟩ := hlin_err_bud rfl
            obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
            sep_rw [Entails.of_eq hsplit428_nil,
                    chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
            sym_steps to 0x788; sym_bind_regs rb788
            refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre (by sep_perm)
              (ep_err788 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh curEp []
                pa_ep sa_ep rb0 rb788 rfl hsp0 hsp_bound (decodeCore_step hc_ret rb788)
                (by simpa using nonown_init_8 0x8000000000000005#64 5)
                hp3_ep hs3_ep hpa_rem3_ep hsa_rem3_ep (herr85c em hem))
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_e, hwt_tr8, _hwt0, _hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rb418
            exact Reaches.mono_pre (by sep_perm)
              (ep_dispatch deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr
                curCh rest_f rest_ep0 len_ep limit_ch rb0 hsp0 hsp_bound hbs_max hrf_lt_bs hdv0 hr0_lt hlen_le
                herr85c (fuel - 1) (fun e' c' p' s' r' hf => ih_strong (fuel - 1) hfuel_lt e' c' p' s' r' hf)
                curEp cur_ep rest_e keyVal wt_e pa_ep sa_ep rb418 hfuel_sub hcur_le hgt hlt_dv hwt_tr8 hdk
                (decodeCore_step hc_ret rb418) rfl rfl rfl rfl rfl hloop_eq hbud)

set_option maxHeartbeats 400000 in
theorem chain_links_step_ok (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (wt_f : WireType) (rest_f : List (BitVec 8))
    (limit_ch : BitVec 64) (pa_ch sa_ch : Nat) (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hrf_lt_bs : rest_f.length < bs.length)
    (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hbud : LinksEntryBudgetU deps bs physAvail slotsAvail epBaseP epBaseS curCh wt_f rest_f pa_ch sa_ch)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx0_wt : rb.x0.truncate 8 = wt_f.toU32.truncate 8)
    (hx0_hi : rb.x0 = rb.x0 &&& 7#64)
    (hx20 : rb.x20 = limit_ch)
    (hok204 : wt_f = .lengthDelimited →
      ChainOk204At deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f limit_ch rb0)
    (herr85c : ∀ e, ChainPB.mergeField curCh 3#32 wt_f rest_f 99 = .error e →
      ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x258#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f ∗
        ptsTo dataPtr dq bs ∗
        ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa_ch sa_ch ∗ R_ch)
      post := by
  have _hcode := deps.h_code_ds
  have hv270 := veneerAt_of_all deps.h_ven_ds (off := 0x270)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb2c0 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 0x70 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  have hfp := fp_sub_offsets rb0.sp
  have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.1
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by omega
  have hlin_err_bud : mode = .linear →
      3 * prostErrStepPhys ≤ pa_ch ∧ 3 * prostErrStepSlots ≤ sa_ch ∧
      physAvail - deps.physNeedU bs ≤ pa_ch - 3 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ch - 3 * prostErrStepSlots ∧
      2 * prostErrStepPhys + deps.codec.varintPhys ≤ pa_ch ∧
      2 * prostErrStepSlots + deps.codec.varintSlots ≤ sa_ch ∧
      physAvail - deps.physNeedU bs ≤ pa_ch - deps.codec.varintPhys - 2 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ch - deps.codec.varintSlots - 2 * prostErrStepSlots := by
    intro hm; subst hm
    rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
    have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
    have hstp_b := deps.codec.stepPhys_bounds; have hsts_b := deps.codec.stepSlots_bounds
    have hsl_p := top_linear_slack (sLen := rest_f.length + 1) (by omega) hphys_in hpa_ch
    have hsl_s := top_linear_slack (sLen := rest_f.length + 1) (by omega) hslots_in hsa_ch
    have hts_p : deps.codec.stepPhys ≤ deps.topStepPhys := Nat.le_add_right _ _
    have hts_s : deps.codec.stepSlots ≤ deps.topStepSlots := Nat.le_add_right _ _
    have h1_p : deps.topStepPhys ≤ deps.topStepPhys * (rest_f.length + 1) :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left deps.topStepPhys (by omega))
    have h1_s : deps.topStepSlots ≤ deps.topStepSlots * (rest_f.length + 1) :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left deps.topStepSlots (by omega))
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hsl_p hsl_s ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have htr_7 : (rb.x0 &&& 7#64).truncate 8 = wt_f.toU32.truncate 8 := by rw [← hx0_hi]; exact hx0_wt
  have hx0_eq2_iff : (rb.x0 &&& 7#64) = 2#64 ↔ wt_f = .lengthDelimited := by
    rw [and7_eq2_iff_truncate8, htr_7]; cases wt_f <;> decide
  conv in regsOwn _ =>
    rw [regs_ds_norm hcore, hx20]
    conv in rb.x0 => rw [hx0_hi]
  sym_steps to 0x25c; sym_branch hwt_ne2
  · have hnot2 : rb.x0 &&& 7#64 ≠ 2#64 := by simpa using hwt_ne2
    have hwt_ne : wt_f ≠ .lengthDelimited := fun h => hnot2 (hx0_eq2_iff.mpr h)
    have hlin : mode = .linear := linksEntryBudgetU_lin_of_wt hwt_ne hbud
    subst hlin
    have ⟨hp3_ch, hs3_ch, hpa_rem3_ch, hsa_rem3_ch, _⟩ := hlin_err_bud rfl
    have hmf_wt : ChainPB.mergeField curCh 3#32 wt_f rest_f 99 = .error (.unexpectedWireType .lengthDelimited wt_f) := by
      simp [ChainPB.mergeField, mergeRepeatedMessage, mergeMessage_err_of_wt _ _ _ _ hwt_ne, Bind.bind, Except.bind]
    sym_bind_regs rbab4
    sep_rw [chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm)
      (ep_err_ab4 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh
        (wt_f.toU32.truncate 8) pa_ch sa_ch rb0 rbab4 rfl hsp0 hsp_bound (decodeCore_step hcore rbab4)
        htr_7 hp3_ch hs3_ch hpa_rem3_ch hsa_rem3_ch (herr85c _ hmf_wt))
  · have hwt2 : wt_f = .lengthDelimited := hx0_eq2_iff.mp (by simpa using hwt_ne2)
    subst hwt2
    have hsplit2c0 : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 =
        (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 8 ∗
         ptsToUninit (((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64) 48 ∗
         ptsToUninit ((rb0.sp - 0x580#64) + 0x2f8#64) 8 ∗
         ptsToUninit (((rb0.sp - 0x580#64) + 0x2c0#64) + 0x40#64) 48 ∗
         ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0) := by
      have m0 := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x2c0#64) (m := 8) (n := 344) (by decide)).symm
      have m1 : ptsToUninit (((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64) 344 =
          ptsToUninit (((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64) 48 ∗
          ptsToUninit ((rb0.sp - 0x580#64) + 0x2f8#64) 296 := by
        have h := (ptsToUninit_merge_step (base := ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64) (m := 48) (n := 296) (by decide)).symm
        have ha : (((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64) + BitVec.ofNat 64 48 = (rb0.sp - 0x580#64) + 0x2f8#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
        rwa [ha] at h
      have m2 : ptsToUninit ((rb0.sp - 0x580#64) + 0x2f8#64) 296 =
          ptsToUninit ((rb0.sp - 0x580#64) + 0x2f8#64) 8 ∗
          ptsToUninit (((rb0.sp - 0x580#64) + 0x2c0#64) + 0x40#64) 288 := by
        have h := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x2f8#64) (m := 8) (n := 288) (by decide)).symm
        rwa [BitVec.add_assoc, show (0x2f8#64 + BitVec.ofNat 64 8) = 0x300#64 from rfl,
             show (rb0.sp - 0x580#64) + 0x300#64 = ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x40#64 by rw [BitVec.add_assoc]; rfl] at h
      have m3 : ptsToUninit (((rb0.sp - 0x580#64) + 0x2c0#64) + 0x40#64) 288 =
          ptsToUninit (((rb0.sp - 0x580#64) + 0x2c0#64) + 0x40#64) 48 ∗
          ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 := by
        have h := (ptsToUninit_merge_step (base := ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x40#64) (m := 48) (n := 0xf0) (by decide)).symm
        have ha : (((rb0.sp - 0x580#64) + 0x2c0#64) + 0x40#64) + BitVec.ofNat 64 48 = (rb0.sp - 0x580#64) + 0x330#64 := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
        rwa [ha] at h
      rw [m0, m1, m2, m3]
    sep_rw [Entails.of_eq hsplit2c0]
    sym_steps to 0x270
    rw [hfp.1]
    have h2c0_u64 : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 vecNoneNicheWord) =
        ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full vecNoneNicheWord := rfl
    have h2f8_u64 : ptsTo ((rb0.sp - 0x580#64) + 0x2f8#64) .full (leBytes64 vecNoneNicheWord) =
        ptsToU64 (((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64) .full vecNoneNicheWord := by
      rw [BitVec.add_assoc]; rfl
    rw [h2c0_u64, h2f8_u64]
    refine reaches_chainEpoch_init_default block ((rb0.sp - 0x580#64) + 0x2c0#64) hb2c0
      (by sep_frame; exact Entails.rfl) ?_
    have ⟨hdv_p, hdv_s, hok_dv⟩ := linksEntryBudgetU_has_dv hrf_lt_bs hbud
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64)
      dataPtr dq bs rest_f pa_ch sa_ch hrf_max hok_dv)
    have hc_ret := decodeCore_of_call hcore hcs
    rcases hdv0 : decodeVarint rest_f with edv | ⟨len_ep, rest_ep0⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hlin : mode = .linear := linksEntryBudgetU_lin_of_dv_err hdv0 hbud
      subst hlin
      have ⟨_, _, _, _, hp_dv, hs_dv, hpr_dv, hsr_dv⟩ := hlin_err_bud rfl
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0),
              prostDecodeErrOwn_mono block rb_ret.x1 (by decide : 0 ≤ 3),
              chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
      sym_open_inv as ⟨hbox_ne⟩
      have hmf_dv : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 = .error edv := by
        simp [ChainPB.mergeField, mergeRepeatedMessage, mergeMessage_err_of_dv _ _ 98 hdv0, Bind.bind, Except.bind]
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret]
      sym_steps to 0x278; sym_branch hcbnz
      · sym_bind_regs rb798
        exact Reaches.mono_pre (by sep_perm)
          (ep_drop798 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh default
            pa' sa' rb0 rb798 rfl hsp0 hsp_bound (decodeCore_step hc_ret rb798)
            (by omega) (by omega) (by omega) (by omega) (herr85c edv hmf_dv))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
      have ⟨hr0_lt, _⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest_ep0.length < 2 ^ 64 := by omega
      sep_rw [subCursor_expose_len ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_ep0]
      sym_open_inv as ⟨R_cur, hcur_sub, hback_cur⟩
      rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by rw [BitVec.add_assoc]; rfl]
      conv in regsOwn _ => rw [regs_ds_norm hc_ret, hx0_ret, hx1_ret]
      sym_steps to 0x3c8
      rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by rw [BitVec.add_assoc]; rfl] at hback_cur
      sep_rw [hback_cur]
      sym_branch hhs
      · have hlen_le : len_ep.toNat ≤ rest_ep0.length := (subs_hs_iff_le hr0_lt64).mp (by simpa using hhs)
        sym_bind_regs rb3e4
        exact Reaches.mono_pre (by sep_perm)
          (ep_loop deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr
            curCh rest_f rest_ep0 len_ep limit_ch rb0 hsp0 hsp_bound hbs_max hrf_lt_bs hmax_cap
            hdv0 hcur_sub hr0_lt hlen_le (hok204 rfl)
            (fun em hem => herr85c em (by simp [ChainPB.mergeField, mergeRepeatedMessage, hem, Bind.bind, Except.bind]))
            (rest_ep0.length - (rest_ep0.length - len_ep.toNat)) default rest_ep0 pa_ch sa_ch rb3e4
            (Nat.le_refl _) (Nat.le_refl _) (decodeCore_step hc_ret rb3e4)
            rfl (sub_len_bv hr0_lt64 hlen_le) rfl rfl (linksEntryBudgetU_to_epLoop hdv0 hbud))
      · have hnot_le : ¬ (len_ep ≤ BitVec.ofNat 64 rest_ep0.length) := by simpa using hhs
        have hlen_gt : rest_ep0.length < len_ep.toNat := by
          have : ¬ (len_ep.toNat ≤ rest_ep0.length) := fun hle =>
            hnot_le ((subs_hs_iff_le hr0_lt64).mpr hle)
          omega
        have hlin : mode = .linear := linksEntryBudgetU_lin_of_underflow hdv0 hlen_gt hbud
        subst hlin
        have ⟨hp3_ch, hs3_ch, hpa_rem3_ch, hsa_rem3_ch, _⟩ := hlin_err_bud rfl
        have hmf_uf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 = .error .bufferUnderflow := by
          simp [ChainPB.mergeField, mergeRepeatedMessage, mergeMessage_err_of_underflow _ _ 98 hdv0 hlen_gt, Bind.bind, Except.bind]
        have hsplit428_nil : ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 =
            (ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 8 ∗ ptsTo ((rb0.sp - 0x580#64) + 0x428#64 + 8#64) .full [] ∗
             ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64 + 8#64 + BitVec.ofNat 64 ([] : List (BitVec 8)).length) 40) := by
          simp only [Carbon.ptsTo_nil, emp_sepConj, List.length_nil]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64) (m := 8) (n := 40) (by decide)).symm
        sep_rw [Entails.of_eq hsplit428_nil,
                chainFlexOwn_to_own false fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh]
        sym_steps to 0x788; sym_bind_regs rb788
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_perm)
          (ep_err788 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh default []
            pa_ch sa_ch rb0 rb788 rfl hsp0 hsp_bound (decodeCore_step hc_ret rb788)
            (by simpa using nonown_init_8 0x8000000000000007#64 7)
            hp3_ch hs3_ch hpa_rem3_ch hsa_rem3_ch (herr85c _ hmf_uf))

end ChainEpochLoop

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch
