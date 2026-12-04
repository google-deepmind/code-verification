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
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNFields
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateDispatch
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `spqr::decode_state` Prologue & Top-Level Loop (`ProtoDecodeStateLoop`)

Proves `spqr_decode_state_deps_u_ok` (unified over `BudgetMode`) and `spqr_decode_state_deps_ok`,
verifying the prologue (`0x00..0x78`), empty-slice fast path (`0x660`), and top-level
`PqRatchetState::decode` wire-key loop (`0x7c..0xa4` -> `ds_dispatch_a8`) for `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs Reaches regsOwn
  StackBelow emp ptsTo ptsToU64 ptsToUninit
  sepConj_mono_left sepExists_intro pure_sepConj_intro_left
  ptsToUninit_merge_step length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState spqrDecodeState)
open CryptoVerification.LibsignalSpqrV1.Proto (RECURSION_LIMIT decodeVarint decodeKey)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus3Word PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom
  decodeVarint_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (regs_with_x0 regs_with_x0_x1
  wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec (ofNat_eq_zero_of_lt
  bupd_frame_right u64_to_uninit)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (stp64_split)
open LibsignalBinary.Generated.Spqr (cst8_off0Atom)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeLoopCanon sub_decode_varint_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU pqRatchetStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDeps SpqrDecodeStateDepsU
  TopLoopBudgetU topLoopBudgetU_init topLoopBudgetU_has_varint topLoopBudgetU_lin_of_dk_err
  SavedFrameDecodeState CsAboveD9
  spqrDecodeState_err_of_loopBin topLoopBin_err_of_dk
  reaches_pqRatchetStatePBOwn_default_of_niche_strs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (decode_state_empty660
  decode_state_err974 decode_state_err694)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase (VnCoreRegs x29_sub_8_eq ds_sp_bounds)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNFields (vnRegs_norm vnCore_step vnCore_call)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (chain_epoch_grow_one_u_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateDispatch (and7_eq_wt_u64 forget_sub_cursor_ds
  forget_err_cursor_ds split_2c0_err694 split_2c0_err690 DsIH ds_dispatch_a8)

private theorem csAboveD9_step {rb0 rb1 : MachineRegs} (h : CsAboveD9 rb0 rb1) (rb2 : MachineRegs)
    (hv9 : rb2.simd.v9.truncate 64 = rb1.simd.v9.truncate 64 := by rfl)
    (hv10 : rb2.simd.v10.truncate 64 = rb1.simd.v10.truncate 64 := by rfl)
    (hv11 : rb2.simd.v11.truncate 64 = rb1.simd.v11.truncate 64 := by rfl)
    (hv12 : rb2.simd.v12.truncate 64 = rb1.simd.v12.truncate 64 := by rfl)
    (hv13 : rb2.simd.v13.truncate 64 = rb1.simd.v13.truncate 64 := by rfl)
    (hv14 : rb2.simd.v14.truncate 64 = rb1.simd.v14.truncate 64 := by rfl)
    (hv15 : rb2.simd.v15.truncate 64 = rb1.simd.v15.truncate 64 := by rfl) :
    CsAboveD9 rb0 rb2 := by
  rcases h with ⟨d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨hv9.trans d9, hv10.trans d10, hv11.trans d11, hv12.trans d12,
    hv13.trans d13, hv14.trans d14, hv15.trans d15⟩

/-! ## 1. Inductive Loop Body (`0x7c`) -/

section DecodeStateBody

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (VecShell : SepProp)

private theorem ds_body_7c (rb0 : MachineRegs)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat) :
    ∀ (fuel : Nat),
      DsIH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell rb0 fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih_strong =>
    intro curM cur curPhys curSlots rb hne_cur hfuel hcur_le hvec_cur hlinks_cur hbud hvc hloop
    let sp := rb0.sp - 0x580#64
    have _hcode := deps.h_code_ds
    have hv80 := veneerAt_of_all deps.h_ven_ds (off := 0x80)
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have ⟨hsp_al, _, _, _, _, _, _, _⟩ := ds_sp_bounds hsp0 hsp_b
    have hcur_pos : 0 < cur.length := List.length_pos_iff.mpr hne_cur
    have hneed_dv : deps.codec.varintStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.1
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := topLoopBudgetU_has_varint hne_cur hbud
    have hlin_err_bud : mode = .linear →
        6 * deps.codec.errPhys ≤ curPhys ∧ 6 * deps.codec.errSlots ≤ curSlots ∧
        physAvail - deps.physNeedU bs ≤ curPhys - prostErrStepPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ curSlots - prostErrStepSlots ∧
        physAvail - deps.physNeedU bs ≤ curPhys - deps.codec.varintPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ curSlots - deps.codec.varintSlots := by
      intro hm; subst hm
      rcases hbud with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need ⊢
      have hm1 := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length by omega)
      have hm2 := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length by omega)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    conv in regsOwn _ => rw [vnRegs_norm hvc]
    sym_steps to 0x80
    rw [x29_sub_8_eq rb0.sp]
    sym_call (sub_decode_varint_u_ok deps.codec ((rb0.sp - 0x580#64) + 0x518#64)
      ((rb0.sp - 0x580#64) + 0x150#64) dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok)
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
      have hdk_none : (decodeKey cur).toOption = none := by
        unfold decodeKey; simp [hdv_k, Bind.bind, Except.bind, Except.toOption]
      have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_none hbud
      subst hlin
      have ⟨_, _, _, _, hpa_v, hsa_v⟩ := hlin_err_bud rfl
      have hdec_err := spqrDecodeState_err_of_loopBin hbs_ne
        (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_none))
      conv in regsOwn _ => rw [regs_with_x0 hx0_ret]
      sym_steps to 0x974; sym_bind_regs rb974
      have hvc' := vnCore_call hvc rb974 hcs
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0x150 ∗ ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
           ptsToUninit (sp + 0x150#64) 16) ∗ _)
        exact bupd_frame_right _ (forget_err_cursor_ds sp)
      · refine Reaches.mono_pre ?_
          (decode_state_err974 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb974
            curM 0 pa' sa' rfl hdec_err hsret_b hsret_al hsp0 hsp_b hvc'.1
            (by omega) (by omega))
        apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo dataPtr dq bs ∗ VecShell) ∗ _)
        exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by dsimp only [rb974, sp]; sep_perm)
    · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
      have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_ret hx1_ret]
      sym_steps to 0x90; sym_bind_regs rb90
      have hx20_90 : rb90.x20 = keyVal := by dsimp only [rb90]
      have hvc_dv := vnCore_call hvc rb90 hcs
      conv in regsOwn _ => rw [vnRegs_norm hvc_dv, hx20_90]
      sym_branch hhi32
      · have hhi_ne : keyVal >>> 32 ≠ 0#64 := bne_iff_ne.mp hhi32
        have hdk_err := decodeKey_err_of_hi32 hdv_k hhi_ne
        have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
        subst hlin
        have ⟨hrem6_p, hrem6_s, hp_rem_base, hs_rem_base, _, _⟩ := hlin_err_bud rfl
        have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
        have hdec_err := spqrDecodeState_err_of_loopBin hbs_ne
          (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
        sep_rw [Entails.of_eq (split_2c0_err694 (rb0.sp - 0x580#64))]
        sym_steps to 0x694; sym_bind_regs rb694
        have hvc' := vnCore_step hvc_dv rb694
        apply Reaches.bupd_left
        · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
            (ptsToUninit sp 0x150 ∗
             ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest) ∗ _)
          exact bupd_frame_right _ (forget_sub_cursor_ds sp dataPtr bs rest)
        · have hu_tail : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64 + BitVec.ofNat 64 (leBytes64 keyVal).length)
              (40 - (leBytes64 keyVal).length) = ptsToUninit ((rb0.sp - 0x580#64) + 0x2d0#64) 32 := by
            rw [length_leBytes64, BitVec.add_assoc, show (0x2c8#64 + BitVec.ofNat 64 8) = 0x2d0#64 from rfl]
          refine Reaches.mono_pre ?_
            (decode_state_err694 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb694
              curM (leBytes64 keyVal) curPhys curSlots rfl hdec_err hsret_b hsret_al hsp0 hsp_b hvc'.1
              (by rw [length_leBytes64]; decide) ⟨4, by decide, rfl⟩
              (by omega) (by omega) hp_rem_base hs_rem_base)
          dsimp only [sp]; rw [hu_tail]
          apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo dataPtr dq bs ∗ VecShell) ∗ _)
          exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by sep_perm)
      · have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi32
        sym_steps to 0x9c; sym_branch hwt6
        · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
          have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
          subst hlin
          have ⟨hrem6_p, hrem6_s, hp_rem_base, hs_rem_base, _, _⟩ := hlin_err_bud rfl
          have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
          have hdec_err := spqrDecodeState_err_of_loopBin hbs_ne
            (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
          sep_rw [Entails.of_eq (split_2c0_err694 (rb0.sp - 0x580#64))]
          sym_steps to 0x694; sym_bind_regs rb694
          have hvc' := vnCore_step hvc_dv rb694
          apply Reaches.bupd_left
          · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
              (ptsToUninit sp 0x150 ∗
               ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest) ∗ _)
            exact bupd_frame_right _ (forget_sub_cursor_ds sp dataPtr bs rest)
          · have hu_tail : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64 + BitVec.ofNat 64 (leBytes64 (keyVal &&& 7#64)).length)
                (40 - (leBytes64 (keyVal &&& 7#64)).length) = ptsToUninit ((rb0.sp - 0x580#64) + 0x2d0#64) 32 := by
              rw [length_leBytes64, BitVec.add_assoc, show (0x2c8#64 + BitVec.ofNat 64 8) = 0x2d0#64 from rfl]
            refine Reaches.mono_pre ?_
              (decode_state_err694 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb694
                curM (leBytes64 (keyVal &&& 7#64)) curPhys curSlots rfl hdec_err hsret_b hsret_al hsp0 hsp_b hvc'.1
                (by rw [length_leBytes64]; decide) ⟨3, by decide, rfl⟩
                (by omega) (by omega) hp_rem_base hs_rem_base)
            dsimp only [sp]; rw [hu_tail]
            apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo dataPtr dq bs ∗ VecShell) ∗ _)
            exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by sep_perm)
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to 0xa4; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0
            have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
            subst hlin
            have ⟨hrem6_p, hrem6_s, hp_rem_base, hs_rem_base, _, _⟩ := hlin_err_bud rfl
            have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
            have hdec_err := spqrDecodeState_err_of_loopBin hbs_ne
              (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
            sep_rw [Entails.of_eq (split_2c0_err690 (rb0.sp - 0x580#64))]
            sym_steps to 0x694; sym_bind_regs rb694
            have hvc' := vnCore_step hvc_dv rb694
            apply Reaches.bupd_left
            · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
                (ptsToUninit sp 0x150 ∗
                 ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest) ∗ _)
              exact bupd_frame_right _ (forget_sub_cursor_ds sp dataPtr bs rest)
            · have hnil : ptsTo ((rb0.sp - 0x580#64) + 0x2c8#64) .full ([] : List (BitVec 8)) = emp :=
                Carbon.ptsTo_nil _ _
              have hu_tail : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64 + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
                  (40 - ([] : List (BitVec 8)).length) = ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64) 40 := by
                simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero]
              refine Reaches.mono_pre ?_
                (decode_state_err694 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb694
                  curM [] curPhys curSlots rfl hdec_err hsret_b hsret_al hsp0 hsp_b hvc'.1
                  (by simp) ⟨5, by decide, rfl⟩
                  (by omega) (by omega) hp_rem_base hs_rem_base)
              dsimp only [sp]; rw [hnil, hu_tail]
              apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo dataPtr dq bs ∗ VecShell) ∗ _)
              exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by sep_perm)
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rba8
            have hx1_rba8 : rba8.x1.truncate 32 = (keyVal.truncate 32) >>> 3 := by
              dsimp only [rba8]; bv_omega
            exact Reaches.mono_pre (by sep_perm)
              (ds_dispatch_a8 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell
                (fuel := cur.length - 1)
                (fun m' c' p' s' r' hne' hf_le => ih_strong (cur.length - 1) (by omega) m' c' p' s' r' hne' hf_le)
                hreclose_vec hbs_ne hbs_max hsret_b hsret_al hsp0 hsp_b
                curM cur rest ((keyVal.truncate 32) >>> 3) wt curPhys curSlots rba8
                hne_cur (by omega) hcur_le hlt_dv hvec_cur hlinks_cur hdk hbud
                (vnCore_step hvc_dv rba8) (and7_eq_wt_u64 hwt_lt hwt_tr8)
                hx1_rba8 hloop)

end DecodeStateBody

/-! ## 2. Unified & Legacy Top-Level `AbiCallOk` (`spqr_decode_state_deps_u_ok`, `spqr_decode_state_deps_ok`) -/

/-- Verified unified `0-sorry` `AbiCallOk` contract for `spqr::decode_state` (`spqrDecodeStateAtom`)
parameterized over `BudgetMode` and `SpqrDecodeStateDepsU`. -/
theorem spqr_decode_state_deps_u_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hcan : mode = .canon →
      (mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100).isSome = true) :
    AbiCallOk onExit (pl.atomAddr spqrDecodeStateAtom.id) ctx
      (spqrDecodeStateSpec heap block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail (deps.physNeedU bs) (deps.slotsNeedU bs)
        deps.stackNeedU) := by
  have _hcode := deps.h_code_ds
  have _hro := deps.h_ro_cst8_0
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [spqrDecodeStateSpec]
  sym_open_inv as ⟨hx0_vec, hx8_sret, hvec_b, _hvec_al, hsret_b, hsret_al, hbs_lt62, hp_need, hs_need⟩
  dsimp only [SpqrByteVecOwn]
  sym_open_inv as ⟨cap, bufPtr, _, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩
  have hrb0 : rb0 = { rb0 with x0 := vecHdrPtr, x8 := sretPtr } := by
    cases rb0; subst hx0_vec hx8_sret; rfl
  have hneed580 : 0x580 ≤ deps.stackNeedU := by dsimp only [SpqrDecodeStateDepsU.stackNeedU]; omega
  conv in regsOwn _ => rw [hrb0]
  sym_stack_alloc 0x580
  let sp := rb0.sp - 0x580#64
  have ⟨hsp_al, _, _, _, hb160, _, _, _⟩ := ds_sp_bounds hsp0 hsp_bound
  have hx29_sub : (rb0.sp - 0x70#64) + 0x10#64 = rb0.sp - 0x60#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have h510_eq : rb0.sp - 0x70#64 = (rb0.sp - 0x580#64) + 0x510#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have h520_eq : (rb0.sp - 0x70#64) + 0x10#64 = (rb0.sp - 0x580#64) + 0x520#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hstk_eq : deps.stackNeedU - 0x580 = deps.calleeStackU := by
    dsimp only [SpqrDecodeStateDepsU.stackNeedU]; omega
  sym_steps to 0x30; simp only [BitVec.add_assoc]
  rw [hstk_eq, h520_eq, h510_eq]
  sym_branch hcbz_len
  · have hbs_nil : bs = [] :=
      List.eq_nil_of_length_eq_zero (ofNat_eq_zero_of_lt (by omega) (beq_iff_eq.mp hcbz_len))
    sym_bind_regs rb660
    have hd9 : CsAboveD9 rb0 rb660 := csAboveD9_step (CsAboveD9.refl rb0) rb660
    have hreclose_empty :
        (ptsToU64 vecHdrPtr dq (BitVec.ofNat 64 cap) ∗
         ptsToU64 (vecHdrPtr + 8#64) dq bufPtr ∗
         ptsToU64 (vecHdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
         (if cap = 0 then emp
          else ptsTo bufPtr dq bs ∗
            (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
             else emp))) ⊢
        SpqrByteVecOwn block vecHdrPtr dq bs := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      exact pure_sepConj_intro_left ⟨hvec_b, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩ Entails.rfl
    have hm510 : (ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 0x508) = ptsToUninit sp 0x510 :=
      ptsToUninit_merge_step (base := sp) (m := 8) (n := 0x508) (by decide)
    have hu0 : ptsTo sp .full (leBytes64 0#64) ⊢ |==> ptsToUninit sp 8 := u64_to_uninit sp 0#64
    apply Reaches.bupd_left
    · apply Entails.trans (by dsimp only [sp]; sep_frame; exact Entails.rfl : _ ⊢
        (ptsTo sp .full (leBytes64 0#64) ∗ ptsToUninit (sp + 8#64) 0x508) ∗ _)
      exact bupd_frame_right _ (Entails.trans (bupd_frame_right _ hu0)
        (Carbon.bupd_mono (Entails.of_eq hm510)))
    · refine Reaches.mono_pre ?_
        (decode_state_empty660 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb660
          hbs_nil hsret_b hsret_al hsp0 hsp_bound (by dsimp only [rb660]) rfl hd9)
      sep_rw [hreclose_empty]
      dsimp only [SavedFrameDecodeState, sp]; sep_perm
  · have hbs_ne : bs ≠ [] := fun hnil => by subst hnil; simp at hcbz_len
    have hcap_ne : cap ≠ 0 := by
      have hpos : 0 < bs.length := List.length_pos_iff.mpr hbs_ne; omega
    simp only [hcap_ne, ↓reduceIte]
    let VecShell : SepProp :=
      ptsToU64 vecHdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecHdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (vecHdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      (if dq = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
       else emp)
    have hreclose_vec : (ptsTo bufPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs := by
      unfold SpqrByteVecOwn VecShell
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      simp only [hcap_ne, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hvec_b, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩ (by sep_perm)
    sym_steps to 0x7c; simp only [BitVec.add_assoc]; sym_bind_regs rb7c
    have h7c_x29 : rb7c.x29 = rb0.sp - 0x60#64 :=
      (show rb7c.x29 = (rb0.sp - 0x580#64) + 0x520#64 by dsimp only [rb7c]).trans
        (h520_eq.symm.trans hx29_sub)
    have h7c_d8 : rb7c.simd.v8.truncate 64 = 1#64 :=
      (congrArg (BitVec.truncate 64) (show rb7c.simd.v8 =
        BitVec.zeroExtend 128 (word64OfBytesLE cst8_off0Atom.bytes 0) by dsimp only [rb7c])).trans
        (by decide)
    have hcore0 : VnCoreRegs rb0 rb7c sretPtr :=
      ⟨⟨by dsimp only [rb7c], h7c_x29, rfl, rfl, by dsimp only [rb7c], rfl,
        by dsimp only [rb7c], rfl, rfl,
        h7c_d8, csAboveD9_step (CsAboveD9.refl rb0) rb7c⟩, rfl⟩
    have hm150 : (ptsToUninit sp 8 ∗ ptsToUninit (sp + 8#64) 0x148) = ptsToUninit sp 0x150 :=
      ptsToUninit_merge_step (base := sp) (m := 8) (n := 0x148) (by decide)
    have hu0 : ptsTo sp .full (leBytes64 0#64) ⊢ |==> ptsToUninit sp 8 := u64_to_uninit sp 0#64
    apply Reaches.bupd_left
    · apply Entails.trans (by dsimp only [sp]; sep_frame; exact Entails.rfl : _ ⊢
        (ptsTo sp .full (leBytes64 0#64) ∗ ptsToUninit (sp + 8#64) 0x148) ∗ _)
      exact bupd_frame_right _ (Entails.trans (bupd_frame_right _ hu0)
        (Carbon.bupd_mono (Entails.of_eq hm150)))
    · have hstp158 := stp64_split ((rb0.sp - 0x580#64) + 0x158#64)
        (BitVec.ofNat 64 bs.length) vecNoneNicheWord
      rw [show ((rb0.sp - 0x580#64) + 0x158#64) + 8#64 = (rb0.sp - 0x580#64) + 0x160#64 by
        simp only [BitVec.add_assoc]; rfl] at hstp158
      have h808_split : ptsToUninit ((rb0.sp - 0x580#64) + 0x1e8#64) 808 =
          (ptsToUninit ((rb0.sp - 0x580#64) + 0x1e8#64) 216 ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x250) := by
        have hm := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x1e8#64)
          (m := 216) (n := 0x250) (by decide)).symm
        rwa [BitVec.add_assoc, show (0x1e8#64 + BitVec.ofNat 64 216) = 0x2c0#64 from rfl] at hm
      sep_rw [Entails.of_eq hstp158, Entails.of_eq h808_split]
      have hbuf_cur :
          (ptsTo ((rb0.sp - 0x580#64) + 0x518#64) .full (leBytes64 ((rb0.sp - 0x580#64) + 0x150#64)) ∗
           ptsTo ((rb0.sp - 0x580#64) + 0x150#64) .full (leBytes64 bufPtr) ∗
           ptsToU64 ((rb0.sp - 0x580#64) + 0x158#64) .full (BitVec.ofNat 64 bs.length)) ⊢
          ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) bufPtr bs bs := by
        refine Entails.trans ?_ (prostSubCursorOwn_init ((rb0.sp - 0x580#64) + 0x518#64)
          ((rb0.sp - 0x580#64) + 0x150#64) bufPtr bs)
        unfold ProstBufCursorOwn ptsToU64
        have hsub_sp : (rb0.sp - 0x580#64).toNat = rb0.sp.toNat - 0x580 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_bound)]; rfl
        have h518_b : ((rb0.sp - 0x580#64) + 0x518#64).toNat + 8 ≤ 2 ^ 64 := by
          have hlt := rb0.sp.isLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have h150_b : ((rb0.sp - 0x580#64) + 0x150#64).toNat + 16 ≤ 2 ^ 64 := by
          have hlt := rb0.sp.isLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [show ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 by
          simp only [BitVec.add_assoc]; rfl]
        exact pure_sepConj_intro_left ⟨h518_b, h150_b, by omega⟩ (by sep_perm)
      sep_rw [hbuf_cur]
      have hc1 : (8#64 + 352#64 : BitVec 64) = 360#64 := rfl
      have hc2 : (352#64 + 48#64 : BitVec 64) = 400#64 := rfl
      have hc3 : (8#64 + 400#64 : BitVec 64) = 408#64 := rfl
      have hc4 : (352#64 + 8#64 : BitVec 64) = 360#64 := rfl
      have hc5 : (352#64 + 56#64 : BitVec 64) = 408#64 := rfl
      have hc6 : (352#64 + 128#64 : BitVec 64) = 480#64 := rfl
      have hc7 : (352#64 + 136#64 : BitVec 64) = 488#64 := rfl
      have hs1 : (16#64 + 16#64 : BitVec 64) = 32#64 := rfl
      have hs2 : (16#64 + 32#64 : BitVec 64) = 48#64 := rfl
      have hs3 : (16#64 + 48#64 : BitVec 64) = 64#64 := rfl
      have hs4 : (24#64 + 16#64 : BitVec 64) = 40#64 := rfl
      have hs5 : (24#64 + 32#64 : BitVec 64) = 56#64 := rfl
      have hs6 : (24#64 + 48#64 : BitVec 64) = 72#64 := rfl
      have hs7 : (24#64 + 64#64 : BitVec 64) = 88#64 := rfl
      have hs8 : (1304#64 + 24#64 : BitVec 64) = 0x530#64 := rfl
      have hs9 : (1304#64 + 40#64 : BitVec 64) = 0x540#64 := rfl
      have hs10 : (1304#64 + 56#64 : BitVec 64) = 0x550#64 := rfl
      have hs11 : (1304#64 + 72#64 : BitVec 64) = 0x560#64 := rfl
      have hs12 : (1304#64 + 88#64 : BitVec 64) = 0x570#64 := rfl
      simp only [hc1, hc2, hc3, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
      refine reaches_pqRatchetStatePBOwn_default_of_niche_strs
        (R := ctx ∗ regsOwn rb7c ∗ StackBelow sp deps.calleeStackU ∗ ptsToUninit sp 0x150 ∗
          ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) bufPtr bs bs ∗ ptsTo bufPtr dq bs ∗
          ptsToUninit (sp + 0x2c0#64) 0x250 ∗ SavedFrameDecodeState sp rb0 ∗
          ptsToUninit sretPtr 0x160 ∗ VecShell ∗ heap physAvail slotsAvail)
        block (sp + 0x160#64) hb160 ?_ ?_
      · dsimp only [SavedFrameDecodeState, VecShell, sp, ptsToU64, vecNoneNicheWord, nicheMinus3Word]
        simp only [BitVec.add_assoc, hc2, hc4, hc5, hc6, hc7]
        sep_perm
      · exact Reaches.mono_pre (by sep_perm)
          (ds_body_7c deps vecHdrPtr sretPtr bufPtr dq bs physAvail slotsAvail VecShell rb0
            hreclose_vec hbs_ne hbs_max hsret_b hsret_al hsp0 hsp_bound
            bs.length default bs physAvail slotsAvail rb7c hbs_ne (Nat.le_refl _) (Nat.le_refl _)
            (by have := deps.h_maxWire_le_vec; change 0 + bs.length ≤ _; omega)
            (by have := deps.h_maxWire_le_epoch; change 0 + bs.length ≤ _; omega)
            (topLoopBudgetU_init deps hp_need hs_need hcan) hcore0 rfl)

private noncomputable def spqrDecodeStateDepsToU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrDecodeStateDeps onExit pl ctx m) :
    SpqrDecodeStateDepsU onExit pl ctx .linear m.Heap m.Block where
  codec := spqrProtoCodecDepsToU deps.codec
  maxEpochCap := deps.maxEpochCap
  h_maxWire_le_vec := deps.h_maxWire_le_vec
  h_maxWire_le_epoch := deps.h_maxWire_le_epoch
  h_maxEpochCap_req := fun _ => deps.h_maxEpochCap_req
  growEpochPhys := deps.growEpochPhys
  growEpochSlots := deps.growEpochSlots
  growEpochStack := 112 + Nat.max deps.codec.allocStack deps.codec.reallocStack
  dropPqStack := deps.dropPqStack
  dropInnerStack := deps.dropInnerStack
  v1MergeStack := deps.v1MergeStack
  h_canon_stacks := fun h => nomatch h
  h_lin_growEpochStack := fun _ => Nat.le_refl _
  h_ro_cst8_0 := deps.h_ro_cst8_0
  h_code_ds := deps.h_code_ds
  h_ven_ds := deps.h_ven_ds
  h_code_cp := deps.h_code_cp
  h_ven_cp := deps.h_ven_cp
  h_code_ed := deps.h_code_ed
  h_ven_ed := deps.h_ven_ed
  memcpy_ok := deps.memcpy_ok
  grow_epoch_ok := fun hdrPtr bufPtr links pa sa hmax _ =>
    chain_epoch_grow_one_u_ok deps hdrPtr bufPtr links pa sa hmax
  drop_pq_ok := fun _ => deps.drop_pq_ok
  drop_opt_inner_ok := fun _ => deps.drop_opt_inner_ok
  merge_v1_ok := fun wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa hb hv _ =>
    deps.merge_v1_ok wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa hb hv
  merge_v1_vec_le := deps.merge_v1_vec_le

/-- Verified `0-sorry` `AbiCallOk` contract for `spqr::decode_state` (`spqrDecodeStateAtom`)
given `deps : SpqrDecodeStateDeps onExit pl ctx m`. -/
theorem spqr_decode_state_deps_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrDecodeStateDeps onExit pl ctx m)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) :
    AbiCallOk onExit (pl.atomAddr spqrDecodeStateAtom.id) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail (deps.physNeed bs.length) (deps.slotsNeed bs.length)
        deps.stackNeed) :=
  spqr_decode_state_deps_u_ok (spqrDecodeStateDepsToU deps) vecHdrPtr sretPtr dq bs
    physAvail slotsAvail hbs_max (fun h => nomatch h)

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop
