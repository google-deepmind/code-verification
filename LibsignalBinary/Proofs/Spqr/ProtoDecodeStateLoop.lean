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
import ProofLib.IPM
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain
import GeneratedLean.SpqrAtoms
import GeneratedLean.VDec.SpqrDecodeStateDecomp

/-!
# SPQR v1.6.0 `spqr::decode_state` V2 Entry, Top-Level Loop, & `AbiCallOk` (`ProtoDecodeStateLoop`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2` + `VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack`)
proof of `spqr_decode_state_deps_u_ok` (unified over `BudgetMode`) and `spqr_decode_state_deps_ok`
for `_RNvCs9vWyNfiRYgx_4spqr12decode_state` (`spqrDecodeStateAtom`). Covers blocks
`B0..B8`, `B25..B26`, composing `ProtoDecodeStateEpilogue`, `ProtoDecodeStateVN`, and
`ProtoDecodeStateChain`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU64 ptsToUninit
  sepConj_emp emp_sepConj sepExists_intro pure_sepConj_intro_left
  bupd_mono bupd_frame_r bupd_intro
)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSpec AtomVeneersLoaded)
open VDec.IR (AllocaId Val AllocaBaseBoundsOk allocasUninit)
open VDec.V2 (FnV2Ok liftFn_abiCallOk_decompiled_withMaxCalleeStack)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState spqrDecodeState)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType RECURSION_LIMIT decodeVarint decodeKey skipField
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word nicheMinus3Word PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  spqrDecodeStateAtom decodeVarint_suffix skipField_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (wt_not_lt6 wt_lt6 err_ptr_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  atomVeneersLoaded_of_atomNoVeneers
  subDecodeVarintV2Spec fnSpecAt_subDecodeVarint
  subSkipFieldV2Spec fnSpecAt_subSkipField
  spqrDecodeStateV2Spec spqrDecodeStateV2Spec_toAbiSpec
  fnSpecAt_atom_add_zero ptsToUninit_split_len ptsTo_u64_to_uninit
  add_bnd_v2 v8_after_call
)
open LibsignalBinary.Generated.Spqr (cst8_off0Atom)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeLoopCanon sub_decode_varint_u_ok sub_skip_field_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU pqRatchetStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDeps SpqrDecodeStateDepsU TopLoopBudgetU
  pqMaxVecLen pqChainLinksLen
  topLoopBudgetU_init topLoopBudgetU_has_varint topLoopBudgetU_lin_of_dk_err topLoopBudgetU_lin_of_skip
  spqrDecodeState_err_of_loopBin topLoopBin_err_of_dk topLoopBin_err_of_field topLoopBin_step_ok
  pqRatchetStatePBOwn_default_of_niche_pts
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (
  dsCfg dsPost dsPost_eq_fnV2Ok ds_alloca_bounds
  ds_chk_decodeVarint ds_chk_skipField ds_symAddr_7 ds_symAddr_9 ds_symAddr_13
  dsLoopArgs DsB2Cont forget_sub_cursor_v2
  wp_ds_122 wp_ds_129 wp_ds_130 wp_ds_131 wp_ds_132 wp_ds_134 wp_ds_179
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN (wp_ds_9 wp_ds_21)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (
  chain_epoch_grow_one_u_ok subCursor_expose_len
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch (DsWp)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain (wp_ds_15)
open GeneratedLean.VDec.SpqrDecodeStateDecomp (
  spqrDecodeStateMachCFG spqrDecodeStateHints spqrDecodeStateIR spqrDecodeState_decompiled
  spqrDecodeState_ir_0 spqrDecodeState_ir_1 spqrDecodeState_ir_26
)

/-! ## 1. Small Pure Helpers -/

private theorem and7_eq_wt_u64 {keyVal : BitVec 64} {wt : WireType}
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    keyVal &&& 7#64 = wt.toU32.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have htr := congrArg BitVec.toNat hwt_tr8
  have hwt_u32_lt : wt.toU32.toNat < 6 := by cases wt <;> decide
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htr
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  exact htr.symm

private theorem ofNat_eq_zero_of_lt {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact this

/-! ## 2. Top-Level Unknown Field (`B25..B26`) & Inductive Key Loop (`B2..B8`) -/

section OuterLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)
  {tailPost : List Val → SepProp}

/-- `B25..B26`: unknown top-level field -> `skip_field(..., 100)` -> `B122` or `B134`. -/
private theorem wp_ds_25 (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (tag : BitVec 32) (wt : WireType)
    (keyVal : BitVec 64) (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hne_cur : cur ≠ []) (hrest_fuel : rest.length ≤ fuel) (hcur_le : cur.length ≤ bs.length)
    (hr_lt_cur : rest.length < cur.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64) (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32)
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      25 [.i64 (keyVal &&& 7#64), .i64 (BitVec.zeroExtend 64 tag),
          .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
          .i64 8#64, .i64 1#64, .v128 v8, .i64 vecNoneNicheWord] := by
  have hlin : mode = .linear := topLoopBudgetU_lin_of_skip hne_cur hdk hne.1 hne.2.1 hne.2.2 hbud
  subst hlin
  have hsk_stk : deps.codec.skipStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl
    have h2 := deps.codec.baseCalleeStack_bounds.2.1; omega
  have hchk_sk := ds_chk_skipField pl deps.calleeStackU _ hsk_stk
  have hsym_sk := ds_symAddr_7 pl deps.calleeStackU
  have hmax_lt := deps.codec.h_maxWireLen_lt
  rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hm_cur_p := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length by omega)
  have hm_cur_s := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length by omega)
  dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_in hs_in
  iStart as [#hctx hu150 hcur hdata hvs hpq hu2c0 hsret hh]
  have hsk_spec := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
    (sub_skip_field_u_ok deps.codec rfl wt tag 100 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
      curPhys curSlots (by omega)))
  rw [← hsym_sk] at hsk_spec
  iDestruct (hsk_spec) with [#hctx] as #hsk
  wp_steps
  wp_call (subSkipFieldV2Spec heap block wt tag 100 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
    curPhys curSlots deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack)
  dsimp only [subSkipFieldV2Spec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hcur hdata hh]
  · iSplit
    · exact ⟨hwt_tr8.symm, by bv_omega, rfl, by decide, by decide, by omega, by omega⟩
    · iFrame
  · iIntros %retSk hpostSk; iClear hsk
    rcases hne with ⟨ht1, ht2, ht3⟩
    rcases hsk_r : skipField wt tag rest 100 with e_sk | rest'
    · dsimp only
      iDestruct hpostSk as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
      rcases hpe with ⟨hpa', hsa'⟩
      iDestruct (err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)) with [herr] as [%hne0 herr]
      have hmf : PqRatchetState.mergeField curM tag wt rest 100 = .error e_sk := by
        simp [PqRatchetState.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2,
          beq_false_of_ne ht3, hsk_r, Bind.bind, Except.bind]
      have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_field hne_cur hdk hmf))
      wp_steps; wp_branch hcz
      · exfalso; exact hne0 (by simpa using hcz)
      · wp_block; dsimp only [spqrDecodeState_ir_26]; wp_jump
        iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
            ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
        iDestruct (hreclose_vec) with [hdata' hvs] as hvec
        iApply (wp_ds_134 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          curM retSk 0 pa' sa' rfl hdec hab hsret_b
          (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega)
          (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega))
        rw [← hu160_m]; iFrame
    · dsimp only
      iDestruct hpostSk as ⟨%hret0, hcur', hdata', hh'⟩
      have ⟨hle_sk, _⟩ := skipField_suffix hsk_r
      have hmf : PqRatchetState.mergeField curM tag wt rest 100 = .ok (curM, rest') := by
        simp [PqRatchetState.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2,
          beq_false_of_ne ht3, hsk_r, Bind.bind, Except.bind]
      have hloop' := hloop.trans (topLoopBin_step_ok hne_cur hdk hmf)
      have hbud' : TopLoopBudgetU deps bs physAvail slotsAvail curM rest' curPhys curSlots := by
        have hm1 := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length - rest'.length by omega)
        have hm2 := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length - rest'.length by omega)
        exact ⟨hp_in, hs_in, by omega, by omega⟩
      wp_steps; wp_branch hcz
      · iDestruct (subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs rest') with [hcur'] as
          ⟨%R_c, %hrest'_drop, h158, hRc, %hback⟩
        iDestruct (hback) with [h158 hRc] as hcur''
        iApply (wp_ds_122 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
          hB2 hreclose_vec hab hbs_ne (by omega) hsret_b curM rest' curPhys curSlots _
          (by omega) (by omega) hrest'_drop (by omega) (by omega) (v8_after_call hv8) hbud' hloop')
        iFrame
      · exfalso; simp [hret0] at hcz

/-- `B2..B8`: inductive top-level `PqRatchetState::decode` key loop. -/
private theorem wp_ds_2 (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) :
    ∀ (fuel : Nat),
      DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
        dataPtr VecShell fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih_strong =>
    intro curM cur curPhys curSlots v8 hne_cur hfuel hcur_le _hcur_drop hvec_cur hlinks_cur hv8 hbud hloop
    have hstk := deps.calleeStackU_bounds
    have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
    have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
    have hcur_pos : 0 < cur.length := List.length_pos_iff.mpr hne_cur
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := topLoopBudgetU_has_varint hne_cur hbud
    have hlin_err : mode = .linear →
        prostErrStepPhys ≤ curPhys ∧ prostErrStepSlots ≤ curSlots ∧
        physAvail - deps.physNeedU bs ≤ curPhys - prostErrStepPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ curSlots - prostErrStepSlots ∧
        physAvail - deps.physNeedU bs ≤ curPhys - deps.codec.varintPhys ∧
        slotsAvail - deps.slotsNeedU bs ≤ curSlots - deps.codec.varintSlots := by
      intro hm; subst hm
      rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
      have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
      have hm1 := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length by omega)
      have hm2 := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length by omega)
      dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_in hs_in ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    iStart as [#hctx hu150 hcur hdata hvs hpq hu2c0 hsret hh]
    have hdv_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur
        curPhys curSlots (by omega) hdv_ok))
    rw [← hsym_dv] at hdv_spec
    iDestruct (hdv_spec) with [#hctx] as #hdv
    wp_steps
    wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur
      curPhys curSlots deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
    dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hcur hdata hh]
    · iSplit; · exact ⟨rfl, hdv_p, hdv_s⟩
      · iFrame
    · iIntros %ret0 %ret1 hpostDv; iClear hdv
      rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
      · dsimp only
        iDestruct hpostDv as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
        rcases hpe with ⟨hret0_1, hpa', hsa'⟩
        have hdk_none : (decodeKey cur).toOption = none := by
          unfold decodeKey; simp [hdv_k, Bind.bind, Except.bind, Except.toOption]
        have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_none hbud
        subst hlin; have ⟨_, _, _, _, hpa_v, hsa_v⟩ := hlin_err rfl
        have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_none))
        wp_steps; wp_branch hbit
        · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
          have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
              ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
          iDestruct (hreclose_vec) with [hdata' hvs] as hvec
          iApply (wp_ds_179 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
            curM ret1 0 pa' sa' rfl hdec hab hsret_b (by omega) (by omega))
          rw [← hu160_m]; iFrame
        · exfalso; simp [hret0_1] at hbit
      · dsimp only
        iDestruct hpostDv as ⟨%hpok, hcur', hdata', hh'⟩
        rcases hpok with ⟨hret0_0, hret1_kv⟩
        have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
        wp_steps; wp_branch hbit
        · exfalso; simp [hret0_0] at hbit
        · rw [hret1_kv]
          wp_steps; wp_branch hhi
          · have hdk_err := decodeKey_err_of_hi32 hdv_k (bne_iff_ne.mp hhi)
            have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
            subst hlin; have ⟨hp1, hs1, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
            have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
            iMod (forget_sub_cursor_v2 ab dataPtr bs rest) with [hu150 hcur'] as [hu160 ha1]
            iDestruct (hreclose_vec) with [hdata' hvs] as hvec
            iApply (wp_ds_130 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              curM keyVal curPhys curSlots rfl hdec hab hsret_b hp1 hs1 hpa_rem hsa_rem)
            iFrame
          · have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi
            wp_steps; wp_branch hwt6
            · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
              have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
              subst hlin; have ⟨hp1, hs1, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
              have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
              iMod (forget_sub_cursor_v2 ab dataPtr bs rest) with [hu150 hcur'] as [hu160 ha1]
              iDestruct (hreclose_vec) with [hdata' hvs] as hvec
              iApply (wp_ds_131 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                curM (keyVal &&& 7#64) curPhys curSlots rfl hdec hab hsret_b hp1 hs1 hpa_rem hsa_rem)
              iFrame
            · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
              wp_steps; wp_branch htag0
              · have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)
                have hlin : mode = .linear := topLoopBudgetU_lin_of_dk_err hne_cur hdk_err hbud
                subst hlin; have ⟨hp1, hs1, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
                have hdec := spqrDecodeState_err_of_loopBin hbs_ne (hloop.trans (topLoopBin_err_of_dk hne_cur hdk_err))
                iMod (forget_sub_cursor_v2 ab dataPtr bs rest) with [hu150 hcur'] as [hu160 ha1]
                iDestruct (hreclose_vec) with [hdata' hvs] as hvec
                iApply (wp_ds_132 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                  curM curPhys curSlots rfl hdec hab hsret_b hp1 hs1 hpa_rem hsa_rem)
                iFrame
              · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0
                obtain ⟨wt, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
                let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
                have htag_tr : (BitVec.zeroExtend 64 tag).truncate 32 = tag := by bv_omega
                have ih_next := ih_strong (cur.length - 1) (by omega)
                wp_steps; wp_branch ht3
                · have ht3_eq : tag = 3#32 := htag_tr.symm.trans (by simpa [tag] using ht3)
                  rw [and7_eq_wt_u64 hwt_lt hwt_tr8]
                  iApply (wp_ds_21 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                    (cur.length - 1) ih_next hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt
                    curPhys curSlots _ (by omega) hlt_dv hcur_le hvec_cur hlinks_cur (v8_after_call hv8)
                    (by rwa [← ht3_eq]) hbud hloop)
                  iFrame
                · have ht3_ne : tag ≠ 3#32 := fun h => by
                    have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 3#32 := by simpa [tag] using ht3
                    exact h' (htag_tr.trans h)
                  wp_steps; wp_branch ht2
                  · have ht2_eq : tag = 2#32 := htag_tr.symm.trans (by simpa [tag] using ht2)
                    iApply (wp_ds_15 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                      (cur.length - 1) ih_next hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt
                      keyVal curPhys curSlots _ hne_cur (Nat.le_refl _) hcur_le hlt_dv hvec_cur hlinks_cur
                      (v8_after_call hv8) hwt_tr8 (by rwa [← ht2_eq]) hbud hloop)
                    iFrame
                  · have ht2_ne : tag ≠ 2#32 := fun h => by
                      have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 2#32 := by simpa [tag] using ht2
                      exact h' (htag_tr.trans h)
                    wp_steps; wp_branch ht1
                    · have ht1_ne : tag ≠ 1#32 := fun h => by
                        have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 1#32 := by simpa [tag] using ht1
                        exact h' (htag_tr.trans h)
                      iApply (wp_ds_25 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                        (cur.length - 1) ih_next hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest tag wt
                        keyVal curPhys curSlots _ hne_cur (by omega) hcur_le hlt_dv hvec_cur hlinks_cur
                        (v8_after_call hv8) hwt_tr8 hdk ⟨ht1_ne, ht2_ne, ht3_ne⟩ hbud hloop)
                      iFrame
                    · have ht1_eq : tag = 1#32 := htag_tr.symm.trans (by simpa [tag] using ht1)
                      rw [and7_eq_wt_u64 hwt_lt hwt_tr8]
                      iApply (wp_ds_9 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                        (cur.length - 1) ih_next hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest wt
                        curPhys curSlots _ (by omega) hlt_dv hcur_le hvec_cur hlinks_cur (v8_after_call hv8)
                        (by rwa [← ht1_eq]) hbud hloop)
                      iFrame

end OuterLoop

/-! ## 3. Entry Block (`B0..B1`), `FnV2Ok`, & Top-Level `AbiCallOk` -/

/-- Pack initialized `B1` stack stores (including `storePair64` at `ab 0 + 0x158`) into
`ProstSubCursorOwn` + `PqRatchetStatePBOwn ... default` and enter `wp_ds_2`. -/
private theorem wp_ds_1_handoff {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)
    {tailPost : List Val → SepProp}
    {t1 t2 t3 : List (BitVec 8)}
    (hreclose_vec : (ptsTo bufPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hbuf_b : bufPtr.toNat + bs.length ≤ 2 ^ 64)
    (hp_need : deps.physNeedU bs ≤ physAvail) (hs_need : deps.slotsNeedU bs ≤ slotsAvail)
    (hcan : mode = .canon →
      (mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100).isSome = true)
    (ht1 : t1.length = 40) (ht2 : t2.length = 72) (ht3 : t3.length = 216) :
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ptsTo (ab 1) .full (leBytes64 (ab 0 + 0x150#64)) ∗
     ptsTo (ab 0 + 0x150#64) .full (leBytes64 bufPtr) ∗
     ptsTo (ab 0 + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (344 + 8)) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (ab 0 + 0x168#64) .full t1 ∗
     ptsTo (ab 0 + 0x190#64) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (ab 0 + 0x198#64) .full t2 ∗
     ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
     ptsTo (ab 0 + 0x1e8#64) .full t3 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsTo bufPtr dq bs ∗ VecShell ∗
     ptsToUninit sretPtr 0x160 ∗
     heap physAvail slotsAvail) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      2 (dsLoopArgs sretPtr ((word64OfBytesLE cst8_off0Atom.bytes 0).zeroExtend 128)) := by
  have ⟨hab0, _, hab1, _⟩ := ds_alloca_bounds hab
  have hmax_lt := deps.codec.h_maxWireLen_lt
  iStart as [#hctx hu150 ha1 h150 h158 h160 ht1_p h190 ht2_p h1e0 ht3_p hu2c0 hdata hvs hsret hh]
  have hcur_init :
      (ptsTo (ab 1) .full (leBytes64 (ab 0 + 0x150#64)) ∗
       ptsTo (ab 0 + 0x150#64) .full (leBytes64 bufPtr) ∗
       ptsTo (ab 0 + 0x158#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
      ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) bufPtr bs bs := by
    refine Entails.trans ?_ (prostSubCursorOwn_init (ab 1) (ab 0 + 0x150#64) bufPtr bs)
    unfold ProstBufCursorOwn ptsToU64
    rw [show (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 by rw [BitVec.add_assoc]; rfl]
    refine pure_sepConj_intro_left
      ⟨hab1, add_bnd_v2 (p := ab 0) (off := 0x150) (sz := 16) (by omega), hbuf_b⟩ ?_
    iStart as [a [b c]]; iFrame
  have hpq_init :
      (ptsTo (ab 0 + BitVec.ofNat 64 (344 + 8)) .full (leBytes64 vecNoneNicheWord) ∗
       ptsTo (ab 0 + 0x168#64) .full t1 ∗
       ptsTo (ab 0 + 0x190#64) .full (leBytes64 vecNoneNicheWord) ∗
       ptsTo (ab 0 + 0x198#64) .full t2 ∗
       ptsTo (ab 0 + 0x1e0#64) .full (leBytes64 nicheMinus3Word) ∗
       ptsTo (ab 0 + 0x1e8#64) .full t3) ⊢
      PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full default := by
    have h := pqRatchetStatePBOwn_default_of_niche_pts block (ab 0 + 0x160#64)
      (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)) ht1 ht2 ht3
    rw [show ab 0 + BitVec.ofNat 64 (344 + 8) = ab 0 + 0x160#64 from rfl]
    rw [show (ab 0 + 0x160#64) + 8#64 = ab 0 + 0x168#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x160#64) + 0x38#64 = ab 0 + 0x198#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x160#64) + 0x88#64 = ab 0 + 0x1e8#64 by rw [BitVec.add_assoc]; rfl] at h
    dsimp only [ptsToU64] at h
    iStart as [a [b [c [d [e f]]]]]; iApply (h); iFrame
  iDestruct (hcur_init) with [ha1 h150 h158] as hcur
  iDestruct (hpq_init) with [h160 ht1_p h190 ht2_p h1e0 ht3_p] as hpq
  iApply (wp_ds_2 deps vecHdrPtr sretPtr bufPtr dq bs physAvail slotsAvail ab VecShell
    hreclose_vec hab hbs_ne hbs_max hsret_b bs.length
    default bs physAvail slotsAvail _ hbs_ne (Nat.le_refl _) (Nat.le_refl _) (by simp)
    (by have := deps.h_maxWire_le_vec; change 0 + bs.length ≤ _; omega)
    (by have := deps.h_maxWire_le_epoch; change 0 + bs.length ≤ _; omega)
    (by decide) (topLoopBudgetU_init deps hp_need hs_need hcan) rfl)
  iFrame

private theorem spqr_decode_state_fnV2Ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hcan : mode = .canon →
      (mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100).isSome = true) :
    FnV2Ok onExit (dsCfg pl deps.calleeStackU) ctx spqrDecodeStateIR
      (spqrDecodeStateV2Spec heap block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail (deps.physNeedU bs) (deps.slotsNeedU bs) deps.stackNeedU) := by
  intro ab args hab hmatch
  obtain ⟨x8, x0, rfl⟩ : ∃ x8 x0, args = [.i64 x8, .i64 x0] := by
    have hg1 : AtomSep.ABI.V2.RegLoc.gprs 1 = [.x 0] := rfl
    dsimp only [VDec.V2.ArgsMatchSig, spqrDecodeStateV2Spec, CallSpec.sret1, AtomSep.ABI.V2.CallSig.sret] at hmatch
    rw [hg1] at hmatch
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
    · exact False.elim hmatch
    · exact False.elim hmatch.2
    · cases a0 with
      | i64 x8 =>
        cases a1 with
        | i64 x0 => exact ⟨x8, x0, rfl⟩
        | _ => exact False.elim hmatch.2.1
      | _ => exact False.elim hmatch.1
    · exact False.elim hmatch.2.2
  rw [dsPost_eq_fnV2Ok]
  rw [show allocasUninit ab spqrDecodeStateIR.allocas 0 =
      (ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8 ∗ emp) from rfl]
  dsimp only [spqrDecodeStateV2Spec, CallSpec.sret1, CallSpec.a64,
    CallSpec.listGetD, VDec.V2.abiValsOfVals, AtomSep.ABI.V2.AbiVal.as64]
  change _ ⊢ DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 0 [.i64 x8, .i64 x0]
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hu0_split : ptsToUninit (ab 0) 1296 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1288) := by
    rw [show (1296 : Nat) = 8 + 1288 from rfl]
    exact ptsToUninit_split_len (ab 0) 8 1288 (by decide)
  iStart as [#hctx [[%hpre hsret hvec hh] [ha0 [ha1 _hemp]]]]
  rcases hpre with ⟨hx0, hx8, hvec_b, _hvec_al, hsret_b, _hsret_al, hbs_lt62, hp_need, hs_need⟩
  dsimp only [List.map, VDec.V2.abiValOfVal, CallSpec.listGetD] at hx0 hx8
  subst x0; subst x8
  have hopen_vec : SpqrByteVecOwn block vecHdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
        ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
            else emp)) := Entails.rfl
  iDestruct (hopen_vec) with [hvec] as ⟨%cap, %bufPtr, %hvp, hcap, hbuf, hlen, hrest_vec⟩
  rcases hvp with ⟨_, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩
  iDestruct (Entails.of_eq hu0_split) with [ha0] as [ha0_8 ha0_rest]
  wp_steps; wp_branch hlen0
  · have hbs_nil : bs = [] :=
      List.eq_nil_of_length_eq_zero (ofNat_eq_zero_of_lt (by omega) (by simpa using hlen0))
    have hreclose_empty :
        (ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
         ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
         ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
         (if cap = 0 then emp
          else ptsTo bufPtr dq bs ∗
            (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
             else emp))) ⊢
        SpqrByteVecOwn block vecHdrPtr dq bs := by
      unfold SpqrByteVecOwn ptsToU64
      iStart as [a [b [c d]]]; iExists cap, bufPtr
      iSplit; · exact ⟨hvec_b, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩
      · iFrame
    iMod (ptsTo_u64_to_uninit (ab 0) 0#64) with [ha0_8] as hu0_8
    iDestruct (hreclose_empty) with [hcap hbuf hlen hrest_vec] as hvec'
    iApply (wp_ds_129 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab hbs_nil hsret_b)
    rw [hu0_split]; iFrame
  · have hbs_ne : bs ≠ [] := fun hnil => by subst hnil; simp at hlen0
    have hcap_ne : cap ≠ 0 := by
      have hpos : 0 < bs.length := List.length_pos_iff.mpr hbs_ne; omega
    simp only [hcap_ne, ↓reduceIte]
    iDestruct hrest_vec as [hdata hbuf_tail]
    let VecShell : SepProp :=
      ptsTo vecHdrPtr dq (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (vecHdrPtr + 8#64) dq (leBytes64 bufPtr) ∗
      ptsTo (vecHdrPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (if dq = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
       else emp)
    have hreclose_vec : (ptsTo bufPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs := by
      unfold SpqrByteVecOwn VecShell ptsToU64
      iStart as [hd [a [b [c d]]]]; iExists cap, bufPtr
      simp only [hcap_ne, ↓reduceIte]
      iSplit; · exact ⟨hvec_b, hlen_cap, hcap_63, hbuf_ne, hbuf_b⟩
      · iFrame
    have hro_pts : ctx ⊢ ptsTo ((dsCfg pl deps.calleeStackU).symAddr 13) .discarded cst8_off0Atom.bytes := by
      refine Entails.trans deps.h_ro_cst8_0 ?_
      have hsym13 : pl.atomAddr cst8_off0Atom.id = (dsCfg pl deps.calleeStackU).symAddr 13 := by
        rw [ds_symAddr_13, BitVec.add_zero]; rfl
      rw [← hsym13]
      exact roDataAtomLoaded_noRelocs (by rfl) (by decide)
    iDestruct (hro_pts) with [#hctx] as #hro
    have hu_b1 : ptsToUninit (ab 0 + 8#64) 1288 =
        (ptsToUninit (ab 0 + 8#64) 0x148 ∗
         ptsToUninit (ab 0 + 0x150#64) 8 ∗
         ptsToUninit (ab 0 + 0x158#64) 16 ∗
         ptsToUninit (ab 0 + 0x168#64) 40 ∗
         ptsToUninit (ab 0 + 0x190#64) 8 ∗
         ptsToUninit (ab 0 + 0x198#64) 72 ∗
         ptsToUninit (ab 0 + 0x1e0#64) 8 ∗
         ptsToUninit (ab 0 + 0x1e8#64) 216 ∗
         ptsToUninit (ab 0 + 0x2c0#64) 0x250) := by
      rw [show (1288 : Nat) = 0x148 + (8 + (16 + (40 + (8 + (72 + (8 + (216 + 0x250))))))) from rfl]
      repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
      simp only [BitVec.add_assoc]; rfl
    iDestruct (Entails.of_eq hu_b1) with [ha0_rest] as [hu148 [hu150 [hu158 [hu168 [hu190 [hu198 [hu1e0 [hu1e8 hu2c0]]]]]]]]
    have ha1_fold : ab 1 = ab 1 + BitVec.ofNat 64 (8 + 18446744073709551608) := by
      rw [show BitVec.ofNat 64 (8 + 18446744073709551608) = 0#64 from rfl, BitVec.add_zero]
    iDestruct (Entails.of_eq (congrArg (fun a => ptsToUninit a 8) ha1_fold)) with [ha1] as ha1
    wp_steps
    dsimp only [spqrDecodeState_ir_1]
    wp_jump
    iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (ab 0 + 0x150#64))) ha1_fold.symm)) with [ha1] as ha1
    iMod (ptsTo_u64_to_uninit (ab 0) 0#64) with [ha0_8] as hu0_8
    have hu150_m : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 0x148) = ptsToUninit (ab 0) 0x150 :=
      (ptsToUninit_split_len (ab 0) 8 0x148 (by decide)).symm
    iMaterialize hu168 as ⟨%t1, %ht1, ht1_p⟩
    iMaterialize hu198 as ⟨%t2, %ht2, ht2_p⟩
    iMaterialize hu1e8 as ⟨%t3, %ht3, ht3_p⟩
    iApply (wp_ds_1_handoff deps vecHdrPtr sretPtr bufPtr dq bs physAvail slotsAvail ab VecShell
      hreclose_vec hab hbs_ne hbs_max hsret_b (by omega) hp_need hs_need hcan ht1 ht2 ht3)
    rw [← hu150_m]
    dsimp only [VecShell, vecNoneNicheWord, nicheMinus3Word]
    iFrame

public section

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
  rw [← spqrDecodeStateV2Spec_toAbiSpec]
  have hven : ctx ⊢ AtomVeneersLoaded spqrDecodeStateAtom pl :=
    atomVeneersLoaded_of_atomNoVeneers deps.h_ven_ds
  exact liftFn_abiCallOk_decompiled_withMaxCalleeStack
    spqrDecodeStateAtom spqrDecodeStateMachCFG spqrDecodeStateHints spqrDecodeStateIR
    (spqrDecodeStateV2Spec heap block vecHdrPtr sretPtr dq bs
      physAvail slotsAvail (deps.physNeedU bs) (deps.slotsNeedU bs) deps.stackNeedU)
    deps.calleeStackU deps.h_code_ds hven spqrDecodeState_decompiled
    (spqr_decode_state_fnV2Ok deps vecHdrPtr sretPtr dq bs physAvail slotsAvail hbs_max hcan)
    (hstack := by dsimp only [spqrDecodeStateV2Spec, CallSpec.sret1, AtomSep.ABI.V2.CallSig.sret,
      SpqrDecodeStateDepsU.stackNeedU, spqrDecodeStateHints])
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by
      have h := deps.calleeStackU_bounds.1
      dsimp only [AutoArm64W1S3Base.SpqrProtoCodecDepsU.stackNeedU,
        AutoArm64W1S3Base.SpqrProtoCodecDepsU.levelStackNeed] at h
      cases mode <;> simp at h <;> omega))
    (hchkShape := by dsimp only [spqrDecodeStateV2Spec, CallSpec.sret1, AtomSep.ABI.V2.CallSig.sret]; decide)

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

end

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop
