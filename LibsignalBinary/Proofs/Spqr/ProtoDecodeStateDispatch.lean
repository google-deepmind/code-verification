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
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNFields
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3

/-!
# SPQR v1.6.0 `spqr::decode_state` Loop Joins & Tag Dispatch (`ProtoDecodeStateDispatch`)

Proves the unified top-level loop join blocks (`0x640`, `0x644`), unknown-tag `skip_field`
(`0x1d0`), and tag dispatch (`0xa8..0xbc` -> Tag 1 `VN`, Tag 2 `Chain`, Tag 3 `V1`, or
`skip_field`) for `spqr::decode_state` in `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateDispatch

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs Reaches regsOwn
  StackBelow ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left
  ptsToUninit_merge_step)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType RECURSION_LIMIT
  decodeKey skipField)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom
  skipField_suffix ProstSubCursorOwn prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (regs_with_x0 err_ptr_ne_zero refold_sub_cursor)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec (ofNat_eq_zero_of_lt
  bupd_frame_right bupd_frame_left bupd_sep u64_to_uninit)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode sub_skip_field_u_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU TopLoopBudgetU
  topLoopBudgetU_exit_ok topLoopBudgetU_lin_of_skip SavedFrameDecodeState
  pqMaxVecLen pqChainLinksLen
  spqrDecodeState_ok_of_loopBin spqrDecodeState_err_of_loopBin
  topLoopBin_step_ok topLoopBin_err_of_field)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (dsPost
  decode_state_ok6a8 decode_state_err974 decode_state_err740)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase (VnCoreRegs x29_sub_8_eq ds_sp_bounds)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNFields (vnRegs_norm vnCore_step vnCore_call)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVN (decode_state_vn_step_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain (decode_state_chain_step_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3 (decode_state_v1_step_ok)

/-! ## 1. Pure BitVec & Stack/Cursor Framing Helpers -/

theorem and7_eq_wt_u64 {keyVal : BitVec 64} {wt : WireType}
    (hlt : (keyVal &&& 7#64).toNat < 6)
    (htr : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    keyVal &&& 7#64 = wt.toU32.setWidth 64 := by
  have h1 : (keyVal &&& 7#64).toNat = ((keyVal &&& 7#64).truncate 8).toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h2 : (wt.toU32.setWidth 64).toNat = (wt.toU32.truncate 8).toNat := by
    cases wt <;> decide
  exact BitVec.eq_of_toNat_eq (by rw [h1, ← htr, h2])

private theorem tag_eq_of_x1 {tag : BitVec 32} {k : BitVec 64} {c : BitVec 32}
    (hx1 : k.truncate 32 = tag) (hcmp : k.truncate 32 == c) : tag = c := by
  rw [← hx1]; exact eq_of_beq hcmp

private theorem tag_ne_of_x1 {tag : BitVec 32} {k : BitVec 64} {c : BitVec 32}
    (hx1 : k.truncate 32 = tag) (hcmp : (k.truncate 32 != c) = true) : tag ≠ c := by
  rw [← hx1]; exact bne_iff_ne.mp hcmp

theorem forget_sub_cursor_ds (sp dataPtr : BitVec 64) (bs cur : List (BitVec 8)) :
    (ptsToUninit sp 0x150 ∗ ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs cur) ⊢
      |==> (ptsToUninit sp 0x160 ∗ ptsToUninit (sp + 0x518#64) 8) := by
  have hc : ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs cur ⊢
      |==> (ptsToUninit (sp + 0x518#64) 8 ∗ ptsToUninit (sp + 0x150#64) 16) := by
    unfold ProstSubCursorOwn ProstBufCursorOwn
    apply Carbon.pure_sepConj_elim_left; intro _
    apply Carbon.pure_sepConj_elim_left; intro _
    have hu518 := u64_to_uninit (sp + 0x518#64) (sp + 0x150#64)
    have hu150 := u64_to_uninit (sp + 0x150#64) (dataPtr + BitVec.ofNat 64 (bs.length - cur.length))
    have hu158 := u64_to_uninit ((sp + 0x150#64) + 8#64) (BitVec.ofNat 64 cur.length)
    have hm16 : (ptsToUninit (sp + 0x150#64) 8 ∗ ptsToUninit ((sp + 0x150#64) + 8#64) 8) =
        ptsToUninit (sp + 0x150#64) 16 :=
      ptsToUninit_merge_step (base := sp + 0x150#64) (m := 8) (n := 8) (by decide)
    exact Entails.trans (bupd_sep hu518 (bupd_sep hu150 hu158))
      (Carbon.bupd_mono (by rw [hm16]; exact Entails.rfl))
  have hm160 : (ptsToUninit sp 0x150 ∗ ptsToUninit (sp + 0x150#64) 16) = ptsToUninit sp 0x160 :=
    ptsToUninit_merge_step (base := sp) (m := 0x150) (n := 16) (by decide)
  refine Entails.trans (bupd_frame_left (ptsToUninit sp 0x150) hc) (Carbon.bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit sp 0x150 ∗ ptsToUninit (sp + 0x150#64) 16) ∗ ptsToUninit (sp + 0x518#64) 8) ?_
  rw [hm160]; exact Entails.rfl

theorem forget_err_cursor_ds (sp : BitVec 64) :
    (ptsToUninit sp 0x150 ∗ ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
     ptsToUninit (sp + 0x150#64) 16) ⊢
      |==> (ptsToUninit sp 0x160 ∗ ptsToUninit (sp + 0x518#64) 8) := by
  have hm160 : (ptsToUninit sp 0x150 ∗ ptsToUninit (sp + 0x150#64) 16) = ptsToUninit sp 0x160 :=
    ptsToUninit_merge_step (base := sp) (m := 0x150) (n := 16) (by decide)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit sp 0x150 ∗ ptsToUninit (sp + 0x150#64) 16) ∗
    ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64)) ?_
  rw [hm160]
  exact bupd_frame_left _ (u64_to_uninit (sp + 0x518#64) (sp + 0x150#64))

private theorem split_2c0_vn (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x250 =
      (ptsToUninit (sp + 0x2c0#64) 0x160 ∗ ptsToUninit (sp + 0x420#64) 0xf0) := by
  have hm := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 0x160) (n := 0xf0) (by decide)).symm
  rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 0x160) = 0x420#64 from rfl] at hm

private theorem split_2c0_chain (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x250 =
      (ptsToUninit (sp + 0x2c0#64) 0x160 ∗ ptsToUninit (sp + 0x420#64) 8 ∗
       ptsToUninit (sp + 0x428#64) 0x30 ∗ ptsToUninit (sp + 0x458#64) 0xb8) := by
  have h1 := split_2c0_vn sp
  have h2 := (ptsToUninit_merge_step (base := sp + 0x420#64) (m := 8) (n := 0xe8) (by decide)).symm
  have h3 := (ptsToUninit_merge_step (base := sp + 0x428#64) (m := 0x30) (n := 0xb8) (by decide)).symm
  rw [BitVec.add_assoc, show (0x420#64 + BitVec.ofNat 64 8) = 0x428#64 from rfl] at h2
  rw [BitVec.add_assoc, show (0x428#64 + BitVec.ofNat 64 0x30) = 0x458#64 from rfl] at h3
  rw [h1, h2, h3, ← sepConj_assoc, ← sepConj_assoc]

theorem split_2c0_err694 (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x250 =
      (ptsToUninit (sp + 0x2c0#64) 8 ∗ ptsToUninit (sp + 0x2c8#64) 8 ∗
       ptsToUninit (sp + 0x2d0#64) 32 ∗ ptsToUninit (sp + 0x2f0#64) 0x220) := by
  have m0 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 48) (n := 0x220) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 8) (n := 40) (by decide)).symm
  have m2 := (ptsToUninit_merge_step (base := sp + 0x2c8#64) (m := 8) (n := 32) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 48) = 0x2f0#64 from rfl] at m0
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 8) = 0x2c8#64 from rfl] at m1
  rw [BitVec.add_assoc, show (0x2c8#64 + BitVec.ofNat 64 8) = 0x2d0#64 from rfl] at m2
  rw [m0, m1, m2]; simp only [← sepConj_assoc]

theorem split_2c0_err690 (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x250 =
      (ptsToUninit (sp + 0x2c0#64) 8 ∗ ptsToUninit (sp + 0x2c8#64) 40 ∗
       ptsToUninit (sp + 0x2f0#64) 0x220) := by
  have m0 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 48) (n := 0x220) (by decide)).symm
  have m1 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 8) (n := 40) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 48) = 0x2f0#64 from rfl] at m0
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 8) = 0x2c8#64 from rfl] at m1
  rw [m0, m1, ← sepConj_assoc]

/-! ## 2. Top-Level Loop Joins (`0x640`, `0x644`), `skip_field` (`0x1d0`), & Dispatch (`0xa8`) -/

section DecodeStateDispatch

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (VecShell : SepProp)

abbrev DsIH (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  let sp := rb0.sp - 0x580#64
  ∀ (curM : PqRatchetState) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur ≠ [] →
    cur.length ≤ fuel →
    cur.length ≤ bs.length →
    pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap →
    pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap →
    TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots →
    VnCoreRegs rb0 rb sretPtr →
    mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x7c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x150 ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs cur ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full curM ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit sretPtr 0x160 ∗
        VecShell ∗
        heap curPhys curSlots)
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0)

private theorem ds_join_644 {rb0 : MachineRegs} {fuel : Nat}
    (ih : DsIH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell rb0 fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hbs_ne : bs ≠ []) (hbs_lt62 : bs.length < 2 ^ 62)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (nextM : PqRatchetState) (rest' : List (BitVec 8)) (pa' sa' : Nat) (rb : MachineRegs)
    (hfuel : rest'.length ≤ fuel) (hle_bs : rest'.length ≤ bs.length)
    (hvec_le : pqMaxVecLen nextM + rest'.length ≤ deps.codec.maxVecCap)
    (hlinks_le : pqChainLinksLen nextM + rest'.length ≤ deps.maxEpochCap)
    (hbud' : TopLoopBudgetU deps bs physAvail slotsAvail nextM rest' pa' sa')
    (hvc : VnCoreRegs rb0 rb sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 rest'.length)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField rest'.length nextM rest' 0 RECURSION_LIMIT) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x644#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x150 ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full nextM ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit sretPtr 0x160 ∗
        VecShell ∗
        heap pa' sa')
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  intro sp
  have _hcode := deps.h_code_ds
  have ⟨hsp_al, _, _, _, _, _, _, _⟩ := ds_sp_bounds hsp0 hsp_b
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x19 := sretPtr,
        x20 := BitVec.ofNat 64 rest'.length,
        x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := vecNoneNicheWord, x24 := (rb0.sp - 0x580#64) + 0x1e0#64,
        x25 := 8#64, x26 := nicheMinus2Word, x28 := 1#64 } := by
    have hn := vnRegs_norm hvc; (conv_lhs => rw [hn]); cases rb; subst hx20; rfl
  conv in regsOwn _ => rw [hrb_eq]
  rcases rest' with _ | ⟨b0, tail'⟩
  · have ⟨hpa_ok, hsa_ok⟩ := topLoopBudgetU_exit_ok hbud'
    dsimp only [List.length_nil] at hloop ⊢
    have hloop0 : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
        some nextM := by
      rw [hloop, mergeLoopBin.eq_def]; rfl
    have hdec := spqrDecodeState_ok_of_loopBin hbs_ne hloop0
    sym_steps to 0x6a8; sym_bind_regs rb6a8
    have hvc' := vnCore_step hvc rb6a8
    unfold ProstSubCursorOwn ProstBufCursorOwn
    sym_open_inv
    have hu518 := u64_to_uninit (sp + 0x518#64) (sp + 0x150#64)
    have hu150 := u64_to_uninit (sp + 0x150#64) (dataPtr + BitVec.ofNat 64 (bs.length - 0))
    have hu158 := u64_to_uninit ((sp + 0x150#64) + 8#64) 0#64
    have hm16 : (ptsToUninit (sp + 0x150#64) 8 ∗ ptsToUninit ((sp + 0x150#64) + 8#64) 8) =
        ptsToUninit (sp + 0x150#64) 16 :=
      ptsToUninit_merge_step (base := sp + 0x150#64) (m := 8) (n := 8) (by decide)
    apply Reaches.bupd_left
    · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
         (ptsToU64 (sp + 0x150#64) .full (dataPtr + BitVec.ofNat 64 (bs.length - 0)) ∗
          ptsToU64 ((sp + 0x150#64) + 8#64) .full 0#64)) ∗ _)
      apply bupd_frame_right
      exact Entails.trans (bupd_sep hu518 (bupd_sep hu150 hu158))
        (Carbon.bupd_mono (by rw [hm16]; exact Entails.rfl))
    · refine Reaches.mono_pre ?_
        (decode_state_ok6a8 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb6a8
          nextM pa' sa' hdec hsret_b hsret_al hsp0 hsp_b hvc'.1 hpa_ok hsa_ok)
      apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo dataPtr dq bs ∗ VecShell) ∗ _)
      exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by dsimp only [sp]; sep_perm)
  · have hne_bv : BitVec.ofNat 64 (b0 :: tail').length ≠ 0#64 := by
      intro h0
      have hz := ofNat_eq_zero_of_lt (by omega) h0
      simp at hz
    sym_branch hcbnz
    · sym_bind_regs rb7c
      exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
        (ih nextM (b0 :: tail') pa' sa' rb7c (List.cons_ne_nil _ _) hfuel hle_bs
          hvec_le hlinks_le hbud' (vnCore_step hvc rb7c) hloop)
    · exfalso; exact hne_bv (bne_eq_false_iff_eq.mp hcbnz)

private theorem ds_join_640 {rb0 : MachineRegs} {fuel : Nat}
    (ih : DsIH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell rb0 fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hbs_ne : bs ≠ []) (hbs_lt62 : bs.length < 2 ^ 62)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (nextM : PqRatchetState) (rest' : List (BitVec 8)) (pa' sa' : Nat) (rb : MachineRegs)
    (hfuel : rest'.length ≤ fuel) (hle_bs : rest'.length ≤ bs.length)
    (hvec_le : pqMaxVecLen nextM + rest'.length ≤ deps.codec.maxVecCap)
    (hlinks_le : pqChainLinksLen nextM + rest'.length ≤ deps.maxEpochCap)
    (hbud' : TopLoopBudgetU deps bs physAvail slotsAvail nextM rest' pa' sa')
    (hvc : VnCoreRegs rb0 rb sretPtr)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField rest'.length nextM rest' 0 RECURSION_LIMIT) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x640#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x150 ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full nextM ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit sretPtr 0x160 ∗
        VecShell ∗
        heap pa' sa')
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  intro sp
  have _hcode := deps.h_code_ds
  have ⟨hsp_al, _, _, _, _, _, _, _⟩ := ds_sp_bounds hsp0 hsp_b
  sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩
  have h158_eq : ((rb0.sp - 0x580#64) + 0x150#64) + 8#64 = (rb0.sp - 0x580#64) + 0x158#64 := by
    simp only [BitVec.add_assoc]; rfl
  dsimp only [sp]; rw [h158_eq]
  conv in regsOwn _ => rw [vnRegs_norm hvc]
  sym_steps to 0x644; sym_bind_regs rb644
  rw [← h158_eq]
  sep_rw [refold_sub_cursor ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest' ⟨hc1, hc2, hc3⟩ ⟨hc4, hc5, hc6⟩]
  exact Reaches.mono_pre (by sep_perm)
    (ds_join_644 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell ih
      hreclose_vec hbs_ne hbs_lt62 hsret_b hsret_al hsp0 hsp_b nextM rest' pa' sa' rb644
      hfuel hle_bs hvec_le hlinks_le hbud' (vnCore_step hvc rb644) rfl hloop)

private theorem ds_skip_1d0 {rb0 : MachineRegs} {fuel : Nat}
    (ih : DsIH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell rb0 fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (curM : PqRatchetState) (cur rest : List (BitVec 8))
    (tag : BitVec 32) (wt : WireType) (curPhys curSlots : Nat) (rb : MachineRegs)
    (hne_cur : cur ≠ []) (hfuel : cur.length ≤ fuel + 1)
    (hcur_le : cur.length ≤ bs.length) (hrest_lt : rest.length < cur.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (ht1 : tag ≠ 1#32) (ht2 : tag ≠ 2#32) (ht3 : tag ≠ 3#32)
    (hvc : VnCoreRegs rb0 rb sretPtr)
    (hx0 : rb.x0 = wt.toU32.setWidth 64)
    (hx1_tag : rb.x1.truncate 32 = tag)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x1d0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x150 ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full curM ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit sretPtr 0x160 ∗
        VecShell ∗
        heap curPhys curSlots)
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  have hlin : mode = .linear := topLoopBudgetU_lin_of_skip hne_cur hdk ht1 ht2 ht3 hbud
  subst hlin
  rcases hbud with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
  intro sp
  have _hcode := deps.h_code_ds
  have hv1d8 := veneerAt_of_all deps.h_ven_ds (off := 0x1d8)
  have hstk := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hbstk := deps.codec.baseCalleeStack_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have ⟨hsp_al, _, _, _, _, _, _, _⟩ := ds_sp_bounds hsp0 hsp_b
  have hneed_skip : deps.codec.skipStack ≤ deps.calleeStackU := Nat.le_trans hbstk.2.1 hstk
  have hp_skip : deps.codec.skipPhys ≤ curPhys := by
    dsimp only [SpqrDecodeStateDepsU.physNeedU] at hp_need
    have := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length by omega)
    omega
  have hs_skip : deps.codec.skipSlots ≤ curSlots := by
    dsimp only [SpqrDecodeStateDepsU.slotsNeedU] at hs_need
    have := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length by omega)
    omega
  have hx0_tr : rb.x0.truncate 8 = wt.toU32.truncate 8 := by
    rw [hx0]; cases wt <;> rfl
  let x1Save := rb.x1
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x0 := wt.toU32.setWidth 64,
        x1 := x1Save, x19 := sretPtr,
        x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := vecNoneNicheWord, x24 := (rb0.sp - 0x580#64) + 0x1e0#64,
        x25 := 8#64, x26 := nicheMinus2Word, x28 := 1#64 } := by
    have hn := vnRegs_norm hvc; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  dsimp only [sp]
  sym_steps to 0x1d8
  rw [x29_sub_8_eq rb0.sp]
  sym_call (sub_skip_field_u_ok deps.codec rfl wt tag RECURSION_LIMIT
    ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr dq bs rest curPhys curSlots (by omega))
  rcases hskip : skipField wt tag rest RECURSION_LIMIT with eskip | rest'
  · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 0)]
    sym_open_inv as ⟨hne0⟩
    have hmf_err : PqRatchetState.mergeField curM tag wt rest RECURSION_LIMIT = .error eskip := by
      simp [PqRatchetState.mergeField, ht1, ht2, ht3, hskip, Bind.bind, Except.bind]
    have hdec_err := spqrDecodeState_err_of_loopBin hbs_ne
      (hloop.trans (topLoopBin_err_of_field hne_cur hdk hmf_err))
    sym_branch hcbz
    · exfalso; exact hne0 (eq_of_beq hcbz)
    · sym_steps to 0x974; sym_bind_regs rb974
      have hvc' := vnCore_call hvc rb974 hcs
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0x150 ∗ ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
           ptsToUninit (sp + 0x150#64) 16) ∗ _)
        exact bupd_frame_right _ (forget_err_cursor_ds sp)
      · refine Reaches.mono_pre ?_
          (decode_state_err974 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb974
            curM 0 pa' sa' rfl hdec_err hsret_b hsret_al hsp0 hsp_b hvc'.1
            (by dsimp only [SpqrDecodeStateDepsU.physNeedU] at hp_need ⊢;
                have := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length by omega);
                omega)
            (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU] at hs_need ⊢;
                have := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length by omega);
                omega))
        apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo dataPtr dq bs ∗ VecShell) ∗ _)
        exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by dsimp only [rb974, sp]; sep_perm)
  · dsimp only; sym_open_inv as ⟨hx0_ok⟩
    have ⟨hle_s, _⟩ := skipField_suffix hskip
    have hmf_ok : PqRatchetState.mergeField curM tag wt rest RECURSION_LIMIT = .ok (curM, rest') := by
      simp [PqRatchetState.mergeField, ht1, ht2, ht3, hskip, Bind.bind, Except.bind]
    have hloop' := hloop.trans (topLoopBin_step_ok hne_cur hdk hmf_ok)
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x640; sym_bind_regs rb640
    have hcp_m := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur.length ≤ bs.length - rest'.length by omega)
    have hcs_m := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur.length ≤ bs.length - rest'.length by omega)
    exact Reaches.mono_pre (by sep_perm)
      (ds_join_640 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell ih
        hreclose_vec hbs_ne (Nat.lt_of_le_of_lt hbs_max hmax_lt) hsret_b hsret_al hsp0 hsp_b
        curM rest' curPhys curSlots rb640 (by omega) (by omega) (by omega) (by omega)
        ⟨hp_need, hs_need, by omega, by omega⟩ (vnCore_call hvc rb640 hcs) hloop')

theorem ds_dispatch_a8 {rb0 : MachineRegs} {fuel : Nat}
    (ih : DsIH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell rb0 fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (curM : PqRatchetState) (cur rest : List (BitVec 8))
    (tag : BitVec 32) (wt : WireType) (curPhys curSlots : Nat) (rb : MachineRegs)
    (hne_cur : cur ≠ []) (hfuel : cur.length ≤ fuel + 1)
    (hcur_le : cur.length ≤ bs.length) (hrest_lt : rest.length < cur.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hvc : VnCoreRegs rb0 rb sretPtr)
    (hx0 : rb.x0 = wt.toU32.setWidth 64)
    (hx1_tag : rb.x1.truncate 32 = tag)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xa8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x150 ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full curM ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit sretPtr 0x160 ∗
        VecShell ∗
        heap curPhys curSlots)
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  intro sp
  have _hcode := deps.h_code_ds
  have hbs_lt62 := Nat.lt_of_le_of_lt hbs_max deps.codec.h_maxWireLen_lt
  let x1Save := rb.x1
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 0x580#64, x29 := rb0.sp - 0x60#64, x0 := wt.toU32.setWidth 64,
        x1 := x1Save, x19 := sretPtr,
        x21 := 0x8000000000000006#64, x22 := (rb0.sp - 0x580#64) + 0x160#64,
        x23 := vecNoneNicheWord, x24 := (rb0.sp - 0x580#64) + 0x1e0#64,
        x25 := 8#64, x26 := nicheMinus2Word, x28 := 1#64 } := by
    have hn := vnRegs_norm hvc; (conv_lhs => rw [hn]); cases rb; subst hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xac; sym_branch ht3
  · have htag3 : tag = 3#32 := tag_eq_of_x1 hx1_tag ht3
    subst htag3; sym_bind_regs rb140
    refine Reaches.mono_pre (by dsimp only [sp]; sep_perm)
      (decode_state_v1_step_ok deps sretPtr dataPtr dq bs cur rest wt curM
        physAvail slotsAvail curPhys curSlots
        (ptsToUninit sp 0x150 ∗ SavedFrameDecodeState sp rb0 ∗ ptsToUninit sretPtr 0x160 ∗ VecShell)
        (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0)
        rb0 rb140 hsp0 hsp_b hbs_max hrest_lt hcur_le hvec_cur hdk hbud
        (vnCore_step hvc rb140).1 rfl rfl ?_ ?_)
    · dsimp only; intro nextM rest' pa' sa' rb' hmf hle_r _ hv1_vec hv1_links hc' hx25' hbud'
      exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
        (ds_join_640 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell ih
          hreclose_vec hbs_ne hbs_lt62 hsret_b hsret_al hsp0 hsp_b nextM rest' pa' sa' rb'
          (by omega) (by omega) (by omega) (by omega) hbud' ⟨hc', hx25'⟩
          (hloop.trans (topLoopBin_step_ok hne_cur hdk hmf)))
    · dsimp only; intro hlin stErr e pa' sa' rb' hmf_err hc' _ hp_p hs_p hpa' hsa'
      subst hlin
      have hdec_err := spqrDecodeState_err_of_loopBin hbs_ne
        (hloop.trans (topLoopBin_err_of_field hne_cur hdk hmf_err))
      apply Reaches.bupd_left
      · apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit sp 0x150 ∗ ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
           ptsToUninit (sp + 0x150#64) 16) ∗ _)
        exact bupd_frame_right _ (forget_err_cursor_ds sp)
      · refine Reaches.mono_pre ?_
          (decode_state_err740 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb'
            stErr pa' sa' rfl hdec_err hsret_b hsret_al hsp0 hsp_b hc' hp_p hs_p hpa' hsa')
        apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo dataPtr dq bs ∗ VecShell) ∗ _)
        exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by dsimp only [sp]; sep_perm)
  · have hne3 : tag ≠ 3#32 := fun heq => by subst heq; rw [hx1_tag] at ht3; simp at ht3
    sym_steps to 0xb4; sym_branch ht2
    · have htag2 : tag = 2#32 := tag_eq_of_x1 hx1_tag ht2
      subst htag2; sym_bind_regs rbfc
      sep_rw [Entails.of_eq (split_2c0_chain (rb0.sp - 0x580#64))]
      refine Reaches.mono_pre (by dsimp only [sp]; sep_perm)
        (decode_state_chain_step_ok deps sretPtr dataPtr dq bs physAvail slotsAvail
          (ptsToUninit sp 0x150 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x420#64) 8 ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x458#64) 0xb8 ∗ SavedFrameDecodeState sp rb0 ∗
           ptsToUninit sretPtr 0x160 ∗ VecShell)
          (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0)
          curM wt cur rest curPhys curSlots rb0 rbfc hsp0 hsp_b hbs_max hrest_lt hcur_le hlinks_cur
          hdk hbud (vnCore_step hvc rbfc).1 rfl rfl ?_ ?_)
      · intro ch' rest' pa' sa' rb' hmf hle_r hlinks' hbud' hc' hx25' hx20'
        have hvec' : pqMaxVecLen { curM with chain := some ch' } = pqMaxVecLen curM := rfl
        refine Reaches.mono_pre ?_
          (ds_join_644 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell ih
            hreclose_vec hbs_ne hbs_lt62 hsret_b hsret_al hsp0 hsp_b
            { curM with chain := some ch' } rest' pa' sa' rb'
            (by omega) (by omega) (by omega) hlinks' hbud' ⟨hc', hx25'⟩ hx20'
            (hloop.trans (topLoopBin_step_ok hne_cur hdk hmf)))
        apply Entails.trans (by dsimp only [sp]; sep_frame; exact Entails.rfl : _ ⊢
          (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x420#64) 8 ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x458#64) 0xb8) ∗ _)
        rw [← split_2c0_chain (rb0.sp - 0x580#64)]; sep_perm
      · intro hlin stErr e pa' sa' rb' hmf_err hc' hpa' hsa'
        subst hlin
        have hdec_err := spqrDecodeState_err_of_loopBin hbs_ne
          (hloop.trans (topLoopBin_err_of_field hne_cur hdk hmf_err))
        apply Reaches.bupd_left
        · apply Entails.trans (by dsimp only [sp]; sep_frame; exact Entails.rfl : _ ⊢
            (ptsToUninit sp 0x150 ∗ ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
             ptsToUninit (sp + 0x150#64) 16) ∗ _)
          exact bupd_frame_right _ (forget_err_cursor_ds sp)
        · refine Reaches.mono_pre ?_
            (decode_state_err974 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb'
              stErr 5 pa' sa' rfl hdec_err hsret_b hsret_al hsp0 hsp_b hc' hpa' hsa')
          apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
            (ptsTo dataPtr dq bs ∗ VecShell) ∗
            (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
             ptsToUninit ((rb0.sp - 0x580#64) + 0x420#64) 8 ∗
             ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
             ptsToUninit ((rb0.sp - 0x580#64) + 0x458#64) 0xb8) ∗ _)
          rw [← split_2c0_chain (rb0.sp - 0x580#64)]
          exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by dsimp only [sp]; sep_perm)
    · have hne2 : tag ≠ 2#32 := fun heq => by subst heq; rw [hx1_tag] at ht2; simp at ht2
      sym_steps to 0xbc; sym_branch ht1_ne
      · have hne1 : tag ≠ 1#32 := tag_ne_of_x1 hx1_tag ht1_ne
        sym_bind_regs rb1d0
        exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
          (ds_skip_1d0 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell ih
            hreclose_vec hbs_ne hbs_max hsret_b hsret_al hsp0 hsp_b
            curM cur rest tag wt curPhys curSlots rb1d0 hne_cur hfuel hcur_le hrest_lt
            hvec_cur hlinks_cur hdk hbud hne1 hne2 hne3 (vnCore_step hvc rb1d0) rfl hx1_tag hloop)
      · have htag1 : tag = 1#32 := by
          rw [← hx1_tag]; exact bne_eq_false_iff_eq.mp ht1_ne
        subst htag1; sym_bind_regs rbc0
        sep_rw [Entails.of_eq (split_2c0_vn (rb0.sp - 0x580#64))]
        refine Reaches.mono_pre (by dsimp only [sp]; sep_perm)
          (decode_state_vn_step_ok deps sretPtr dataPtr dq bs cur rest wt curM
            physAvail slotsAvail curPhys curSlots
            (ptsToUninit sp 0x150 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x420#64) 0xf0 ∗
             SavedFrameDecodeState sp rb0 ∗ ptsToUninit sretPtr 0x160 ∗ VecShell)
            (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0)
            rb0 rbc0 hsp0 hsp_b hbs_max hrest_lt hcur_le hdk hbud
            (vnCore_step hvc rbc0).1 rfl rfl ?_ ?_)
        · dsimp only; intro nextM rest' pa' sa' rb' hmf hle_r _ hvn_vec hvn_links hc' hx25' hx20' hbud'
          refine Reaches.mono_pre ?_
            (ds_join_644 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail VecShell ih
              hreclose_vec hbs_ne hbs_lt62 hsret_b hsret_al hsp0 hsp_b nextM rest' pa' sa' rb'
              (by omega) (by omega) (by omega) (by omega) hbud' ⟨hc', hx25'⟩ hx20'
              (hloop.trans (topLoopBin_step_ok hne_cur hdk hmf)))
          apply Entails.trans (by dsimp only [sp]; sep_frame; exact Entails.rfl : _ ⊢
            (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
             ptsToUninit ((rb0.sp - 0x580#64) + 0x420#64) 0xf0) ∗ _)
          rw [← split_2c0_vn (rb0.sp - 0x580#64)]; sep_perm
        · dsimp only; intro hlin stErr e pa' sa' rb' hmf_err hc' _ hpa' hsa'
          subst hlin
          have hdec_err := spqrDecodeState_err_of_loopBin hbs_ne
            (hloop.trans (topLoopBin_err_of_field hne_cur hdk hmf_err))
          apply Reaches.bupd_left
          · apply Entails.trans (by dsimp only [sp]; sep_frame; exact Entails.rfl : _ ⊢
              (ptsToUninit sp 0x150 ∗ ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
               ptsToUninit (sp + 0x150#64) 16) ∗ _)
            exact bupd_frame_right _ (forget_err_cursor_ds sp)
          · refine Reaches.mono_pre ?_
              (decode_state_err974 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb'
                stErr 3 pa' sa' rfl hdec_err hsret_b hsret_al hsp0 hsp_b hc' hpa' hsa')
            apply Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
              (ptsTo dataPtr dq bs ∗ VecShell) ∗
              (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
               ptsToUninit ((rb0.sp - 0x580#64) + 0x420#64) 0xf0) ∗ _)
            rw [← split_2c0_vn (rb0.sp - 0x580#64)]
            exact Entails.trans (sepConj_mono_left _ hreclose_vec) (by dsimp only [sp]; sep_perm)

end DecodeStateDispatch

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateDispatch
