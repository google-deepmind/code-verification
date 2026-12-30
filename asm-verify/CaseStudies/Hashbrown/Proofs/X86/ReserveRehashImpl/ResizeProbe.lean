/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.ReserveRehashImpl.Common

/-!
# Path B (`resize`) Epilogue & Probe Helpers (`ReserveRehash.ResizeProbe`)

Proves the resize epilogue (`48 -> 49/47`), low-16 bitmask helpers, inner probe loop
(`22 -> 23 -> 24 -> 19 -> 20`), and group-advance block (`17`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbReserveRehashCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

/-- Path B epilogue: Blocks `48 -> (49 -> 46) / 47 -> ret 0xffffffffffffffff#64`. -/
public theorem rrResizeBlk48_49_ok
    {M : HbAllocModel} {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {mapPtr : BitVec 64} {oldEntries newEntries : List Pure.BucketEntry} {m : CliMap}
    {hOld : RawMapHdr} {newBase newCtrl : BitVec 64} {kNew netBudget liveUsed : Nat} {sc : Bool}
    {u0 u1 u2 : Val}
    (hDeallocCall : ∀ ptr sz al nb lu lt sc', envCtx.calls 7 ccSysv6 (rustDeallocV4Spec M ptr sz al nb lu lt sc'))
    (hMapNe : mapPtr ≠ 0#64) (hMapAlign : mapPtr.toNat % 8 = 0) (hMapBound : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hOldInv : SwissTableInv16 oldEntries hOld.growthLeft.toNat hOld.items.toNat)
    (hNewK2 : 2 ≤ kNew) (hNewK30 : kNew ≤ 30)
    (hNewLen : newEntries.length = 2 ^ kNew)
    (hNextBuckets : reserveRehashNextBuckets oldEntries = 2 ^ kNew)
    (hWillResize : reserveRehashWillResize oldEntries = true)
    (hNewNoDel : newEntries.countP Pure.BucketEntry.isDeleted = 0)
    (hNewSw : SwissTableInv16 newEntries (fullCapacity (2 ^ kNew) - hOld.items.toNat) hOld.items.toNat)
    (hNewRef : Pure.RefinesAssocMap newEntries m)
    (hOldItemsLtCap : hOld.items.toNat < fullCapacity (2 ^ kNew))
    (hNewBaseNe : newBase ≠ 0#64) (hNewBaseAlign : newBase.toNat % 16 = 0)
    (hNewCtrlEq : newCtrl = newBase + BitVec.ofNat 64 (16 * 2 ^ kNew))
    (hNewBaseVa : newBase.toNat + tableAllocBytes16 (2 ^ kNew) ≤ X86.X86_USER_VA_LIMIT.toNat)
    (hNewBase64 : newBase.toNat + tableAllocBytes16 (2 ^ kNew) ≤ 2 ^ 64)
    (hLiveLe : M.liveCost oldEntries ≤ liveUsed)
    (hNewUsedLe : liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew)) ≤ netBudget) :
    let Post := (reserveRehashOneV4Spec M mapPtr oldEntries m netBudget liveUsed sc).post
      [.int .w64 mapPtr, .int .w64 1#64, .int .w64 0#64, .int .w64 1#64, .int .w64 0#64, .int .w64 0#64]
    let PostB := fun rets => |==> (X86.ptsToUninit (ab 0) 24 ∗ Post rets)
    let newFullCap : BitVec 64 := BitVec.ofNat 64 (fullCapacity (2 ^ kNew))
    let newMask : BitVec 64 := BitVec.ofNat 64 (2 ^ kNew - 1)
    let postUsedMid := liveUsed + M.cost (tableAllocBytes16 (2 ^ kNew))
    X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
    X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
    X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
    rawMapHdrOwn mapPtr .full hOld ∗
    TableBackingOwn M.Block hOld oldEntries ∗
    M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
    TableBucketsOwn newCtrl newEntries ∗
    X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
    M.Pool netBudget postUsedMid (liveTableCount oldEntries + 1) sc ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 48
        [u0, .int .w64 mapPtr, .int .w64 hOld.ctrl, u1, u2, .int .w64 newMask, .int .w64 hOld.bucketMask,
         .int .w64 newCtrl] := by
  intro Post PostB newFullCap newMask postUsedMid
  have hNewGr : (newFullCap - hOld.items).toNat = fullCapacity (2 ^ kNew) - hOld.items.toNat := by
    have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hNewK30
    have h30 : 2 ^ 30 = 1073741824 := by decide
    have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hCapLt : fullCapacity (2 ^ kNew) < 2 ^ kNew := fullCapacity_lt_pow2_16 hNewK2
    rw [BitVec.toNat_sub, show newFullCap = BitVec.ofNat 64 (fullCapacity (2 ^ kNew)) from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fullCapacity (2 ^ kNew) < 2 ^ 64)]
    have hSub : 2 ^ 64 - hOld.items.toNat + fullCapacity (2 ^ kNew) =
        (fullCapacity (2 ^ kNew) - hOld.items.toNat) + 2 ^ 64 := by omega
    rw [hSub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hNewCtrlToNat : newCtrl.toNat = newBase.toNat + 16 * 2 ^ kNew := by
    have ⟨_, _, hSum⟩ := tableAllocBytes16_no_overflow hNewK30
    rw [hNewCtrlEq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * 2 ^ kNew < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hNewBaseSub : newCtrl - BitVec.ofNat 64 (16 * 2 ^ kNew) = newBase := by
    rw [hNewCtrlEq]; bv_omega
  let h₁ : RawMapHdr :=
    { ctrl := newCtrl, bucketMask := newMask, growthLeft := newFullCap - hOld.items, items := hOld.items }
  -- Unpack `TableBackingOwn` BEFORE stepping Block 48 so both empty & non-empty cases have exact `hOld.bucketMask`!
  have hNewBacking :
      M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
      TableBucketsOwn newCtrl newEntries ∗
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ⊢
      TableBackingOwn M.Block h₁ newEntries := by
    have hNewNotEmp : newEntries.isEmpty = false := by
      cases newEntries with
      | nil => simp at hNewLen; have := Nat.pow_pos (a := 2) (n := kNew) (by omega); omega
      | cons _ _ => rfl
    simp only [TableBackingOwn, hNewNotEmp, Bool.false_eq_true, ↓reduceIte, hNewLen, h₁]
    rw [hNewBaseSub]
    exact X86.pure_sepConj_intro_left
      ⟨rfl, hNewBaseNe, hNewBaseAlign, hNewCtrlToNat, hNewBaseVa, hNewBase64⟩ X86.Entails.rfl
  have hNewNe : newEntries ≠ [] := by
    intro hN; subst hN; simp at hNewLen; have := Nat.pow_pos (a := 2) (n := kNew) (by omega); omega
  rcases hOldInv with ⟨rfl, _, _⟩ | ⟨kOld, hkOld2, hkOld30, hOldLenK, _, _, _, _⟩
  · -- Case 1: `oldEntries = []` (`hOld.bucketMask = 0#64`) -> Block 48 jumps to Block 47!
    simp only [TableBackingOwn, List.isEmpty_nil, liveTableCount_nil, Nat.zero_add, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜True ∧ hOld.bucketMask = 0#64 ∧ hOld.growthLeft = 0#64 ∧ hOld.items = 0#64 ∧
        hOld.ctrl ≠ 0#64 ∧ hOld.ctrl.toNat % 16 = 0 ∧ hOld.ctrl.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
       X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
       X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
       rawMapHdrOwn mapPtr .full hOld ∗
       X86.ptsTo hOld.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
       M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
       TableBucketsOwn newCtrl newEntries ∗
       X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
       M.Pool netBudget postUsedMid 1 sc)) ?_
    apply X86.pure_sepConj_elim_left; rintro ⟨_, hOldMask0, _, _, _, _, _⟩
    dsimp only [rawMapHdrOwn]
    prog_steps_block
    simp only [hOldMask0, BitVec.and_self, beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans ?_ rrBlk47_ok
    have hBudgetEq : reserveRehashPostLiveUsed M [] liveUsed = postUsedMid := by
      simp [reserveRehashPostLiveUsed, hWillResize, hNextBuckets, HbAllocModel.liveCost, postUsedMid]
    dsimp only [PostB, Post, reserveRehashOneV4Spec]
    rw [hBudgetEq]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr)) ∗
      ((X86.ptsTo mapPtr .full (AsmCore.leBytes64 newCtrl) ∗
        X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 newMask) ∗
        X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 (newFullCap - hOld.items)) ∗
        X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items)) ∗
       (M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
        TableBucketsOwn newCtrl newEntries ∗
        X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte))) ∗
       M.Pool netBudget postUsedMid 1 sc) ∗
      X86.ptsTo hOld.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY)) ?_
    refine X86.Entails.trans (X86.sepConj_mono (rrAlloca_to_uninit24 (ab 0) newFullCap hOld.items mapPtr)
      (X86.sepConj_elim_left _ _)) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    refine X86.sepConj_mono X86.Entails.rfl ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ newEntries)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ h₁)
    refine X86.pure_sepConj_intro_left
      ⟨rfl, by omega, hNewNe, by dsimp only [h₁]; omega, hNewNoDel, hMapNe, hMapAlign, hMapBound,
       by dsimp only [h₁]; rw [hNewGr]; exact hNewSw, hNewRef⟩ ?_
    refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hNewBacking X86.Entails.rfl)
  · -- Case 2: `oldEntries.length = 2 ^ kOld` -> Block 48 -> Block 49 (`__rust_dealloc`) -> Block 46 -> 47!
    have hOldNotEmp : oldEntries.isEmpty = false := by
      cases oldEntries with
      | nil => simp at hOldLenK; have := Nat.pow_pos (a := 2) (n := kOld) (by omega); omega
      | cons _ _ => rfl
    simp only [TableBackingOwn, hOldNotEmp, liveTableCount, Bool.false_eq_true, ↓reduceIte, hOldLenK]
    let oldBase := hOld.ctrl - BitVec.ofNat 64 (16 * 2 ^ kOld)
    let oldReq := tableAllocBytes16 (2 ^ kOld)
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜hOld.bucketMask = BitVec.ofNat 64 (2 ^ kOld - 1) ∧ oldBase ≠ 0#64 ∧
        oldBase.toNat % 16 = 0 ∧ hOld.ctrl.toNat = oldBase.toNat + 16 * 2 ^ kOld ∧
        oldBase.toNat + oldReq ≤ X86.X86_USER_VA_LIMIT.toNat ∧
        oldBase.toNat + oldReq ≤ 2 ^ 64⌝ ∗
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
       X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
       X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
       rawMapHdrOwn mapPtr .full hOld ∗
       M.Block oldBase oldReq ∗
       TableBucketsOwn hOld.ctrl oldEntries ∗
       X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗
       M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
       TableBucketsOwn newCtrl newEntries ∗
       X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
       M.Pool netBudget postUsedMid 2 sc)) ?_
    apply X86.pure_sepConj_elim_left; rintro ⟨hOldMaskEq, hOldBaseNe, _, hOldCtrlNat, _, hOldBase64⟩
    have hOldMaskNe0 : (hOld.bucketMask &&& hOld.bucketMask == 0#64) = false := by
      have hPow30 : 2 ^ 30 = 1073741824 := by decide
      have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
      have hGe4 : 4 ≤ 2 ^ kOld := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hkOld2
        have h4 : 2 ^ 2 = 4 := by decide
        omega
      have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [BitVec.and_self, beq_eq_false_iff_ne, hOldMaskEq]
      intro h0
      have hT : (BitVec.ofNat 64 (2 ^ kOld - 1)).toNat = 0 := by rw [h0]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hT; omega
    have hOldReqDecomp := tableAllocBytes16_no_overflow hkOld30
    have hOldBucketsLe : 16 * oldEntries.length ≤ 2 ^ 64 := by
      rw [hOldLenK]; have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega); omega
    have hOldToUninit :
        TableBucketsOwn hOld.ctrl oldEntries ∗
        X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ⊢
          |==> X86.ptsToUninit oldBase oldReq := by
      have hB := tableBucketsOwn_to_uninit hOld.ctrl oldEntries hOldBucketsLe
      rw [hOldLenK] at hB
      have hCLen : (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)).length = 2 ^ kOld + 16 :=
        mirrorCtrlBytes16_length (by simp [hOldLenK]) (pow2_ge_four_cases hkOld2)
      have hC : X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ⊢
          |==> X86.ptsToUninit hOld.ctrl (2 ^ kOld + 16) := by
        simpa [hCLen] using X86.ptsTo_to_uninit hOld.ctrl
          (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte))
      refine X86.Entails.trans (X86.sepConj_mono hB hC) (X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_))
      have hJoin : X86.ptsToUninit oldBase oldReq =
          (X86.ptsToUninit oldBase (16 * 2 ^ kOld) ∗ X86.ptsToUninit (oldBase + BitVec.ofNat 64 (16 * 2 ^ kOld)) (2 ^ kOld + 16)) := by
        rw [show oldReq = 16 * 2 ^ kOld + (2 ^ kOld + 16) from hOldReqDecomp.2.2.symm]
        exact X86.ptsToUninit_add (by have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega); omega)
      have hAddr : oldBase + BitVec.ofNat 64 (16 * 2 ^ kOld) = hOld.ctrl := by
        dsimp only [oldBase]; bv_omega
      rw [hJoin, hAddr]; exact X86.Entails.rfl
    -- Keep `rawMapHdrOwn` folded until after the 2 alloca loads, then absorb `hOldToUninit` at Block 48's first `.store .w64`!
    prog_steps_block
    dsimp only [rawMapHdrOwn]
    refine ProofLib.V4.Tactics.wpOps_store_bupd_erased (A := x86V4Arch) (a := mapPtr)
      (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
            X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 hOld.bucketMask) ∗
            X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 hOld.growthLeft) ∗
            X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items) ∗
            M.Block oldBase oldReq ∗
            X86.ptsToUninit oldBase oldReq ∗
            M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
            TableBucketsOwn newCtrl newEntries ∗
            X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗
            M.Pool netBudget postUsedMid 2 sc)
      rfl ?_ ?_
    · have hM0 : X86.ptsTo mapPtr .full (AsmCore.leBytes64 hOld.ctrl) ⊢ |==> X86.ptsToUninit mapPtr 8 := by
        simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit mapPtr (AsmCore.leBytes64 hOld.ctrl)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (X86.ptsTo mapPtr .full (AsmCore.leBytes64 hOld.ctrl) ∗
         (TableBucketsOwn hOld.ctrl oldEntries ∗
          X86.ptsTo hOld.ctrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)))) ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono
        (X86.Entails.trans (X86.sepConj_mono hM0 hOldToUninit) (X86.bupd_sepConj _ _)) X86.Entails.rfl) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      change _ ⊢ (X86.ptsToUninit mapPtr 8 ∗ _)
      sep_perm
    · change (X86.ptsTo mapPtr .full (AsmCore.leBytes64 newCtrl) ∗ _) ⊢ _
      prog_steps_block
      rw [hOldMaskNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Step Block 49 pure ops up to `.call 7` (`__rust_dealloc(oldBase, oldReq, 16)`)!
      prog_steps_block
      have hOldBaseCalc : hOld.ctrl - ((hOld.bucketMask + 1#64) <<< 4) = oldBase := by
        have hPow30 : 2 ^ 30 = 1073741824 := by decide
        have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
        have hGe4 : 4 ≤ 2 ^ kOld := show 2 ^ 2 ≤ 2 ^ kOld from Nat.pow_le_pow_right (by omega) hkOld2
        have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        have hB : hOld.bucketMask + 1#64 = BitVec.ofNat 64 (2 ^ kOld) := by
          rw [hOldMaskEq]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ kOld),
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64)]
        have hS : (BitVec.ofNat 64 (2 ^ kOld) <<< 4) = BitVec.ofNat 64 (16 * 2 ^ kOld) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
            Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide, Nat.mul_comm]
        rw [hB, hS]
      have hOldReqCalc : ((hOld.bucketMask + 1#64) <<< 4) + hOld.bucketMask + 17#64 = BitVec.ofNat 64 oldReq := by
        have hPow30 : 2 ^ 30 = 1073741824 := by decide
        have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
        have hGe4 : 4 ≤ 2 ^ kOld := show 2 ^ 2 ≤ 2 ^ kOld from Nat.pow_le_pow_right (by omega) hkOld2
        have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        have hB : hOld.bucketMask + 1#64 = BitVec.ofNat 64 (2 ^ kOld) := by
          rw [hOldMaskEq]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld - 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ kOld),
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64)]
        have hS : (BitVec.ofNat 64 (2 ^ kOld) <<< 4) = BitVec.ofNat 64 (16 * 2 ^ kOld) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 ^ kOld < 2 ^ 64),
            Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide, Nat.mul_comm]
        rw [hB, hS, hOldMaskEq]; apply BitVec.eq_of_toNat_eq
        have h17 : (17#64 : BitVec 64).toNat = 17 := rfl
        have h16lt : 16 * 2 ^ kOld < 2 ^ 64 := by omega
        have hMlt : 2 ^ kOld - 1 < 2 ^ 64 := by omega
        have hSum1 : 16 * 2 ^ kOld + (2 ^ kOld - 1) < 2 ^ 64 := by omega
        have hReqLt : oldReq < 2 ^ 64 := by omega
        have hSum2 : 16 * 2 ^ kOld + (2 ^ kOld - 1) + 17 < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_add, h17, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h16lt, Nat.mod_eq_of_lt hMlt, Nat.mod_eq_of_lt hSum1,
          Nat.mod_eq_of_lt hSum2, Nat.mod_eq_of_lt hReqLt]
        omega
      have hOldReqNat : (BitVec.ofNat 64 oldReq).toNat = oldReq := by
        have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hOldSwissReq : IsSwissTableReq16 oldReq := ⟨kOld, hkOld2, hkOld30, rfl⟩
      have hOldCostLeMid : M.cost oldReq ≤ postUsedMid := by
        have hLc : M.liveCost oldEntries = M.cost oldReq := by
          simp [HbAllocModel.liveCost, hOldNotEmp, hOldLenK, oldReq]
        omega
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
        (spec := rustDeallocV4Spec M oldBase (BitVec.ofNat 64 oldReq) 16#64 netBudget postUsedMid 2 sc)
        (F := X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
              X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
              X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr) ∗
              X86.ptsTo mapPtr .full (AsmCore.leBytes64 newCtrl) ∗
              X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 newMask) ∗
              X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 (newFullCap - hOld.items)) ∗
              X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items) ∗
              M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
              TableBucketsOwn newCtrl newEntries ∗
              X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)))
        (hDeallocCall oldBase (BitVec.ofNat 64 oldReq) 16#64 netBudget postUsedMid 2 sc) ?_ ?_
      · dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, rustDeallocV4Spec]
        change _ ⊢ ((⌜_⌝ ∗ M.Block oldBase (BitVec.ofNat 64 oldReq).toNat ∗
          X86.ptsToUninit oldBase (BitVec.ofNat 64 oldReq).toNat ∗ M.Pool netBudget postUsedMid 2 sc) ∗ _)
        rw [hOldReqNat]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (M.Block oldBase oldReq ∗ X86.ptsToUninit oldBase oldReq ∗ M.Pool netBudget postUsedMid 2 sc) ∗ _) ?_
        refine X86.sepConj_mono (X86.pure_sepConj_intro_left
          ⟨by simpa [BitVec.add_assoc] using hOldBaseCalc,
           by simpa [BitVec.add_assoc] using hOldReqCalc, rfl, hOldBaseNe, rfl,
           hOldSwissReq, by omega, hOldCostLeMid, hNewUsedLe⟩ X86.Entails.rfl) (by sep_perm)
      · intro rets
        dsimp only [rustDeallocV4Spec]
        change (M.Pool netBudget (postUsedMid - M.cost (BitVec.ofNat 64 oldReq).toNat) (2 - 1) sc ∗ _) ⊢ _
        rw [hOldReqNat]
        prog_steps_block 1; prog_term
        refine X86.Entails.trans ?_ rrBlk46_47_ok
        have hBudgetEq : reserveRehashPostLiveUsed M oldEntries liveUsed =
            postUsedMid - M.cost oldReq := by
          simp [reserveRehashPostLiveUsed, hWillResize, hNextBuckets, HbAllocModel.liveCost,
            hOldNotEmp, hOldLenK, postUsedMid, oldReq]
        dsimp only [PostB, Post, reserveRehashOneV4Spec]
        rw [hBudgetEq]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 newFullCap) ∗
            X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 hOld.items) ∗
            X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 mapPtr)) ∗
          ((X86.ptsTo mapPtr .full (AsmCore.leBytes64 newCtrl) ∗
            X86.ptsTo (mapPtr + 8#64) .full (AsmCore.leBytes64 newMask) ∗
            X86.ptsTo (mapPtr + 16#64) .full (AsmCore.leBytes64 (newFullCap - hOld.items)) ∗
            X86.ptsTo (mapPtr + 24#64) .full (AsmCore.leBytes64 hOld.items)) ∗
           (M.Block newBase (tableAllocBytes16 (2 ^ kNew)) ∗
            TableBucketsOwn newCtrl newEntries ∗
            X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte))) ∗
           M.Pool netBudget (postUsedMid - M.cost oldReq) 1 sc)) ?_
        refine X86.Entails.trans (X86.sepConj_mono (rrAlloca_to_uninit24 (ab 0) newFullCap hOld.items mapPtr)
          X86.Entails.rfl) ?_
        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
        refine X86.sepConj_mono X86.Entails.rfl ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ newEntries)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ h₁)
        refine X86.pure_sepConj_intro_left
          ⟨rfl, by omega, hNewNe, by dsimp only [h₁]; omega, hNewNoDel, hMapNe, hMapAlign, hMapBound,
           by dsimp only [h₁]; rw [hNewGr]; exact hNewSw, hNewRef⟩ ?_
        refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hNewBacking X86.Entails.rfl)


private theorem fxHash_shr57_trunc8_eq_h2Tag (k : BitVec 64) :
    (Pure.fxHash k >>> 57).truncate 8 = Pure.h2Tag k := by
  rw [← x86_h2Tag_eq k]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Pure.fxHash, Pure.fxState, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [BitVec.mul_comm k Pure.FX_SEED]
  by_cases h64 : 57 + i < 64
  · have hHi : (Pure.FX_SEED * k).getLsbD (32 + (57 + i)) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hHi]
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 57 + i),
      BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ 32 + (57 + i))]

private theorem bvCtz32_go_low16 (v : BitVec 32) :
    ∀ (fuel i : Nat), i + fuel = 32 →
      (∃ k, i ≤ k ∧ k < 16 ∧ v.getLsbD k = true) →
      let res := bvCtz.go v i fuel
      i ≤ res ∧ res < 16 ∧ v.getLsbD res = true ∧ ∀ j, i ≤ j → j < res → v.getLsbD j = false
  | 0, i, hsum, hex => by rcases hex with ⟨k, hik, hk16, _⟩; omega
  | fuel + 1, i, hsum, hex => by
    simp only [bvCtz.go]
    split
    · rename_i ht
      rcases hex with ⟨k, hik, hk16, _⟩
      exact ⟨Nat.le_refl _, by omega, ht, fun _ h1 h2 => by omega⟩
    · rename_i hf
      have hf' : v.getLsbD i = false := by cases h : v.getLsbD i <;> simp_all
      have hex' : ∃ k, i + 1 ≤ k ∧ k < 16 ∧ v.getLsbD k = true := by
        rcases hex with ⟨k, hik, hk16, hk⟩
        by_cases hki : k = i
        · subst hki; rw [hf'] at hk; contradiction
        · exact ⟨k, by omega, hk16, hk⟩
      have ih := bvCtz32_go_low16 v fuel (i + 1) (by omega) hex'
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun j hij hjr => ?_⟩
      by_cases hji : j = i
      · subst hji; exact hf'
      · exact ih.2.2.2 j (by omega) hjr

public theorem bvCtz32_of_low16_ne_zero {r : BitVec 64} (hne : r.truncate 16 ≠ 0#16) :
    let lane := bvCtz (r.truncate 32)
    lane < 16 ∧ (r.truncate 16).getLsbD lane = true ∧
      ∀ j < lane, (r.truncate 16).getLsbD j = false := by
  have hex : ∃ k, 0 ≤ k ∧ k < 16 ∧ (r.truncate 32).getLsbD k = true :=
    Classical.byContradiction fun hno => by
      apply hne; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_zero]
      have hk32 : k < 32 := by omega
      have hfalse : (r.truncate 32).getLsbD k = false := by
        cases h : (r.truncate 32).getLsbD k
        · rfl
        · exfalso; exact hno ⟨k, Nat.zero_le _, hk, h⟩
      simpa [BitVec.getLsbD_setWidth, hk, hk32] using hfalse
  have hspec := bvCtz32_go_low16 (r.truncate 32) 32 0 rfl hex
  have hLt16 : bvCtz (r.truncate 32) < 16 := hspec.2.1
  have hLt32 : bvCtz (r.truncate 32) < 32 := by omega
  refine ⟨hLt16, ?_, fun j hj => ?_⟩
  · have h1 := hspec.2.2.1
    dsimp only [bvCtz] at hLt16 hLt32 ⊢
    rw [BitVec.getLsbD_setWidth]; simp only [hLt16, decide_true, Bool.true_and]
    simpa [BitVec.getLsbD_setWidth, hLt32] using h1
  · have h2 := hspec.2.2.2 j (Nat.zero_le _) hj
    have hj16 : j < 16 := by omega
    have hj32 : j < 32 := by omega
    rw [BitVec.getLsbD_setWidth]; simp only [hj16, decide_true, Bool.true_and]
    simpa [BitVec.getLsbD_setWidth, hj32] using h2

public theorem blsr32_low16_eq {r : BitVec 64} (hne : r.truncate 16 ≠ 0#16) :
    ((((r + 0xffffffffffffffff#64).truncate 32 &&& r.truncate 32).zeroExtend 64).truncate 16) =
      (r.truncate 16) &&& ((r.truncate 16) - 1#16) := by
  have hPos : 0 < (r.truncate 16).toNat :=
    Classical.byContradiction fun h0 => by
      apply hne; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_zero]; omega
  have hSub32 : (r + 0xffffffffffffffff#64).truncate 16 = r.truncate 16 - 1#16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth]
    have hFF : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    have h1 : (1#16 : BitVec 16).toNat = 1 := rfl
    rw [hFF, h1]
    have hMod16 : (r.toNat + (2 ^ 64 - 1)) % 2 ^ 64 % 2 ^ 16 = (r.toNat + (2 ^ 64 - 1)) % 2 ^ 16 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64)]
    rw [hMod16]
    have h16 : (2 ^ 64 - 1) % 2 ^ 16 = 2 ^ 16 - 1 := by decide
    have hA : (r.toNat + (2 ^ 64 - 1)) % 2 ^ 16 = (r.toNat % 2 ^ 16 + (2 ^ 64 - 1) % 2 ^ 16) % 2 ^ 16 :=
      Nat.add_mod _ _ _
    have hPos' : 0 < r.toNat % 2 ^ 16 := by simpa [BitVec.toNat_setWidth] using hPos
    rw [hA, h16]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and]
  have h1 := congrArg (fun x : BitVec 16 => x.getLsbD i) hSub32
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at h1
  rw [h1, Bool.and_comm]

/-- Path B Block 19 -> (Block 25 if pad-wrap on `2^kNew < 16` ->) Block 20. -/
public theorem rrResizeBlk19_to_20_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {newEntries : List Pure.BucketEntry} {kNew newGr newIt step : Nat}
    {fxSeed base oldCtrlPos probeMask mapPtr remItems oldCtrl mask r9Val r10Val hash oldMask newCtrl : BitVec 64}
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hNewLen : newEntries.length = 2 ^ kNew)
    (hNewSw : SwissTableInv16 newEntries newGr newIt)
    (hNewNoDel : newEntries.countP Pure.BucketEntry.isDeleted = 0)
    (hNewGrPos : 0 < newGr)
    (hNewCtrlAlign : newCtrl.toNat % 16 = 0)
    (hStepLt : step < 2 ^ kNew)
    (hPriorNoEmpty : ∀ s < step, ∀ l < 16,
      groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY)
    (hProbeNe0 : probeMask ≠ 0#64)
    (hProbeLt16 : probeMask.toNat < 2 ^ 16)
    (hProbeBits : ∀ l < 16, probeMask.getLsbD l = true →
      (groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) step) l).getLsbD 7 = true)
    (hCont : ∀ (dstIdx : Nat) (pLane : Nat) (hDstLt : dstIdx < 2 ^ kNew),
      newEntries[dstIdx]'(by rw [hNewLen]; exact hDstLt) = .empty →
      (2 ^ kNew < 16 ∨
        (step < 2 ^ kNew ∧ pLane < 16 ∧
         (probeGroupPos16 hash (2 ^ kNew) step + pLane) % 2 ^ kNew = dstIdx ∧
         ∀ s < step, ∀ l < 16, groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY)) →
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 20
          [.int .w64 fxSeed, .int .w64 base, .int .w64 oldCtrlPos, .int .w64 (BitVec.ofNat 64 dstIdx),
           .int .w64 mapPtr, .int .w64 remItems, .int .w64 oldCtrl, .int .w64 mask,
           .int .w64 r9Val, .int .w64 r10Val, .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)),
           .int .w64 oldMask, .int .w64 newCtrl]) :
    X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 19
        [.int .w64 fxSeed, .int .w64 base, .int .w64 oldCtrlPos, .int .w64 probeMask,
         .int .w64 mapPtr, .int .w64 remItems, .int .w64 oldCtrl, .int .w64 mask,
         .int .w64 r9Val, .int .w64 r10Val, .int .w64 (BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step)),
         .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)), .int .w64 oldMask, .int .w64 newCtrl] := by
  let mbs := mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)
  have hbNew : newEntries.length = 4 ∨ newEntries.length = 8 ∨ 16 ≤ newEntries.length := by
    rw [hNewLen]; exact pow2_ge_four_cases hkNew2
  have hMbsLen : mbs.length = 2 ^ kNew + 16 := by
    simpa [mbs, hNewLen] using mirrorCtrlBytes16_length (List.length_map _) hbNew
  have hPow2Pos : 0 < 2 ^ kNew := Nat.pow_pos (by omega)
  have hPosLt : probeGroupPos16 hash (2 ^ kNew) step < 2 ^ kNew := probeGroupPos16_lt hash hPow2Pos step
  have hCtz := bvCtz_mask16_spec hProbeNe0 hProbeLt16
  let pLane := bvCtz (probeMask.truncate 32)
  have hpLane16 : pLane < 16 := hCtz.1
  have hpLaneOn : probeMask.getLsbD pLane = true := hCtz.2.1
  have hpLaneMsb : (groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) step) pLane).getLsbD 7 = true :=
    hProbeBits pLane hpLane16 hpLaneOn
  let cand := (probeGroupPos16 hash (2 ^ kNew) step + pLane) % 2 ^ kNew
  have hCandLt : cand < 2 ^ kNew := Nat.mod_lt _ hPow2Pos
  have hCandBv :
      ((BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step) +
        (BitVec.ofNat 32 pLane).zeroExtend 64) &&& BitVec.ofNat 64 (2 ^ kNew - 1)) =
        BitVec.ofNat 64 cand := by
    have hZext : (BitVec.ofNat 32 pLane).zeroExtend 64 = BitVec.ofNat 64 pLane := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pLane < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : pLane < 2 ^ 64)]
    rw [hZext]
    exact bucket_idx_x86_eq hkNew2 hkNew30 hPosLt hpLane16
  -- Step Block 19 up to `.load .w8` at `newCtrl + cand`
  prog_enter
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
    simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hNe32 := (mask16_trunc32_ne_zero_iff hProbeLt16).mpr hProbeNe0
    rwa [BitVec.and_self] at hNe32) ?_
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
  have hCandAddr : (newCtrl + (((BitVec.ofNat 32 pLane).zeroExtend 64 +
      BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step)) &&& BitVec.ofNat 64 (2 ^ kNew - 1))) =
      newCtrl + BitVec.ofNat 64 cand := by
    rw [BitVec.add_comm ((BitVec.ofNat 32 pLane).zeroExtend 64), hCandBv]
  refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch)
    (base := newCtrl) (idx := cand) (bs := mbs) (F := F)
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, 
        Option.getD_some, Val.as64, W.bits]
      exact hCandAddr)
    (by simp only [MemW.bytes, hMbsLen]; omega) ?_
  have hByteAtCand : mbs[cand]'(by rw [hMbsLen]; omega) = (newEntries[cand]'(by omega)).ctrlByte := by
    have h0 := mirrorCtrlBytes16_getElem_groupLaneByte16 hbNew (pos := cand) (lane := 0) (by omega) (by omega)
    simp only [Nat.add_zero, hNewLen] at h0
    have hGL : groupLaneByte16 newEntries cand 0 = (newEntries[cand]'(by omega)).ctrlByte := by
      unfold groupLaneByte16
      simp only [Nat.add_zero, hNewLen, Nat.mod_eq_of_lt hCandLt]
      split
      · exfalso; rename_i hPad; omega
      · simp [List.getElem?_eq_getElem (by omega : cand < newEntries.length)]
    simpa [mbs, hGL] using h0
  have hDecCand : Val.decodeLE .w8 ((mbs.drop cand).take 1) = .int .w8 (newEntries[cand]'(by omega)).ctrlByte := by
    have hTk : (mbs.drop cand).take 1 = [(newEntries[cand]'(by omega)).ctrlByte] := by
      apply List.ext_getElem (by simp [List.length_take, List.length_drop, hMbsLen]; omega)
      intro j hj1 _
      have hj0 : j = 0 := by simp at hj1; omega
      subst hj0; simp [List.getElem_take, List.getElem_drop, hByteAtCand]
    rw [hTk]; rfl
  simp only [MemW.bytes]
  rw [hDecCand]
  prog_steps_block
  simp only [
    W.bits,
    L2.cmpPredInvert, evalCmpPred]
  rw [BitVec.add_comm ((BitVec.ofNat 32 pLane).zeroExtend 64), hCandBv]
  -- Case split on `(0#8).sle ctrlByte` i.e. `!(ctrlByte.getLsbD 7)`
  simp only [sle_zero_iff_not_getLsbD7]
  cases hMsb : (newEntries[cand]'(by omega)).ctrlByte.getLsbD 7
  · -- `ctrlByte.getLsbD 7 = false` -> `!false = true` -> Block 25!
    -- This is ONLY possible when `2 ^ kNew < 16`!
    have hSmall : 2 ^ kNew < 16 := Classical.byContradiction fun hGe => by
      have hGe16 : 16 ≤ newEntries.length := by omega
      have hNoPad : ¬ isPadLane16 newEntries.length (probeGroupPos16 hash (2 ^ kNew) step) pLane := by
        simp [isPadLane16]; omega
      have hGL : groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) step) pLane =
          (newEntries[cand]'(by omega)).ctrlByte := by
        unfold groupLaneByte16
        simp only [hNewLen, hGe, false_and, ↓reduceIte]
        rw [List.getElem?_eq_getElem (by omega : cand < newEntries.length)]
        rfl
      rw [hGL, hMsb] at hpLaneMsb; cases hpLaneMsb
    simp only [Bool.not_false, ↓reduceIte]
    -- Block 25: aligned load 16 bytes at `newCtrl + 0`, `pmovmskb`, `ctz32`!
    wp_erased_enter_l2
    repeat' wp_erased_pure
    have hAlign0 : (newCtrl &&& 15#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
        Nat.and_two_pow_sub_one_eq_mod _ 4]; exact hNewCtrlAlign
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        hAlign0, beq_self_eq_true]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch)
      (base := newCtrl) (idx := 0) (bs := mbs) (F := F)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, BitVec.add_zero])
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hSlice0Len : ((mbs.drop 0).take 16).length = 16 := by
      simp [List.length_take, hMbsLen]
    have hDec128 : Val.decodeLE .w128 ((mbs.drop 0).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec128]
    suffices hGen0 : ∀ (mStart : BitVec 64),
        mStart = _root_.X86.computePmovmskbAux (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0) 16 0#64 →
        X86.ptsTo newCtrl .full mbs ∗ F ⊢ _ by
      exact hGen0 _ rfl
    intro mStart hmStartEq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop 0).take 16) 0)]) (out := .int .w64 mStart)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hmStartEq.symm)) ?_
    have hmStartLt : mStart.toNat < 2 ^ 16 := by rw [hmStartEq]; exact pmovmskb_lt_65536 _
    -- Because `0 < newGr` and `newEntries.countP isDeleted = 0`, some `eIdx < 2^kNew` is `.empty`!
    have hExEmpty : ∃ j, ∃ hj : j < 2 ^ kNew, newEntries[j]'(by rw [hNewLen]; exact hj) = .empty := by
      have hPart := countP_bucketEntry_partition16 newEntries
      have hCapLt : fullCapacity (2 ^ kNew) < 2 ^ kNew := fullCapacity_lt_pow2_16 hkNew2
      have hEmpPos : 0 < newEntries.countP Pure.BucketEntry.isEmpty := by
        rcases hNewSw with ⟨hNil, _, _⟩ | ⟨k', _, _, hLk', hSum', hCnt, _, _⟩
        · simp [hNil] at hNewLen; omega
        · have hEqB : 2 ^ k' = 2 ^ kNew := by omega
          have h1 : newIt + newGr ≤ fullCapacity (2 ^ k') := by omega
          rw [hEqB] at h1; omega
      obtain ⟨j, hj, hEmptyJ⟩ : ∃ j, ∃ hj : j < newEntries.length, (newEntries[j]'hj).isEmpty = true :=
        Classical.byContradiction fun hNo => by
          have hZero : newEntries.countP Pure.BucketEntry.isEmpty = 0 := by
            rw [List.countP_eq_zero]; intro e he
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
            intro hT; exact hNo ⟨j, hj, hT⟩
          omega
      refine ⟨j, by omega, ?_⟩
      cases hE : newEntries[j]'hj <;> simp [Pure.BucketEntry.isEmpty, hE] at hEmptyJ ⊢
    obtain ⟨jEmp, hjEmpLt, hjEmpEq⟩ := hExEmpty
    have hmStartBit : ∀ j (hj : j < 2 ^ kNew),
        mStart.getLsbD j = (newEntries[j]'(by rw [hNewLen]; exact hj)).ctrlByte.getLsbD 7 := by
      intro j hj
      have hj16 : j < 16 := by omega
      have h1 := matchEmptyOrDeletedMask16_getLsbD hSlice0Len (i := j) (by omega)
      simp only [hj16, ↓reduceDIte] at h1
      have h2 := mirrorCtrlBytes16_slice16_getElem hbNew (pos := 0) (lane := j) (by rw [hNewLen]; exact hPow2Pos) hj16
      simp only [hNewLen] at h2
      have hGL : groupLaneByte16 newEntries 0 j = (newEntries[j]'(by rw [hNewLen]; exact hj)).ctrlByte := by
        unfold groupLaneByte16
        simp only [Nat.zero_add, hNewLen, Nat.mod_eq_of_lt hj]
        split
        · exfalso; rename_i hPad; omega
        · simp [List.getElem?_eq_getElem (by omega : j < newEntries.length)]
      rw [hmStartEq, h1, h2, hGL]
    have hmStartNe0 : mStart ≠ 0#64 := by
      intro h0
      have hBit := hmStartBit jEmp hjEmpLt
      rw [h0, BitVec.getLsbD_zero, hjEmpEq] at hBit
      simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY] at hBit
    have hCtz0 := bvCtz_mask16_spec hmStartNe0 hmStartLt
    let dst0 := bvCtz (mStart.truncate 32)
    have hdst0Lt : dst0 < 2 ^ kNew := Classical.byContradiction fun hGe => by
      have hFalse := hCtz0.2.2 jEmp (by omega)
      rw [hmStartBit jEmp hjEmpLt, hjEmpEq] at hFalse
      simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY] at hFalse
    have hdst0Empty : newEntries[dst0]'(by rw [hNewLen]; exact hdst0Lt) = .empty := by
      have hMsb0 : (newEntries[dst0]'(by rw [hNewLen]; exact hdst0Lt)).ctrlByte.getLsbD 7 = true := by
        rw [← hmStartBit dst0 hdst0Lt]; exact hCtz0.2.1
      cases hE : newEntries[dst0]'(by rw [hNewLen]; exact hdst0Lt) with
      | empty => rfl
      | full k' v' =>
        exfalso
        have hM : (Pure.BucketEntry.full k' v').ctrlByte.getLsbD 7 = true := by simpa [hE] using hMsb0
        have hF := h2Tag_msb_false k'
        simp only [Pure.BucketEntry.ctrlByte] at hM; rw [hF] at hM; cases hM
      | deleted =>
        exfalso
        have hMem : Pure.BucketEntry.deleted ∈ newEntries := hE ▸ List.getElem_mem (by omega)
        have hPos : 0 < newEntries.countP Pure.BucketEntry.isDeleted :=
          List.countP_pos_iff.mpr ⟨.deleted, hMem, rfl⟩
        omega
    have hZext0 : (BitVec.ofNat 32 dst0).zeroExtend 64 = BitVec.ofNat 64 dst0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : dst0 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : dst0 < 2 ^ 64)]
    clear hmStartEq hSlice0Len hDec128
    repeat prog_pure
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hNe32 := (mask16_trunc32_ne_zero_iff hmStartLt).mpr hmStartNe0
      rwa [BitVec.and_self] at hNe32) ?_
    prog_steps_block
    rw [hZext0]
    exact hCont dst0 0 hdst0Lt hdst0Empty (Or.inl hSmall)
  · -- `ctrlByte.getLsbD 7 = true` -> `!true = false` -> directly to Block 20 with `dstIdx = cand`!
    simp only [Bool.not_true]
    have hCandEmpty : newEntries[cand]'(by rw [hNewLen]; exact hCandLt) = .empty := by
      cases hE : newEntries[cand]'(by rw [hNewLen]; exact hCandLt) with
      | empty => rfl
      | full k' v' =>
        exfalso
        have hM : (Pure.BucketEntry.full k' v').ctrlByte.getLsbD 7 = true := by
          simpa [hE] using hMsb
        have hF := h2Tag_msb_false k'
        simp only [Pure.BucketEntry.ctrlByte] at hM; rw [hF] at hM; cases hM
      | deleted =>
        exfalso
        have hMem : Pure.BucketEntry.deleted ∈ newEntries := hE ▸ List.getElem_mem (by omega)
        have hPos : 0 < newEntries.countP Pure.BucketEntry.isDeleted :=
          List.countP_pos_iff.mpr ⟨.deleted, hMem, rfl⟩
        omega
    exact hCont cand pLane hCandLt hCandEmpty
      (if hS : 2 ^ kNew < 16 then Or.inl hS
       else Or.inr ⟨hStepLt, hpLane16, rfl, hPriorNoEmpty⟩)

/-- Path B inner probe loop (Block 23 -> Block 24 -> Block 23 / Block 19). -/
public theorem rrResizeProbeLoop_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {newEntries : List Pure.BucketEntry} {kNew newGr newIt sMax : Nat}
    {fxSeed base oldCtrlPos mapPtr remItems oldCtrl mask r9Val r10Val hash oldMask newCtrl : BitVec 64}
    (hkNew2 : 2 ≤ kNew) (hkNew30 : kNew ≤ 30)
    (hNewLen : newEntries.length = 2 ^ kNew)
    (hNewSw : SwissTableInv16 newEntries newGr newIt)
    (hNewNoDel : newEntries.countP Pure.BucketEntry.isDeleted = 0)
    (hNewGrPos : 0 < newGr)
    (hNewCtrlAlign : newCtrl.toNat % 16 = 0)
    (hsMaxLt : sMax < 2 ^ kNew)
    (hsMaxEmp : ∃ l < 16, groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) sMax) l = Pure.TAG_EMPTY)
    (hCont : ∀ (dstIdx : Nat) (step pLane : Nat) (hDstLt : dstIdx < 2 ^ kNew),
      newEntries[dstIdx]'(by rw [hNewLen]; exact hDstLt) = .empty →
      (2 ^ kNew < 16 ∨
        (step < 2 ^ kNew ∧ pLane < 16 ∧
         (probeGroupPos16 hash (2 ^ kNew) step + pLane) % 2 ^ kNew = dstIdx ∧
         ∀ s < step, ∀ l < 16, groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY)) →
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 20
          [.int .w64 fxSeed, .int .w64 base, .int .w64 oldCtrlPos, .int .w64 (BitVec.ofNat 64 dstIdx),
           .int .w64 mapPtr, .int .w64 remItems, .int .w64 oldCtrl, .int .w64 mask,
           .int .w64 r9Val, .int .w64 r10Val, .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)),
           .int .w64 oldMask, .int .w64 newCtrl]) :
    ∀ (rem step : Nat),
      step + rem = sMax →
      1 ≤ rem →
      (∀ s ≤ step, ∀ l < 16,
        groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) s) l ≠ Pure.TAG_EMPTY) →
      X86.ptsTo newCtrl .full (mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 23
          [.int .w64 fxSeed, .int .w64 base, .int .w64 oldCtrlPos,
           .int .w64 mapPtr, .int .w64 remItems, .int .w64 oldCtrl, .int .w64 mask,
           .int .w64 r9Val, .int .w64 r10Val,
           .int .w64 (BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step)),
           .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)), .int .w64 oldMask, .int .w64 newCtrl,
           .int .w64 (BitVec.ofNat 64 (16 * (step + 1)))] := by
  intro rem
  induction rem with
  | zero => intro _ _ hGe; omega
  | succ rem' ih =>
    intro step hSum _ hPrior
    let mbs := mirrorCtrlBytes16 (2 ^ kNew) (newEntries.map Pure.BucketEntry.ctrlByte)
    have hbNew : newEntries.length = 4 ∨ newEntries.length = 8 ∨ 16 ≤ newEntries.length := by
      rw [hNewLen]; exact pow2_ge_four_cases hkNew2
    have hMbsLen : mbs.length = 2 ^ kNew + 16 := by
      simpa [mbs, hNewLen] using mirrorCtrlBytes16_length (List.length_map _) hbNew
    have hPow2Pos : 0 < 2 ^ kNew := Nat.pow_pos (by omega)
    have hStepLt : step < 2 ^ kNew := by omega
    have hNextPosBv :
        ((BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step) +
          BitVec.ofNat 64 (16 * (step + 1))) &&& BitVec.ofNat 64 (2 ^ kNew - 1)) =
          BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) (step + 1)) := by
      have h16Add : BitVec.ofNat 64 (16 * (step + 1)) = BitVec.ofNat 64 (16 * step) + 16#64 := by
        rw [show 16 * (step + 1) = 16 * step + 16 by omega, BitVec.ofNat_add]
      rw [h16Add, ← BitVec.add_assoc]
      exact probeGroupPos16_succ_bv hash hkNew2 hkNew30 hStepLt
    have hNextPosLt : probeGroupPos16 hash (2 ^ kNew) (step + 1) < 2 ^ kNew :=
      probeGroupPos16_lt hash hPow2Pos (step + 1)
    prog_steps_block
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, W.bits]
    have hLoadAddr :
        (newCtrl + ((BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) step) +
          BitVec.ofNat 64 (16 * (step + 1))) &&& BitVec.ofNat 64 (2 ^ kNew - 1))) =
          newCtrl + BitVec.ofNat 64 (probeGroupPos16 hash (2 ^ kNew) (step + 1)) := by
      rw [hNextPosBv]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch)
      (base := newCtrl) (idx := probeGroupPos16 hash (2 ^ kNew) (step + 1)) (bs := mbs) (F := F)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, 
          Option.getD_some, Val.as64]
        exact hLoadAddr)
      (by simp only [MemW.bytes, hMbsLen]; omega) ?_
    have hSliceLen : ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16).length = 16 := by
      simp [List.length_take, List.length_drop, hMbsLen]; omega
    have hDec128 : Val.decodeLE .w128 ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec128]
    suffices hGen : ∀ (pmV : BitVec 64),
        pmV = _root_.X86.computePmovmskbAux
          (AsmCore.word128OfBytesLE ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16) 0) 16 0#64 →
        X86.ptsTo newCtrl .full mbs ∗ F ⊢ _ by
      exact hGen _ rfl
    intro pmV hPmEq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((mbs.drop (probeGroupPos16 hash (2 ^ kNew) (step + 1))).take 16) 0)])
      (out := .int .w64 pmV)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPmEq.symm)) ?_
    have hPmLt16 : pmV.toNat < 2 ^ 16 := by rw [hPmEq]; exact pmovmskb_lt_65536 _
    have hPmBits : ∀ l < 16, pmV.getLsbD l =
        (groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) (step + 1)) l).getLsbD 7 := by
      intro l hl
      have h1 := matchEmptyOrDeletedMask16_getLsbD hSliceLen (i := l) (by omega)
      simp only [hl, ↓reduceDIte] at h1
      have h2 := mirrorCtrlBytes16_slice16_getElem hbNew (pos := probeGroupPos16 hash (2 ^ kNew) (step + 1))
        (lane := l) (by rw [hNewLen]; exact hNextPosLt) hl
      simp only [hNewLen] at h2
      rw [hPmEq, h1, h2]
    clear hPmEq hSliceLen hDec128
    prog_steps_block
    simp only [
      W.bits,
      L2.cmpPredInvert, evalCmpPred]
    rw [hNextPosBv]
    have hCondIff : ((pmV.truncate 32 &&& pmV.truncate 32) != 0#32) = true ↔ pmV ≠ 0#64 :=
      mask16_trunc32_ne_zero_iff hPmLt16
    by_cases hPm0 : pmV = 0#64
    · have hCondF : ((pmV.truncate 32 &&& pmV.truncate 32) != 0#32) = false := by
        cases h : ((pmV.truncate 32 &&& pmV.truncate 32) != 0#32)
        · rfl
        · exact absurd (hCondIff.mp h) (by simp [hPm0])
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      -- All lanes at `step + 1` have MSB = false, hence != TAG_EMPTY!
      have hNoEmpNext : ∀ l < 16,
          groupLaneByte16 newEntries (probeGroupPos16 hash (2 ^ kNew) (step + 1)) l ≠ Pure.TAG_EMPTY := by
        intro l hl hEq
        have hb := hPmBits l hl
        rw [hPm0, BitVec.getLsbD_zero, hEq] at hb
        simp [Pure.TAG_EMPTY] at hb
      -- Contradiction if `rem' = 0` (`step + 1 = sMax`)!
      rcases rem' with _ | rem''
      · exfalso
        rcases hsMaxEmp with ⟨l, hl, hEq⟩
        exact hNoEmpNext l hl (by simpa [show step + 1 = sMax by omega] using hEq)
      · -- Step Block 24 -> Block 23 via IH!
        prog_steps_block
        have hStrideNext : BitVec.ofNat 64 (16 * (step + 1)) + 16#64 = BitVec.ofNat 64 (16 * (step + 1 + 1)) := by
          apply BitVec.eq_of_toNat_eq
          have hPow30 : 2 ^ 30 = 1073741824 := by decide
          have hLe30 : 2 ^ kNew ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkNew30
          have hPow64 : 2 ^ 36 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hStrideNext]
        exact ih (step + 1) (by omega) (by omega) fun s hs l hl =>
          if hEqS : s = step + 1 then hEqS ▸ hNoEmpNext l hl else hPrior s (by omega) l hl
    · have hCondT : ((pmV.truncate 32 &&& pmV.truncate 32) != 0#32) = true := hCondIff.mpr hPm0
      simp only [hCondT, ↓reduceIte]
      exact rrResizeBlk19_to_20_ok hkNew2 hkNew30 hNewLen hNewSw hNewNoDel hNewGrPos hNewCtrlAlign
        (by omega) (fun s hs l hl => hPrior s (by omega) l hl) hPm0 hPmLt16
        (fun l hl hOn => by rw [← hPmBits l hl]; exact hOn)
        (fun dstIdx pLane hDstLt hDstEmp hPr => hCont dstIdx (step + 1) pLane hDstLt hDstEmp hPr)

private theorem ffff32_getLsbD_lt16 (l : Nat) (hl : l < 16) : (0xffff#32 : BitVec 32).getLsbD l = true := by
  revert l hl; decide

private theorem ffff32_getLsbD_ge16 (i : Nat) (hi32 : i < 32) (hi : 16 ≤ i) : (0xffff#32 : BitVec 32).getLsbD i = false := by
  revert i hi32 hi; decide

/-- Path B group-advance loop (Block 17 -> Block 17 / Block 18). -/
public theorem rrResizeBlk17_ok
    {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : x86V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {PostB : List Val → X86.SepProp} {F : X86.SepProp}
    {oldEntries newEntries : List Pure.BucketEntry} {kOld kNew remItems newGr newIt : Nat}
    {mapPtr oldCtrl newCtrl : BitVec 64}
    (hkOld2 : 2 ≤ kOld) (hkOld30 : kOld ≤ 30)
    (hOldLen : oldEntries.length = 2 ^ kOld)
    (hOldCtrlAlign : oldCtrl.toNat % 16 = 0)
    (hRemPos : 0 < remItems)
    (hCont18 : ∀ (base' : Nat) (maskV : BitVec 64),
      base' < 2 ^ kOld →
      base' % 16 = 0 →
      maskV.truncate 16 ≠ 0#16 →
      ResizeScanInv16 oldEntries newEntries base' remItems newGr newIt (maskV.truncate 16) →
      X86.ptsTo oldCtrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 18
          [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 base'),
           .int .w64 (oldCtrl + BitVec.ofNat 64 base'), .int .w64 mapPtr,
           .int .w64 (BitVec.ofNat 64 remItems), .int .w64 oldCtrl, .int .w64 maskV,
           .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)), .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 newCtrl]) :
    ∀ (remG base : Nat),
      base + 16 * remG = 2 ^ kOld →
      base % 16 = 0 →
      ResizeScanInv16 oldEntries newEntries base remItems newGr newIt 0#16 →
      X86.ptsTo oldCtrl .full (mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)) ∗ F ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rrFn ab PostB PostB onExit 17
          [.int .w64 Pure.FX_SEED, .int .w64 (BitVec.ofNat 64 base),
           .int .w64 (oldCtrl + BitVec.ofNat 64 base), .int .w64 mapPtr,
           .int .w64 (BitVec.ofNat 64 remItems), .int .w64 oldCtrl,
           .int .w64 (BitVec.ofNat 64 (2 ^ kNew - 1)), .int .w64 (BitVec.ofNat 64 (2 ^ kOld - 1)),
           .int .w64 newCtrl] := by
  intro remG
  induction remG with
  | zero =>
    intro base hSum _ hScan
    exfalso
    have hNext := resizeScanInv16_next_base_lt hScan hRemPos
    omega
  | succ remG' ih =>
    intro base hSum hMod16 hScan
    let oldMbs := mirrorCtrlBytes16 (2 ^ kOld) (oldEntries.map Pure.BucketEntry.ctrlByte)
    have hbOld : oldEntries.length = 4 ∨ oldEntries.length = 8 ∨ 16 ≤ oldEntries.length := by
      rw [hOldLen]; exact pow2_ge_four_cases hkOld2
    have hOldMbsLen : oldMbs.length = 2 ^ kOld + 16 := by
      simpa [oldMbs, hOldLen] using mirrorCtrlBytes16_length (List.length_map _) hbOld
    have hNextLt : base + 16 < 2 ^ kOld := by
      have := resizeScanInv16_next_base_lt hScan hRemPos; omega
    have hBase16Add : BitVec.ofNat 64 base + 16#64 = BitVec.ofNat 64 (base + 16) := by
      rw [BitVec.ofNat_add]
    have hAlignNext : ((oldCtrl + BitVec.ofNat 64 base) + 16#64) &&& 15#64 = 0#64 := by
      rw [BitVec.add_assoc, hBase16Add]
      apply BitVec.eq_of_toNat_eq
      have hPow30 : 2 ^ 30 = 1073741824 := by decide
      have hLe30 : 2 ^ kOld ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hkOld30
      have hPow64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
        Nat.and_two_pow_sub_one_eq_mod _ 4, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : base + 16 < 2 ^ 64),
        Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), BitVec.toNat_zero]
      omega
    prog_steps_block 3
    refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        hAlignNext, beq_self_eq_true]
    refine ProofLib.V4.Tactics.wpOps_load_slice_erased (A := x86V4Arch)
      (base := oldCtrl) (idx := base + 16) (bs := oldMbs) (F := F)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64]
        rw [BitVec.add_assoc, hBase16Add])
      (by simp only [MemW.bytes, hOldMbsLen]; omega) ?_
    have hSliceLen : ((oldMbs.drop (base + 16)).take 16).length = 16 := by
      simp [List.length_take, List.length_drop, hOldMbsLen]; omega
    have hDec128 : Val.decodeLE .w128 ((oldMbs.drop (base + 16)).take 16) =
        .v128 (AsmCore.word128OfBytesLE ((oldMbs.drop (base + 16)).take 16) 0) := rfl
    simp only [MemW.bytes]
    rw [hDec128]
    prog_steps_block
    suffices hGen : ∀ (pmV : BitVec 64),
        pmV = _root_.X86.computePmovmskbAux
          (AsmCore.word128OfBytesLE ((oldMbs.drop (base + 16)).take 16) 0) 16 0#64 →
        X86.ptsTo oldCtrl .full oldMbs ∗ F ⊢ _ by
      exact hGen _ rfl
    intro pmV hPmEq
    refine wpOps_isaRaw_eval (A := x86V4Arch)
      (vs := [.v128 (AsmCore.word128OfBytesLE ((oldMbs.drop (base + 16)).take 16) 0)])
      (out := .int .w64 pmV)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hPmEq.symm)) ?_
    have hPmLt16 : pmV.toNat < 2 ^ 16 := by rw [hPmEq]; exact pmovmskb_lt_65536 _
    have hFullBits : ∀ l < 16,
        (((pmV.truncate 32 ^^^ 0xffff#32).zeroExtend 64).truncate 16).getLsbD l = true ↔
          (base + 16 + l < oldEntries.length ∧ ∃ k v, oldEntries[base + 16 + l]? = some (Pure.BucketEntry.full k v)) := by
      intro l hl
      have hG := groupFullMask16_getLsbD hkOld2 hOldLen (by omega : base + 16 < oldEntries.length) (by omega)
      have hGl := hG l hl
      have hBit : (((pmV.truncate 32 ^^^ 0xffff#32).zeroExtend 64).truncate 16).getLsbD l = !(pmV.getLsbD l) := by
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hl, show l < 32 by omega,
          show l < 64 by omega, decide_true, Bool.true_and, ffff32_getLsbD_lt16 l hl, Bool.xor_true]
      have hNotBit : (~~~pmV.truncate 16).getLsbD l = !(pmV.getLsbD l) := by
        simp only [BitVec.getLsbD_not, BitVec.getLsbD_setWidth, hl, decide_true, Bool.true_and]
      rw [hBit, ← hNotBit, hPmEq]
      simpa [oldMbs, hOldLen] using hGl
    let fullMask64 : BitVec 64 := (pmV.truncate 32 ^^^ 0xffff#32).zeroExtend 64
    have hFullLt16 : fullMask64.toNat < 2 ^ 16 := by
      have hGe : ∀ i, 16 ≤ i → i < 32 → (pmV.truncate 32 ^^^ 0xffff#32).getLsbD i = false := by
        intro i hi hi32
        have hPmHi : pmV.getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem (by omega : i < 64), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq]
          have hPow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
          have hDiv : pmV.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hPmLt16 hPow)
          simp [hDiv]
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, hi32, decide_true, Bool.true_and,
          hPmHi, ffff32_getLsbD_ge16 i hi32 hi, Bool.xor_self]
      have hEq16 : (pmV.truncate 32 ^^^ 0xffff#32) = ((pmV.truncate 32 ^^^ 0xffff#32).truncate 16).zeroExtend 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hi16 : i < 16
        · simp only [BitVec.getLsbD_setWidth, hi, hi16, decide_true, Bool.true_and]
        · rw [hGe i (by omega) hi]
          simp only [BitVec.getLsbD_setWidth, hi, hi16, decide_true, decide_false, Bool.true_and, Bool.false_and]
      have hXorLt : (pmV.truncate 32 ^^^ 0xffff#32).toNat < 2 ^ 16 := by
        rw [hEq16, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans ((pmV.truncate 32 ^^^ 0xffff#32).truncate 16).isLt (by decide : 2 ^ 16 < 2 ^ 32))]
        exact ((pmV.truncate 32 ^^^ 0xffff#32).truncate 16).isLt
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hXorLt (by decide : 2 ^ 16 < 2 ^ 64))]
      exact hXorLt
    clear hPmEq hSliceLen hDec128 hPmLt16
    prog_steps_block
    have hAdv := resizeScanInv16_advance hScan hFullBits
    have hCtrlAdd : oldCtrl + BitVec.ofNat 64 base + 16#64 = oldCtrl + BitVec.ofNat 64 (base + 16) := by
      rw [BitVec.add_assoc, hBase16Add]
    rw [hCtrlAdd, hBase16Add]
    by_cases hM0 : fullMask64.truncate 16 = 0#16
    · have hF0 : fullMask64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have h16 := congrArg BitVec.toNat hM0
        rw [BitVec.toNat_setWidth, BitVec.toNat_zero, Nat.mod_eq_of_lt hFullLt16] at h16
        simpa using h16
      have hCondT : ((fullMask64.truncate 32 &&& fullMask64.truncate 32) == 0#32) = true :=
        (mask16_trunc32_and_self_eq_zero_iff hFullLt16).mpr hF0
      have hCondT'' : ((pmV.truncate 32 ^^^ 0xffff#32) == 0#32) = true := by
        simpa [fullMask64, BitVec.and_self] using hCondT
      simp only [hCondT'', ↓reduceIte]
      rw [hM0] at hAdv
      exact ih (base + 16) (by omega) (by omega) hAdv
    · have hFNe0 : fullMask64 ≠ 0#64 := by
        intro h0; apply hM0; rw [h0]; rfl
      have hCondF : ((fullMask64.truncate 32 &&& fullMask64.truncate 32) == 0#32) = false := by
        cases h : ((fullMask64.truncate 32 &&& fullMask64.truncate 32) == 0#32)
        · rfl
        · exact absurd ((mask16_trunc32_and_self_eq_zero_iff hFullLt16).mp h) hFNe0
      have hCondF'' : ((pmV.truncate 32 ^^^ 0xffff#32) == 0#32) = false := by
        simpa [fullMask64, BitVec.and_self] using hCondF
      simp only [hCondF'', Bool.false_eq_true, ↓reduceIte]
      exact hCont18 (base + 16) fullMask64 hNextLt (by omega) hM0 hAdv


end CaseStudies.Hashbrown.X86
