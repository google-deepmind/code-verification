/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertBase
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertLeaf
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertAscendSplit
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-!
# New-Root Growth (`b50..b54`) & Non-Full Internal Insert (`b57..b63`) for `VacantEntry<K, V>::insert_entry` (`BTreeMap24x32`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

private theorem vac24_asc_len_leBytes128 (w : BitVec 128) : (leBytes128 w).length = 16 := by
  simp [leBytes128]

private theorem vac24_asc_len_leBytes64 (w : BitVec 64) : (leBytes64 w).length = 8 := by
  simp [leBytes64]

/-! ## 1. Canonical Ascend-Loop Alloca Layout (`vac24B24Alloca`) -/

/-- Canonical `272`-byte `ab 0` layout at the ascend-loop header `b24` and new-root entry `b50`:
    - `0x00..0x28`: saved `(outHeight, outNodePtr, outIdx, sretPtr, entryPtr)`
    - `0x28..0x38`: `16` bytes uninit scratch (`savedRightChild`, `savedSepWord0`)
    - `0x38..0x40`: `curH` (current subtree height)
    - `0x40..0x70`: promoted `(sepKey[8..24], sepVal[0..16], sepVal[16..32])`
    - `0x70..0x110`: `160` bytes uninit scratch. -/
@[expose] public def vac24B24Alloca (ab : AllocaId → BitVec 64)
    (outHeight : Nat) (outNodePtr : BitVec 64) (outIdx : Nat)
    (sretPtr entryPtr : BitVec 64) (curH : Nat)
    (sepKeyBs sepValBs : List (BitVec 8)) : SepProp :=
  ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
  ptsToU64 (ab 0 + 0x08#64) .full outNodePtr ∗
  ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
  ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
  ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
  ptsToUninit (ab 0 + 0x28#64) 16 ∗
  ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
  ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
  ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
  ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
  ptsToUninit (ab 0 + 0x70#64) 160

/-- Reclaim the `232`-byte scratch tail (`ab 0 + 0x28..0x110`) of `vac24B24Alloca` back to
    `ptsToUninit (ab 0 + 0x28#64) 232` for `vac24_epilogue_b55_wp`. -/
public theorem vac24B24Alloca_reclaim_tail (ab : AllocaId → BitVec 64)
    (curH : Nat) (sepK8 sepV0 sepV16 : BitVec 128) :
    (ptsToUninit (ab 0 + 0x28#64) 16 ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
     ptsToU128 (ab 0 + 0x40#64) .full sepK8 ∗
     ptsToU128 (ab 0 + 0x50#64) .full sepV0 ∗
     ptsToU128 (ab 0 + 0x60#64) .full sepV16 ∗
     ptsToUninit (ab 0 + 0x70#64) 160) ⊢
      |==> ptsToUninit (ab 0 + 0x28#64) 232 := by
  have hJoin :
      (ptsToUninit (ab 0 + 0x28#64) 16 ∗
       ptsToUninit (ab 0 + 0x38#64) 8 ∗
       ptsToUninit (ab 0 + 0x40#64) 16 ∗
       ptsToUninit (ab 0 + 0x50#64) 16 ∗
       ptsToUninit (ab 0 + 0x60#64) 16 ∗
       ptsToUninit (ab 0 + 0x70#64) 160) =
      ptsToUninit (ab 0 + 0x28#64) 232 := by
    have h1 := ptsToUninit_split (ab 0 + 0x28#64) 16 216 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0x38#64) 8 208 (by decide)
    have h3 := ptsToUninit_split (ab 0 + 0x40#64) 16 192 (by decide)
    have h4 := ptsToUninit_split (ab 0 + 0x50#64) 16 176 (by decide)
    have h5 := ptsToUninit_split (ab 0 + 0x60#64) 16 160 (by decide)
    rw [BitVec.add_assoc, show (0x28#64 : BitVec 64) + 16#64 = 0x38#64 by decide] at h1
    rw [BitVec.add_assoc, show (0x38#64 : BitVec 64) + 8#64 = 0x40#64 by decide] at h2
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 16#64 = 0x50#64 by decide] at h3
    rw [BitVec.add_assoc, show (0x50#64 : BitVec 64) + 16#64 = 0x60#64 by decide] at h4
    rw [BitVec.add_assoc, show (0x60#64 : BitVec 64) + 16#64 = 0x70#64 by decide] at h5
    rw [h1, h2, h3, h4, h5]
  rw [← hJoin]
  refine Entails.trans (sepConj_mono (bupd_intro _)
    (sepConj_mono (ptsTo_uninit_of_full _ _)
      (sepConj_mono (ptsTo_uninit_of_full _ _)
        (sepConj_mono (ptsTo_uninit_of_full _ _)
          (sepConj_mono (ptsTo_uninit_of_full _ _) (bupd_intro _)))))) ?_
  simp only [vac24_asc_len_leBytes64, vac24_asc_len_leBytes128]
  refine Entails.trans (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))

/-! ## 2. New-Root Growth (`b50..b54 -> b55 -> b56`) -/

/-- New-root growth (`b50..b54 -> b55 -> b56`): allocates a `728`-byte internal node `newRootPtr`,
    initializes its single entry `(sepKeyBs, sepValBs)` and two children `[oldRootPtr, rightPtr]`,
    reparents both children to `(newRootPtr, some 0)` and `(newRootPtr, some 1)`, updates the
    `BTreeMap` header to `(newRootPtr, curH + 1, oldSize + 1)`, reclaims the `272`-byte alloca,
    and writes the `OccupiedEntry` at `sretPtr`. -/
public theorem vac24_new_root_b50_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bIn : B) (entryPtr sretPtr mapPtr outNodePtr oldRootPtr rightPtr : BitVec 64)
    (outHeight outIdx curH oldSize : Nat)
    (sepKeyBs sepValBs : List (BitVec 8))
    (oldLeftPar oldRightPar : BitVec 64) (oldLeftIdx oldRightIdx : Option Nat) (F : SepProp)
    (hOldRootNe : oldRootPtr ≠ 0#64)
    (hCurHLt : curH + 1 < 2 ^ 64)
    (hCanAlloc : allocOps.canAlloc bIn 728)
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hDone : ∀ (newRootPtr : BitVec 64) (bFin : B),
      allocOps.validAlloc newRootPtr 728 →
      allocOps.allocStep bIn 728 bFin →
      (ptsToUninit (ab 0) 272 ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
       ptsToU64 mapPtr .full newRootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
       allocOps.pool bFin ∗ allocOps.block newRootPtr 728 ∗
       BTreeParentHdrAt btreeLayout24x32 newRootPtr 0#64 none ∗
       ptsToU16 (newRootPtr + 0x272#64) .full 1#16 ∗
       ptsToUninit (newRootPtr + 0x274#64) 4 ∗
       ptsTo (newRootPtr + 0x168#64) .full sepKeyBs ∗
       ptsToUninit ((newRootPtr + 0x168#64) + 24#64) 240 ∗
       ptsTo newRootPtr .full sepValBs ∗
       ptsToUninit (newRootPtr + 32#64) 320 ∗
       ptsTo (newRootPtr + 0x278#64) .full (usizeListBytes [oldRootPtr, rightPtr]) ∗
       ptsToUninit ((newRootPtr + 0x278#64) + 16#64) 80 ∗
       BTreeParentHdrAt btreeLayout24x32 oldRootPtr newRootPtr (some 0) ∗
       BTreeParentHdrAt btreeLayout24x32 rightPtr newRootPtr (some 1) ∗ F) ⊢
        post []) :
    (vac24B24Alloca ab outHeight outNodePtr outIdx sretPtr entryPtr curH sepKeyBs sepValBs ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU64 mapPtr .full oldRootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 curH) ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     BTreeParentHdrAt btreeLayout24x32 oldRootPtr oldLeftPar oldLeftIdx ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr oldRightPar oldRightIdx ∗
     allocOps.pool bIn ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 50
        [.int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0), .int .w64 rightPtr] := by
  unfold vac24B24Alloca
  have hOldRootNeBool : (oldRootPtr == 0#64) = false := beq_false_of_ne hOldRootNe
  prog_steps_block
  prog_branch
  prog_steps_block
  refine vac24_call_no_alloc_shim allocOps plCanon cfg ab _ _ _ _ _ rfl ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ allocOps.pool bIn ∗ _) ?_
  refine vac24_call_alloc allocOps plCanon cfg ab bIn 728 hCanAlloc _ _ _ _ _ rfl
    fun newRootPtr bFin hNewValid hAllocStep => ?_
  have ⟨hNewNe, _, _, _⟩ := allocOps.validAlloc_basic newRootPtr 728 hNewValid
  have hNewNeBool : (newRootPtr == 0#64) = false := beq_false_of_ne hNewNe
  prog_steps_block
  prog_branch
  have hNewSplit := ptsToUninit_728_split_internal newRootPtr
  have hNewKSplit : ptsToUninit (newRootPtr + 0x168#64) 264 =
      (ptsToUninit (newRootPtr + 0x168#64) 8 ∗
       ptsToUninit ((newRootPtr + 0x168#64) + 8#64) 16 ∗
       ptsToUninit ((newRootPtr + 0x168#64) + 24#64) 240) := by
    have h1 := ptsToUninit_split (newRootPtr + 0x168#64) 24 240 (by decide)
    rw [h1, ptsToUninit_24_split_u64_v128, sepConj_assoc]
  have hNewVSplit : ptsToUninit newRootPtr 352 =
      (ptsToUninit newRootPtr 16 ∗
       ptsToUninit (newRootPtr + 16#64) 16 ∗
       ptsToUninit (newRootPtr + 32#64) 320) := by
    have h1 := ptsToUninit_split newRootPtr 32 320 (by decide)
    rw [h1, ptsToUninit_32_split_v128_v128, sepConj_assoc]
  have hNewESplit : ptsToUninit (newRootPtr + 0x278#64) 96 =
      (ptsToUninit (newRootPtr + 0x278#64) 8 ∗
       ptsToUninit ((newRootPtr + 0x278#64) + 8#64) 8 ∗
       ptsToUninit ((newRootPtr + 0x278#64) + 16#64) 80) := by
    have h1 := ptsToUninit_split (newRootPtr + 0x278#64) 8 88 (by decide)
    have h2 := ptsToUninit_split ((newRootPtr + 0x278#64) + 8#64) 8 80 (by decide)
    rw [BitVec.add_assoc (newRootPtr + 0x278#64) 8#64 8#64,
      show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at h2
    rw [h1, h2]
  have hK8Addr : newRootPtr + 0x170#64 = (newRootPtr + 0x168#64) + 8#64 := by
    rw [BitVec.add_assoc]; congr 1
  have hE1Addr : newRootPtr + 0x280#64 = (newRootPtr + 0x278#64) + 8#64 := by
    rw [BitVec.add_assoc]; congr 1
  have h50Addr : (ab 0 + 0x40#64) + 16#64 = ab 0 + 0x50#64 := by
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 16#64 = 0x50#64 by decide]
  have hNoCarry : evalOvfPred .addU .w64 (BitVec.ofNat 64 curH) 1#64 = false := by
    simp [evalOvfPred, Nat.mod_eq_of_lt (by omega : curH < 2 ^ 64)]; omega
  have hKJoin :
      (ptsToU64 (newRootPtr + 0x168#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 ((newRootPtr + 0x168#64) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8)) =
      ptsTo (newRootPtr + 0x168#64) .full sepKeyBs := by
    rw [ptsTo_24_join_u64_v128, leBytes64_append_leBytes128_of_len24 hSepKLen]
  have hVJoin :
      (ptsToU128 newRootPtr .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (newRootPtr + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16)) =
      ptsTo newRootPtr .full sepValBs := by
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hSepVLen]
  have hEJoin :
      (ptsToU64 (newRootPtr + 0x278#64) .full oldRootPtr ∗
       ptsToU64 ((newRootPtr + 0x278#64) + 8#64) .full rightPtr) =
      ptsTo (newRootPtr + 0x278#64) .full (usizeListBytes [oldRootPtr, rightPtr]) := by
    have h := ptsTo_usizeListBytes_split_at (newRootPtr + 0x278#64) [oldRootPtr, rightPtr] 1
      (by simp) (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      usizeListBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    exact h.symm
  have hParentHdrUninit : ∀ (p par : BitVec 64) (idx? : Option Nat),
      ∃ R : SepProp,
        BTreeParentHdrAt btreeLayout24x32 p par idx? =
          (ptsToU64 (p + 0x160#64) .full par ∗ R) ∧
        (R ⊢ |==> ptsToUninit (p + 0x270#64) 2) := by
    intro p par idx?
    cases idx? with
    | none =>
      exact ⟨ptsToUninit (p + 0x270#64) 2, vac24_parentHdrAt_none p par, bupd_intro _⟩
    | some k =>
      refine ⟨ptsToU16 (p + 0x270#64) .full (BitVec.ofNat 16 k), vac24_parentHdrAt_some p par k, ?_⟩
      unfold ptsToU16
      refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
      rw [show (leBytes16 (BitVec.ofNat 16 k)).length = 2 by simp [leBytes16]]
      exact Entails.rfl
  obtain ⟨lIdxRes, hLHdrEq, hLUninit⟩ := hParentHdrUninit oldRootPtr oldLeftPar oldLeftIdx
  obtain ⟨rIdxRes, hRHdrEq, hRUninit⟩ := hParentHdrUninit rightPtr oldRightPar oldRightIdx
  rw [hNewSplit, hNewKSplit, hNewVSplit, hNewESplit, hLHdrEq, hRHdrEq,
    ← hK8Addr, ← hE1Addr, ← h50Addr]
  prog_steps_block
  prog_branch
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ lIdxRes ∗ _) ?_
  refine Entails.trans (sepConj_mono hLUninit (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine Entails.trans (bupd_mono ?_) (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _)
  prog_steps_block
  rw [show (BitVec.ofNat 64 curH != BitVec.ofNat 64 curH) = false from bne_self_eq_false _]
  prog_branch
  prog_steps_block
  refine Entails.trans (by
    sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 0x28#64) 16 ∗
       ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
       ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 ((ab 0 + 0x40#64) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ptsToUninit (ab 0 + 0x70#64) 160) ∗ rIdxRes ∗ _) ?_
  rw [h50Addr]
  refine Entails.trans (sepConj_mono
    (vac24B24Alloca_reclaim_tail ab curH _ _ _)
    (sepConj_mono hRUninit (bupd_intro _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine Entails.trans (bupd_mono ?_) (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _)
  prog_steps_block
  refine Entails.trans (by
    sep_perm : _ ⊢
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
      ptsToU64 (ab 0 + 0x08#64) .full outNodePtr ∗
      ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
      ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
      ptsToUninit (ab 0 + 0x28#64) 232 ∗
      ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
      ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
      ptsToUninit sretPtr 32 ∗ _) ?_
  refine vac24_epilogue_b55_wp allocOps cfg ab post
    entryPtr sretPtr mapPtr outNodePtr outHeight outIdx oldSize _ ?_
  rw [hK8Addr, hE1Addr, ← BitVec.ofNat_add curH 1]
  simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w128, ptsTo_encodeLE_w16_v]
  refine Entails.trans (by
    sep_perm : _ ⊢
      ptsToUninit (ab 0) 272 ∗
      ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
      RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
      ptsToU64 mapPtr .full newRootPtr ∗
      ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
      ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
      allocOps.pool bFin ∗ allocOps.block newRootPtr 728 ∗
      (ptsToU64 (newRootPtr + 0x160#64) .full 0#64 ∗ ptsToUninit (newRootPtr + 0x270#64) 2) ∗
      ptsToU16 (newRootPtr + 0x272#64) .full 1#16 ∗
      ptsToUninit (newRootPtr + 0x274#64) 4 ∗
      (ptsToU64 (newRootPtr + 0x168#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 ((newRootPtr + 0x168#64) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8)) ∗
      ptsToUninit ((newRootPtr + 0x168#64) + 24#64) 240 ∗
      (ptsToU128 newRootPtr .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (newRootPtr + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16)) ∗
      ptsToUninit (newRootPtr + 32#64) 320 ∗
      (ptsToU64 (newRootPtr + 0x278#64) .full oldRootPtr ∗
       ptsToU64 ((newRootPtr + 0x278#64) + 8#64) .full rightPtr) ∗
      ptsToUninit ((newRootPtr + 0x278#64) + 16#64) 80 ∗
      (ptsToU64 (oldRootPtr + 0x160#64) .full newRootPtr ∗
       ptsToU16 (oldRootPtr + 0x270#64) .full 0#16) ∗
      (ptsToU64 (rightPtr + 0x160#64) .full newRootPtr ∗
       ptsToU16 (rightPtr + 0x270#64) .full 1#16) ∗ F) ?_
  rw [← vac24_parentHdrAt_none, hKJoin, hVJoin, hEJoin,
    ← vac24_parentHdrAt_some, ← vac24_parentHdrAt_some]
  exact hDone newRootPtr bFin hNewValid hAllocStep

/-! ## 3. Non-Full Internal Insert (`b24 -> b25 -> b57 -> (b58 | b59) -> b60..b63 -> b55 -> b56`) -/

/-- `b62` child parent-header fixup loop after inserting into a non-full internal node (`parPtr`),
    exiting via `b63` to `b55 []`. -/
private theorem vac24_fix_children_nonfull_b62_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (parPtr : BitVec 64) (parLen : Nat) (cps : List (BitVec 64)) (F : SepProp)
    (hParLt : parLen < 11) (hcpsLen : cps.length = parLen + 2) :
    ∀ (rest : List (BitVec 64)) (cp oldPar : BitVec 64) (oldIdx : Option Nat) (j : Nat),
      cps.drop j = cp :: rest →
      j + (cp :: rest).length = parLen + 2 →
      ((ptsTo (parPtr + 0x278#64) .full (usizeListBytes cps) ∗
        BTreeParentHdrsAt btreeLayout24x32 parPtr j (cp :: rest) ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 55 []) →
      (ptsTo (parPtr + 0x278#64) .full (usizeListBytes cps) ∗
       BTreeParentHdrAt btreeLayout24x32 cp oldPar oldIdx ∗
       BTreeParentHdrsAt btreeLayout24x32 parPtr j rest ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 62
          [.int .w64 (BitVec.ofNat 64 (j + 79)), .int .w64 parPtr,
           .int .w64 (0#64 - BitVec.ofNat 64 parLen)]
  | rest, cp, oldPar, oldIdx, j, hdrop, hjLen, hExit => by
      have hjLt : j < cps.length := by simp at hjLen; omega
      have hcpEq : cps[j]'hjLt = cp := by
        have h := (List.getElem_cons_drop hjLt).symm
        rw [hdrop] at h; exact (List.cons.inj h).1.symm
      have hsplit := ptsTo_usizeListBytes_split_elem (parPtr + 0x278#64) cps j hjLt (by omega)
      rw [hcpEq] at hsplit
      have hLoadAddr : parPtr + (BitVec.ofNat 64 (j + 79) <<< 3) =
          (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * j) := by
        rw [vac24_shl3_mul8 (j + 79) (by omega), BitVec.add_assoc,
            show (0x278#64 : BitVec 64) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (632 + 8 * j) from
              (BitVec.ofNat_add 632 (8 * j)).symm]
        congr 2; omega
      have hIdxTrunc : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (j + 79)) - 79#32) =
          BitVec.ofNat 16 j := by
        rw [vac24_bv64_trunc32 (j + 79)]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hHdrUninit : ∃ R : SepProp,
          BTreeParentHdrAt btreeLayout24x32 cp oldPar oldIdx =
            (ptsToU64 (cp + 0x160#64) .full oldPar ∗ R) ∧
          (R ⊢ |==> ptsToUninit (cp + 0x270#64) 2) := by
        cases oldIdx with
        | none => exact ⟨ptsToUninit (cp + 0x270#64) 2, vac24_parentHdrAt_none cp oldPar, bupd_intro _⟩
        | some k =>
          refine ⟨ptsToU16 (cp + 0x270#64) .full (BitVec.ofNat 16 k), vac24_parentHdrAt_some cp oldPar k, ?_⟩
          unfold ptsToU16
          refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
          rw [show (leBytes16 (BitVec.ofNat 16 k)).length = 2 by simp [leBytes16]]
          exact Entails.rfl
      obtain ⟨cIdxRes, hCHdrEq, hCUninit⟩ := hHdrUninit
      rw [hsplit, hCHdrEq, ← hLoadAddr]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ cIdxRes ∗ _) ?_
      refine Entails.trans (sepConj_mono hCUninit (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) ?_
      refine Entails.trans (bupd_mono ?_) (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _)
      prog_steps_block
      rw [hLoadAddr]
      simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w16_v, hIdxTrunc]
      have hRejoinEdges :
          (ptsTo (parPtr + 0x278#64) .full (usizeListBytes (cps.take j)) ∗
           ptsToU64 ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
           ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
             (usizeListBytes (cps.drop (j + 1)))) =
          ptsTo (parPtr + 0x278#64) .full (usizeListBytes cps) := hsplit.symm
      have hSum81 : (0#64 - BitVec.ofNat 64 parLen) + (BitVec.ofNat 64 (j + 79) + 1#64) =
          BitVec.ofNat 64 (j + 80) - BitVec.ofNat 64 parLen := by
        rw [← BitVec.ofNat_add, BitVec.add_comm, BitVec.zero_sub, ← BitVec.sub_eq_add_neg]
      rw [hSum81]
      cases rest with
      | nil =>
        have hjEq : j = parLen + 1 := by simp at hjLen; omega
        have hEq81 : (BitVec.ofNat 64 (j + 80) - BitVec.ofNat 64 parLen != 81#64) = false := by
          have hSub : BitVec.ofNat 64 (j + 80) - BitVec.ofNat 64 parLen = 81#64 := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          rw [hSub]; decide
        prog_branch
        prog_steps_block
        refine Entails.trans ?_ hExit
        simp only [BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp]
        rw [vac24_parentHdrAt_some, ← hRejoinEdges]
        sep_perm
      | cons cp' rest' =>
        have hjLtEnd : j < parLen + 1 := by simp at hjLen; omega
        have hNe81 : (BitVec.ofNat 64 (j + 80) - BitVec.ofNat 64 parLen != 81#64) = true := by
          have hNe : BitVec.ofNat 64 (j + 80) - BitVec.ofNat 64 parLen ≠ 81#64 := by
            intro hEq
            have h := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
            omega
          simp [bne, beq_false_of_ne hNe]
        prog_branch
        have hNextJ : BitVec.ofNat 64 (j + 79) + 1#64 = BitVec.ofNat 64 ((j + 1) + 79) := by
          rw [← BitVec.ofNat_add]
        rw [hNextJ]
        have hDropNext : cps.drop (j + 1) = cp' :: rest' := by
          have h := (List.getElem_cons_drop hjLt).symm
          rw [hdrop] at h; exact (List.cons.inj h).2.symm
        have hStep := vac24_fix_children_nonfull_b62_wp allocOps cfg ab post
          parPtr parLen cps
          (BTreeParentHdrAt btreeLayout24x32 cp parPtr (some j) ∗ F)
          hParLt hcpsLen rest' cp' parPtr (some j) (j + 1) hDropNext (by simp at hjLen ⊢; omega)
          (by
            refine Entails.trans ?_ hExit
            simp only [BTreeParentHdrsAt_cons]; sep_perm)
        refine Entails.trans ?_ hStep
        simp only [BTreeParentHdrsAt_cons]
        rw [vac24_parentHdrAt_some, vac24_parentHdrAt_some, ← hRejoinEdges]
        sep_perm

/-- `b60 -> b61 -> b62 -> b63 -> b55 -> b56`: writes updated `parLen + 1` and `rightChildPtr`
    at `edges[holeIdx + 1]`, reclaims `ab 0 + 0x28..0x110` and `edgeSlotRes`, updates moved
    children's parent headers, and finishes via `vac24_epilogue_b55_wp`. -/
private theorem vac24_ascend_nonfull_b60_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (entryPtr sretPtr mapPtr outNodePtr parPtr rightChildPtr : BitVec 64)
    (outHeight outIdx curH oldSize parLen holeIdx : Nat)
    (sepK8 sepV0 sepV16 : BitVec 128)
    (leftCps shiftedCps : List (BitVec 64))
    (oldRcPar : BitVec 64) (oldRcIdx : Option Nat)
    (edgeSlotRes F : SepProp)
    (hParLt : parLen < 11) (hHole : holeIdx ≤ parLen)
    (hLeftLen : leftCps.length = holeIdx + 1)
    (hShiftedLen : shiftedCps.length = parLen - holeIdx)
    (hEdgeSlot : edgeSlotRes ⊢ |==> ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) 8)
    (hDone :
      (ptsToUninit (ab 0) 272 ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
       RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
       ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 (parLen + 1)) ∗
       ptsTo (parPtr + 0x278#64) .full (usizeListBytes (leftCps ++ rightChildPtr :: shiftedCps)) ∗
       BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1) (rightChildPtr :: shiftedCps) ∗ F) ⊢
        post []) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
     ptsToU64 (ab 0 + 0x08#64) .full outNodePtr ∗
     ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
     ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
     ptsToUninit (ab 0 + 0x28#64) 16 ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
     ptsToU128 (ab 0 + 0x40#64) .full sepK8 ∗
     ptsToU128 (ab 0 + 0x50#64) .full sepV0 ∗
     ptsToU128 (ab 0 + 0x60#64) .full sepV16 ∗
     ptsToUninit (ab 0 + 0x70#64) 160 ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 parLen) ∗
     ptsTo (parPtr + 0x278#64) .full (usizeListBytes leftCps) ∗
     edgeSlotRes ∗
     ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2))) .full (usizeListBytes shiftedCps) ∗
     BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
     BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1) shiftedCps ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 60
        [.int .w64 parPtr, .int .w64 rightChildPtr,
         .int .w64 (BitVec.ofNat 64 (holeIdx + 1)),
         .int .w64 (BitVec.ofNat 64 (parLen + 1)),
         .int .w64 (BitVec.ofNat 64 holeIdx),
         .int .w64 (BitVec.ofNat 64 parLen)] := by
  have hEAddr : (parPtr + (BitVec.ofNat 64 (holeIdx + 1) <<< 3)) + 0x278#64 =
      (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1)) := by
    rw [vac24_shl3_mul8 (holeIdx + 1) (by omega),
        BitVec.add_assoc, BitVec.add_comm _ 0x278#64, ← BitVec.add_assoc]
  prog_steps_block
  refine Entails.trans (by
    sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 0x28#64) 16 ∗
       ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
       ptsToU128 (ab 0 + 0x40#64) .full sepK8 ∗
       ptsToU128 (ab 0 + 0x50#64) .full sepV0 ∗
       ptsToU128 (ab 0 + 0x60#64) .full sepV16 ∗
       ptsToUninit (ab 0 + 0x70#64) 160) ∗ edgeSlotRes ∗ _) ?_
  refine Entails.trans (sepConj_mono
    (vac24B24Alloca_reclaim_tail ab curH sepK8 sepV0 sepV16)
    (sepConj_mono hEdgeSlot (bupd_intro _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine Entails.trans (bupd_mono ?_) (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _)
  rw [← hEAddr]
  prog_steps_block
  rw [hEAddr]
  simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w16_v, vac24_bv64_trunc16]
  have hNotGeEnd : ¬ (BitVec.ofNat 64 parLen + 2#64).ule (BitVec.ofNat 64 (holeIdx + 1)) = true := by
    rw [← BitVec.ofNat_add]
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : parLen + 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : holeIdx + 1 < 2 ^ 64)]; omega
  prog_branch
  prog_steps_block
  have hHole80 : BitVec.ofNat 64 holeIdx + 80#64 = BitVec.ofNat 64 ((holeIdx + 1) + 79) := by
    rw [← BitVec.ofNat_add]
  rw [hHole80]
  have hRejoinEdges :
      (ptsTo (parPtr + 0x278#64) .full (usizeListBytes leftCps) ∗
       ptsToU64 ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full rightChildPtr ∗
       ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2))) .full (usizeListBytes shiftedCps)) =
      ptsTo (parPtr + 0x278#64) .full (usizeListBytes (leftCps ++ rightChildPtr :: shiftedCps)) := by
    have h := ptsTo_usizeListBytes_insert_rejoin (parPtr + 0x278#64)
      (leftCps ++ shiftedCps) (holeIdx + 1) rightChildPtr
      (by simp [hLeftLen, hShiftedLen])
      (by simp [hLeftLen, hShiftedLen]; omega)
    have hTake : (leftCps ++ shiftedCps).take (holeIdx + 1) = leftCps := by
      rw [List.take_append_of_le_length (hLeftLen ▸ Nat.le_refl _), ← hLeftLen, List.take_length]
    have hDrop' : (leftCps ++ shiftedCps).drop (holeIdx + 1) = shiftedCps := by
      rw [List.drop_append_of_le_length (hLeftLen ▸ Nat.le_refl _), ← hLeftLen, List.drop_length, List.nil_append]
    have hIns : listInsertAt (leftCps ++ shiftedCps) (holeIdx + 1) rightChildPtr =
        leftCps ++ rightChildPtr :: shiftedCps := by
      simp [listInsertAt, hTake, hDrop']
    rw [hTake, hDrop', hIns] at h
    exact h
  have hCpsLen : (leftCps ++ rightChildPtr :: shiftedCps).length = parLen + 2 := by
    simp [hLeftLen, hShiftedLen]; omega
  have hDrop : (leftCps ++ rightChildPtr :: shiftedCps).drop (holeIdx + 1) = rightChildPtr :: shiftedCps := by
    rw [List.drop_append_of_le_length (hLeftLen ▸ Nat.le_refl _), ← hLeftLen, List.drop_length, List.nil_append]
  have hStep62 := vac24_fix_children_nonfull_b62_wp (plCanon := plCanon) allocOps cfg ab post
    parPtr parLen (leftCps ++ rightChildPtr :: shiftedCps)
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
     ptsToU64 (ab 0 + 0x08#64) .full outNodePtr ∗
     ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
     ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
     ptsToUninit (ab 0 + 0x28#64) 232 ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 (parLen + 1)) ∗ F)
    hParLt hCpsLen shiftedCps rightChildPtr oldRcPar oldRcIdx (holeIdx + 1) hDrop
    (by simp [hShiftedLen]; omega)
    (by
      refine Entails.trans (by
        sep_perm : _ ⊢
          ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
          ptsToU64 (ab 0 + 0x08#64) .full outNodePtr ∗
          ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
          ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
          ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
          ptsToUninit (ab 0 + 0x28#64) 232 ∗
          ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
          ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
          ptsToUninit sretPtr 32 ∗ _) ?_
      refine vac24_epilogue_b55_wp (plCanon := plCanon) allocOps cfg ab post
        entryPtr sretPtr mapPtr outNodePtr outHeight outIdx oldSize _ ?_
      exact Entails.trans (by sep_perm) hDone)
  refine Entails.trans ?_ hStep62
  rw [← hRejoinEdges]; sep_perm

/-- `b59 -> b60` (`holeIdx = parLen`): append `(sepKeyBs, sepValBs)` directly into slot `parLen`. -/
private theorem vac24_ascend_nonfull_b59_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (parPtr rightChildPtr : BitVec 64) (parLen : Nat)
    (sepKeyBs sepValBs : List (BitVec 8)) (F : SepProp)
    (hParLt : parLen < 11)
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hCont :
      (ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) .full sepKeyBs ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * parLen)) .full sepValBs ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 60
          [.int .w64 parPtr, .int .w64 rightChildPtr,
           .int .w64 (BitVec.ofNat 64 (parLen + 1)),
           .int .w64 (BitVec.ofNat 64 (parLen + 1)),
           .int .w64 (BitVec.ofNat 64 parLen),
           .int .w64 (BitVec.ofNat 64 parLen)]) :
    (ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) 24 ∗
     ptsToUninit (parPtr + BitVec.ofNat 64 (32 * parLen)) 32 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 59
        [.int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0), .int .w64 parPtr, .int .w64 rightChildPtr,
         .int .w64 (BitVec.ofNat 64 (parLen + 1)),
         .int .w64 (BitVec.ofNat 64 (parLen + 1)),
         .int .w64 (BitVec.ofNat 64 parLen),
         .int .w64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)),
         .int .w64 (BitVec.ofNat 64 parLen)] := by
  have h50 : (ab 0 + 0x40#64) + 16#64 = ab 0 + 0x50#64 := by
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 16#64 = 0x50#64 by decide]
  have h60 : (ab 0 + 0x40#64) + 32#64 = ab 0 + 0x60#64 := by
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 32#64 = 0x60#64 by decide]
  have hVAddr : parPtr + (BitVec.ofNat 64 parLen <<< 5) = parPtr + BitVec.ofNat 64 (32 * parLen) := by
    rw [vac24_shl5_mul32 parLen (by omega)]
  rw [ptsToUninit_24_split_u64_v128, ptsToUninit_32_split_v128_v128, ← hVAddr, ← h60, ← h50]
  prog_steps_block
  rw [hVAddr, h60, h50]
  simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w128]
  have hKJoin :
      (ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8)) =
      ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) .full sepKeyBs := by
    rw [ptsTo_24_join_u64_v128, leBytes64_append_leBytes128_of_len24 hSepKLen]
  have hVJoin :
      (ptsToU128 (parPtr + BitVec.ofNat 64 (32 * parLen)) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * parLen)) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16)) =
      ptsTo (parPtr + BitVec.ofNat 64 (32 * parLen)) .full sepValBs := by
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hSepVLen]
  refine Entails.trans ?_ hCont
  rw [← hKJoin, ← hVJoin]; sep_perm

/-- `b58 -> b60` (`holeIdx < parLen`): shifts keys/vals/edges right via 3 `memmove` calls and
    writes `(sepKeyBs, sepValBs)` into slot `holeIdx`. -/
private theorem vac24_ascend_nonfull_b58_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (parPtr rightChildPtr : BitVec 64) (parLen holeIdx : Nat)
    (sepKeyBs sepValBs dropKeysBs dropValsBs dropEdgesBs : List (BitVec 8)) (F : SepProp)
    (hParLt : parLen < 11) (hHoleLt : holeIdx < parLen)
    (hParBnd : parPtr.toNat + 728 ≤ 2 ^ 64)
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hDropKLen : dropKeysBs.length = 24 * (parLen - holeIdx))
    (hDropVLen : dropValsBs.length = 32 * (parLen - holeIdx))
    (hDropELen : dropEdgesBs.length = 8 * (parLen - holeIdx))
    (hCont : ∀ (staleE : List (BitVec 8)), staleE.length = 8 →
      (ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full sepKeyBs ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (holeIdx + 1))) .full dropKeysBs ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full sepValBs ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * (holeIdx + 1))) .full dropValsBs ∗
       ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full staleE ∗
       ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2))) .full dropEdgesBs ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 60
          [.int .w64 parPtr, .int .w64 rightChildPtr,
           .int .w64 (BitVec.ofNat 64 (holeIdx + 1)),
           .int .w64 (BitVec.ofNat 64 (parLen + 1)),
           .int .w64 (BitVec.ofNat 64 holeIdx),
           .int .w64 (BitVec.ofNat 64 parLen)]) :
    (ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full dropKeysBs ∗
     ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) 24 ∗
     ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full dropValsBs ∗
     ptsToUninit (parPtr + BitVec.ofNat 64 (32 * parLen)) 32 ∗
     ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full dropEdgesBs ∗
     ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (parLen + 1))) 8 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 58
        [.int .w64 (parPtr + 0x168#64),
         .int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0),
         .int .w64 parPtr, .int .w64 rightChildPtr,
         .int .w64 (BitVec.ofNat 64 (holeIdx + 1)),
         .int .w64 (BitVec.ofNat 64 (parLen + 1)),
         .int .w64 (BitVec.ofNat 64 holeIdx),
         .int .w64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)),
         .int .w64 (BitVec.ofNat 64 parLen)] := by
  have hDiff : BitVec.ofNat 64 parLen - BitVec.ofNat 64 holeIdx = BitVec.ofNat 64 (parLen - holeIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hKShift : ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) +
      BitVec.ofNat 64 dropKeysBs.length =
      (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen) := by
    rw [hDropKLen, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * holeIdx + 24 * (parLen - holeIdx) = 24 * parLen by omega]
  have hVShift : (parPtr + BitVec.ofNat 64 (32 * holeIdx)) +
      BitVec.ofNat 64 dropValsBs.length =
      parPtr + BitVec.ofNat 64 (32 * parLen) := by
    rw [hDropVLen, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * holeIdx + 32 * (parLen - holeIdx) = 32 * parLen by omega]
  have hEShift : ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) +
      BitVec.ofNat 64 dropEdgesBs.length =
      (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (parLen + 1)) := by
    rw [hDropELen, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (holeIdx + 1) + 8 * (parLen - holeIdx) = 8 * (parLen + 1) by omega]
  have hKDst : (parPtr + 0x168#64) +
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (holeIdx + 1))) * 24#64 =
      ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc (parPtr + 0x168#64)]; congr 1
    rw [vac24_bv64_trunc32 (holeIdx + 1)]
    have hZ : BitVec.zeroExtend 64 (BitVec.ofNat 32 (holeIdx + 1)) = BitVec.ofNat 64 (holeIdx + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : holeIdx + 1 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : holeIdx + 1 < 2 ^ 64)]
    rw [hZ, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1; omega
  have hKBytes : ((BitVec.ofNat 64 parLen - BitVec.ofNat 64 holeIdx) +
      ((BitVec.ofNat 64 parLen - BitVec.ofNat 64 holeIdx) <<< 1)) <<< 3 =
      BitVec.ofNat 64 dropKeysBs.length := by
    rw [hDiff, vac24_mul24_shl3 _ (by omega), hDropKLen]
  have hVSrc : parPtr + (BitVec.ofNat 64 holeIdx <<< 5) = parPtr + BitVec.ofNat 64 (32 * holeIdx) := by
    rw [vac24_shl5_mul32 holeIdx (by omega)]
  have hVDst : parPtr + (BitVec.ofNat 64 (holeIdx + 1) <<< 5) =
      (parPtr + BitVec.ofNat 64 (32 * holeIdx)) + BitVec.ofNat 64 32 := by
    rw [vac24_shl5_mul32 (holeIdx + 1) (by omega)]
    conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * holeIdx + 32 = 32 * (holeIdx + 1) by omega]
  have hVBytes : (BitVec.ofNat 64 parLen - BitVec.ofNat 64 holeIdx) <<< 5 =
      BitVec.ofNat 64 dropValsBs.length := by
    rw [hDiff, vac24_shl5_mul32 _ (by omega), hDropVLen]
  have hESrc : (parPtr + 0x278#64) + (BitVec.ofNat 64 (holeIdx + 1) <<< 3) =
      (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1)) := by
    rw [vac24_shl3_mul8 (holeIdx + 1) (by omega)]
  have hEDst : ((parPtr + 0x278#64) + (BitVec.ofNat 64 holeIdx <<< 3)) + 16#64 =
      ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) + BitVec.ofNat 64 8 := by
    rw [vac24_shl3_mul8 holeIdx (by omega)]
    conv => lhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hEBytes : (BitVec.ofNat 64 parLen - BitVec.ofNat 64 holeIdx) <<< 3 =
      BitVec.ofNat 64 dropEdgesBs.length := by
    rw [hDiff, vac24_shl3_mul8 _ (by omega), hDropELen]
  rw [← hKShift]
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full dropKeysBs ∗
    ptsToUninit (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) +
      BitVec.ofNat 64 dropKeysBs.length) 24 ∗ _) ?_
  refine vac24_call_memmove allocOps plCanon cfg ab
    ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) dropKeysBs 24 _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hKDst, hKBytes]; rfl)
    (by omega)
    (by have : ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)).toNat =
            parPtr.toNat + 360 + 24 * holeIdx := by
          rw [BitVec.toNat_add, BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 360 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 24 * holeIdx < 2 ^ 64)]; omega
        omega)
    fun staleK hStaleKLen => ?_
  have hStaleKToUninit :
      ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full staleK ⊢
      |==> (ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) 8 ∗
            ptsToUninit (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + 8#64) 16) := by
    have hu := ptsTo_uninit_of_full ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) staleK
    rw [hStaleKLen, ptsToUninit_24_split_u64_v128] at hu; exact hu
  refine Entails.trans (sepConj_mono hStaleKToUninit (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine Entails.trans (bupd_mono ?_) (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _)
  prog_steps 16
  rw [← hVShift]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full dropValsBs ∗
    ptsToUninit ((parPtr + BitVec.ofNat 64 (32 * holeIdx)) +
      BitVec.ofNat 64 dropValsBs.length) 32 ∗ _) ?_
  refine vac24_call_memmove allocOps plCanon cfg ab
    (parPtr + BitVec.ofNat 64 (32 * holeIdx)) dropValsBs 32 _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hVSrc, hVDst, hVBytes]; rfl)
    (by omega)
    (by have : (parPtr + BitVec.ofNat 64 (32 * holeIdx)).toNat = parPtr.toNat + 32 * holeIdx := by
          rw [BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 32 * holeIdx < 2 ^ 64)]; omega
        omega)
    fun staleV hStaleVLen => ?_
  have hStaleVToUninit :
      ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full staleV ⊢
      |==> (ptsToUninit (parPtr + BitVec.ofNat 64 (32 * holeIdx)) 16 ∗
            ptsToUninit ((parPtr + BitVec.ofNat 64 (32 * holeIdx)) + 16#64) 16) := by
    have hu := ptsTo_uninit_of_full (parPtr + BitVec.ofNat 64 (32 * holeIdx)) staleV
    rw [hStaleVLen, ptsToUninit_32_split_v128_v128] at hu; exact hu
  prog_steps 5
  refine Entails.trans (sepConj_mono hStaleVToUninit (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine Entails.trans (bupd_mono ?_) (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _)
  rw [← hVSrc]
  prog_steps 3
  rw [← hEShift]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full dropEdgesBs ∗
    ptsToUninit (((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) +
      BitVec.ofNat 64 dropEdgesBs.length) 8 ∗ _) ?_
  refine vac24_call_memmove allocOps plCanon cfg ab
    ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) dropEdgesBs 8 _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hESrc, hEDst, hEBytes]; rfl)
    (by omega)
    (by have : ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))).toNat =
            parPtr.toNat + 632 + 8 * (holeIdx + 1) := by
          rw [BitVec.toNat_add, BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 632 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * (holeIdx + 1) < 2 ^ 64)]; omega
        omega)
    fun staleE hStaleELen => ?_
  dsimp only [wpOps, wpTerm]
  rw [show envGetList _ [61, 18, 59, 58, 57, 55] =
    [.int .w64 parPtr, .int .w64 rightChildPtr,
     .int .w64 (BitVec.ofNat 64 (holeIdx + 1)),
     .int .w64 (BitVec.ofNat 64 (parLen + 1)),
     .int .w64 (BitVec.ofNat 64 holeIdx),
     .int .w64 (BitVec.ofNat 64 parLen)] from rfl]
  rw [hVSrc]
  simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w128]
  have hKAddrShift : ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + BitVec.ofNat 64 24 =
      (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (holeIdx + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * holeIdx + 24 = 24 * (holeIdx + 1) by omega]
  have hVAddrShift : (parPtr + BitVec.ofNat 64 (32 * holeIdx)) + BitVec.ofNat 64 32 =
      parPtr + BitVec.ofNat 64 (32 * (holeIdx + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * holeIdx + 32 = 32 * (holeIdx + 1) by omega]
  have hEAddrShift : ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) + BitVec.ofNat 64 8 =
      (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (holeIdx + 1) + 8 = 8 * (holeIdx + 2) by omega]
  rw [hKAddrShift, hVAddrShift, hEAddrShift]
  have hKJoin :
      (ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8)) =
      ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full sepKeyBs := by
    rw [ptsTo_24_join_u64_v128, leBytes64_append_leBytes128_of_len24 hSepKLen]
  have hVJoin :
      (ptsToU128 (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * holeIdx)) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16)) =
      ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full sepValBs := by
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hSepVLen]
  refine Entails.trans ?_ (hCont staleE hStaleELen)
  rw [← hKJoin, ← hVJoin]; sep_perm

/-- Complete non-full internal insert from `b24` (`b24 -> b25 -> b57 -> (b58 | b59) -> b60..b63 -> b55 -> b56`):
    inserts `(sepKeyBs, sepValBs)` and `rightChildPtr` into non-full parent `parPtr` at `holeIdx`,
    updates shifted children's parent headers, increments `mapPtr.len`, reclaims `ab 0`, and writes
    `OccupiedEntry` at `sretPtr`. -/
public theorem vac24_ascend_nonfull_raw_b24_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (entryPtr sretPtr mapPtr outNodePtr parPtr leftPtr rightChildPtr : BitVec 64)
    (outHeight outIdx curH oldSize holeIdx : Nat)
    (sepKeyBs sepValBs : List (BitVec 8))
    (keyBytes valBytes : List (List (BitVec 8))) (edges : List (BitVec 64))
    (oldRcPar : BitVec 64) (oldRcIdx : Option Nat) (F : SepProp)
    (hParBnd : parPtr.toNat + 728 ≤ 2 ^ 64)
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hKeyAll : AllLen 24 keyBytes) (hValAll : AllLen 32 valBytes)
    (hValLen : valBytes.length = keyBytes.length)
    (hEdgesLen : edges.length = keyBytes.length + 1)
    (hNotFull : keyBytes.length < 11)
    (hHole : holeIdx ≤ keyBytes.length)
    (hDone :
      (ptsToUninit (ab 0) 272 ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
       RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
       ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 holeIdx) ∗
       ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 (keyBytes.length + 1)) ∗
       ptsTo (parPtr + 0x168#64) .full (listInsertAt keyBytes holeIdx sepKeyBs).flatten ∗
       ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (keyBytes.length + 1)))
         (24 * (11 - (keyBytes.length + 1))) ∗
       ptsTo parPtr .full (listInsertAt valBytes holeIdx sepValBs).flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (32 * (keyBytes.length + 1)))
         (32 * (11 - (keyBytes.length + 1))) ∗
       ptsTo (parPtr + 0x278#64) .full (usizeListBytes (listInsertAt edges (holeIdx + 1) rightChildPtr)) ∗
       ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (keyBytes.length + 2)))
         (8 * (12 - (keyBytes.length + 2))) ∗
       BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1) (rightChildPtr :: edges.drop (holeIdx + 1)) ∗ F) ⊢
        post []) :
    (vac24B24Alloca ab outHeight outNodePtr outIdx sretPtr entryPtr curH sepKeyBs sepValBs ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 holeIdx) ∗
     ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 keyBytes.length) ∗
     ptsTo (parPtr + 0x168#64) .full keyBytes.flatten ∗
     ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * keyBytes.length))
       (24 * (11 - keyBytes.length)) ∗
     ptsTo parPtr .full valBytes.flatten ∗
     ptsToUninit (parPtr + BitVec.ofNat 64 (32 * keyBytes.length))
       (32 * (11 - keyBytes.length)) ∗
     ptsTo (parPtr + 0x278#64) .full (usizeListBytes edges) ∗
     ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (keyBytes.length + 1)))
       (8 * (12 - (keyBytes.length + 1))) ∗
     BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
     BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1) (edges.drop (holeIdx + 1)) ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 24
        [.int .w64 parPtr, .int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0),
         .int .w64 rightChildPtr, .int .w64 leftPtr,
         .int .w64 (ab 0 + 0x110#64), .int .w64 24#64, .int .w64 1#64] := by
  unfold vac24B24Alloca
  let parLen := keyBytes.length
  prog_steps_block
  prog_steps_block
  have hLo : (BitVec.ofNat 32 parLen).ult 11#32 = true := by
    simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 32)]; omega
  rw [vac24_bv16_zext32 parLen (by omega)]
  prog_branch
  prog_steps_block
  rw [vac24_bv16_zext64 parLen (by omega), vac24_bv16_zext64 holeIdx (by omega),
    vac24_bv64_trunc32 parLen, vac24_bv64_trunc32 holeIdx]
  have hPopK := ptsToUninit_stride_pop (stride := 24) (cap := 11) (len := parLen)
    (parPtr + 0x168#64) (by omega) (by omega)
  have hPopV := ptsToUninit_stride_pop (stride := 32) (cap := 11) (len := parLen)
    parPtr (by omega) (by omega)
  have hPopE := ptsToUninit_stride_pop (stride := 8) (cap := 12) (len := parLen + 1)
    (parPtr + 0x278#64) (by omega) (by omega)
  have hHolePlus1 : BitVec.ofNat 64 holeIdx + 1#64 = BitVec.ofNat 64 (holeIdx + 1) := by
    rw [← BitVec.ofNat_add]
  have hParLenPlus1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 parLen + 1#32) = BitVec.ofNat 64 (parLen + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hHoleMul24 : BitVec.zeroExtend 64 (BitVec.ofNat 32 holeIdx) * 24#64 = BitVec.ofNat 64 (24 * holeIdx) := by
    exact vac24_umaddl24 holeIdx (by omega)
  have hInsEdgesEq : edges.take (holeIdx + 1) ++ rightChildPtr :: edges.drop (holeIdx + 1) =
      listInsertAt edges (holeIdx + 1) rightChildPtr := by
    simp [listInsertAt]
  by_cases hLt : holeIdx < parLen
  · have hNotGe : ¬ (BitVec.ofNat 32 parLen).ule (BitVec.ofNat 32 holeIdx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
    prog_branch
    rw [hHolePlus1, hParLenPlus1, hHoleMul24]
    have hSplitK := ptsTo_allLen_split_at (base := parPtr + 0x168#64) hKeyAll hHole (by omega)
    have hSplitV := ptsTo_allLen_split_at (base := parPtr) hValAll (by omega : holeIdx ≤ valBytes.length) (by omega)
    have hSplitE := ptsTo_usizeListBytes_split_at (parPtr + 0x278#64) edges (holeIdx + 1)
      (by omega) (by omega)
    have hRejoinK := ptsTo_allLen_insert_rejoin (stride := 24) (xs := keyBytes) (idx := holeIdx)
      (x := sepKeyBs) (parPtr + 0x168#64) hKeyAll hSepKLen hHole (by omega)
    have hRejoinV := ptsTo_allLen_insert_rejoin (stride := 32) (xs := valBytes) (idx := holeIdx)
      (x := sepValBs) parPtr hValAll hSepVLen (by omega) (by omega)
    rw [hPopK, hPopV, hPopE, hSplitK, hSplitV, hSplitE]
    refine Entails.trans (by
      sep_perm : _ ⊢
        ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
        ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
        ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
        ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full (keyBytes.drop holeIdx).flatten ∗
        ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) 24 ∗
        ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full (valBytes.drop holeIdx).flatten ∗
        ptsToUninit (parPtr + BitVec.ofNat 64 (32 * parLen)) 32 ∗
        ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full (usizeListBytes (edges.drop (holeIdx + 1))) ∗
        ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (parLen + 1))) 8 ∗ _) ?_
    refine vac24_ascend_nonfull_b58_wp allocOps cfg ab post parPtr rightChildPtr parLen holeIdx
      sepKeyBs sepValBs (keyBytes.drop holeIdx).flatten (valBytes.drop holeIdx).flatten
      (usizeListBytes (edges.drop (holeIdx + 1))) _ hNotFull hLt hParBnd hSepKLen hSepVLen
      (by rw [allLen_flatten_length (fun a ha => hKeyAll a (List.mem_of_mem_drop ha)), List.length_drop])
      (by rw [allLen_flatten_length (fun a ha => hValAll a (List.mem_of_mem_drop ha)), List.length_drop, hValLen])
      (by rw [usizeListBytes_length, List.length_drop, hEdgesLen]; omega)
      fun staleE hStaleELen => ?_
    refine Entails.trans (by
      sep_perm : _ ⊢
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
        ptsToU64 (ab 0 + 0x08#64) .full outNodePtr ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
        ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
        ptsToUninit (ab 0 + 0x28#64) 16 ∗
        ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
        ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
        ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
        ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
        ptsToUninit (ab 0 + 0x70#64) 160 ∗
        ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
        ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
        ptsToUninit sretPtr 32 ∗
        ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 parLen) ∗
        ptsTo (parPtr + 0x278#64) .full (usizeListBytes (edges.take (holeIdx + 1))) ∗
        ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full staleE ∗
        ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2))) .full (usizeListBytes (edges.drop (holeIdx + 1))) ∗
        BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
        BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1) (edges.drop (holeIdx + 1)) ∗ _) ?_
    refine vac24_ascend_nonfull_b60_wp allocOps cfg ab post
      entryPtr sretPtr mapPtr outNodePtr parPtr rightChildPtr
      outHeight outIdx curH oldSize parLen holeIdx _ _ _
      (edges.take (holeIdx + 1)) (edges.drop (holeIdx + 1)) oldRcPar oldRcIdx
      (ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full staleE) _
      hNotFull hHole
      (by simp [List.length_take, hEdgesLen]; omega)
      (by simp [List.length_drop, hEdgesLen]; omega)
      (by
        have hu := ptsTo_uninit_of_full ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) staleE
        rw [hStaleELen] at hu; exact hu)
      ?_
    rw [hInsEdgesEq]
    refine Entails.trans ?_ hDone
    rw [← hRejoinK, ← hRejoinV, show parLen + 1 + 1 = parLen + 2 by omega]
    sep_perm
  · have hHoleEq : holeIdx = parLen := by omega
    have hGe : (BitVec.ofNat 32 parLen).ule (BitVec.ofNat 32 holeIdx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
    prog_branch
    rw [hHolePlus1, hParLenPlus1, hHoleMul24, hHoleEq]
    have hDropNil : edges.drop (parLen + 1) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    have hTakeAll : edges.take (parLen + 1) = edges := by
      rw [List.take_of_length_le]; omega
    have hRejoinK :
        (ptsTo (parPtr + 0x168#64) .full keyBytes.flatten ∗
         ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) .full sepKeyBs) =
        ptsTo (parPtr + 0x168#64) .full (listInsertAt keyBytes parLen sepKeyBs).flatten := by
      have h := ptsTo_allLen_insert_rejoin (stride := 24) (xs := keyBytes) (idx := parLen)
        (x := sepKeyBs) (parPtr + 0x168#64) hKeyAll hSepKLen (Nat.le_refl _) (by omega)
      simp only [show keyBytes.take parLen = keyBytes by rw [List.take_of_length_le]; omega,
        show keyBytes.drop parLen = [] by rw [List.drop_eq_nil_iff]; omega,
        List.flatten_nil, ptsTo_nil, sepConj_emp] at h
      exact h
    have hRejoinV :
        (ptsTo parPtr .full valBytes.flatten ∗
         ptsTo (parPtr + BitVec.ofNat 64 (32 * parLen)) .full sepValBs) =
        ptsTo parPtr .full (listInsertAt valBytes parLen sepValBs).flatten := by
      have h := ptsTo_allLen_insert_rejoin (stride := 32) (xs := valBytes) (idx := parLen)
        (x := sepValBs) parPtr hValAll hSepVLen (by omega) (by omega)
      simp only [show valBytes.take parLen = valBytes by rw [List.take_of_length_le]; omega,
        show valBytes.drop parLen = [] by rw [List.drop_eq_nil_iff]; omega,
        List.flatten_nil, ptsTo_nil, sepConj_emp] at h
      exact h
    rw [hPopK, hPopV, hPopE]
    refine Entails.trans (by
      sep_perm : _ ⊢
        ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
        ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
        ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
        ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * parLen)) 24 ∗
        ptsToUninit (parPtr + BitVec.ofNat 64 (32 * parLen)) 32 ∗ _) ?_
    refine vac24_ascend_nonfull_b59_wp allocOps cfg ab post parPtr rightChildPtr parLen
      sepKeyBs sepValBs _ hNotFull hSepKLen hSepVLen ?_
    have hEmptyShifted :
        ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (parLen + 2))) .full (usizeListBytes []) = emp := by
      simp [usizeListBytes, ptsTo_nil]
    rw [hDropNil]
    refine Entails.trans (by
      conv => lhs; rw [← sepConj_emp (ptsTo (parPtr + 0x278#64) .full (usizeListBytes edges)), ← hEmptyShifted]
      sep_perm : _ ⊢
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
        ptsToU64 (ab 0 + 0x08#64) .full outNodePtr ∗
        ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
        ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
        ptsToUninit (ab 0 + 0x28#64) 16 ∗
        ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
        ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
        ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
        ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
        ptsToUninit (ab 0 + 0x70#64) 160 ∗
        ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
        ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
        ptsToUninit sretPtr 32 ∗
        ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 parLen) ∗
        ptsTo (parPtr + 0x278#64) .full (usizeListBytes edges) ∗
        ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (parLen + 1))) 8 ∗
        ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (parLen + 2))) .full (usizeListBytes []) ∗
        BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
        BTreeParentHdrsAt btreeLayout24x32 parPtr (parLen + 1) [] ∗ _) ?_
    refine vac24_ascend_nonfull_b60_wp allocOps cfg ab post
      entryPtr sretPtr mapPtr outNodePtr parPtr rightChildPtr
      outHeight outIdx curH oldSize parLen parLen _ _ _
      edges [] oldRcPar oldRcIdx
      (ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (parLen + 1))) 8) _
      hNotFull (Nat.le_refl _)
      (by omega) (by simp) (bupd_intro _) ?_
    have hInsEnd : edges ++ [rightChildPtr] = listInsertAt edges (parLen + 1) rightChildPtr := by
      simp [listInsertAt, hTakeAll, hDropNil]
    rw [hHoleEq, hDropNil] at hDone
    rw [hInsEnd, show parLen + 1 + 1 = parLen + 2 by omega]
    refine Entails.trans ?_ hDone
    rw [← hRejoinK, ← hRejoinV]
    sep_perm

end VerifiedLibraries.RustStd.BTreeMap
