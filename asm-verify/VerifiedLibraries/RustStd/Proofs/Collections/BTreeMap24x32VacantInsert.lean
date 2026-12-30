/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAtoms

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertBase
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertLeaf
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertLeafSplit
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertAscend

/-!
# Rust 1.98.1 `VacantEntry<K, V>::insert_entry` (`24x32`) — Top-Level Verification

End-to-end ProofLib V5 Tier-0 `MidProg` verification of `btreeMap24x32VacantInsertCanonAtom`
(`519` instructions, `2076` B, `368` B stack frame, `sret` in `x8`, `entryPtr` in `x0`, `valPtr`
in `x1`), combining:

- `BTreeMap24x32VacantInsertLeaf`: empty-map allocation path (`b0 -> b4..b6 -> b56`) and non-full
  leaf insertion path (`b0 -> b1 -> b7 -> b8..b10 -> b56`);
- `BTreeMap24x32VacantInsertLeafSplit`: full-leaf split path (`b0 -> b1 -> b7 -> b11..b21 -> b22`);
- `BTreeMap24x32VacantInsertAscend`: inductive upward split/insert/new-root ascension
  (`b22 -> b23..b54 -> b55 -> b56`).

Exports placement-generic AAPCS64 `AbiCallOk` and V2 `FnSpecAt` contracts for both empty and
non-empty map insertion, with general `AtomVeneersLoaded` and veneer-free static placement
variants.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-! ## 1. Combined Non-Empty `MidProg` Entry Proof -/

private theorem vac24_nonempty_entry_wp {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B)
    (hMapWf : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hRootNe : rootPtr ≠ 0#64) (hLeafNe : leafPtr ≠ 0#64)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (hIdxLe : idx ≤ leafEntries.length)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf leafEntries) else BTreeLenWf false (.leaf leafEntries))
    (hOldSizeLt : (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size < 2 ^ 63)
    (hNoNicheKey : ∀ bs a, keyHeap bs a ⊢ ⌜rawKeyNoNiche bs⌝)
    (hBudget : BTreeNonEmptyInsert24x32Budget allocOps.canAlloc allocOps.allocStep (z.length + 1) b0)
    (hPost :
      let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
      let preFlat := BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx
      let postFlat := leafEntries.drop idx ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)
      (ptsToUninit (ab 0) 272 ∗
       RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
       ptsTo valPtr .full valBs ∗
       BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
         mapPtr sretPtr oldTree.size oldTree.nodeCount 0 (z.length + 2) preFlat postFlat k v b0) ⊢
        post []) :
    let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
    (ptsToUninit (ab 0) 272 ∗
     RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
     keyHeap keyBs k ∗
     ptsTo valPtr .full valBs ∗
     valHeap valBs v ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldTree.size) ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf leafEntries) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
     allocOps.pool b0) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 0
        [.int .w64 entryPtr, .int .w64 valPtr, .int .w64 sretPtr] := by
  by_cases hNotFull : leafEntries.length < BTREE_CAPACITY
  · exact vac24_nonfull_entry_wp allocOps cfg ab post keyHeap valHeap
      entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0
      hMapWf.1 hMapWf.2.1 hMapWf.2.2 hLeafNe hkLen hvLen hIdxLe hNotFull
      hLenZ hHeightZ hLenL hPost
  · have hLeCap : leafEntries.length ≤ BTREE_CAPACITY := by
      cases z with
      | nil =>
        simp only [List.isEmpty_nil, ite_true, btreeLenWf_leaf_iff] at hLenL
        exact hLenL.2
      | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, btreeLenWf_leaf_iff] at hLenL
        exact hLenL.2
    have hFull : leafEntries.length = BTREE_CAPACITY := by omega
    let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
    have hCanLeaf : allocOps.canAlloc b0 632 := hBudget.1
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 272 ∗
      RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
      keyHeap keyBs k ∗
      ptsTo valPtr .full valBs ∗
      valHeap valBs v ∗
      BTreeNodeOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
        leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf leafEntries) ∗
      allocOps.pool b0 ∗
      (ptsToUninit sretPtr 32 ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldTree.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
         leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z)) ?_
    refine vac24_full_leaf_split_entry_wp allocOps cfg ab post keyHeap valHeap
      entryPtr valPtr sretPtr mapPtr leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z)
      keyBs valBs leafEntries idx k v b0 _
      hNoNicheKey hLeafNe hkLen hvLen hFull hIdxLe hCanLeaf ?_
    dsimp only
    intro rightPtr b1 medKeyBs medValBs hRightValid hAllocLeaf hMedKLen hMedVLen _
    have hRightNe : rightPtr ≠ 0#64 := (allocOps.validAlloc_basic rightPtr 632 hRightValid).1
    have hCanInt : BTreeCanAllocInternals24x32 allocOps.canAlloc allocOps.allocStep (z.length + 1) b1 :=
      hBudget.2 b1 hAllocLeaf
    have hAsc := vac24_ascend_b22_wp (plCanon := plCanon) allocOps cfg ab post keyHeap valHeap
      entryPtr valPtr sretPtr mapPtr rootPtr leafPtr rightPtr
      keyBs valBs medKeyBs medValBs leafEntries z idx k v b0 b1 emp
      (btreeSplitParams11 idx).1 (btreeSplitParams11 idx).2.1 (btreeSplitParams11 idx).2.2
      hMapWf hRootNe hLeafNe hRightNe hNoNicheKey hFull hIdxLe rfl
      hMedKLen hMedVLen hLenZ hHeightZ hOldSizeLt hAllocLeaf hCanInt
      (Entails.trans (by sep_perm) hPost)
    exact Entails.trans (by sep_perm) hAsc

/-! ## 2. Placement Transport & Shared Core `AbiCallOk` Proofs -/

private theorem vac24_linked_of_match {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_live : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32VacantInsertCanonAtom
      btreeMap24x32VacantInsert_hints
      (pullPlacementBTree pl btreeMap24x32VacantInsertCanonAtom atom targets.symMap))
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym) :
    Arm64ProgLinked onExit ctx vac24Prog
      (vac24Ext allocOps (pullPlacementBTree pl btreeMap24x32VacantInsertCanonAtom atom targets.symMap))
      (vac24StackOf allocOps.allocStackNeed) .sysv := by
  let plCanon := pullPlacementBTree pl btreeMap24x32VacantInsertCanonAtom atom targets.symMap
  have hNoAllocAddr : plCanon.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymNoAllocShim false,
      pullPlacementBTree_resolveTarget_noAllocShim]
    simpa [BTreeInsertTargets.symMap, btreeSymNoAllocShim] using hno_alloc_tgt
  have hAllocAddr : plCanon.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymAlloc false,
      pullPlacementBTree_resolveTarget_alloc]
    simpa [BTreeInsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc] using halloc_tgt
  have hMemmoveAddr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymMemmove false,
      pullPlacementBTree_resolveTarget_memmove]
    simpa [BTreeInsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc, btreeSymMemmove] using hmemmove_tgt
  have hMemcpyAddr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymMemcpy false,
      pullPlacementBTree_resolveTarget_memcpy]
    simpa [BTreeInsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc, btreeSymMemmove, btreeSymMemcpy] using hmemcpy_tgt
  have hExt := vac24ExtSound allocOps memOps halloc_ctx hmem_ctx
    hNoAllocAddr hAllocAddr hMemmoveAddr hMemcpyAddr
  have hCodeCanon : ctx ⊢ CodeAtomLoaded btreeMap24x32VacantInsertCanonAtom plCanon :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeMap24x32VacantInsertAtom hmatch)
  exact vac24ProgLinked allocOps hExt hCodeCanon hven_live rfl rfl rfl rfl

private theorem btreeMap24x32_vacant_insert_empty_atom_ok_core {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_live : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32VacantInsertCanonAtom
      btreeMap24x32VacantInsert_hints
      (pullPlacementBTree pl btreeMap24x32VacantInsertCanonAtom atom targets.symMap))
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (k : K) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32VacantInsertEmptySpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0) := by
  let plCanon := pullPlacementBTree pl btreeMap24x32VacantInsertCanonAtom atom targets.symMap
  have hLinked := vac24_linked_of_match allocOps memOps targets atom hmatch hcode hven_live
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
  have hEntry : (vac24Ext allocOps plCanon).symAddr 4 = pl.atomAddr atom.id := by
    simp only [vac24Ext, plCanon, pullPlacementBTree_atomAddr_self]
  rw [← hEntry]
  refine abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 2)
    hLinked (by simp [vac24Ext, vac24_cc0_eq])
    (by simp [vac24StackOf, btreeMap24x32VacantInsertEmptySpec, btreeMap24x32VacantInsertStackNeed])
    (fun sret xs =>
      ⌜xs.getD 0 0#64 = entryPtr ∧ xs.getD 1 0#64 = valPtr ∧ sret = sretPtr ∧
        mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧
        keyBs.length = 24 ∧ valBs.length = 32 ∧
        (∀ bs k', keyHeap bs k' ⊢ ⌜rawKeyNoNiche bs⌝) ∧
        allocOps.canAlloc b0 btree24x32LeafSize⌝ ∗
      RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr ∗
      keyHeap keyBs k ∗
      ptsTo valPtr .full valBs ∗
      valHeap valBs v ∗
      ptsToUninit sretPtr 32 ∗
      ptsToU64 mapPtr .full 0#64 ∗
      ptsToUninit (mapPtr + 8#64) 8 ∗
      ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
      allocOps.pool b0)
    (fun _ _ =>
      RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr ∗
      ptsTo valPtr .full valBs ∗
      BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
        mapPtr sretPtr 0 0 1 1 [] [] k v b0)
    (fun rb => by
      dsimp only [btreeMap24x32VacantInsertEmptySpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [btreeMap24x32VacantInsertEmptySpec]; exact Entails.rfl)
    ?_
  intro sret xs hLen
  cases xs with
  | nil => simp at hLen
  | cons x0 xs1 =>
    cases xs1 with
    | nil => simp at hLen
    | cons x1 xs2 =>
      cases xs2 with
      | cons _ _ => simp at hLen
      | nil =>
        dsimp only [List.getD]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret, hMapNe, hMapAl, hMapWrap, hkLen, hvLen, _, hCanAlloc⟩ => ?_
        subst x0; subst x1; subst sret
        refine wpProgCall_enter (A := arm64V4Arch) (P := vac24Prog)
          (ext := vac24Ext allocOps plCanon) (sym := 4) (cc := 0)
          (mf := { fn := btreeMap24x32VacantInsert_l2, cc := 0,
                   abPred := FrameChunksAbLayout btreeMap24x32VacantInsert_hints.frameSize
                     btreeMap24x32VacantInsert_hints.chunks })
          (by simp [vac24Prog, MidProg.add]) rfl ?_
        intro ab _
        change (_ ∗ midAllocaRes arm64V4Arch.logic btreeMap24x32VacantInsert_l2.allocas ab) ⊢ _
        rw [midAllocaRes_vac24_eq ab]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hAbWrap => ?_
        dsimp only [wpFnTerm]
        rw [show btreeMap24x32VacantInsert_l2.entry = 0 by decide]
        refine Entails.trans ?_
          (vac24_empty_entry_wp (plCanon := plCanon) allocOps { tlsBase := 0#64 } ab _ keyHeap valHeap
            entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0
            hMapNe hMapAl hMapWrap hkLen hvLen hCanAlloc ?_)
        · sep_perm
        · change _ ⊢ |==> ((⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 272) ∗ _)
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 272 ∗ _) ?_
          exact sepConj_mono (pure_sepConj_intro_left hAbWrap Entails.rfl) Entails.rfl

private theorem btreeMap24x32_vacant_insert_nonempty_atom_ok_core {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_live : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32VacantInsertCanonAtom
      btreeMap24x32VacantInsert_hints
      (pullPlacementBTree pl btreeMap24x32VacantInsertCanonAtom atom targets.symMap))
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32VacantInsertNonEmptySpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0) := by
  let plCanon := pullPlacementBTree pl btreeMap24x32VacantInsertCanonAtom atom targets.symMap
  have hLinked := vac24_linked_of_match allocOps memOps targets atom hmatch hcode hven_live
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
  have hEntry : (vac24Ext allocOps plCanon).symAddr 4 = pl.atomAddr atom.id := by
    simp only [vac24Ext, plCanon, pullPlacementBTree_atomAddr_self]
  rw [← hEntry]
  let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
  let preFlat := BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx
  let postFlat := leafEntries.drop idx ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)
  refine abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 2)
    hLinked (by simp [vac24Ext, vac24_cc0_eq])
    (by simp [vac24StackOf, btreeMap24x32VacantInsertNonEmptySpec, btreeMap24x32VacantInsertStackNeed])
    (fun sret xs =>
      ⌜xs.getD 0 0#64 = entryPtr ∧ xs.getD 1 0#64 = valPtr ∧ sret = sretPtr ∧
        mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧
        rootPtr ≠ 0#64 ∧ leafPtr ≠ 0#64 ∧
        keyBs.length = 24 ∧ valBs.length = 32 ∧
        idx ≤ leafEntries.length ∧
        BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
        BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
        (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
         else BTreeLenWf false (.leaf leafEntries)) ∧
        oldTree.size < 2 ^ 63 ∧
        (∀ bs k', keyHeap bs k' ⊢ ⌜rawKeyNoNiche bs⌝) ∧
        BTreeNonEmptyInsert24x32Budget allocOps.canAlloc allocOps.allocStep (z.length + 1) b0⌝ ∗
      RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
      keyHeap keyBs k ∗
      ptsTo valPtr .full valBs ∗
      valHeap valBs v ∗
      ptsToUninit sretPtr 32 ∗
      ptsToU64 mapPtr .full rootPtr ∗
      ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
      ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldTree.size) ∗
      BTreeNodeOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
        leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf leafEntries) ∗
      BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
        leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
      allocOps.pool b0)
    (fun _ _ =>
      RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
      ptsTo valPtr .full valBs ∗
      BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
        mapPtr sretPtr oldTree.size oldTree.nodeCount 0 (z.length + 2) preFlat postFlat k v b0)
    (fun rb => by
      dsimp only [btreeMap24x32VacantInsertNonEmptySpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [btreeMap24x32VacantInsertNonEmptySpec]; exact Entails.rfl)
    ?_
  intro sret xs hLen
  cases xs with
  | nil => simp at hLen
  | cons x0 xs1 =>
    cases xs1 with
    | nil => simp at hLen
    | cons x1 xs2 =>
      cases xs2 with
      | cons _ _ => simp at hLen
      | nil =>
        dsimp only [List.getD]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsret, hMapNe, hMapAl, hMapWrap,
          hRootNe, hLeafNe, hkLen, hvLen, hIdxLe, hLenZ, hHeightZ, hLenL, hOldSizeLt,
          hNoNicheKey, hBudget⟩ => ?_
        subst x0; subst x1; subst sret
        refine wpProgCall_enter (A := arm64V4Arch) (P := vac24Prog)
          (ext := vac24Ext allocOps plCanon) (sym := 4) (cc := 0)
          (mf := { fn := btreeMap24x32VacantInsert_l2, cc := 0,
                   abPred := FrameChunksAbLayout btreeMap24x32VacantInsert_hints.frameSize
                     btreeMap24x32VacantInsert_hints.chunks })
          (by simp [vac24Prog, MidProg.add]) rfl ?_
        intro ab _
        change (_ ∗ midAllocaRes arm64V4Arch.logic btreeMap24x32VacantInsert_l2.allocas ab) ⊢ _
        rw [midAllocaRes_vac24_eq ab]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hAbWrap => ?_
        dsimp only [wpFnTerm]
        rw [show btreeMap24x32VacantInsert_l2.entry = 0 by decide]
        refine Entails.trans ?_
          (vac24_nonempty_entry_wp (plCanon := plCanon) allocOps { tlsBase := 0#64 } ab _ keyHeap valHeap
            entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0
            ⟨hMapNe, hMapAl, hMapWrap⟩ hRootNe hLeafNe hkLen hvLen hIdxLe
            hLenZ hHeightZ hLenL hOldSizeLt hNoNicheKey hBudget ?_)
        · sep_perm
        · change _ ⊢ |==> ((⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 272) ∗ _)
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 272 ∗ _) ?_
          exact sepConj_mono (pure_sepConj_intro_left hAbWrap Entails.rfl) Entails.rfl

/-! ## 3. Public `AbiCallOk` and V2 `FnSpecAt` Exports -/

public section

/-- Verified AAPCS64 `AbiCallOk` specification for `VacantEntry<K, V>::insert_entry` (`24x32`) on
    an **empty** map, accepting general `AtomVeneersLoaded atom pl`. -/
theorem btreeMap24x32_vacant_insert_empty_atom_ok {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (k : K) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32VacantInsertEmptySpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0) :=
  btreeMap24x32_vacant_insert_empty_atom_ok_core allocOps memOps targets atom hmatch hcode
    (Entails.trans hven
      (Entails.trans (atomVeneersLoaded_of_isBTreeMap24x32VacantInsertAtom hmatch)
        atomLiveVeneersLoaded_of_atomVeneersLoaded))
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
    keyHeap valHeap entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0

/-- Verified AAPCS64 `AbiCallOk` specification for `VacantEntry<K, V>::insert_entry` (`24x32`) on
    an **empty** map under a veneer-free static placement (`∀ off, pl.veneerAt atom.id off = none`). -/
theorem btreeMap24x32_vacant_insert_empty_atom_ok_no_veneers {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (k : K) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32VacantInsertEmptySpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0) :=
  btreeMap24x32_vacant_insert_empty_atom_ok_core allocOps memOps targets atom hmatch hcode
    (atomLiveVeneersLoaded_of_isBTreeMap24x32VacantInsert_no_veneers ctx hven)
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
    keyHeap valHeap entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0

/-- V2 `FnSpecAt` export for `VacantEntry<K, V>::insert_entry` (`24x32`) on an **empty** map,
    accepting general `AtomVeneersLoaded atom pl`. -/
theorem btreeMap24x32_vacant_insert_empty_fnSpecAt {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (k : K) (v : V) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32VacantInsertEmptyCallSpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.sret 2 (btreeMap24x32VacantInsertStackNeed allocOps))
    (btreeMap24x32_vacant_insert_empty_atom_ok allocOps memOps targets atom hmatch hcode hven
      halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
      keyHeap valHeap entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0)

/-- V2 `FnSpecAt` export for `VacantEntry<K, V>::insert_entry` (`24x32`) on an **empty** map
    under a veneer-free static placement (`∀ off, pl.veneerAt atom.id off = none`). -/
theorem btreeMap24x32_vacant_insert_empty_fnSpecAt_no_veneers {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (k : K) (v : V) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32VacantInsertEmptyCallSpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.sret 2 (btreeMap24x32VacantInsertStackNeed allocOps))
    (btreeMap24x32_vacant_insert_empty_atom_ok_no_veneers allocOps memOps targets atom hmatch hcode
      hven halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
      keyHeap valHeap entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0)

/-- Verified AAPCS64 `AbiCallOk` specification for `VacantEntry<K, V>::insert_entry` (`24x32`) on
    a **non-empty** map, accepting general `AtomVeneersLoaded atom pl`. -/
theorem btreeMap24x32_vacant_insert_nonempty_atom_ok {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32VacantInsertNonEmptySpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0) :=
  btreeMap24x32_vacant_insert_nonempty_atom_ok_core allocOps memOps targets atom hmatch hcode
    (Entails.trans hven
      (Entails.trans (atomVeneersLoaded_of_isBTreeMap24x32VacantInsertAtom hmatch)
        atomLiveVeneersLoaded_of_atomVeneersLoaded))
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
    keyHeap valHeap entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0

/-- Verified AAPCS64 `AbiCallOk` specification for `VacantEntry<K, V>::insert_entry` (`24x32`) on
    a **non-empty** map under a veneer-free static placement (`∀ off, pl.veneerAt atom.id off = none`). -/
theorem btreeMap24x32_vacant_insert_nonempty_atom_ok_no_veneers {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32VacantInsertNonEmptySpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0) :=
  btreeMap24x32_vacant_insert_nonempty_atom_ok_core allocOps memOps targets atom hmatch hcode
    (atomLiveVeneersLoaded_of_isBTreeMap24x32VacantInsert_no_veneers ctx hven)
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
    keyHeap valHeap entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0

/-- V2 `FnSpecAt` export for `VacantEntry<K, V>::insert_entry` (`24x32`) on a **non-empty** map,
    accepting general `AtomVeneersLoaded atom pl`. -/
theorem btreeMap24x32_vacant_insert_nonempty_fnSpecAt {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32VacantInsertNonEmptyCallSpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.sret 2 (btreeMap24x32VacantInsertStackNeed allocOps))
    (btreeMap24x32_vacant_insert_nonempty_atom_ok allocOps memOps targets atom hmatch hcode hven
      halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
      keyHeap valHeap entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0)

/-- V2 `FnSpecAt` export for `VacantEntry<K, V>::insert_entry` (`24x32`) on a **non-empty** map
    under a veneer-free static placement (`∀ off, pl.veneerAt atom.id off = none`). -/
theorem btreeMap24x32_vacant_insert_nonempty_fnSpecAt_no_veneers {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32VacantInsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32VacantInsertNonEmptyCallSpec allocOps keyHeap valHeap
        entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.sret 2 (btreeMap24x32VacantInsertStackNeed allocOps))
    (btreeMap24x32_vacant_insert_nonempty_atom_ok_no_veneers allocOps memOps targets atom hmatch
      hcode hven halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt
      keyHeap valHeap entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0)

end

end VerifiedLibraries.RustStd.BTreeMap
