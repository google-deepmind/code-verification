/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapZipPure
import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapInsertPure
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMapZipperAt
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Atoms
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Defs
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32BulkStealLeft
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32BulkStealRight
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Merge
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32RemoveLeafKv
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAtoms
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsert
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Insert
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32CloneSubtree

/-!
# Smoke Tests for Non-ZST `BTreeMap<K, V>` Ownership/Zipper & ProofLib V5 `(24, 32, 8)` Templates

Verifies that:
1. `btreeLayout24x32` satisfies `BTreeNodeLayout.Valid` and `leafPartitionOk = true`, and
   `BTreeMapInsertPure` insert/split/lexicographic-order/subtree-clone lemmas instantiate cleanly.
2. Layout-parametric `BTreeNodeOwnKV` / `BTreeChildrenOwnKV` / `BTreeEdgeZipOwnKV` lemmas and the
   `RustBTreeNodeAt` bridge instantiate cleanly over arbitrary `(K, V, keyHeap, valHeap)`.
3. All seven dead-relocation-agnostic `by decide +kernel` matchers succeed on both the canonical
   atoms and concrete atoms with crate-local symbol names and dead panic metadata relocations.
4. All standalone and bundled ProofLib V5 `(kSize = 24, vSize = 32, align = 8)` balancing,
   leaf-removal, insertion (`VacantEntry::insert_entry`, `BTreeMap<String, V>::insert`), and
   recursive subtree-cloning (`clone_subtree`) theorems instantiate cleanly.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Testing.BTreeMap24x32Smoke

open AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.BTreeMap

/-! ### 1. Layout & Pure / Ownership Zipper Checks -/

example : btreeLayout24x32.Valid := btreeLayout24x32_valid
example : btreeLayout24x32.leafPartitionOk = true := btreeLayout24x32_leafPartitionOk

example {K V : Type} (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout) (hL : L.Valid)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (t : BTreeNode K V) :
    BTreeNodeOwnKV block L keyHeap valHeap nodePtr parentPtr parentIdx? t =
      RustBTreeNodeAt block L (relocRep L.keySize keyHeap) (relocRep L.valSize valHeap)
        nodePtr parentPtr parentIdx? t :=
  btreeNodeOwnKV_equiv_rustBTreeNodeAt block keyHeap valHeap hL nodePtr parentPtr parentIdx? t

example {K V : Type} (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (edgeNode : BitVec 64) (leafL leafR : List (K × V))
    (topPtr topP : BitVec 64) (topI : Option Nat) (z : List (BTreeZipPtrFrame K V)) :
    BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafL leafR topPtr topP topI z =
      (BTreeParentHdrAt L topPtr topP topI ∗
        BTreeEdgeZipBodyKV block L keyHeap valHeap edgeNode leafL leafR topPtr z) :=
  btreeEdgeZipOwnKV_eq_hdr_body block L keyHeap valHeap edgeNode leafL leafR topPtr topP topI z

/-! ### 2. Computable (`by decide +kernel`) Dead-Reloc-Agnostic Matcher Checks -/

example : isBTreeMap24x32BulkStealLeftAtom btreeMap24x32BulkStealLeftCanonAtom
    { memmove := .sym btreeSymMemmove false
      memcpy := .sym btreeSymMemcpy false } = true := by decide +kernel

example : isBTreeMap24x32BulkStealRightAtom btreeMap24x32BulkStealRightCanonAtom
    { memmove := .sym btreeSymMemmove false
      memcpy := .sym btreeSymMemcpy false } = true := by decide +kernel

example : isBTreeMap24x32MergeTrackingAtom btreeMap24x32MergeTrackingCanonAtom
    { memmove := .sym btreeSymMemmove false
      memcpy := .sym btreeSymMemcpy false
      dealloc := .sym btreeSymDealloc false } = true := by decide +kernel

example : isBTreeMap24x32RemoveLeafKvAtom btreeMap24x32RemoveLeafKvCanonAtom
    { memmove := .sym btreeSymMemmove false
      memcpy := .sym btreeSymMemcpy false
      dealloc := .sym btreeSymDealloc false
      bulkStealLeft := .sym btreeSymBulkStealLeft false
      bulkStealRight := .sym btreeSymBulkStealRight false
      mergeTracking := .sym btreeSymMergeTracking false } = true := by decide +kernel

/-- Concrete atom with crate-local live targets and distinct dead panic metadata atoms
    still matches `isBTreeMap24x32RemoveLeafKvAtom` via `by decide +kernel`. -/
private def sampleCrateRemoveLeafKvAtom : CodeAtom :=
  { btreeMap24x32RemoveLeafKvCanonAtom with
    id := ⟨"sample_crate.o", 42⟩
    relocs := btreeMap24x32RemoveLeafKvCanonAtom.relocs.map fun r =>
      match r.target with
      | .sym s false =>
        if s == btreeSymMemmove then { r with target := .sym "memmove" false }
        else if s == btreeSymMemcpy then { r with target := .sym "memcpy" false }
        else if s == btreeSymDealloc then { r with target := .sym "___rust_dealloc" false }
        else if s == btreeSymBulkStealLeft then { r with target := .atom ⟨"sample_crate.o", 10⟩ 0 }
        else if s == btreeSymBulkStealRight then { r with target := .atom ⟨"sample_crate.o", 11⟩ 0 }
        else if s == btreeSymMergeTracking then { r with target := .atom ⟨"sample_crate.o", 12⟩ 0 }
        else if r.kind == .call26 then { r with target := .sym "core_panicking_panic" false }
        else { r with target := .atom ⟨"sample_crate.o", 99⟩ 0 }
      | _ => r }

example : isBTreeMap24x32RemoveLeafKvAtom sampleCrateRemoveLeafKvAtom
    { memmove := .sym "memmove" false
      memcpy := .sym "memcpy" false
      dealloc := .sym "___rust_dealloc" false
      bulkStealLeft := .atom ⟨"sample_crate.o", 10⟩ 0
      bulkStealRight := .atom ⟨"sample_crate.o", 11⟩ 0
      mergeTracking := .atom ⟨"sample_crate.o", 12⟩ 0 } = true := by decide +kernel

/-! ### 3. Machine-Code Template Instantiation Checks -/

example : @btreeMap24x32_bulk_steal_left_raw_atom_ok =
    @btreeMap24x32_bulk_steal_left_raw_atom_ok := rfl
example : @btreeMap24x32_bulk_steal_left_atom_ok =
    @btreeMap24x32_bulk_steal_left_atom_ok := rfl
example : @btreeMap24x32_bulk_steal_left_fnSpecAt =
    @btreeMap24x32_bulk_steal_left_fnSpecAt := rfl

example : @btreeMap24x32_bulk_steal_right_raw_atom_ok =
    @btreeMap24x32_bulk_steal_right_raw_atom_ok := rfl
example : @btreeMap24x32_bulk_steal_right_atom_ok =
    @btreeMap24x32_bulk_steal_right_atom_ok := rfl
example : @btreeMap24x32_bulk_steal_right_fnSpecAt =
    @btreeMap24x32_bulk_steal_right_fnSpecAt := rfl

example : @btreeMap24x32_merge_tracking_raw_atom_ok =
    @btreeMap24x32_merge_tracking_raw_atom_ok := rfl
example : @btreeMap24x32_merge_tracking_atom_ok =
    @btreeMap24x32_merge_tracking_atom_ok := rfl
example : @btreeMap24x32_merge_tracking_fnSpecAt =
    @btreeMap24x32_merge_tracking_fnSpecAt := rfl

example : @btreeMap24x32_remove_leaf_kv_atom_ok =
    @btreeMap24x32_remove_leaf_kv_atom_ok := rfl
example : @btreeMap24x32_remove_leaf_kv_atom_ok_no_veneers =
    @btreeMap24x32_remove_leaf_kv_atom_ok_no_veneers := rfl
example : @btreeMap24x32_remove_leaf_kv_fnSpecAt =
    @btreeMap24x32_remove_leaf_kv_fnSpecAt := rfl
example : @btreeMap24x32_remove_leaf_kv_bundled_ok =
    @btreeMap24x32_remove_leaf_kv_bundled_ok := rfl
example : @btreeMap24x32_remove_leaf_kv_bundled_ok_no_veneers =
    @btreeMap24x32_remove_leaf_kv_bundled_ok_no_veneers := rfl
example : @btreeMap24x32_remove_leaf_kv_bundled_fnSpecAt =
    @btreeMap24x32_remove_leaf_kv_bundled_fnSpecAt := rfl

/-- End-to-end instantiation of the bundled `remove_leaf_kv` theorem over concrete `(K, V)` types. -/
example {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (stealLTargets : BTreeMemTargets) (stealLAtom : CodeAtom)
    (stealRTargets : BTreeMemTargets) (stealRAtom : CodeAtom)
    (mergeTargets : BTreeMergeTargets) (mergeAtom : CodeAtom)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (kvIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (hmatch : isBTreeMap24x32RemoveLeafKvAtom atom targets = true)
    (hmatchSL : isBTreeMap24x32BulkStealLeftAtom stealLAtom stealLTargets = true)
    (hmatchSR : isBTreeMap24x32BulkStealRightAtom stealRAtom stealRTargets = true)
    (hmatchMT : isBTreeMap24x32MergeTrackingAtom mergeAtom mergeTargets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcodeSL : ctx ⊢ CodeAtomLoaded stealLAtom pl)
    (hvenSL : ∀ off, pl.veneerAt stealLAtom.id off = none)
    (hcodeSR : ctx ⊢ CodeAtomLoaded stealRAtom pl)
    (hvenSR : ∀ off, pl.veneerAt stealRAtom.id off = none)
    (hcodeMT : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hvenMT : ∀ off, pl.veneerAt mergeAtom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hsl_tgt : pl.resolveTarget targets.bulkStealLeft 0 = pl.atomAddr stealLAtom.id)
    (hsr_tgt : pl.resolveTarget targets.bulkStealRight 0 = pl.atomAddr stealRAtom.id)
    (hmt_tgt : pl.resolveTarget targets.mergeTracking 0 = pl.atomAddr mergeAtom.id)
    (hsl_mm : pl.resolveTarget stealLTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hsl_mc : pl.resolveTarget stealLTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hsr_mm : pl.resolveTarget stealRTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hsr_mc : pl.resolveTarget stealRTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmt_mm : pl.resolveTarget mergeTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmt_mc : pl.resolveTarget mergeTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmt_de : pl.resolveTarget mergeTargets.dealloc 0 = pl.symAddr deallocOps.deallocSym) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32RemoveLeafKvSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0) :=
  btreeMap24x32_remove_leaf_kv_bundled_ok_no_veneers memOps deallocOps keyHeap valHeap targets atom
    stealLTargets stealLAtom stealRTargets stealRAtom mergeTargets mergeAtom
    handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0
    hmatch hmatchSL hmatchSR hmatchMT hcode hven hcodeSL hvenSL hcodeSR hvenSR hcodeMT hvenMT
    hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt hsl_tgt hsr_tgt hmt_tgt
    hsl_mm hsl_mc hsr_mm hsr_mc hmt_mm hmt_mc hmt_de

/-! ### 4. Insert & Subtree-Clone Pure + Matcher + Instantiation Checks -/

example {K V : Type} (leafSz intSz : Nat) (t : BTreeNode K V) :
    (btreeCloneNodeSizes leafSz intSz t).length = t.nodeCount :=
  btreeCloneNodeSizes_length leafSz intSz t

example {K V : Type} {t1 t2 : BTreeNode K V} (h : BTreeSameShape t1 t2) :
    t1.nodeCount = t2.nodeCount :=
  h.nodeCount_eq

example : lexBytesOrder.cmp [1#8, 2#8] [1#8, 3#8] = .lt := by
  rw [lexBytesOrder_cmp]; decide

example : isBTreeMap24x32VacantInsertAtom btreeMap24x32VacantInsertCanonAtom
    { noAllocShim := .sym btreeSymNoAllocShim false
      alloc := .sym btreeSymAlloc false
      memmove := .sym btreeSymMemmove false
      memcpy := .sym btreeSymMemcpy false } = true := by decide +kernel

example : isBTreeMap24x32InsertAtom btreeMap24x32InsertCanonAtom
    { noAllocShim := .sym btreeSymNoAllocShim false
      alloc := .sym btreeSymAlloc false
      dealloc := .sym btreeSymDealloc false
      memcmp := .sym btreeSymMemcmp false
      memmove := .sym btreeSymMemmove false
      memcpy := .sym btreeSymMemcpy false } = true := by decide +kernel

example : isBTreeMap24x32CloneSubtreeAtom btreeMap24x32CloneSubtreeCanonAtom
    { noAllocShim := .sym btreeSymNoAllocShim false
      alloc := .sym btreeSymAlloc false
      keyClone := .sym btreeSymKeyClone false
      strValClone := .sym btreeSymStrValClone false
      vecValClone := .sym btreeSymVecValClone false } = true := by decide +kernel

/-- Concrete `VacantEntry::insert_entry` atom with crate-local live targets and distinct dead
    panic metadata atoms matches `isBTreeMap24x32VacantInsertAtom` via `by decide +kernel`. -/
private def sampleCrateVacantInsertAtom : CodeAtom :=
  { btreeMap24x32VacantInsertCanonAtom with
    id := ⟨"sample_crate.o", 43⟩
    relocs := btreeMap24x32VacantInsertCanonAtom.relocs.map fun r =>
      match r.target with
      | .sym s false =>
        if s == btreeSymNoAllocShim then { r with target := .sym "___rust_no_alloc_shim" false }
        else if s == btreeSymAlloc then { r with target := .sym "___rust_alloc" false }
        else if s == btreeSymMemmove then { r with target := .sym "memmove" false }
        else if s == btreeSymMemcpy then { r with target := .sym "memcpy" false }
        else if r.kind == .call26 then { r with target := .sym "core_panicking_panic" false }
        else { r with target := .atom ⟨"sample_crate.o", 101⟩ 0 }
      | _ => r }

example : isBTreeMap24x32VacantInsertAtom sampleCrateVacantInsertAtom
    { noAllocShim := .sym "___rust_no_alloc_shim" false
      alloc := .sym "___rust_alloc" false
      memmove := .sym "memmove" false
      memcpy := .sym "memcpy" false } = true := by decide +kernel

/-- Concrete `BTreeMap<String, V>::insert` atom with crate-local live targets and distinct dead
    panic metadata atoms matches `isBTreeMap24x32InsertAtom` via `by decide +kernel`. -/
private def sampleCrateInsertAtom : CodeAtom :=
  { btreeMap24x32InsertCanonAtom with
    id := ⟨"sample_crate.o", 44⟩
    relocs := btreeMap24x32InsertCanonAtom.relocs.map fun r =>
      match r.target with
      | .sym s false =>
        if s == btreeSymNoAllocShim then { r with target := .sym "___rust_no_alloc_shim" false }
        else if s == btreeSymAlloc then { r with target := .sym "___rust_alloc" false }
        else if s == btreeSymDealloc then { r with target := .sym "___rust_dealloc" false }
        else if s == btreeSymMemcmp then { r with target := .sym "memcmp" false }
        else if s == btreeSymMemmove then { r with target := .sym "memmove" false }
        else if s == btreeSymMemcpy then { r with target := .sym "memcpy" false }
        else if r.kind == .call26 then { r with target := .sym "core_panicking_panic" false }
        else { r with target := .atom ⟨"sample_crate.o", 102⟩ 0 }
      | _ => r }

example : isBTreeMap24x32InsertAtom sampleCrateInsertAtom
    { noAllocShim := .sym "___rust_no_alloc_shim" false
      alloc := .sym "___rust_alloc" false
      dealloc := .sym "___rust_dealloc" false
      memcmp := .sym "memcmp" false
      memmove := .sym "memmove" false
      memcpy := .sym "memcpy" false } = true := by decide +kernel

/-- Concrete `clone_subtree` atom with crate-local live targets (including `.atom` `vecValClone`)
    and distinct dead panic metadata atoms matches `isBTreeMap24x32CloneSubtreeAtom`. -/
private def sampleCrateCloneSubtreeAtom : CodeAtom :=
  { btreeMap24x32CloneSubtreeCanonAtom with
    id := ⟨"sample_crate.o", 45⟩
    relocs := btreeMap24x32CloneSubtreeCanonAtom.relocs.map fun r =>
      match r.target with
      | .sym s false =>
        if s == btreeSymNoAllocShim then { r with target := .sym "___rust_no_alloc_shim" false }
        else if s == btreeSymAlloc then { r with target := .sym "___rust_alloc" false }
        else if s == btreeSymKeyClone then { r with target := .sym "string_clone" false }
        else if s == btreeSymStrValClone then { r with target := .sym "string_clone" false }
        else if s == btreeSymVecValClone then { r with target := .atom ⟨"sample_crate.o", 20⟩ 0 }
        else if r.kind == .call26 then { r with target := .sym "core_panicking_panic" false }
        else { r with target := .atom ⟨"sample_crate.o", 103⟩ 0 }
      | _ => r }

example : isBTreeMap24x32CloneSubtreeAtom sampleCrateCloneSubtreeAtom
    { noAllocShim := .sym "___rust_no_alloc_shim" false
      alloc := .sym "___rust_alloc" false
      keyClone := .sym "string_clone" false
      strValClone := .sym "string_clone" false
      vecValClone := .atom ⟨"sample_crate.o", 20⟩ 0 } = true := by decide +kernel

example : @btreeMap24x32_vacant_insert_empty_atom_ok =
    @btreeMap24x32_vacant_insert_empty_atom_ok := rfl
example : @btreeMap24x32_vacant_insert_empty_atom_ok_no_veneers =
    @btreeMap24x32_vacant_insert_empty_atom_ok_no_veneers := rfl
example : @btreeMap24x32_vacant_insert_empty_fnSpecAt =
    @btreeMap24x32_vacant_insert_empty_fnSpecAt := rfl
example : @btreeMap24x32_vacant_insert_empty_fnSpecAt_no_veneers =
    @btreeMap24x32_vacant_insert_empty_fnSpecAt_no_veneers := rfl
example : @btreeMap24x32_vacant_insert_nonempty_atom_ok =
    @btreeMap24x32_vacant_insert_nonempty_atom_ok := rfl
example : @btreeMap24x32_vacant_insert_nonempty_atom_ok_no_veneers =
    @btreeMap24x32_vacant_insert_nonempty_atom_ok_no_veneers := rfl
example : @btreeMap24x32_vacant_insert_nonempty_fnSpecAt =
    @btreeMap24x32_vacant_insert_nonempty_fnSpecAt := rfl
example : @btreeMap24x32_vacant_insert_nonempty_fnSpecAt_no_veneers =
    @btreeMap24x32_vacant_insert_nonempty_fnSpecAt_no_veneers := rfl

example : @btreeMap24x32_insert_atom_ok =
    @btreeMap24x32_insert_atom_ok := rfl
example : @btreeMap24x32_insert_atom_ok_no_veneers =
    @btreeMap24x32_insert_atom_ok_no_veneers := rfl
example : @btreeMap24x32_insert_fnSpecAt =
    @btreeMap24x32_insert_fnSpecAt := rfl
example : @btreeMap24x32_insert_fnSpecAt_no_veneers =
    @btreeMap24x32_insert_fnSpecAt_no_veneers := rfl

example : @btreeMap24x32_clone_subtree_atom_ok =
    @btreeMap24x32_clone_subtree_atom_ok := rfl
example : @btreeMap24x32_clone_subtree_atom_ok_no_veneers =
    @btreeMap24x32_clone_subtree_atom_ok_no_veneers := rfl
example : @btreeMap24x32_clone_subtree_fnSpecAt =
    @btreeMap24x32_clone_subtree_fnSpecAt := rfl
example : @btreeMap24x32_clone_subtree_fnSpecAt_no_veneers =
    @btreeMap24x32_clone_subtree_fnSpecAt_no_veneers := rfl

end VerifiedLibraries.RustStd.Testing.BTreeMap24x32Smoke
