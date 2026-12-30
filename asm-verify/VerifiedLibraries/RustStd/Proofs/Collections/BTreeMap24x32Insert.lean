/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertBase
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescent
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescentLoop
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertLeafSplit
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAscend

/-!
# Verified `BTreeMap<String, V>::insert` (`541` insns, ProofLib V5)

ProofLib V5 Tier-0 (`MidProg`) verification, placement transport, and public `AbiCallOk` / V2
`FnSpecAt` exports for the canonical 541-instruction (`2164` B, `352` B frame) Rust 1.98.1
`alloc::collections::btree::map::BTreeMap<String, V>::insert` template
(`btreeMap24x32InsertCanonAtom`).

## Public Exports (`VerifiedLibraries.RustStd.BTreeMap`)
- `btreeMap24x32_insert_atom_ok`
- `btreeMap24x32_insert_atom_ok_no_veneers`
- `btreeMap24x32_insert_fnSpecAt`
- `btreeMap24x32_insert_fnSpecAt_no_veneers`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

/-! ## 1. Helper Lemmas -/

private theorem btreeNodeOwnKV_ne_zero {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (t : BTreeNode K V) :
    BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr parentPtr parentIdx? t ⊢
      ⌜nodePtr ≠ 0#64⌝ ∗
      BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr parentPtr parentIdx? t := by
  rw [btreeNodeOwnKV_eq_hdr_body]
  cases t with
  | leaf es =>
    refine Entails.trans
      (sepConj_mono_right _ (Entails.of_eq (btreeNodeBodyKV_leaf_eq block btreeLayout24x32 keyHeap valHeap nodePtr es))) ?_
    simp only [sepExists_sepConj_right]
    refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
    dsimp only [BTreeRawNodeSlotsAt]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
        nodePtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
        es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧
        AllLen btreeLayout24x32.keySize keysBs ∧
        valsBs.length = es.length ∧ AllLen btreeLayout24x32.valSize valsBs⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hwf => ?_
    refine pure_sepConj_intro_left hwf.1 ?_
    refine Entails.trans (by sep_perm : _ ⊢
      BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗ _) ?_
    refine sepConj_mono_right _ ?_
    rw [btreeNodeBodyKV_leaf_eq]
    refine Entails.trans ?_ (sepExists_intro _ valsBs)
    refine Entails.trans ?_ (sepExists_intro _ keysBs)
    dsimp only [BTreeRawNodeSlotsAt]
    refine Entails.trans (pure_sepConj_intro_left hwf Entails.rfl) ?_
    sep_perm
  | internal es cs =>
    refine Entails.trans
      (sepConj_mono_right _ (Entails.of_eq (btreeNodeBodyKV_internal_eq block btreeLayout24x32 keyHeap valHeap nodePtr es cs))) ?_
    simp only [sepExists_sepConj_right]
    refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => sepExists_elim fun edgePtrs => ?_
    dsimp only [BTreeRawNodeSlotsAt]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
        nodePtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
        es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧
        AllLen btreeLayout24x32.keySize keysBs ∧
        valsBs.length = es.length ∧ AllLen btreeLayout24x32.valSize valsBs⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hwf => ?_
    refine pure_sepConj_intro_left hwf.1 ?_
    refine Entails.trans (by sep_perm : _ ⊢
      BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗ _) ?_
    refine sepConj_mono_right _ ?_
    rw [btreeNodeBodyKV_internal_eq]
    refine Entails.trans ?_ (sepExists_intro _ valsBs)
    refine Entails.trans ?_ (sepExists_intro _ keysBs)
    refine Entails.trans ?_ (sepExists_intro _ edgePtrs)
    dsimp only [BTreeRawNodeSlotsAt]
    refine Entails.trans (pure_sepConj_intro_left hwf Entails.rfl) ?_
    sep_perm

private theorem rustStringKeyHeap_extract_fields {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (keyBs k : List (BitVec 8)) :
    rustStringKeyHeap strDeallocOps.block keyBs k ⊢
      ⌜AsmCore.word64OfBytesLE keyBs 16 = BitVec.ofNat 64 k.length⌝ ∗
      rustStringKeyHeap strDeallocOps.block keyBs k := by
  change (∃ₛ (cap ptr len : BitVec 64),
    ⌜keyBs = AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr ++ AsmCore.leBytes64 len ∧
      len.toNat = k.length ∧ len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
      (cap.toNat > 0 → ptr ≠ 0#64 ∧ ptr.toNat + cap.toNat ≤ 2 ^ 64)⌝ ∗ _) ⊢ _
  refine sepExists_elim fun cap => sepExists_elim fun ptr => sepExists_elim fun len =>
    pure_sepConj_elim_left fun ⟨hbs, hlen, hle, hcapLt, hpos⟩ => ?_
  have hLenEq : len = BitVec.ofNat 64 k.length := by
    apply BitVec.eq_of_toNat_eq
    simp [hlen, Nat.mod_eq_of_lt (by omega : k.length < 2 ^ 64)]
  have hW16 : AsmCore.word64OfBytesLE keyBs 16 = BitVec.ofNat 64 k.length := by
    have hPreLen : (AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr).length = 16 := by
      simp [AsmCore.leBytes64]
    rw [hbs, ← hLenEq]
    have hDrop : ((AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr) ++ AsmCore.leBytes64 len).drop 16 =
        AsmCore.leBytes64 len := by
      rw [List.drop_append, hPreLen, Nat.sub_self, List.drop_zero,
        List.drop_of_length_le (by omega), List.nil_append]
    simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
    have hTake : ∀ i, i < 8 →
        ((AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr) ++ AsmCore.leBytes64 len).getD (16 + i) 0#8 =
        (AsmCore.leBytes64 len).getD i 0#8 := by
      intro i hi
      simp only [List.getD_eq_getElem?_getD, ← List.getElem?_drop, hDrop]
    have h0 := hTake 0 (by omega)
    have h1 := hTake 1 (by omega)
    have h2 := hTake 2 (by omega)
    have h3 := hTake 3 (by omega)
    have h4 := hTake 4 (by omega)
    have h5 := hTake 5 (by omega)
    have h6 := hTake 6 (by omega)
    have h7 := hTake 7 (by omega)
    simp only [Nat.add_zero] at h0
    have ha (a b : Nat) : 16 + a + b = 16 + (a + b) := by omega
    simp only [ha]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    simpa [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, AsmCore.word16OfBytesLE] using
      AtomSep.word64OfBytesLE_append_leBytes64_zero len []
  refine pure_sepConj_intro_left hW16 ?_
  unfold rustStringKeyHeap
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  refine Entails.trans ?_ (sepExists_intro _ len)
  exact pure_sepConj_intro_left ⟨hbs, hlen, hle, hcapLt, hpos⟩ Entails.rfl

/-! ## 2. Entry `MidProg` WP (`blk 0` → `blk 14` | `blk 1` → `blk 2`) -/

private theorem btree_insert_24x32_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (vNew : V) (b0 : B)
    (hPoolEq : strDeallocOps.pool = allocOps.pool)
    (hSizeLt : root.size < 2 ^ 63)
    (hBudget : BTreeInsert24x32Budget allocOps.canAlloc allocOps.allocStep b0 root) :
    (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
     RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
       (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
       mapPtr root ∗
     relocRep 24 (rustStringKeyHeap strDeallocOps.block) keyPtr k ∗
     relocRep 32 valHeap valPtr vNew ∗
     ptsToUninit sretPtr 32 ∗
     allocOps.pool b0) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            btreeMap24x32InsertPost allocOps strDeallocOps valHeap
              mapPtr keyPtr valPtr sretPtr root k vNew b0))).wpBlk 0
        [.int .w64 mapPtr, .int .w64 keyPtr, .int .w64 valPtr, .int .w64 sretPtr] := by
  let post : List Val → SepProp := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      matchGprList 0 rets fun _ =>
        btreeMap24x32InsertPost allocOps strDeallocOps valHeap
          mapPtr keyPtr valPtr sretPtr root k vNew b0)
  have hpostDirect : (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr root k vNew b0) ⊢ post [] := by
    dsimp only [post, matchGprList]
    exact bupd_intro _
  have hpostBupd : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr root k vNew b0)) ⊢ post [] := by
    dsimp only [post, matchGprList]
    exact Entails.rfl
  change _ ⊢ (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 0
    [.int .w64 mapPtr, .int .w64 keyPtr, .int .w64 valPtr, .int .w64 sretPtr]
  -- Lower `RustBTreeAt` to `RustBTreeMapHeaderAt` + `BTreeRootSorted`
  refine Entails.trans (by sep_perm : _ ⊢
    RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
      (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
      mapPtr root ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (rustBTreeAt_to_rustBTreeMapHeaderAt allocOps.block lexBytesOrder
      (rustStringKeyHeap strDeallocOps.block) valHeap mapPtr root)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜BTreeRootSorted lexBytesOrder root⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hRootSort => ?_
  dsimp only [RustBTreeMapHeaderAt]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧
      BTreeRootStructWf root⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hm1, hm2, hm3, hRootWf⟩ => ?_
  have hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 := ⟨hm1, hm2, hm3⟩
  have hRootInv : BTreeRootInv lexBytesOrder root :=
    (btreeRootInv_iff_structWf_sorted lexBytesOrder root).mpr ⟨hRootWf, hRootSort⟩
  cases root with
  | empty =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 mapPtr .full 0#64 ∗ _) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm)
      (empty_insert_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
        mapPtr keyPtr valPtr sretPtr k vNew b0 hmap hBudget hpostDirect)
  | root h t =>
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun rootPtr => ?_
    -- Extract `rootPtr ≠ 0#64` from `BTreeNodeOwnKV`
    refine Entails.trans (by sep_perm : _ ⊢
      BTreeNodeOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none t ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (btreeNodeOwnKV_ne_zero allocOps.block (rustStringKeyHeap strDeallocOps.block) valHeap
        rootPtr 0#64 none t)) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rootPtr ≠ 0#64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hRootNe => ?_
    -- Step `blk 0` → `blk 1`
    prog_steps_block
    have hRootNeF : (rootPtr == 0#64) = false := by simp [hRootNe]
    rw [hRootNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Unpack `midAllocaRes` → `hAb` + `ins24Frame`, and unpack `relocRep` on `keyPtr`, `valPtr`
    rw [midAllocaRes_ins24_eq ab]
    dsimp only [relocRep]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun newValBs => sepExists_elim fun keyBs => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ⌜keyBs.length = 24⌝ ∗ ⌜newValBs.length = 32⌝ ∗
      rustStringKeyHeap strDeallocOps.block keyBs k ∗ _) ?_
    refine pure_sepConj_elim_left fun hAb =>
      pure_sepConj_elim_left fun hKeyLen =>
      pure_sepConj_elim_left fun hNewValLen => ?_
    refine Entails.trans (sepConj_mono_left _
      (rustStringKeyHeap_extract_fields strDeallocOps keyBs k)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜AsmCore.word64OfBytesLE keyBs 16 = BitVec.ofNat 64 k.length⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hKeyW16 => ?_
    -- Open `ptsToUninit (ab 0) 256` into `ins24Frame` with slots `24, 32, 40` exposed
    rw [ptsToUninit_256_eq_ins24Frame (ab 0)]
    have hFrameOpen (s3x s4x s5x : Option (BitVec 64)) :
        ins24Frame (ab 0) none none none s3x s4x s5x
          none none none none none none none none none none none none =
        (ins24Slot8 (ab 0 + 24#64) s3x ∗
         ins24Slot8 (ab 0 + 32#64) s4x ∗
         ins24Slot8 (ab 0 + 40#64) s5x ∗
         ins24Slot8 (ab 0) none ∗
         ins24Slot8 (ab 0 + 8#64) none ∗
         ins24Slot8 (ab 0 + 16#64) none ∗
         ins24Slot48 (ab 0 + 48#64) none none none ∗
         ins24Slot48 (ab 0 + 96#64) none none none ∗
         ins24Slot48 (ab 0 + 144#64) none none none ∗
         ins24Slot48 (ab 0 + 192#64) none none none ∗
         ptsToUninit (ab 0 + 240#64) 16) := by
      dsimp only [ins24Frame, ins24FrameHdr]
      apply Entails.antisymm <;> sep_perm
    rw [hFrameOpen none none none]
    dsimp only [ins24Slot8]
    -- Split `ptsTo keyPtr .full keyBs` to read `keyPtr + 8` and `keyPtr + 16`
    have hKey16 : (keyPtr + 8#64) + 8#64 = keyPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hAb40 : (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; rfl
    rw [ptsTo_24_split_u64_u64_u64 hKeyLen, ← hKey16, ← hAb40]
    -- Step `blk 1` → `blk 2`
    prog_steps_block
    rw [hKey16, hAb40, hKeyW16]
    have hSizeT : t.size < 2 ^ 63 := by
      have hlen := BTreeInsertUsizeAux.btreeNode_toList_length_eq_size hRootInv.1
      have hrootSz : (BTreeRoot.root h t).size = t.toList.length := rfl
      omega
    -- Wire `descent_loop_wp` → `leaf_entry_wp` → `ascend_loop_wp`!
    refine Entails.trans ?_
      (descent_loop_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
        mapPtr keyPtr (AsmCore.word64OfBytesLE keyBs 8) valPtr sretPtr rootPtr
        h t k vNew keyBs newValBs b0 hPoolEq hAb hmap hKeyLen hNewValLen rfl
        hRootInv hSizeT hpostBupd
        (fun z leafPtr leafP leafI es idx hZLen hLenZ hHeightZ hLenL hPlug
            hLeftLt hRightGt hIdxLe hPreLt hPostHead =>
          leaf_entry_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
            mapPtr keyPtr (AsmCore.word64OfBytesLE keyBs 8) valPtr sretPtr rootPtr leafPtr leafP
            leafI h t z es idx k vNew keyBs newValBs b0 hAb hmap hKeyLen hNewValLen rfl
            hRootInv hBudget hZLen hLenZ hHeightZ hLenL hPlug hLeftLt hRightGt hIdxLe hPreLt
            hPostHead hpostBupd
            (ascend_loop_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
              mapPtr keyPtr valPtr sretPtr rootPtr leafPtr leafP leafI h t z k vNew
              keyBs newValBs b0 hAb hmap hRootNe hSizeT hKeyLen hNewValLen hRootInv
              hZLen hLenZ hHeightZ hpostBupd))
        h [] rootPtr 0#64 none t
        (by simp) (by simp [BTreeZipper.LenWf]) (by simp [BTreeZipper.HeightWf])
        (by simpa using hRootInv.1) hRootInv.2.1 rfl
        (by simp [BTreeZipper.leftToList]) (by simp [BTreeZipper.rightToList]))
    rw [hFrameOpen (some mapPtr) (some valPtr) (some sretPtr), btreeZipSegOwnKV_nil,
      ptsTo_24_split_u64_u64_u64 hKeyLen, hKeyW16]
    dsimp only [ins24Slot8]
    refine Entails.trans
      (pure_sepConj_intro_left
        (⟨rfl, rfl, rfl⟩ : rootPtr = rootPtr ∧ (0#64 : BitVec 64) = 0#64 ∧ (none : Option Nat) = none)
        Entails.rfl) ?_
    sep_perm

/-! ## 3. Placement Transport & `AbiCallOk` Core -/

private theorem btreeMap24x32_insert_atom_ok_core {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (memOps : BTreeMemOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeMap24x32InsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32InsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_live : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32InsertCanonAtom btreeMap24x32Insert_hints
      (pullPlacementBTreeMap24x32 pl btreeMap24x32InsertCanonAtom atom targets.symMap))
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hdealloc_ctx : ctx ⊢ strDeallocOps.Ctx)
    (hmemcmp_ctx : ctx ⊢ memcmpOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.resolveTarget strDeallocOps.deallocSym 0)
    (hmemcmp_tgt : pl.resolveTarget targets.memcmp 0 = pl.resolveTarget memcmpOps.memcmpSym 0)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32InsertSpec allocOps strDeallocOps memcmpOps valHeap
        mapPtr keyPtr valPtr sretPtr root k v b0) := by
  let plCanon := pullPlacementBTreeMap24x32 pl btreeMap24x32InsertCanonAtom atom targets.symMap
  have hMemcmpAddr : plCanon.symAddr btreeSymMemcmp = pl.resolveTarget memcmpOps.memcmpSym 0 := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymMemcmp false,
      pullPlacementBTreeMap24x32_resolveTarget_memcmp]
    simpa [BTreeMap24x32InsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc,
      btreeSymDealloc, btreeSymMemcmp] using hmemcmp_tgt
  have hDeallocAddr : plCanon.symAddr btreeSymDealloc = pl.resolveTarget strDeallocOps.deallocSym 0 := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymDealloc false,
      pullPlacementBTreeMap24x32_resolveTarget_dealloc]
    simpa [BTreeMap24x32InsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc,
      btreeSymDealloc] using hdealloc_tgt
  have hNoAllocAddr : plCanon.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymNoAllocShim false,
      pullPlacementBTreeMap24x32_resolveTarget_noAllocShim]
    simpa [BTreeMap24x32InsertTargets.symMap, btreeSymNoAllocShim] using hno_alloc_tgt
  have hAllocAddr : plCanon.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymAlloc false,
      pullPlacementBTreeMap24x32_resolveTarget_alloc]
    simpa [BTreeMap24x32InsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc] using halloc_tgt
  have hMemmoveAddr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymMemmove false,
      pullPlacementBTreeMap24x32_resolveTarget_memmove]
    simpa [BTreeMap24x32InsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc,
      btreeSymDealloc, btreeSymMemcmp, btreeSymMemmove] using hmemmove_tgt
  have hMemcpyAddr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymMemcpy false,
      pullPlacementBTreeMap24x32_resolveTarget_memcpy]
    simpa [BTreeMap24x32InsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc,
      btreeSymDealloc, btreeSymMemcmp, btreeSymMemmove, btreeSymMemcpy] using hmemcpy_tgt
  have hExt := ins24ExtSound allocOps strDeallocOps memcmpOps memOps
    halloc_ctx hdealloc_ctx hmemcmp_ctx hmem_ctx
    hMemcmpAddr hDeallocAddr hNoAllocAddr hAllocAddr hMemmoveAddr hMemcpyAddr
  have hCodeCanon : ctx ⊢ CodeAtomLoaded btreeMap24x32InsertCanonAtom plCanon :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeMap24x32InsertAtom hmatch)
  have hLinked := ins24ProgLinked allocOps strDeallocOps memcmpOps
    hExt hCodeCanon hven_live rfl rfl rfl rfl rfl rfl
  have hEntry : (ins24Ext allocOps strDeallocOps memcmpOps plCanon).symAddr 6 = pl.atomAddr atom.id := by
    simp only [ins24Ext, plCanon, pullPlacementBTreeMap24x32_atomAddr_self]
  rw [← hEntry]
  refine abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 6) (ccId := 0) (nArgs := 3)
    hLinked (by simp [ins24Ext, ins24_cc0_eq]) (Nat.le_refl _)
    (fun sr xs =>
      ⌜xs.getD 0 0#64 = mapPtr ∧ xs.getD 1 0#64 = keyPtr ∧ xs.getD 2 0#64 = valPtr ∧
        sr = sretPtr ∧
        strDeallocOps.pool = allocOps.pool ∧
        root.size < 2 ^ 63 ∧
        BTreeInsert24x32Budget allocOps.canAlloc allocOps.allocStep b0 root⌝ ∗
      RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
        (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
        mapPtr root ∗
      relocRep 24 (rustStringKeyHeap strDeallocOps.block) keyPtr k ∗
      relocRep 32 valHeap valPtr v ∗
      ptsToUninit sretPtr 32 ∗
      allocOps.pool b0)
    (fun _ _ =>
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr root k v b0)
    (fun rb => by
      dsimp only [btreeMap24x32InsertSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    ?_
  intro sr xs hLen
  cases xs with
  | nil => simp at hLen
  | cons x0 xs1 =>
    cases xs1 with
    | nil => simp at hLen
    | cons x1 xs2 =>
      cases xs2 with
      | nil => simp at hLen
      | cons x2 xs3 =>
        cases xs3 with
        | cons _ _ => simp at hLen
        | nil =>
          dsimp only [List.getD, List.map, List.append]
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hsr, hPoolEq, hSizeLt, hBudget⟩ => ?_
          subst x0; subst x1; subst x2; subst sr
          refine wpProgCall_enter (A := arm64V4Arch) (P := ins24Prog)
            (ext := ins24Ext allocOps strDeallocOps memcmpOps plCanon) (sym := 6) (cc := 0)
            (mf := { fn := btreeMap24x32Insert_l2, cc := 0,
                     abPred := FrameChunksAbLayout btreeMap24x32Insert_hints.frameSize
                       btreeMap24x32Insert_hints.chunks })
            (by simp [ins24Prog, MidProg.add]) rfl ?_
          intro ab _
          change ((RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
              (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
              mapPtr root ∗
            relocRep 24 (rustStringKeyHeap strDeallocOps.block) keyPtr k ∗
            relocRep 32 valHeap valPtr v ∗
            ptsToUninit sretPtr 32 ∗
            allocOps.pool b0) ∗
            midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab) ⊢ _
          refine Entails.trans (by sep_perm : _ ⊢
            midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
            RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
              (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
              mapPtr root ∗
            relocRep 24 (rustStringKeyHeap strDeallocOps.block) keyPtr k ∗
            relocRep 32 valHeap valPtr v ∗
            ptsToUninit sretPtr 32 ∗
            allocOps.pool b0) ?_
          exact btree_insert_24x32_wp allocOps strDeallocOps memcmpOps valHeap
            { tlsBase := 0#64 } ab mapPtr keyPtr valPtr sretPtr root k v b0
            hPoolEq hSizeLt hBudget

/-! ## 4. Public Exports -/

public section

/-- Verified AAPCS64 `AbiCallOk` specification for `BTreeMap<String, V>::insert` (`541i`),
    accepting general `AtomVeneersLoaded atom pl`. -/
theorem btreeMap24x32_insert_atom_ok {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (memOps : BTreeMemOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeMap24x32InsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32InsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hdealloc_ctx : ctx ⊢ strDeallocOps.Ctx)
    (hmemcmp_ctx : ctx ⊢ memcmpOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.resolveTarget strDeallocOps.deallocSym 0)
    (hmemcmp_tgt : pl.resolveTarget targets.memcmp 0 = pl.resolveTarget memcmpOps.memcmpSym 0)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32InsertSpec allocOps strDeallocOps memcmpOps valHeap
        mapPtr keyPtr valPtr sretPtr root k v b0) :=
  btreeMap24x32_insert_atom_ok_core allocOps strDeallocOps memcmpOps memOps valHeap
    targets atom hmatch hcode
    (Entails.trans hven
      (Entails.trans (atomVeneersLoaded_of_isBTreeMap24x32InsertAtom hmatch)
        atomLiveVeneersLoaded_of_atomVeneersLoaded))
    halloc_ctx hdealloc_ctx hmemcmp_ctx hmem_ctx
    hno_alloc_tgt halloc_tgt hdealloc_tgt hmemcmp_tgt hmemmove_tgt hmemcpy_tgt
    mapPtr keyPtr valPtr sretPtr root k v b0

/-- Verified AAPCS64 `AbiCallOk` specification for `BTreeMap<String, V>::insert` (`541i`)
    under a veneer-free static placement (`∀ off, pl.veneerAt atom.id off = none`). -/
theorem btreeMap24x32_insert_atom_ok_no_veneers {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (memOps : BTreeMemOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeMap24x32InsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32InsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hdealloc_ctx : ctx ⊢ strDeallocOps.Ctx)
    (hmemcmp_ctx : ctx ⊢ memcmpOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.resolveTarget strDeallocOps.deallocSym 0)
    (hmemcmp_tgt : pl.resolveTarget targets.memcmp 0 = pl.resolveTarget memcmpOps.memcmpSym 0)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (v : V) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32InsertSpec allocOps strDeallocOps memcmpOps valHeap
        mapPtr keyPtr valPtr sretPtr root k v b0) :=
  btreeMap24x32_insert_atom_ok_core allocOps strDeallocOps memcmpOps memOps valHeap
    targets atom hmatch hcode
    (atomLiveVeneersLoaded_of_isBTreeMap24x32Insert_no_veneers ctx hven)
    halloc_ctx hdealloc_ctx hmemcmp_ctx hmem_ctx
    hno_alloc_tgt halloc_tgt hdealloc_tgt hmemcmp_tgt hmemmove_tgt hmemcpy_tgt
    mapPtr keyPtr valPtr sretPtr root k v b0

/-- V2 `FnSpecAt` export for `BTreeMap<String, V>::insert` (`541i`),
    accepting general `AtomVeneersLoaded atom pl`. -/
theorem btreeMap24x32_insert_fnSpecAt {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (memOps : BTreeMemOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeMap24x32InsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32InsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hdealloc_ctx : ctx ⊢ strDeallocOps.Ctx)
    (hmemcmp_ctx : ctx ⊢ memcmpOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.resolveTarget strDeallocOps.deallocSym 0)
    (hmemcmp_tgt : pl.resolveTarget targets.memcmp 0 = pl.resolveTarget memcmpOps.memcmpSym 0)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (v : V) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32InsertCallSpec allocOps strDeallocOps memcmpOps valHeap
        mapPtr keyPtr valPtr sretPtr root k v b0) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (.sret 3 (btreeMap24x32InsertStackNeed allocOps strDeallocOps memcmpOps))
    (btreeMap24x32_insert_atom_ok allocOps strDeallocOps memcmpOps memOps valHeap
      targets atom hmatch hcode hven halloc_ctx hdealloc_ctx hmemcmp_ctx hmem_ctx
      hno_alloc_tgt halloc_tgt hdealloc_tgt hmemcmp_tgt hmemmove_tgt hmemcpy_tgt
      mapPtr keyPtr valPtr sretPtr root k v b0)

/-- V2 `FnSpecAt` export for `BTreeMap<String, V>::insert` (`541i`)
    under a veneer-free static placement (`∀ off, pl.veneerAt atom.id off = none`). -/
theorem btreeMap24x32_insert_fnSpecAt_no_veneers {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (memOps : BTreeMemOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeMap24x32InsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32InsertAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hdealloc_ctx : ctx ⊢ strDeallocOps.Ctx)
    (hmemcmp_ctx : ctx ⊢ memcmpOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.resolveTarget strDeallocOps.deallocSym 0)
    (hmemcmp_tgt : pl.resolveTarget targets.memcmp 0 = pl.resolveTarget memcmpOps.memcmpSym 0)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (v : V) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32InsertCallSpec allocOps strDeallocOps memcmpOps valHeap
        mapPtr keyPtr valPtr sretPtr root k v b0) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (.sret 3 (btreeMap24x32InsertStackNeed allocOps strDeallocOps memcmpOps))
    (btreeMap24x32_insert_atom_ok_no_veneers allocOps strDeallocOps memcmpOps memOps valHeap
      targets atom hmatch hcode hven halloc_ctx hdealloc_ctx hmemcmp_ctx hmem_ctx
      hno_alloc_tgt halloc_tgt hdealloc_tgt hmemcmp_tgt hmemmove_tgt hmemcpy_tgt
      mapPtr keyPtr valPtr sretPtr root k v b0)

end

end VerifiedLibraries.RustStd.BTreeMap
