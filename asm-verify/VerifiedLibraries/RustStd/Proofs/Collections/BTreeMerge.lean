/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMergeTrackingUsizeDecomp

/-!
# Verified `BalancingContext<usize, SetValZST>::merge_tracking_child_edge` (`133i`)

Proves functional correctness and memory safety for the canonical `133`-instruction (`532` B)
AArch64 `alloc::collections::btree::node::BalancingContext<usize, SetValZST>::merge_tracking_child_edge`
monomorphization (`x0 = ctxPtr`, `x1 = side`, `x2 = edgeIdx`, `sret x8 = outPtr`) using
ProofLib V5 Tier-0 `MidProg`, polymorphic over allocator/deallocator bundle `BTreeDeallocOps`,
memory-copy bundle `BTreeMemOps`, and concrete relocation targets `BTreeMergeTargets`.

## Public Exports (`VerifiedLibraries.RustStd.Collections`)
- `btreeMergeTrackingUsizeSpec`: `AbiSpec` contract over `BTreeBalancingCtxHdrAt`,
  `BTreeMergeTrackingSretAt`, and `RustBTreeInternalAt`, matching pure `mergeTrackingChildEdge`.
- `btreeMergeTrackingUsizeCallSpec`: V2 `CallSpec.sret3` counterpart.
- `btree_merge_tracking_usize_atom_ok`: `AbiCallOk` against `btreeMergeTrackingUsizeSpec`
  (accepting general `AtomVeneersLoaded atom pl`).
- `btree_merge_tracking_usize_atom_ok_no_veneers`: convenience wrapper for veneer-free links.
- `btree_merge_tracking_usize_fnSpecAt`: V2 `FnSpecAt` against `btreeMergeTrackingUsizeCallSpec`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMergeTrackingUsizeDecomp

/-! ## 1. Public Specification (`AbiSpec` & V2 `CallSpec`) -/

public section

/-- AAPCS64 `sret` contract for
    `BalancingContext<usize, SetValZST>::merge_tracking_child_edge(ctxPtr, side, edgeIdx)`
    (`x0 = ctxPtr`, `x1 = if isRight then 1 else 0`, `x2 = edgeIdx`, `x8 = sretPtr`):
    removes separator key `sep` from `parent`, merges `left ++ sep :: right` into `leftPtr`,
    fixes `parent` / `parent_idx` of shifted parent siblings and (when `childH > 0`) moved
    right-child subtrees, deallocates `rightPtr` (`104` B leaf or `200` B internal), and writes
    `(leftPtr, childH, newEdgeIdx)` matching `mergeTrackingChildEdge` into `sretPtr`. -/
@[expose] def btreeMergeTrackingUsizeSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B) : AbiSpec where
  stackNeed := 144 + deallocOps.deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧
      rb.x1 = (if isRight then 1#64 else 0#64) ∧
      rb.x2 = BitVec.ofNat 64 edgeIdx ∧
      rb.x8 = sretPtr ∧
      edgeIdx ≤ (if isRight then right.entries.length else left.entries.length) ∧
      left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY ∧
      pLps.length = pLks.length ∧ pLcs.length = pLks.length ∧
      pRps.length = pRks.length ∧ pRcs.length = pRks.length ∧
      (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
      (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
      childH + 1 < 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
    ptsToUninit sretPtr 24 ∗
    RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr gp gpi
      (pLks ++ (sep, ()) :: pRks)
      (pLps ++ leftPtr :: rightPtr :: pRps)
      (pLcs ++ left :: right :: pRcs) ∗
    deallocOps.pool b
  post := fun _ _ =>
    ∃ₛ (merged : BTreeNode (BitVec 64) Unit) (newEdgeIdx : Nat) (b' : B),
      ⌜mergeTrackingChildEdge left (sep, ()) right isRight edgeIdx = some (merged, newEdgeIdx) ∧
        deallocOps.deallocStep b (if childH = 0 then 104 else 200) b'⌝ ∗
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
      BTreeMergeTrackingSretAt sretPtr leftPtr childH newEdgeIdx ∗
      RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr gp gpi
        (pLks ++ pRks)
        (pLps ++ leftPtr :: pRps)
        (pLcs ++ merged :: pRcs) ∗
      deallocOps.pool b'

#derive_abi_frames btreeMergeTrackingUsizeSpec

/-- V2 `CallSpec.sret3` counterpart of `btreeMergeTrackingUsizeSpec`. -/
@[expose] def btreeMergeTrackingUsizeCallSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B) : CallSpec :=
  CallSpec.sret3 (144 + deallocOps.deallocStackNeed)
    (pre := fun x8 x0 x1 x2 =>
      ⌜x0 = ctxPtr ∧
        x1 = (if isRight then 1#64 else 0#64) ∧
        x2 = BitVec.ofNat 64 edgeIdx ∧
        x8 = sretPtr ∧
        edgeIdx ≤ (if isRight then right.entries.length else left.entries.length) ∧
        left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY ∧
        pLps.length = pLks.length ∧ pLcs.length = pLks.length ∧
        pRps.length = pRks.length ∧ pRcs.length = pRks.length ∧
        (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
        (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
        childH + 1 < 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
      ptsToUninit sretPtr 24 ∗
      RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr gp gpi
        (pLks ++ (sep, ()) :: pRks)
        (pLps ++ leftPtr :: rightPtr :: pRps)
        (pLcs ++ left :: right :: pRcs) ∗
      deallocOps.pool b)
    (post := fun _ _ _ _ =>
      (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
        pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b).post
        default default)

end

/-! ## 2. Decompiler ABI, Pure Slice, & Separation-Logic Helpers -/

private theorem btreeMerge_cc_eq : btreeMergeTrackingUsize_cc = aapcs64Sret 3 := by decide
private theorem btreeMerge_cc0_eq :
    btreeMergeTrackingUsize_ccTable.lookup 0 = some (aapcs64Sret 3) := by decide
private theorem btreeMerge_cc1_eq :
    btreeMergeTrackingUsize_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
private theorem btreeMerge_canonId_eq :
    btreeMergeTrackingUsizeCanonAtom.id = btreeMergeTrackingUsizeCanonId := rfl
private theorem btreeMerge_frameSize_eq :
    btreeMergeTrackingUsize_hints.frameSize = 144 := rfl

private theorem writeSlice_readSlice_shiftLeft8 (x8 rest : List (BitVec 8)) (hx8 : x8.length = 8) :
    ∃ stale : List (BitVec 8),
      stale.length = 8 ∧
      AtomSep.Pure.writeSlice (x8 ++ rest) 0
        (AtomSep.Pure.readSlice (x8 ++ rest) 8 rest.length) = rest ++ stale := by
  refine ⟨(x8 ++ rest).drop rest.length, ?_, ?_⟩
  · simp [List.length_drop, hx8]
  · unfold AtomSep.Pure.readSlice AtomSep.Pure.writeSlice
    have hdrop : (x8 ++ rest).drop 8 = rest := by
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [hdrop, List.take_of_length_le (Nat.le_refl _)]
    simp

private theorem ptsToUninit_split3_u64 (p : BitVec 64) :
    ptsToUninit p 24 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 := by
  have h1 := ptsToUninit_split p 8 16 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 8 (by decide)
  rw [BitVec.add_assoc] at h2
  have ha : (8#64 : BitVec 64) + 8#64 = 16#64 := by decide
  rw [ha] at h2
  rw [h1, h2]; sep_perm

private theorem rustBTreeNodeAt_usize_reparent_focus (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (idx : Nat) (t : BTreeNode (BitVec 64) Unit) :
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr (some idx) t ⊢
      ∃ₛ rest : SepProp,
        ⌜∀ (newParent : BitVec 64) (newIdx : Nat),
          (ptsToU64 nodePtr .full newParent ∗
           ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 newIdx) ∗ rest) ⊢
            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr newParent (some newIdx) t⌝ ∗
        ptsToU64 nodePtr .full parentPtr ∗
        ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx) ∗
        rest := by
  cases t with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
      let rest : SepProp :=
        block nodePtr 104 ∗
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
        ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
        ptsToUninit (nodePtr + 100#64) 4 ∗
        ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
          (8 * (BTREE_CAPACITY - entries.length))
      refine Entails.trans ?_ (sepExists_intro _ rest)
      refine pure_sepConj_intro_left (fun newParent newIdx => ?_) (by dsimp only [rest]; sep_perm)
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
      dsimp only [rest]; sep_perm
  | internal entries children =>
      rw [rustBTreeNodeAt_internal_eq]
      refine sepExists_elim fun childPtrs => ?_
      rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
      let rest : SepProp :=
        ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
          nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
        block nodePtr 200 ∗
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
        ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
        ptsToUninit (nodePtr + 100#64) 4 ∗
        ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
          (8 * (BTREE_CAPACITY - entries.length)) ∗
        ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
          (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          nodePtr 0 childPtrs children
      refine Entails.trans ?_ (sepExists_intro _ rest)
      refine pure_sepConj_intro_left (fun newParent newIdx => ?_) (by dsimp only [rest]; sep_perm)
      rw [rustBTreeNodeAt_internal_eq]
      refine Entails.trans ?_ (sepExists_intro _ childPtrs)
      rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
      dsimp only [rest]; sep_perm

/-! ## 3. Tier-0 `MidProg` Environment & Linking -/

private def btreeMergeSymAddr (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64) :
    SymId → BitVec 64
  | 0 => memmoveAddr
  | 1 => memcpyAddr
  | 2 => deallocAddr
  | 3 => entryAddr
  | _ => 0#64

private def btreeMergeStackOf (deallocStack : Nat) : SymId → Nat
  | 0 => 0
  | 1 => 0
  | 2 => deallocStack
  | 3 => 144 + deallocStack
  | _ => 0

private def btreeMergeMemmovePre (x : BitVec 64 × List (BitVec 8) × Nat × Nat)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
      ⌜x0 = x.1 + BitVec.ofNat 64 x.2.2.1 ∧
        x1 = x.1 + BitVec.ofNat 64 x.2.2.2 ∧
        x.2.2.1 + x2.toNat ≤ x.2.1.length ∧
        x.2.2.2 + x2.toNat ≤ x.2.1.length ∧
        x2.toNat < 2 ^ 63 ∧
        x.1.toNat + x.2.1.length ≤ 2 ^ 64⌝ ∗
      ptsTo x.1 .full x.2.1
  | _ => ⌜False⌝

private def btreeMergeMemmovePost (x : BitVec 64 × List (BitVec 8) × Nat × Nat)
    (xs _ : List (BitVec 64)) : SepProp :=
  match xs with
  | [_, _, x2] =>
      ptsTo x.1 .full
        (AtomSep.Pure.writeSlice x.2.1 x.2.2.1
          (AtomSep.Pure.readSlice x.2.1 x.2.2.2 x2.toNat))
  | _ => ⌜False⌝

private def btreeMergeMemcpyPre (x : Dfrac × List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
      ⌜x.2.length = x2.toNat ∧
        x0.toNat + x2.toNat ≤ 2 ^ 64 ∧
        x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 x2.toNat ∗
      ptsTo x1 x.1 x.2
  | _ => ⌜False⌝

private def btreeMergeMemcpyPost (x : Dfrac × List (BitVec 8)) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, _] =>
      ptsTo x0 .full x.2 ∗ ptsTo x1 x.1 x.2
  | _ => ⌜False⌝

private def btreeMergeDeallocPre {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (x : B × BitVec 64 × Bool)
    (xs : List (BitVec 64)) : SepProp :=
  let req := if x.2.2 then 200 else 104
  match xs with
  | [x0, x1, x2] =>
      ⌜x0 = x.2.1 ∧ x1 = BitVec.ofNat 64 req ∧ x2 = 8#64⌝ ∗
      ptsToUninit x.2.1 req ∗ block x.2.1 req ∗ pool x.1
  | _ => ⌜False⌝

private def btreeMergeDeallocPost {B : Type} (pool : B → SepProp)
    (deallocStep : B → Nat → B → Prop) (x : B × BitVec 64 × Bool)
    (_ _ : List (BitVec 64)) : SepProp :=
  let req := if x.2.2 then 200 else 104
  ∃ₛ b' : B, ⌜deallocStep x.1 req b'⌝ ∗ pool b'

private def btreeMergeBaseEnv (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64) :
    Arm64EnvCtx where
  symAddr := btreeMergeSymAddr entryAddr memmoveAddr memcpyAddr deallocAddr
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := btreeMergeTrackingUsize_ccTable

private def btreeMergeExt {B : Type} (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64) : Arm64EnvCtx :=
  (((btreeMergeBaseEnv entryAddr memmoveAddr memcpyAddr deallocAddr).withCallFam 0 1
      (fun x : BitVec 64 × List (BitVec 8) × Nat × Nat =>
        mkV4GprSpec 1 3 0 (btreeMergeMemmovePre x) (btreeMergeMemmovePost x))).withCallFam 1 1
      (fun x : Dfrac × List (BitVec 8) =>
        mkV4GprSpec 1 3 0 (btreeMergeMemcpyPre x) (btreeMergeMemcpyPost x))).withCallFam 2 1
      (fun x : B × BitVec 64 × Bool =>
        mkV4GprSpec 1 3 0 (btreeMergeDeallocPre pool block x)
          (btreeMergeDeallocPost pool deallocStep x))

private theorem btreeMergeExt_call_memmove {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64)
    (x : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr).calls 0 1
      (mkV4GprSpec 1 3 0 (btreeMergeMemmovePre x) (btreeMergeMemmovePost x)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 0 1 _ x))

private theorem btreeMergeExt_call_memcpy {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64)
    (x : Dfrac × List (BitVec 8)) :
    (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr).calls 1 1
      (mkV4GprSpec 1 3 0 (btreeMergeMemcpyPre x) (btreeMergeMemcpyPost x)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 1 1 _ x)

private theorem btreeMergeExt_call_dealloc {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64)
    (x : B × BitVec 64 × Bool) :
    (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr).calls 2 1
      (mkV4GprSpec 1 3 0 (btreeMergeDeallocPre pool block x)
        (btreeMergeDeallocPost pool deallocStep x)) :=
  Arm64EnvCtx.withCallFam_self _ 2 1 _ x

private def btreeMergeProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := btreeMergeTrackingUsize_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeMergeTrackingUsize_hints.frameSize
        btreeMergeTrackingUsize_hints.chunks }

private theorem btreeMergeExtSound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (entryAddr : BitVec 64) :
    Arm64ExtSound onExit ctx
      (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym)
        (pl.symAddr deallocOps.deallocSym))
      (btreeMergeStackOf deallocOps.deallocStackNeed) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (btreeMergeBaseEnv entryAddr (pl.symAddr memOps.memmoveSym)
        (pl.symAddr memOps.memcpySym) (pl.symAddr deallocOps.deallocSym))
      (btreeMergeStackOf deallocOps.deallocStackNeed) .sysv := by
    intro _ _ _ _ _ h; exact False.elim h
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x : BitVec 64 × List (BitVec 8) × Nat × Nat =>
      memmoveInBufSpec x.1 x.2.1 x.2.2.1 x.2.2.2)
    (preFn := btreeMergeMemmovePre) (postFn := btreeMergeMemmovePost)
    h0 btreeMerge_cc1_eq (fun _ => Nat.le_refl _)
    (fun x rb => by dsimp only [aapcs64GprVals, btreeMergeMemmovePre, memmoveInBufSpec]; exact Entails.rfl)
    (fun x rb _ => by
      dsimp only [aapcs64GprVals, btreeMergeMemmovePost, memmoveInBufSpec]
      exact sepConj_elim_left _ _)
    (fun x => (memOps.memmove_in_buf_ok x.1 x.2.1 x.2.2.1 x.2.2.2).mono_ctx hmem_ctx)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x : Dfrac × List (BitVec 8) => memcpyUninitSpec x.1 x.2)
    (preFn := btreeMergeMemcpyPre) (postFn := btreeMergeMemcpyPost)
    h1 btreeMerge_cc1_eq (fun _ => Nat.le_refl _)
    (fun x rb => by dsimp only [aapcs64GprVals, btreeMergeMemcpyPre, memcpyUninitSpec]; exact Entails.rfl)
    (fun x rb _ => by
      dsimp only [aapcs64GprVals, btreeMergeMemcpyPost, memcpyUninitSpec]
      exact Entails.trans (by sep_perm : _ ⊢ (ptsTo rb.x0 .full x.2 ∗ ptsTo rb.x1 x.1 x.2) ∗ _)
        (sepConj_elim_left _ _))
    (fun x => (memOps.memcpy_uninit_ok x.1 x.2).mono_ctx hmem_ctx)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x : B × BitVec 64 × Bool =>
      btreeDeallocSpec deallocOps.pool deallocOps.block deallocOps.deallocStep
        x.1 x.2.1 (if x.2.2 then 200 else 104) deallocOps.deallocStackNeed)
    (preFn := btreeMergeDeallocPre deallocOps.pool deallocOps.block)
    (postFn := btreeMergeDeallocPost deallocOps.pool deallocOps.deallocStep)
    h2 btreeMerge_cc1_eq (fun _ => Nat.le_refl _)
    (fun x rb => by dsimp only [aapcs64GprVals, btreeMergeDeallocPre, btreeDeallocSpec]; exact Entails.rfl)
    (fun x rb _ => by dsimp only [aapcs64GprVals, btreeMergeDeallocPost, btreeDeallocSpec]; exact Entails.rfl)
    (fun x => (deallocOps.rust_dealloc_ok x.1 x.2.1 (if x.2.2 then 200 else 104)
      (by cases x.2.2 <;> decide)).mono_ctx hdealloc_ctx)
  exact h3

private theorem btreeMergeLinked {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeMergeTrackingUsizeCanonAtom
      (pullPlacementBTree pl btreeMergeTrackingUsizeCanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomLiveVeneersLoaded btreeMergeTrackingUsizeCanonAtom btreeMergeTrackingUsize_hints
      (pullPlacementBTree pl btreeMergeTrackingUsizeCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym) :
    Arm64ProgLinked onExit ctx btreeMergeProg
      (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym)
        (pl.symAddr deallocOps.deallocSym))
      (btreeMergeStackOf deallocOps.deallocStackNeed) .sysv := by
  let pl' := pullPlacementBTree pl btreeMergeTrackingUsizeCanonAtom atom targets.symMap
  have hExt := btreeMergeExtSound memOps deallocOps hmem_ctx hdealloc_ctx (pl.atomAddr atom.id)
  refine (arm64ProgLinked_empty hExt).add (by exact btreeMerge_cc0_eq) ?_
  intro envCtx hSym _ _ hEnvCalls
  have hLower := btreeMergeTrackingUsize_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
    deallocOps.deallocStackNeed
    (fun d => btreeMergeStackOf deallocOps.deallocStackNeed d.sym)
    hcode hven
    (by
      intro d hd
      simp only [btreeMergeTrackingUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [btreeMergeStackOf])
    (by
      intro d calleeCc sig spec hd hLk hSig hCall
      simp only [btreeMergeTrackingUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · have hFn := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymMemmove false) 0 =
            (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym)
              (pl.symAddr deallocOps.deallocSym)).symAddr 0 := by
          simp only [pl', pullPlacementBTree_resolveTarget_memmove, BTreeMergeTargets.symMap,
            beq_self_eq_true, ↓reduceIte, hmm_tgt, btreeMergeExt, btreeMergeBaseEnv,
            btreeMergeSymAddr, Arm64EnvCtx.withCallFam_symAddr]
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemmove false) 0) _
        rw [hAddr]; exact hFn
      · have hFn := hEnvCalls 1 1 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymMemcpy false) 0 =
            (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym)
              (pl.symAddr deallocOps.deallocSym)).symAddr 1 := by
          simp only [pl', pullPlacementBTree_resolveTarget_memcpy, BTreeMergeTargets.symMap,
            btreeMergeExt, btreeMergeBaseEnv,
            btreeMergeSymAddr, Arm64EnvCtx.withCallFam_symAddr]
          simpa [btreeSymMemmove, btreeSymMemcpy] using hmc_tgt
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemcpy false) 0) _
        rw [hAddr]; exact hFn
      · have hFn := hEnvCalls 2 1 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymDealloc false) 0 =
            (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym)
              (pl.symAddr deallocOps.deallocSym)).symAddr 2 := by
          simp only [pl', pullPlacementBTree_resolveTarget_dealloc, BTreeMergeTargets.symMap,
            btreeMergeExt, btreeMergeBaseEnv,
            btreeMergeSymAddr, Arm64EnvCtx.withCallFam_symAddr]
          simpa [btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc] using hde_tgt
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymDealloc false) 0) _
        rw [hAddr]; exact hFn)
  dsimp only [pl'] at hLower
  rw [pullPlacementBTree_atomAddr_self, btreeMerge_cc_eq, btreeMerge_frameSize_eq] at hLower
  exact hLower

/-! ## 4. Spatial Split Helpers & Loop/Epilogue Lemmas -/

private def RustBTreeNodeExtraAt (block : BitVec 64 → Nat → SepProp) (nodePtr : BitVec 64) :
    BTreeNode (BitVec 64) Unit → SepProp
  | .leaf _ => block nodePtr 104
  | .internal entries children =>
      ∃ₛ childPtrs : List (BitVec 64),
        ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
          nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
        block nodePtr 200 ∗
        ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
          (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          nodePtr 0 childPtrs children

private theorem rustBTreeNodeAt_usize_eq_data_extra (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (t : BTreeNode (BitVec 64) Unit) :
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? t =
    (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? t.entries ∗
     RustBTreeNodeExtraAt block nodePtr t) := by
  cases t with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq]
      dsimp only [RustBTreeNodeExtraAt, BTreeNode.entries]
      apply Entails.antisymm <;> sep_perm
  | internal entries children =>
      rw [rustBTreeNodeAt_internal_eq]
      dsimp only [RustBTreeNodeExtraAt, BTreeNode.entries]
      apply Entails.antisymm
      · refine sepExists_elim fun childPtrs => ?_
        rw [rustBTreeInternalAt_usize_eq]
        refine Entails.trans (by sep_perm : _ ⊢
          BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            nodePtr parentPtr parentIdx? entries ∗
          (⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
              nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
           block nodePtr 200 ∗
           ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
           ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
             (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
           RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             nodePtr 0 childPtrs children)) ?_
        exact sepConj_mono_right _ (sepExists_intro
          (fun childPtrs : List (BitVec 64) =>
            ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
              nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
            block nodePtr 200 ∗
            ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
            ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
              (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
            RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr 0 childPtrs children) childPtrs)
      · rw [sepExists_sepConj_right]
        refine sepExists_elim fun childPtrs => ?_
        refine Entails.trans ?_ (sepExists_intro _ childPtrs)
        rw [rustBTreeInternalAt_usize_eq]
        sep_perm

private theorem ptsTo_usizeListBytes_append (p : BitVec 64) (xs ys : List (BitVec 64))
    (h64 : 8 * xs.length + 8 * ys.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (xs ++ ys)) =
      (ptsTo p .full (usizeListBytes xs) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * xs.length)) .full (usizeListBytes ys)) := by
  rw [usizeListBytes_append, ptsTo_append (addr := p) (dq := .full) (by simp; omega)]
  simp [usizeListBytes_length]

private theorem ptsTo_usizeListBytes_cons (p : BitVec 64) (k : BitVec 64) (ks : List (BitVec 64))
    (h64 : 8 + 8 * ks.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (k :: ks)) =
      (ptsToU64 p .full k ∗ ptsTo (p + 8#64) .full (usizeListBytes ks)) := by
  rw [usizeListBytes_cons, ptsTo_append (addr := p) (dq := .full) (by simp; omega)]
  simp [ptsToU64]

private theorem zext64_ofNat16 {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem btree_rem_keys_shift {pL pR : Nat} (h : pL + 1 + pR ≤ 11) :
    (BitVec.ofNat 64 (pL + 1 + pR) + ~~~BitVec.ofNat 64 pL) <<< 3 =
      BitVec.ofNat 64 (8 * pR) := by
  have hfin : ∀ a b : Fin 12, a.val + 1 + b.val ≤ 11 →
      (BitVec.ofNat 64 (a.val + 1 + b.val) + ~~~BitVec.ofNat 64 a.val) <<< 3 =
        BitVec.ofNat 64 (8 * b.val) := by decide
  exact hfin ⟨pL, by omega⟩ ⟨pR, by omega⟩ h

private theorem bv64_shl3_eq_mul8 {n : Nat} (hn : n ≤ 32) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  have hfin : ∀ k : Fin 33, BitVec.ofNat 64 k.val <<< 3 = BitVec.ofNat 64 (8 * k.val) := by decide
  exact hfin ⟨n, by omega⟩

private theorem ptsToUninit_split_tail (p : BitVec 64) (a b : Nat) (hab : a + b ≤ 2 ^ 64) :
    ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) :=
  ptsToUninit_split p a b hab

private theorem btreeMerge_blk13_absorbs_bupd :
    blockAbsorbsBupd btreeMergeTrackingUsize_l2 4 13 false = true := by decide

private theorem btreeMerge_reclaim_stale8 (base : BitVec 64) (bs stale : List (BitVec 8))
    (hStale : stale.length = 8) (hLen : bs.length + 8 ≤ 2 ^ 64) (rem : Nat)
    (hRem : 8 + rem ≤ 2 ^ 64) :
    (ptsTo base .full (bs ++ stale) ∗
     ptsToUninit (base + BitVec.ofNat 64 (bs.length + 8)) rem) ⊢
      |==> (ptsTo base .full bs ∗ ptsToUninit (base + BitVec.ofNat 64 bs.length) (8 + rem)) := by
  rw [ptsTo_append (addr := base) (dq := .full) (by rw [hStale]; omega)]
  have hUn : ptsTo (base + BitVec.ofNat 64 bs.length) .full stale ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 bs.length) 8 := by
    have h := ptsTo_uninit_of_full (base + BitVec.ofNat 64 bs.length) stale
    simpa [hStale] using h
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ hUn)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo base .full bs ∗
    (|==> ptsToUninit (base + BitVec.ofNat 64 bs.length) 8 ∗
      ptsToUninit (base + BitVec.ofNat 64 (bs.length + 8)) rem)) ?_
  refine Entails.trans (bupd_pair (bupd_intro _) (bupd_pair Entails.rfl (bupd_intro _))) ?_
  refine bupd_mono ?_
  have hSplit := ptsToUninit_split (base + BitVec.ofNat 64 bs.length) 8 rem hRem
  have hAddr : base + BitVec.ofNat 64 bs.length + 8#64 = base + BitVec.ofNat 64 (bs.length + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAddr] at hSplit
  rw [hSplit]; exact Entails.rfl

private theorem btreeMerge_loop1_idx_calc (pL k remLen : Nat)
    (h11 : pL + 1 + k + remLen ≤ 11) (hrem : 1 ≤ remLen) :
    let parLen := pL + 1 + k + remLen
    ((BitVec.ofNat 64 (pL + 14 + k) : BitVec 64) <<< 3 =
        BitVec.ofNat 64 (104 + 8 * (pL + 1 + k))) ∧
    ((BitVec.ofNat 64 (pL + 14 + k)).truncate 32 - 13#32).truncate 16 =
        BitVec.ofNat 16 (pL + 1 + k) ∧
    (BitVec.ofNat 64 (pL + 14 + k) + 1#64 = BitVec.ofNat 64 (pL + 14 + (k + 1))) ∧
    (((1#64 - BitVec.ofNat 64 parLen) + BitVec.ofNat 64 (pL + 14 + (k + 1)) != 14#64) =
        decide (remLen ≠ 1)) := by
  have hfin : ∀ a b c : Fin 12, a.val + 1 + b.val + c.val ≤ 11 → 1 ≤ c.val →
      let parLen := a.val + 1 + b.val + c.val
      ((BitVec.ofNat 64 (a.val + 14 + b.val) : BitVec 64) <<< 3 =
          BitVec.ofNat 64 (104 + 8 * (a.val + 1 + b.val))) ∧
      ((BitVec.ofNat 64 (a.val + 14 + b.val)).truncate 32 - 13#32).truncate 16 =
          BitVec.ofNat 16 (a.val + 1 + b.val) ∧
      (BitVec.ofNat 64 (a.val + 14 + b.val) + 1#64 = BitVec.ofNat 64 (a.val + 14 + (b.val + 1))) ∧
      (((1#64 - BitVec.ofNat 64 parLen) + BitVec.ofNat 64 (a.val + 14 + (b.val + 1)) != 14#64) =
          decide (c.val ≠ 1)) := by decide
  exact hfin ⟨pL, by omega⟩ ⟨k, by omega⟩ ⟨remLen, by omega⟩ h11 hrem

private theorem btreeMerge_loop2_idx_calc (lLen k remLen : Nat)
    (h12 : lLen + 1 + k + remLen ≤ 12) (hrem : 1 ≤ remLen) :
    ((BitVec.ofNat 64 (lLen + 14 + k) : BitVec 64) <<< 3 =
        BitVec.ofNat 64 (104 + 8 * (lLen + 1 + k))) ∧
    ((BitVec.ofNat 64 (lLen + 14 + k)).truncate 32 - 13#32).truncate 16 =
        BitVec.ofNat 16 (lLen + 1 + k) ∧
    (BitVec.ofNat 64 (lLen + 14 + k) + 1#64 = BitVec.ofNat 64 (lLen + 14 + (k + 1))) ∧
    (BitVec.ofNat 64 remLen - 1#64 = BitVec.ofNat 64 (remLen - 1)) ∧
    ((BitVec.ofNat 64 remLen != 1#64) = decide (remLen ≠ 1)) := by
  have hfin : ∀ a b c : Fin 13, a.val + 1 + b.val + c.val ≤ 12 → 1 ≤ c.val →
      ((BitVec.ofNat 64 (a.val + 14 + b.val) : BitVec 64) <<< 3 =
          BitVec.ofNat 64 (104 + 8 * (a.val + 1 + b.val))) ∧
      ((BitVec.ofNat 64 (a.val + 14 + b.val)).truncate 32 - 13#32).truncate 16 =
          BitVec.ofNat 16 (a.val + 1 + b.val) ∧
      (BitVec.ofNat 64 (a.val + 14 + b.val) + 1#64 = BitVec.ofNat 64 (a.val + 14 + (b.val + 1))) ∧
      (BitVec.ofNat 64 c.val - 1#64 = BitVec.ofNat 64 (c.val - 1)) ∧
      ((BitVec.ofNat 64 c.val != 1#64) = decide (c.val ≠ 1)) := by decide
  exact hfin ⟨lLen, by omega⟩ ⟨k, by omega⟩ ⟨remLen, by omega⟩ h12 hrem

/-- Loop 1 (`Block 6`, `+0x0f0..+0x10c`): updates `parent` and `parent_idx` (`pL + 2 + k → pL + 1 + k`)
    of all shifted right siblings `remPs` / `remCs` of `parentPtr`, then transitions to `Block 7`. -/
private theorem btreeMerge_loop1_ok {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (leftPtr rightPtr parentPtr : BitVec 64) (leftLen newLeftLen rightLen pL : Nat)
    (F : SepProp) :
    ∀ (remPs : List (BitVec 64)) (remCs : List (BTreeNode (BitVec 64) Unit))
      (donePs : List (BitVec 64)) (doneCs : List (BTreeNode (BitVec 64) Unit)),
      remPs.length = remCs.length → donePs.length = doneCs.length →
      1 ≤ remPs.length → pL + 1 + donePs.length + remPs.length ≤ 11 →
      ((ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1))) .full
          (usizeListBytes (donePs ++ remPs)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pL + 1) (donePs ++ remPs) (doneCs ++ remCs) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased btreeMergeProg
          (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr)
          { tlsBase := 0#64 } btreeMergeTrackingUsize_l2 ab post post (fun o _ => onExit o) 7
          [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 leftLen), .int .w64 (ab 0 + 48#64),
           .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 newLeftLen),
           .int .w64 (BitVec.ofNat 64 rightLen), .int .w64 parentPtr]) →
      (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1))) .full
          (usizeListBytes (donePs ++ remPs)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pL + 1) donePs doneCs ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pL + 2 + donePs.length) remPs remCs ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased btreeMergeProg
        (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
        (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr)
        { tlsBase := 0#64 } btreeMergeTrackingUsize_l2 ab post post (fun o _ => onExit o) 6
        [.int .w64 (BitVec.ofNat 64 (pL + 14 + donePs.length)),
         .int .w64 (1#64 - BitVec.ofNat 64 (pL + 1 + donePs.length + remPs.length)),
         .int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 leftLen), .int .w64 (ab 0 + 48#64),
         .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 newLeftLen),
         .int .w64 (BitVec.ofNat 64 rightLen), .int .w64 parentPtr] := by
  intro remPs
  induction remPs with
  | nil => intro _ _ _ _ _ h1; simp at h1
  | cons hdP tlPs ih =>
      intro remCs donePs doneCs hRemLen hDoneLen hRemPos h11 hCont
      cases remCs with
      | nil => simp at hRemLen
      | cons hdC tlCs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hRemLen
          have hCalc := btreeMerge_loop1_idx_calc pL donePs.length (tlPs.length + 1)
            (by simp at h11; omega) (by omega)
          rcases hCalc with ⟨hShl, hIdx16, hInc, hCmp⟩
          -- Split `donePs ++ hdP :: tlPs` at `hdP` and focus `hdC`'s `(parent, parent_idx)`.
          have hPtrSplit :
              ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1))) .full
                (usizeListBytes (donePs ++ hdP :: tlPs)) =
              (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1))) .full
                (usizeListBytes donePs) ∗
               ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length))) .full hdP ∗
               ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length + 1))) .full
                 (usizeListBytes tlPs)) := by
            rw [ptsTo_usizeListBytes_append _ donePs (hdP :: tlPs) (by simp at h11 ⊢; omega),
              ptsTo_usizeListBytes_cons _ hdP tlPs (by simp at h11 ⊢; omega)]
            have ha1 : parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1)) +
                  BitVec.ofNat 64 (8 * donePs.length) =
                parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length)) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
            have ha2 : parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length)) + 8#64 =
                parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length + 1)) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
            rw [ha1, ha2]
          rw [hPtrSplit, rustBTreeChildrenAt_cons]
          refine Entails.trans (by sep_perm : _ ⊢
            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              hdP parentPtr (some (pL + 2 + donePs.length)) hdC ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (rustBTreeNodeAt_usize_reparent_focus block hdP parentPtr (pL + 2 + donePs.length) hdC)) ?_
          rw [sepExists_sepConj_left]
          refine sepExists_elim fun rest => ?_
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜∀ (newParent : BitVec 64) (newIdx : Nat),
              (ptsToU64 hdP .full newParent ∗
               ptsToU16 (hdP + 96#64) .full (BitVec.ofNat 16 newIdx) ∗ rest) ⊢
                RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  hdP newParent (some newIdx) hdC⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hClose => ?_
          prog_steps_block
          rw [hIdx16, hInc]
          have hParLenEq : pL + 1 + donePs.length + (hdP :: tlPs).length =
              pL + 1 + donePs.length + (tlPs.length + 1) := by simp
          rw [hParLenEq, hCmp]
          -- Drop persistent `hClose` copy from LHS before re-packing.
          refine Entails.trans (by
            sep_perm : _ ⊢
              ⌜∀ (newParent : BitVec 64) (newIdx : Nat),
                (ptsToU64 hdP .full newParent ∗
                 ptsToU16 (hdP + 96#64) .full (BitVec.ofNat 16 newIdx) ∗ rest) ⊢
                  RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    hdP newParent (some newIdx) hdC⌝ ∗
              (ptsTo (hdP + 96#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (pL + 1 + donePs.length)))) ∗
               ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 parentPtr)) ∗ rest ∗
               ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1))) .full (usizeListBytes donePs) ∗
               ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length))) .full hdP ∗
               ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length + 1))) .full
                 (usizeListBytes tlPs) ∗
               RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 parentPtr (pL + 1) donePs doneCs ∗
               RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 parentPtr (pL + 2 + donePs.length + 1) tlPs tlCs ∗ F)) ?_
          refine Entails.trans (sepConj_elim_right _ _) ?_
          -- Re-close `hdC` with updated `(parentPtr, pL + 1 + donePs.length)` and rejoin `donePs ++ [hdP]`.
          have hDoneJoin :
              (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 parentPtr (pL + 1) donePs doneCs ∗
               RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 hdP parentPtr (some (pL + 1 + donePs.length)) hdC) ⊢
              RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                parentPtr (pL + 1) (donePs ++ [hdP]) (doneCs ++ [hdC]) := by
            rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              parentPtr (pL + 1) donePs [hdP] doneCs [hdC] hDoneLen,
              rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil, sepConj_emp]
            exact Entails.rfl
          have hPack :
              (ptsTo (hdP + 96#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (pL + 1 + donePs.length)))) ∗
               ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 parentPtr)) ∗ rest) ⊢
              RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                hdP parentPtr (some (pL + 1 + donePs.length)) hdC := by
            have he1 : ptsTo (hdP + 96#64) .full
                (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (pL + 1 + donePs.length)))) =
                ptsToU16 (hdP + 96#64) .full (BitVec.ofNat 16 (pL + 1 + donePs.length)) := rfl
            have he2 : ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 parentPtr)) =
                ptsToU64 hdP .full parentPtr := rfl
            rw [he1, he2]
            exact Entails.trans (by sep_perm) (hClose parentPtr (pL + 1 + donePs.length))
          cases tlPs with
          | nil =>
              cases tlCs with
              | cons _ _ => simp at hRemLen
              | nil =>
                  simp only [List.length_nil, Nat.zero_add, ne_eq, not_true_eq_false, decide_false,
                    Bool.false_eq_true, ↓reduceIte]
                  refine Entails.trans (Q :=
                      (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1))) .full (usizeListBytes donePs) ∗
                       ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length))) .full hdP ∗
                       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length + 1))) .full
                         (usizeListBytes [])) ∗
                      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         parentPtr (pL + 1) donePs doneCs ∗
                       (ptsTo (hdP + 96#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (pL + 1 + donePs.length)))) ∗
                        ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 parentPtr)) ∗ rest)) ∗
                      RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        parentPtr (pL + 2 + donePs.length + 1) [] [] ∗ F) ?_ ?_
                  · ipm enter; ipm frame!
                  rw [← hPtrSplit, rustBTreeChildrenAt_nil, emp_sepConj]
                  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                    (Entails.trans (sepConj_mono_right _ hPack) hDoneJoin))) ?_
                  exact hCont
          | cons nextP restPs =>
              have hNe1 : decide ((nextP :: restPs).length + 1 ≠ 1) = true :=
                decide_eq_true (by simp)
              rw [hNe1]; simp only [↓reduceIte]
              have hStep := ih tlCs (donePs ++ [hdP]) (doneCs ++ [hdC]) hRemLen
                (by simp [hDoneLen]) (by simp) (by simp at h11 ⊢; omega)
                (by simpa [List.append_assoc] using hCont)
              have hLenDone' : (donePs ++ [hdP]).length = donePs.length + 1 := by simp
              have hParEq' :
                  pL + 1 + (donePs.length + 1) + (nextP :: restPs).length =
                    pL + 1 + donePs.length + ((nextP :: restPs).length + 1) := by omega
              rw [hLenDone', hParEq'] at hStep
              refine Entails.trans (Q :=
                  (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1))) .full (usizeListBytes donePs) ∗
                   ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length))) .full hdP ∗
                   ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pL + 1 + donePs.length + 1))) .full
                     (usizeListBytes (nextP :: restPs))) ∗
                  (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     parentPtr (pL + 1) donePs doneCs ∗
                   (ptsTo (hdP + 96#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (pL + 1 + donePs.length)))) ∗
                    ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 parentPtr)) ∗ rest)) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    parentPtr (pL + 2 + donePs.length + 1) (nextP :: restPs) tlCs ∗ F) ?_ ?_
              · ipm enter; ipm frame!
              rw [← hPtrSplit]
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                (Entails.trans (sepConj_mono_right _ hPack) hDoneJoin))) ?_
              rw [show pL + 2 + donePs.length + 1 = pL + 2 + (donePs.length + 1) by omega]
              have hListEq : donePs ++ hdP :: nextP :: restPs = (donePs ++ [hdP]) ++ nextP :: restPs := by
                simp [List.append_assoc]
              rw [hListEq]
              exact hStep

/-- Loop 2 (`Block 10`, `+0x158..+0x174`): updates `parent` (`rightPtr → leftPtr`) and `parent_idx`
    (`k → leftLen + 1 + k`) of all moved right children `remPs` / `remCs`, then jumps to `Block 13`. -/
private theorem btreeMerge_loop2_ok {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (leftPtr rightPtr : BitVec 64) (leftLen : Nat) (F : SepProp) :
    ∀ (remPs : List (BitVec 64)) (remCs : List (BTreeNode (BitVec 64) Unit))
      (donePs : List (BitVec 64)) (doneCs : List (BTreeNode (BitVec 64) Unit)),
      remPs.length = remCs.length → donePs.length = doneCs.length →
      1 ≤ remPs.length → leftLen + 1 + donePs.length + remPs.length ≤ 12 →
      ((ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
          (usizeListBytes (donePs ++ remPs)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr (leftLen + 1) (donePs ++ remPs) (doneCs ++ remCs) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased btreeMergeProg
          (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr)
          { tlsBase := 0#64 } btreeMergeTrackingUsize_l2 ab post post (fun o _ => onExit o) 13
          [.int .w64 200#64, .int .w64 leftPtr, .int .w64 (ab 0 + 48#64),
           .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 (leftLen + 1))]) →
      (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
          (usizeListBytes (donePs ++ remPs)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr (leftLen + 1) donePs doneCs ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rightPtr donePs.length remPs remCs ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased btreeMergeProg
        (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
        (btreeMergeExt pool block deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr)
        { tlsBase := 0#64 } btreeMergeTrackingUsize_l2 ab post post (fun o _ => onExit o) 10
        [.int .w64 200#64, .int .w64 (BitVec.ofNat 64 (leftLen + 14 + donePs.length)),
         .int .w64 leftPtr, .int .w64 (ab 0 + 48#64), .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 remPs.length), .int .w64 (BitVec.ofNat 64 (leftLen + 1))] := by
  intro remPs
  induction remPs with
  | nil => intro _ _ _ _ _ h1; simp at h1
  | cons hdP tlPs ih =>
      intro remCs donePs doneCs hRemLen hDoneLen hRemPos h12 hCont
      cases remCs with
      | nil => simp at hRemLen
      | cons hdC tlCs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hRemLen
          have hCalc := btreeMerge_loop2_idx_calc leftLen donePs.length (tlPs.length + 1)
            (by simp at h12; omega) (by omega)
          rcases hCalc with ⟨hShl, hIdx16, hInc, hDec, hCmp⟩
          have hPtrSplit :
              ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
                (usizeListBytes (donePs ++ hdP :: tlPs)) =
              (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
                (usizeListBytes donePs) ∗
               ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length))) .full hdP ∗
               ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length + 1))) .full
                 (usizeListBytes tlPs)) := by
            rw [ptsTo_usizeListBytes_append _ donePs (hdP :: tlPs) (by simp at h12 ⊢; omega),
              ptsTo_usizeListBytes_cons _ hdP tlPs (by simp at h12 ⊢; omega)]
            have ha1 : leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                  BitVec.ofNat 64 (8 * donePs.length) =
                leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length)) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
            have ha2 : leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length)) + 8#64 =
                leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length + 1)) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
            rw [ha1, ha2]
          rw [hPtrSplit, rustBTreeChildrenAt_cons]
          refine Entails.trans (by sep_perm : _ ⊢
            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              hdP rightPtr (some donePs.length) hdC ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (rustBTreeNodeAt_usize_reparent_focus block hdP rightPtr donePs.length hdC)) ?_
          rw [sepExists_sepConj_left]
          refine sepExists_elim fun rest => ?_
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜∀ (newParent : BitVec 64) (newIdx : Nat),
              (ptsToU64 hdP .full newParent ∗
               ptsToU16 (hdP + 96#64) .full (BitVec.ofNat 16 newIdx) ∗ rest) ⊢
                RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  hdP newParent (some newIdx) hdC⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hClose => ?_
          prog_steps_block
          have hLenC : (hdP :: tlPs).length = tlPs.length + 1 := rfl
          rw [hLenC, hIdx16, hInc, hDec]
          rw [hCmp]
          refine Entails.trans (by
            sep_perm : _ ⊢
              ⌜∀ (newParent : BitVec 64) (newIdx : Nat),
                (ptsToU64 hdP .full newParent ∗
                 ptsToU16 (hdP + 96#64) .full (BitVec.ofNat 16 newIdx) ∗ rest) ⊢
                  RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    hdP newParent (some newIdx) hdC⌝ ∗
              (ptsTo (hdP + 96#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (leftLen + 1 + donePs.length)))) ∗
               ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗ rest ∗
               ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full (usizeListBytes donePs) ∗
               ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length))) .full hdP ∗
               ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length + 1))) .full
                 (usizeListBytes tlPs) ∗
               RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 leftPtr (leftLen + 1) donePs doneCs ∗
               RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rightPtr (donePs.length + 1) tlPs tlCs ∗ F)) ?_
          refine Entails.trans (sepConj_elim_right _ _) ?_
          have hDoneJoin :
              (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 leftPtr (leftLen + 1) donePs doneCs ∗
               RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 hdP leftPtr (some (leftLen + 1 + donePs.length)) hdC) ⊢
              RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr (leftLen + 1) (donePs ++ [hdP]) (doneCs ++ [hdC]) := by
            rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              leftPtr (leftLen + 1) donePs [hdP] doneCs [hdC] hDoneLen,
              rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil, sepConj_emp]
            exact Entails.rfl
          have hPack :
              (ptsTo (hdP + 96#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (leftLen + 1 + donePs.length)))) ∗
               ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗ rest) ⊢
              RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                hdP leftPtr (some (leftLen + 1 + donePs.length)) hdC := by
            have he1 : ptsTo (hdP + 96#64) .full
                (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (leftLen + 1 + donePs.length)))) =
                ptsToU16 (hdP + 96#64) .full (BitVec.ofNat 16 (leftLen + 1 + donePs.length)) := rfl
            have he2 : ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) =
                ptsToU64 hdP .full leftPtr := rfl
            rw [he1, he2]
            exact Entails.trans (by sep_perm) (hClose leftPtr (leftLen + 1 + donePs.length))
          cases tlPs with
          | nil =>
              cases tlCs with
              | cons _ _ => simp at hRemLen
              | nil =>
                  simp only [List.length_nil, Nat.zero_add, ne_eq, not_true_eq_false, decide_false,
                    Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  refine Entails.trans (Q :=
                      (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full (usizeListBytes donePs) ∗
                       ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length))) .full hdP ∗
                       ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length + 1))) .full
                         (usizeListBytes [])) ∗
                      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         leftPtr (leftLen + 1) donePs doneCs ∗
                       (ptsTo (hdP + 96#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (leftLen + 1 + donePs.length)))) ∗
                        ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗ rest)) ∗
                      RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        rightPtr (donePs.length + 1) [] [] ∗ F) ?_ ?_
                  · ipm enter; ipm frame!
                  rw [← hPtrSplit, rustBTreeChildrenAt_nil, emp_sepConj]
                  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                    (Entails.trans (sepConj_mono_right _ hPack) hDoneJoin))) ?_
                  exact hCont
          | cons nextP restPs =>
              have hNe1 : decide ((nextP :: restPs).length + 1 ≠ 1) = true :=
                decide_eq_true (by simp)
              rw [hNe1]; simp only [↓reduceIte, Nat.add_sub_cancel]
              have hStep := ih tlCs (donePs ++ [hdP]) (doneCs ++ [hdC]) hRemLen
                (by simp [hDoneLen]) (by simp) (by simp at h12 ⊢; omega)
                (by simpa [List.append_assoc] using hCont)
              have hLenDone' : (donePs ++ [hdP]).length = donePs.length + 1 := by simp
              rw [hLenDone'] at hStep
              refine Entails.trans (Q :=
                  (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full (usizeListBytes donePs) ∗
                   ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length))) .full hdP ∗
                   ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1 + donePs.length + 1))) .full
                     (usizeListBytes (nextP :: restPs))) ∗
                  (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leftPtr (leftLen + 1) donePs doneCs ∗
                   (ptsTo (hdP + 96#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (leftLen + 1 + donePs.length)))) ∗
                    ptsTo hdP .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗ rest)) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rightPtr (donePs.length + 1) (nextP :: restPs) tlCs ∗ F) ?_ ?_
              · ipm enter; ipm frame!
              rw [← hPtrSplit]
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                (Entails.trans (sepConj_mono_right _ hPack) hDoneJoin))) ?_
              have hListEq : donePs ++ hdP :: nextP :: restPs = (donePs ++ [hdP]) ++ nextP :: restPs := by
                simp [List.append_assoc]
              rw [hListEq]
              exact hStep

/-- Shared epilogue (`Block 13`, `+0x180..+0x1c8`): calls `dealloc(rightPtr, 104|200, 8)`,
    computes `newEdgeIdx`, writes 24-byte `sret` (`BTreeMergeTrackingSretAt`), reclaims the
    48-byte local alloca, and packs `btreeMergeTrackingUsizeSpec.post`. -/
private theorem btreeMerge_epilogue_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (hAb48 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (merged : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B)
    (hMerge : mergeNodes left (sep, ()) right = some merged)
    (isInt : Bool) (hIsInt : isInt = decide (childH ≠ 0)) :
    let req := if isInt then 200 else 104
    let postFn : List Val → SepProp := fun rets => matchGprList 0 rets fun _ =>
      (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
        pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b).post
        default default
    (ptsToUninit rightPtr req ∗ deallocOps.block rightPtr req ∗ deallocOps.pool b ∗
     ptsTo (ab 0) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (left.entries.length + 1)))) ∗
     ptsTo (ab 0 + 8#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 childH))) ∗
     ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (.int .w64 (if isRight then 1#64 else 0#64))) ∗
     ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (.int .w64 sretPtr)) ∗
     ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 edgeIdx))) ∗
     ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (childH + 1)))) ∗
     ptsToUninit sretPtr 24 ∗
     BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
     RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps) (pLcs ++ merged :: pRcs)) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased btreeMergeProg
      (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr memmoveAddr memcpyAddr deallocAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
      (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr memmoveAddr memcpyAddr deallocAddr)
      { tlsBase := 0#64 } btreeMergeTrackingUsize_l2 ab
      (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeMergeTrackingUsize_l2.allocas ab ∗ postFn rets))
      (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeMergeTrackingUsize_l2.allocas ab ∗ postFn rets))
      (fun o _ => onExit o) 13
      [.int .w64 (BitVec.ofNat 64 req), .int .w64 leftPtr, .int .w64 (ab 0 + 48#64),
       .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 (left.entries.length + 1))] := by
  intro req postFn
  refine Entails.trans (by
    sep_perm : _ ⊢
      ptsToUninit sretPtr 24 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsToUninit_split3_u64 sretPtr)) ?_
  prog_steps_block
  have hDeallocCall := btreeMergeExt_call_dealloc deallocOps.pool deallocOps.block
    deallocOps.deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr (b, rightPtr, isInt)
  prog_ext_call! hDeallocCall => _
  dsimp only [btreeMergeDeallocPost]
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun b' => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hStep => ?_
  prog_steps_block
  -- Compute exact `newEdgeIdx` and step to `.ret`.
  let newEdgeIdx := if isRight then left.keys.length + 1 + edgeIdx else edgeIdx
  have hNewEdgeBv :
      (if ((if isRight = true then 1#64 else 0#64).truncate 32 &&& 1#32 != 0#32) = true
       then BitVec.ofNat 64 (left.entries.length + 1) else 0#64) + BitVec.ofNat 64 edgeIdx =
      BitVec.ofNat 64 newEdgeIdx := by
    cases isRight <;> simp only [newEdgeIdx, BTreeNode.keys, List.length_map,
      Bool.false_eq_true, ↓reduceIte]
    · simp [BitVec.zero_add]
    · simp only [show ((1#64 : BitVec 64).truncate 32 &&& 1#32 != 0#32) = true by decide, ↓reduceIte]
      rw [← BitVec.ofNat_add]
  have hReqEq : req = (if childH = 0 then 104 else 200) := by
    dsimp only [req]; rw [hIsInt]; by_cases h0 : childH = 0 <;> simp [h0]
  have hMergeTrack : mergeTrackingChildEdge left (sep, ()) right isRight edgeIdx =
      some (merged, newEdgeIdx) := by
    simp [mergeTrackingChildEdge, hMerge, newEdgeIdx]
  refine Entails.trans (pure_sepConj_intro_left hAb48 Entails.rfl) ?_
  prog_reclaim
  dsimp only [postFn, matchGprList, btreeMergeTrackingUsizeSpec]
  refine Entails.trans ?_ (sepExists_intro _ merged)
  refine Entails.trans ?_ (sepExists_intro _ newEdgeIdx)
  refine Entails.trans ?_ (sepExists_intro _ b')
  refine pure_sepConj_intro_left ⟨hMergeTrack, hReqEq ▸ hStep⟩ ?_
  unfold BTreeMergeTrackingSretAt
  have hSret0 : ptsTo sretPtr .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) =
      ptsToU64 sretPtr .full leftPtr := rfl
  have hSret8 : ptsTo (sretPtr + 8#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 childH))) =
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 childH) := rfl
  have hSret16 :
      ptsTo (sretPtr + 16#64) .full
        (Val.encodeLE MemW.w64 (.int .w64
          ((if ((if isRight = true then 1#64 else 0#64).truncate 32 &&& 1#32 != 0#32) = true
            then BitVec.ofNat 64 (left.entries.length + 1) else 0#64) + BitVec.ofNat 64 edgeIdx))) =
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 newEdgeIdx) := by
    rw [hNewEdgeBv]; rfl
  rw [hSret0, hSret8, hSret16]
  sep_perm

private theorem btreeMerge_dec_u16 {n : Nat} (h1 : 1 ≤ n) (h11 : n ≤ 11) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 n) - 1#32) =
      BitVec.ofNat 16 (n - 1) := by
  have hfin : ∀ k : Fin 12, 1 ≤ k.val →
      BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 k.val) - 1#32) =
        BitVec.ofNat 16 (k.val - 1) := by decide
  exact hfin ⟨n, by omega⟩ h1

private def optParentIdxAt (nodePtr : BitVec 64) : Option Nat → SepProp
  | none => ptsToUninit (nodePtr + 96#64) 2
  | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)

private theorem btreeNodeDataAt_usize_opt_eq (nodePtr parentPtr : BitVec 64)
    (parentIdx : Option Nat) (es : List (BitVec 64 × Unit)) :
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx es =
    (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
      nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ es.length ≤ BTREE_CAPACITY⌝ ∗
     (ptsToU64 nodePtr .full parentPtr ∗
      optParentIdxAt nodePtr parentIdx ∗
      ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
      ptsToUninit (nodePtr + 100#64) 4) ∗
     ptsTo (nodePtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * es.length))
       (8 * (BTREE_CAPACITY - es.length))) := by
  rw [btreeNodeDataAt_usize_eq]; cases parentIdx <;> rfl

/-- Reclaim the two `8`-byte stale shift slots in `parent` and re-pack `RustBTreeInternalAt`
    around `merged` at `leftPtr`. -/
private theorem btreeMerge_pack_parent_bupd (block : BitVec 64 → Nat → SepProp)
    (parentPtr gp leftPtr : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit)) (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (sep : BitVec 64) (rightPtr : BitVec 64)
    (merged : BTreeNode (BitVec 64) Unit)
    (staleKeys staleEdges : List (BitVec 8))
    (hStaleK : staleKeys.length = 8) (hStaleE : staleEdges.length = 8)
    (hPLps : pLps.length = pLks.length) (hPLcs : pLcs.length = pLks.length)
    (hPRps : pRps.length = pRks.length) (hPRcs : pRcs.length = pRks.length)
    (hParNe : parentPtr ≠ 0#64) (hParMod : parentPtr.toNat % 8 = 0)
    (hPar200 : parentPtr.toNat + 200 ≤ 2 ^ 64)
    (hParLen11 : pLks.length + 1 + pRks.length ≤ 11) :
    (block parentPtr 200 ∗
     ptsToU64 parentPtr .full gp ∗
     optParentIdxAt parentPtr gpi ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
     ptsToUninit (parentPtr + 100#64) 4 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
       (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
       (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length)) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
       (usizeListBytes pRps ++ staleEdges) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
       (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr 0 pLps pLcs ∗
     RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr parentPtr (some pLks.length) merged ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr (pLks.length + 1) pRps pRcs) ⊢
    |==> RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps) (pLcs ++ merged :: pRcs) := by
  have hKeysRec :
      (ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
         (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
         (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length))) ⊢
      |==> (ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
              (usizeListBytes (pRks.map Prod.fst)) ∗
            ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ pRks).length))
              (8 * (BTREE_CAPACITY - (pLks ++ pRks).length))) := by
    have h1 := btreeMerge_reclaim_stale8
      (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length))
      (usizeListBytes (pRks.map Prod.fst)) staleKeys hStaleK (by simp; omega)
      (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length))
      (by simp [BTREE_CAPACITY, BTREE_B]; omega)
    have ha1 : parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) +
          BitVec.ofNat 64 ((usizeListBytes (pRks.map Prod.fst)).length + 8) =
        parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by simp; omega)
    have ha2 : parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) +
          BitVec.ofNat 64 (usizeListBytes (pRks.map Prod.fst)).length =
        parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ pRks).length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by simp; omega)
    have hsz : 8 + 8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length) =
        8 * (BTREE_CAPACITY - (pLks ++ pRks).length) := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    rw [ha1, ha2, hsz] at h1
    exact h1
  have hEdgesRec :
      (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
         (usizeListBytes pRps ++ staleEdges) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
         (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length))) ⊢
      |==> (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
              (usizeListBytes pRps) ∗
            ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: pRps).length))
              (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: pRps).length))) := by
    have h1 := btreeMerge_reclaim_stale8
      (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)))
      (usizeListBytes pRps) staleEdges hStaleE (by simp; omega)
      (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length))
      (by simp [BTREE_MAX_EDGES, BTREE_B]; omega)
    have ha1 : parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) +
          BitVec.ofNat 64 ((usizeListBytes pRps).length + 8) =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by simp; omega)
    have ha2 : parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) +
          BitVec.ofNat 64 (usizeListBytes pRps).length =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: pRps).length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by simp; omega)
    have hsz : 8 + 8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length) =
        8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: pRps).length) := by
      simp [BTREE_MAX_EDGES, BTREE_B]; omega
    rw [ha1, ha2, hsz] at h1
    exact h1
  refine Entails.trans (Q :=
    ((ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
        (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
        (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length))) ∗
     (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
        (usizeListBytes pRps ++ staleEdges) ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
        (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)))) ∗
    (block parentPtr 200 ∗
     ptsToU64 parentPtr .full gp ∗
     optParentIdxAt parentPtr gpi ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
     ptsToUninit (parentPtr + 100#64) 4 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr 0 pLps pLcs ∗
     RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr parentPtr (some pLks.length) merged ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr (pLks.length + 1) pRps pRcs)) ?_ ?_
  · ipm enter; ipm frame!
  refine Entails.trans (bupd_pair (bupd_pair hKeysRec hEdgesRec) (bupd_intro _)) (bupd_mono ?_)
  rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
  have hKeysJoin :
      ptsTo (parentPtr + 8#64) .full (usizeListBytes ((pLks ++ pRks).map Prod.fst)) =
      (ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
         (usizeListBytes (pRks.map Prod.fst))) := by
    rw [List.map_append, ptsTo_usizeListBytes_append _ _ _ (by simp; omega), List.length_map]
    have ha : parentPtr + 8#64 + BitVec.ofNat 64 (8 * pLks.length) =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]
  have hEdgesJoin :
      ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ leftPtr :: pRps)) =
      (ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
         (usizeListBytes pRps)) := by
    have heq : pLps ++ leftPtr :: pRps = (pLps ++ [leftPtr]) ++ pRps := by simp [List.append_assoc]
    rw [heq, ptsTo_usizeListBytes_append _ _ _ (by simp; omega)]
    have ha : parentPtr + 104#64 + BitVec.ofNat 64 (8 * (pLps ++ [leftPtr]).length) =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; simp [hPLps]
    rw [ha]
  have hChJoin :
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr 0 (pLps ++ leftPtr :: pRps) (pLcs ++ merged :: pRcs) =
      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr 0 pLps pLcs ∗
       (RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr parentPtr (some pLks.length) merged ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pLks.length + 1) pRps pRcs)) := by
    rw [rustBTreeChildrenAt_append _ _ _ _ parentPtr 0 pLps (leftPtr :: pRps) pLcs (merged :: pRcs)
      (by omega), show 0 + pLps.length = pLks.length by omega, rustBTreeChildrenAt_cons]
  rw [hKeysJoin, hEdgesJoin, hChJoin, List.length_append]
  refine pure_sepConj_intro_left ⟨by simp; omega, by simp; omega, hPar200⟩ ?_
  have hParDataPure :
      parentPtr ≠ 0#64 ∧ parentPtr.toNat % 8 = 0 ∧
        parentPtr.toNat + 104 ≤ 2 ^ 64 ∧ pLks.length + pRks.length ≤ BTREE_CAPACITY :=
    ⟨hParNe, hParMod, by omega, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩
  refine Entails.trans (pure_sepConj_intro_left hParDataPure Entails.rfl) ?_
  cases gpi <;> (dsimp only [optParentIdxAt]; ipm enter; ipm frame!)

/-- Block 7 (`+0x110..+0x17c`) through Leaf (`Block 12`) / Internal (`Block 8..11`) into
    `Block 13` (`btreeMerge_epilogue_ok`). -/
private theorem btreeMerge_blk7_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (hAb48 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B)
    (staleKeys staleEdges : List (BitVec 8))
    (hStaleK : staleKeys.length = 8) (hStaleE : staleEdges.length = 8)
    (hCap11 : left.entries.length + 1 + right.entries.length ≤ 11)
    (hParLen11 : pLks.length + 1 + pRks.length ≤ 11)
    (hPLps : pLps.length = pLks.length) (hPLcs : pLcs.length = pLks.length)
    (hPRps : pRps.length = pRks.length) (hPRcs : pRcs.length = pRks.length)
    (hLeaf0 : childH = 0 → left.isLeaf = true ∧ right.isLeaf = true)
    (hIntPos : 0 < childH → left.isLeaf = false ∧ right.isLeaf = false)
    (hHlt : childH + 1 < 2 ^ 64)
    (hParNe : parentPtr ≠ 0#64) (hParMod : parentPtr.toNat % 8 = 0)
    (hPar200 : parentPtr.toNat + 200 ≤ 2 ^ 64)
    (hLeftNe : leftPtr ≠ 0#64) (hLeftMod : leftPtr.toNat % 8 = 0)
    (hLeft104 : leftPtr.toNat + 104 ≤ 2 ^ 64)
    (hRightNe : rightPtr ≠ 0#64) (hRightMod : rightPtr.toNat % 8 = 0)
    (hRight104 : rightPtr.toNat + 104 ≤ 2 ^ 64) :
    let postFn : List Val → SepProp := fun rets => matchGprList 0 rets fun _ =>
      (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
        pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b).post
        default default
    (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
       (usizeListBytes pRps ++ staleEdges) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
       (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pRks).length) ∗
     ptsTo (leftPtr + 98#64) .full
       (Val.encodeLE MemW.w16 (.int .w16
         (BitVec.truncate 16 (BitVec.ofNat 64 (left.entries.length + 1 + right.entries.length))))) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length)) .full
       (Val.encodeLE MemW.w64 (.int .w64 sep)) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1))) .full
       (usizeListBytes (right.entries.map Prod.fst)) ∗
     ptsTo (rightPtr + 8#64) .full (usizeListBytes (right.entries.map Prod.fst)) ∗
     ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 right.entries.length) ∗
     RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr (pLks.length + 1) pRps pRcs ∗
     ptsTo (ab 0) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 left.entries.length + 1#64))) ∗
     ptsTo (ab 0 + 8#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 childH))) ∗
     ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (.int .w64 (if isRight then 1#64 else 0#64))) ∗
     ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (.int .w64 sretPtr)) ∗
     ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 edgeIdx))) ∗
     ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (childH + 1)))) ∗
     BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
     ptsToUninit sretPtr 24 ∗ deallocOps.pool b ∗
     deallocOps.block parentPtr 200 ∗
     ptsToU64 parentPtr .full gp ∗
     optParentIdxAt parentPtr gpi ∗
     ptsToUninit (parentPtr + 100#64) 4 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
       (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length)) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
       (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)) ∗
     RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr 0 pLps pLcs ∗
     ptsToU64 leftPtr .full parentPtr ∗
     ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
     ptsToUninit (leftPtr + 100#64) 4 ∗
     ptsTo (leftPtr + 8#64) .full (usizeListBytes (left.entries.map Prod.fst)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1 + right.entries.length)))
       (8 * (BTREE_CAPACITY - (left.entries.length + 1 + right.entries.length))) ∗
     RustBTreeNodeExtraAt deallocOps.block leftPtr left ∗
     ptsToU64 rightPtr .full parentPtr ∗
     ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (pLks.length + 1)) ∗
     ptsToUninit (rightPtr + 100#64) 4 ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * right.entries.length))
       (8 * (BTREE_CAPACITY - right.entries.length)) ∗
     RustBTreeNodeExtraAt deallocOps.block rightPtr right) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased btreeMergeProg
      (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr memmoveAddr memcpyAddr deallocAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
      (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr memmoveAddr memcpyAddr deallocAddr)
      { tlsBase := 0#64 } btreeMergeTrackingUsize_l2 ab
      (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeMergeTrackingUsize_l2.allocas ab ∗ postFn rets))
      (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeMergeTrackingUsize_l2.allocas ab ∗ postFn rets))
      (fun o _ => onExit o) 7
      [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 left.entries.length), .int .w64 (ab 0 + 48#64),
       .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 (left.entries.length + 1 + right.entries.length)),
       .int .w64 (BitVec.ofNat 64 right.entries.length), .int .w64 parentPtr] := by
  intro postFn
  -- Pack `left`'s merged `BTreeNodeDataAt` and `right`'s `BTreeNodeDataAt` once before branching.
  have hLeftDataPack :
      (ptsToU64 leftPtr .full parentPtr ∗
       ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
       ptsTo (leftPtr + 98#64) .full
         (Val.encodeLE MemW.w16 (.int .w16
           (BitVec.truncate 16 (BitVec.ofNat 64 (left.entries.length + 1 + right.entries.length))))) ∗
       ptsToUninit (leftPtr + 100#64) 4 ∗
       ptsTo (leftPtr + 8#64) .full (usizeListBytes (left.entries.map Prod.fst)) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length)) .full
         (Val.encodeLE MemW.w64 (.int .w64 sep)) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1))) .full
         (usizeListBytes (right.entries.map Prod.fst)) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1 + right.entries.length)))
         (8 * (BTREE_CAPACITY - (left.entries.length + 1 + right.entries.length)))) ⊢
      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        leftPtr parentPtr (some pLks.length) (left.entries ++ (sep, ()) :: right.entries) := by
    rw [btreeNodeDataAt_usize_eq]
    have hLenEq : (left.entries ++ (sep, ()) :: right.entries).length =
        left.entries.length + 1 + right.entries.length := by simp; omega
    have hTrunc : BitVec.truncate 16 (BitVec.ofNat 64 (left.entries.length + 1 + right.entries.length)) =
        BitVec.ofNat 16 (left.entries.length + 1 + right.entries.length) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : left.entries.length + 1 + right.entries.length < 2 ^ 16)]
    have hLen16 :
        ptsTo (leftPtr + 98#64) .full
          (Val.encodeLE MemW.w16 (.int .w16
            (BitVec.truncate 16 (BitVec.ofNat 64 (left.entries.length + 1 + right.entries.length))))) =
        ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (left.entries.length + 1 + right.entries.length)) := by
      rw [hTrunc]; rfl
    have hSep64 :
        ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length)) .full
          (Val.encodeLE MemW.w64 (.int .w64 sep)) =
        ptsToU64 (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length)) .full sep := rfl
    have hKeysJoin :
        ptsTo (leftPtr + 8#64) .full
          (usizeListBytes ((left.entries ++ (sep, ()) :: right.entries).map Prod.fst)) =
        (ptsTo (leftPtr + 8#64) .full (usizeListBytes (left.entries.map Prod.fst)) ∗
         ptsToU64 (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length)) .full sep ∗
         ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1))) .full
           (usizeListBytes (right.entries.map Prod.fst))) := by
      rw [List.map_append, List.map_cons,
        ptsTo_usizeListBytes_append (leftPtr + 8#64) (left.entries.map Prod.fst)
          (sep :: right.entries.map Prod.fst) (by simp; omega),
        List.length_map,
        ptsTo_usizeListBytes_cons (leftPtr + 8#64 + BitVec.ofNat 64 (8 * left.entries.length)) sep
          (right.entries.map Prod.fst) (by simp; omega)]
      have ha1 : leftPtr + 8#64 + BitVec.ofNat 64 (8 * left.entries.length) =
          leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have ha2 : leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length) + 8#64 =
          leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
      rw [ha1, ha2]
    rw [hLen16, hSep64, hLenEq, hKeysJoin]
    refine pure_sepConj_intro_left ⟨hLeftNe, hLeftMod, hLeft104, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩ ?_
    ipm enter; ipm frame!
  have hRightDataPack :
      (ptsToU64 rightPtr .full parentPtr ∗
       ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (pLks.length + 1)) ∗
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 right.entries.length) ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes (right.entries.map Prod.fst)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * right.entries.length))
         (8 * (BTREE_CAPACITY - right.entries.length))) ⊢
      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rightPtr parentPtr (some (pLks.length + 1)) right.entries := by
    rw [btreeNodeDataAt_usize_eq]
    refine pure_sepConj_intro_left ⟨hRightNe, hRightMod, hRight104, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩ ?_
    ipm enter; ipm frame!
  have hAb0Eq : BitVec.ofNat 64 left.entries.length + 1#64 =
      BitVec.ofNat 64 (left.entries.length + 1) := by rw [← BitVec.ofNat_add]
  rw [hAb0Eq]
  -- Step Block 7 (`+0x110..+0x124`).
  prog_steps_block
  have hParLenEq : (pLks ++ (sep, ()) :: pRks).length = pLks.length + 1 + pRks.length := by
    simp; omega
  have hParDec :
      BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pRks).length) - 1#32) =
        BitVec.ofNat 16 (pLks.length + pRks.length) := by
    rw [hParLenEq, btreeMerge_dec_u16 (by omega) hParLen11]
    exact congrArg (BitVec.ofNat 16) (by omega)
  rw [hParDec]
  have hParLen16 :
      ptsTo (parentPtr + 98#64) .full
        (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (pLks.length + pRks.length)))) =
      ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) := rfl
  rw [hParLen16]
  let parPrePack : SepProp :=
    deallocOps.block parentPtr 200 ∗
    ptsToU64 parentPtr .full gp ∗
    optParentIdxAt parentPtr gpi ∗
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
    ptsToUninit (parentPtr + 100#64) 4 ∗
    ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
      (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
      (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length)) ∗
    ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
      (usizeListBytes pRps ++ staleEdges) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
      (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)) ∗
    RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr 0 pLps pLcs ∗
    RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr (pLks.length + 1) pRps pRcs
  let stackAndCtx : SepProp :=
    deallocOps.pool b ∗
    ptsTo (ab 0) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (left.entries.length + 1)))) ∗
    ptsTo (ab 0 + 8#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 childH))) ∗
    ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (.int .w64 (if isRight then 1#64 else 0#64))) ∗
    ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (.int .w64 sretPtr)) ∗
    ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 edgeIdx))) ∗
    ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (childH + 1)))) ∗
    ptsToUninit sretPtr 24 ∗
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH
  by_cases hH0 : childH = 0
  · -- Leaf children (`childH = 0`): Block 12 (`mov w1, #104`) -> Block 13 (`dealloc(rightPtr, 104, 8)`).
    have hUlt2 : (BitVec.ofNat 64 (childH + 1)).ult 2#64 = true := by rw [hH0]; decide
    rw [hUlt2]; simp only [↓reduceIte]
    rcases hLeaf0 hH0 with ⟨hLLeaf, hRLeaf⟩
    cases left with
    | internal _ _ => simp [BTreeNode.isLeaf] at hLLeaf
    | leaf lEs =>
        cases right with
        | internal _ _ => simp [BTreeNode.isLeaf] at hRLeaf
        | leaf rEs =>
            dsimp only [BTreeNode.entries, RustBTreeNodeExtraAt] at *
            prog_steps_block
            let merged : BTreeNode (BitVec 64) Unit := .leaf (lEs ++ (sep, ()) :: rEs)
            have hMergedNode :
                (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr parentPtr (some pLks.length) (lEs ++ (sep, ()) :: rEs) ∗
                 deallocOps.block leftPtr 104) ⊢
                RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr parentPtr (some pLks.length) merged := by
              rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq]; sep_perm
            have hRightReclaim :
                BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr parentPtr (some (pLks.length + 1)) rEs ⊢
                |==> ptsToUninit rightPtr 104 :=
              btreeNodeDataAt_usize_reclaim rightPtr parentPtr (some (pLks.length + 1)) rEs
            refine Entails.trans (Q :=
              (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rightPtr parentPtr (some (pLks.length + 1)) rEs) ∗
              (deallocOps.block parentPtr 200 ∗
               ptsToU64 parentPtr .full gp ∗
               optParentIdxAt parentPtr gpi ∗
               ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
               ptsToUninit (parentPtr + 100#64) 4 ∗
               ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
               ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
                 (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
               ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
                 (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length)) ∗
               ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
               ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
                 (usizeListBytes pRps ++ staleEdges) ∗
               ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
                 (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)) ∗
               RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 parentPtr 0 pLps pLcs ∗
               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 leftPtr parentPtr (some pLks.length) merged ∗
               RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 parentPtr (pLks.length + 1) pRps pRcs) ∗
              (deallocOps.block rightPtr 104 ∗ stackAndCtx)) ?_ ?_
            · refine Entails.trans (Q :=
                (ptsToU64 rightPtr .full parentPtr ∗
                 ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (pLks.length + 1)) ∗
                 ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rEs.length) ∗
                 ptsToUninit (rightPtr + 100#64) 4 ∗
                 ptsTo (rightPtr + 8#64) .full (usizeListBytes (rEs.map Prod.fst)) ∗
                 ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * rEs.length))
                   (8 * (BTREE_CAPACITY - rEs.length))) ∗
                ((ptsToU64 leftPtr .full parentPtr ∗
                  ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
                  ptsTo (leftPtr + 98#64) .full
                    (Val.encodeLE MemW.w16 (.int .w16
                      (BitVec.truncate 16 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))))) ∗
                  ptsToUninit (leftPtr + 100#64) 4 ∗
                  ptsTo (leftPtr + 8#64) .full (usizeListBytes (lEs.map Prod.fst)) ∗
                  ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full
                    (Val.encodeLE MemW.w64 (.int .w64 sep)) ∗
                  ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) .full
                    (usizeListBytes (rEs.map Prod.fst)) ∗
                  ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
                    (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length)))) ∗
                 deallocOps.block leftPtr 104) ∗
                (parPrePack ∗ deallocOps.block rightPtr 104 ∗ stackAndCtx)) ?_ ?_
              · have hEnc64 : ∀ v : BitVec 64, Val.encodeLE MemW.w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
                have hEnc16 : ∀ v : BitVec 16, Val.encodeLE MemW.w16 (.int .w16 v) = leBytes16 v := fun _ => rfl
                dsimp only [parPrePack, stackAndCtx, BTreeNode.entries]
                simp only [hEnc64, hEnc16]
                ipm enter; ipm frame!
              refine Entails.trans (sepConj_mono hRightDataPack
                (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hLeftDataPack) hMergedNode))) ?_
              dsimp only [parPrePack]
              ipm enter; ipm frame!
            refine Entails.trans
              (bupd_pair hRightReclaim
                (bupd_pair
                  (btreeMerge_pack_parent_bupd deallocOps.block parentPtr gp leftPtr gpi
                    pLks pRks pLps pRps pLcs pRcs sep rightPtr merged staleKeys staleEdges
                    hStaleK hStaleE hPLps hPLcs hPRps hPRcs hParNe hParMod hPar200 hParLen11)
                  (bupd_intro _))) ?_
            refine Entails.trans (bupd_mono ?_)
              (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (fuel := 4) btreeMerge_blk13_absorbs_bupd)
            have hEpi := btreeMerge_epilogue_ok deallocOps entryAddr memmoveAddr memcpyAddr deallocAddr
              ab hAb48 ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
              (.leaf lEs) sep (.leaf rEs) merged childH isRight edgeIdx sretPtr b
              rfl false (by simp [hH0])
            dsimp only [BTreeNode.entries] at hEpi
            refine Entails.trans ?_ hEpi
            dsimp only [stackAndCtx]
            ipm enter; ipm frame!
  · -- Internal children (`0 < childH`): Block 8..9 (`memcpy` edges) -> Block 10 (Loop 2) -> Block 13.
    have hUlt2 : (BitVec.ofNat 64 (childH + 1)).ult 2#64 = false := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hHlt]
      exact decide_eq_false (by omega)
    rw [hUlt2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hIntPos (by omega) with ⟨hLInt, hRInt⟩
    cases left with
    | leaf _ => simp [BTreeNode.isLeaf] at hLInt
    | internal lEs lCs =>
        cases right with
        | leaf _ => simp [BTreeNode.isLeaf] at hRInt
        | internal rEs rCs =>
            dsimp only [BTreeNode.entries, RustBTreeNodeExtraAt] at *
            let lExtra : SepProp :=
              ∃ₛ lChildPtrs : List (BitVec 64),
                ⌜lChildPtrs.length = lCs.length ∧ lCs.length = lEs.length + 1 ∧
                  leftPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
                deallocOps.block leftPtr 200 ∗
                ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
                ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lChildPtrs.length))
                  (8 * (BTREE_MAX_EDGES - lChildPtrs.length)) ∗
                RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr 0 lChildPtrs lCs
            let rExtra : SepProp :=
              ∃ₛ rChildPtrs : List (BitVec 64),
                ⌜rChildPtrs.length = rCs.length ∧ rCs.length = rEs.length + 1 ∧
                  rightPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
                deallocOps.block rightPtr 200 ∗
                ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
                ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
                  (8 * (BTREE_MAX_EDGES - rChildPtrs.length)) ∗
                RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr 0 rChildPtrs rCs
            refine Entails.trans (Q :=
              lExtra ∗ rExtra ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr parentPtr (some pLks.length) (lEs ++ (sep, ()) :: rEs) ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
              parPrePack ∗ stackAndCtx) ?_ ?_
            · refine Entails.trans (Q :=
                lExtra ∗ rExtra ∗
                (ptsToU64 leftPtr .full parentPtr ∗
                 ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
                 ptsTo (leftPtr + 98#64) .full
                   (Val.encodeLE MemW.w16 (.int .w16
                     (BitVec.truncate 16 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))))) ∗
                 ptsToUninit (leftPtr + 100#64) 4 ∗
                 ptsTo (leftPtr + 8#64) .full (usizeListBytes (lEs.map Prod.fst)) ∗
                 ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full
                   (Val.encodeLE MemW.w64 (.int .w64 sep)) ∗
                 ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) .full
                   (usizeListBytes (rEs.map Prod.fst)) ∗
                 ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
                   (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length)))) ∗
                (ptsToU64 rightPtr .full parentPtr ∗
                 ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (pLks.length + 1)) ∗
                 ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rEs.length) ∗
                 ptsToUninit (rightPtr + 100#64) 4 ∗
                 ptsTo (rightPtr + 8#64) .full (usizeListBytes (rEs.map Prod.fst)) ∗
                 ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * rEs.length))
                   (8 * (BTREE_CAPACITY - rEs.length))) ∗
                parPrePack ∗ stackAndCtx) ?_ ?_
              · have hEnc64 : ∀ v : BitVec 64, Val.encodeLE MemW.w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
                have hEnc16 : ∀ v : BitVec 16, Val.encodeLE MemW.w16 (.int .w16 v) = leBytes16 v := fun _ => rfl
                dsimp only [lExtra, rExtra, parPrePack, stackAndCtx, BTreeNode.entries]
                simp only [hEnc64, hEnc16]
                ipm enter; ipm frame!
              exact sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono hLeftDataPack (sepConj_mono_left _ hRightDataPack)))
            dsimp only [lExtra]
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun lChildPtrs => ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun ⟨hLPtsLen, hLCsLen, hL200⟩ => ?_
            let lBody : SepProp :=
              deallocOps.block leftPtr 200 ∗
              ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
              ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lChildPtrs.length))
                (8 * (BTREE_MAX_EDGES - lChildPtrs.length)) ∗
              RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr 0 lChildPtrs lCs ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr parentPtr (some pLks.length) (lEs ++ (sep, ()) :: rEs) ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
              parPrePack ∗ stackAndCtx
            refine Entails.trans (Q := rExtra ∗ lBody) ?_ ?_
            · dsimp only [lBody]; ipm enter; ipm frame!
            dsimp only [rExtra]
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun rChildPtrs => ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun ⟨hRPtsLen, hRCsLen, hR200⟩ => ?_
            dsimp only [lBody]
            -- Split `left`'s trailing uninit edge slots for `memcpy` of `rChildPtrs`.
            have hLeftEdgeUninitSplit :
                ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lChildPtrs.length))
                  (8 * (BTREE_MAX_EDGES - lChildPtrs.length)) =
                (ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)))
                   (8 * (rEs.length + 1)) ∗
                 ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lChildPtrs ++ rChildPtrs).length))
                   (8 * (BTREE_MAX_EDGES - (lChildPtrs ++ rChildPtrs).length))) := by
              have hlen1 : lChildPtrs.length = lEs.length + 1 := by omega
              have hlen2 : (lChildPtrs ++ rChildPtrs).length = lEs.length + 1 + (rEs.length + 1) := by
                simp; omega
              have hsum : 8 * (BTREE_MAX_EDGES - lChildPtrs.length) =
                  8 * (rEs.length + 1) + 8 * (BTREE_MAX_EDGES - (lChildPtrs ++ rChildPtrs).length) := by
                simp [BTREE_MAX_EDGES, BTREE_B] at *; omega
              rw [hsum, ptsToUninit_split_tail _ (8 * (rEs.length + 1)) _
                (by simp [BTREE_MAX_EDGES, BTREE_B] at *; omega), hlen1]
              have ha : leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)) +
                    BitVec.ofNat 64 (8 * (rEs.length + 1)) =
                  leftPtr + BitVec.ofNat 64 (104 + 8 * (lChildPtrs ++ rChildPtrs).length) := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add, hlen2]
                exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
              rw [ha]
            rw [hLeftEdgeUninitSplit]
            -- Step Block 8 (`cmp x19, x8`) -> Block 9 (`memcpy` edges) -> Block 10 (Loop 2).
            prog_steps_block
            have hEq : (BitVec.ofNat 64 rEs.length + 1#64 !=
                BitVec.ofNat 64 (lEs.length + 1 + rEs.length) - BitVec.ofNat 64 lEs.length) = false := by
              rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : rEs.length < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : lEs.length + 1 + rEs.length < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : lEs.length < 2 ^ 64)]
              omega
            rw [hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hDst : leftPtr + 104#64 + ((BitVec.ofNat 64 lEs.length + 1#64) <<< 3) =
                leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)) := by
              rw [← BitVec.ofNat_add, bv64_shl3_eq_mul8 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
            have hCnt : (BitVec.ofNat 64 rEs.length + 1#64) <<< 3 =
                BitVec.ofNat 64 (8 * (rEs.length + 1)) := by
              rw [← BitVec.ofNat_add, bv64_shl3_eq_mul8 (by omega)]
            have hN8 : (BitVec.ofNat 64 (8 * (rEs.length + 1))).toNat = 8 * (rEs.length + 1) := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hDst, hCnt]
            have hUnEq : ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) (8 * (rEs.length + 1)) =
                ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)))
                  (BitVec.ofNat 64 (8 * (rEs.length + 1))).toNat := by rw [hN8]
            rw [hUnEq]
            have hMc2Call := btreeMergeExt_call_memcpy deallocOps.pool deallocOps.block
              deallocOps.deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr
              (.full, usizeListBytes rChildPtrs)
            prog_ext_call! hMc2Call => _
            · dsimp only [btreeMergeMemcpyPre]
              have hDstVa : (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))).toNat +
                  8 * (rEs.length + 1) ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]; omega
              have hSrcVa : (rightPtr + 104#64).toNat + 8 * (rEs.length + 1) ≤ 2 ^ 64 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              refine ⟨by simp [hRPtsLen, hRCsLen, hN8], by rw [hN8]; exact hDstVa, by rw [hN8]; exact hSrcVa⟩
            dsimp only [btreeMergeMemcpyPost]
            prog_steps_block
            -- Enter Loop 2 (`Block 10`) to reparent `rCs` from `rightPtr` to `leftPtr`.
            have hL14 : BitVec.ofNat 64 lEs.length + 14#64 = BitVec.ofNat 64 (lEs.length + 14 + 0) := by
              rw [← BitVec.ofNat_add]
            have hRCnt : BitVec.ofNat 64 rEs.length + 1#64 = BitVec.ofNat 64 rChildPtrs.length := by
              rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
            have hL1 : BitVec.ofNat 64 lEs.length + 1#64 = BitVec.ofNat 64 (lEs.length + 1) := by
              rw [← BitVec.ofNat_add]
            rw [hL14, hRCnt, hL1]
            let F2 : SepProp :=
              deallocOps.block rightPtr 200 ∗
              ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
              ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
                (8 * (BTREE_MAX_EDGES - rChildPtrs.length)) ∗
              deallocOps.block leftPtr 200 ∗
              ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
              ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lChildPtrs ++ rChildPtrs).length))
                (8 * (BTREE_MAX_EDGES - (lChildPtrs ++ rChildPtrs).length)) ∗
              RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr 0 lChildPtrs lCs ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr parentPtr (some pLks.length) (lEs ++ (sep, ()) :: rEs) ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
              parPrePack ∗ stackAndCtx
            have hLoop2 := btreeMerge_loop2_ok (onExit := onExit)
              deallocOps.pool deallocOps.block deallocOps.deallocStep
              entryAddr memmoveAddr memcpyAddr deallocAddr ab
              (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeMergeTrackingUsize_l2.allocas ab ∗ postFn rets))
              leftPtr rightPtr lEs.length F2 rChildPtrs rCs [] []
              hRPtsLen rfl (by omega) (by simp; omega)
            refine Entails.trans (Q :=
              ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full (usizeListBytes ([] ++ rChildPtrs)) ∗
              RustBTreeChildrenAt (V := Unit) deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr (lEs.length + 1) [] [] ∗
              RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr ([] : List (BitVec 64)).length rChildPtrs rCs ∗ F2) ?_ ?_
            · rw [List.nil_append, rustBTreeChildrenAt_nil, emp_sepConj]
              dsimp only [F2]
              ipm enter; ipm frame!
            refine hLoop2 ?_
            rw [List.nil_append, List.nil_append]
            let merged : BTreeNode (BitVec 64) Unit :=
              .internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)
            have hMergedNode :
                (deallocOps.block leftPtr 200 ∗
                 BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr parentPtr (some pLks.length) (lEs ++ (sep, ()) :: rEs) ∗
                 ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
                 ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full
                   (usizeListBytes rChildPtrs) ∗
                 ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lChildPtrs ++ rChildPtrs).length))
                   (8 * (BTREE_MAX_EDGES - (lChildPtrs ++ rChildPtrs).length)) ∗
                 RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr 0 lChildPtrs lCs ∗
                 RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr (lEs.length + 1) rChildPtrs rCs) ⊢
                RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr parentPtr (some pLks.length) merged := by
              rw [rustBTreeNodeAt_internal_eq]
              refine Entails.trans ?_ (sepExists_intro _ (lChildPtrs ++ rChildPtrs))
              rw [rustBTreeInternalAt_usize_eq]
              have hEJoin :
                  ptsTo (leftPtr + 104#64) .full (usizeListBytes (lChildPtrs ++ rChildPtrs)) =
                  (ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
                   ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full
                     (usizeListBytes rChildPtrs)) := by
                rw [ptsTo_usizeListBytes_append _ _ _ (by omega)]
                have ha : leftPtr + 104#64 + BitVec.ofNat 64 (8 * lChildPtrs.length) =
                    leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)) := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                  exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
                rw [ha]
              have hCJoin :
                  RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    leftPtr 0 (lChildPtrs ++ rChildPtrs) (lCs ++ rCs) =
                  (RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leftPtr 0 lChildPtrs lCs ∗
                   RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leftPtr (lEs.length + 1) rChildPtrs rCs) := by
                rw [rustBTreeChildrenAt_append _ _ _ _ leftPtr 0 lChildPtrs rChildPtrs lCs rCs hLPtsLen,
                  show 0 + lChildPtrs.length = lEs.length + 1 by omega]
              rw [hEJoin, hCJoin]
              refine pure_sepConj_intro_left ⟨by simp; omega, by simp; omega, hL200⟩ ?_
              ipm enter; ipm frame!
            have hRightReclaim :
                (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
                 ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
                 ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
                   (8 * (BTREE_MAX_EDGES - rChildPtrs.length))) ⊢
                |==> ptsToUninit rightPtr 200 :=
              btreeInternalData_usize_reclaim rightPtr parentPtr (some (pLks.length + 1)) rEs
                rChildPtrs (by simp [BTREE_MAX_EDGES, BTREE_B]; omega)
            refine Entails.trans (Q :=
              (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
               ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
               ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
                 (8 * (BTREE_MAX_EDGES - rChildPtrs.length))) ∗
              (deallocOps.block parentPtr 200 ∗
               ptsToU64 parentPtr .full gp ∗
               optParentIdxAt parentPtr gpi ∗
               ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
               ptsToUninit (parentPtr + 100#64) 4 ∗
               ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
               ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
                 (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
               ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
                 (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length)) ∗
               ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
               ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
                 (usizeListBytes pRps ++ staleEdges) ∗
               ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
                 (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)) ∗
               RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 parentPtr 0 pLps pLcs ∗
               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 leftPtr parentPtr (some pLks.length) merged ∗
               RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 parentPtr (pLks.length + 1) pRps pRcs) ∗
              (deallocOps.block rightPtr 200 ∗ stackAndCtx)) ?_ ?_
            · refine Entails.trans (Q :=
                (deallocOps.block leftPtr 200 ∗
                 BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr parentPtr (some pLks.length) (lEs ++ (sep, ()) :: rEs) ∗
                 ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
                 ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full
                   (usizeListBytes rChildPtrs) ∗
                 ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lChildPtrs ++ rChildPtrs).length))
                   (8 * (BTREE_MAX_EDGES - (lChildPtrs ++ rChildPtrs).length)) ∗
                 RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr 0 lChildPtrs lCs ∗
                 RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr (lEs.length + 1) rChildPtrs rCs) ∗
                (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
                 ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
                 ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
                   (8 * (BTREE_MAX_EDGES - rChildPtrs.length)) ∗
                 deallocOps.block rightPtr 200 ∗ parPrePack ∗ stackAndCtx)) ?_ ?_
              · dsimp only [F2]; ipm enter; ipm frame!
              refine Entails.trans (sepConj_mono_left _ hMergedNode) ?_
              dsimp only [parPrePack]
              ipm enter; ipm frame!
            refine Entails.trans
              (bupd_pair hRightReclaim
                (bupd_pair
                  (btreeMerge_pack_parent_bupd deallocOps.block parentPtr gp leftPtr gpi
                    pLks pRks pLps pRps pLcs pRcs sep rightPtr merged staleKeys staleEdges
                    hStaleK hStaleE hPLps hPLcs hPRps hPRcs hParNe hParMod hPar200 hParLen11)
                  (bupd_intro _))) ?_
            refine Entails.trans (bupd_mono ?_)
              (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (fuel := 4) btreeMerge_blk13_absorbs_bupd)
            have hEpi := btreeMerge_epilogue_ok deallocOps entryAddr memmoveAddr memcpyAddr deallocAddr
              ab hAb48 ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
              (.internal lEs lCs) sep (.internal rEs rCs) merged childH isRight edgeIdx sretPtr b
              rfl true (by simp [hH0])
            dsimp only [BTreeNode.entries] at hEpi
            refine Entails.trans ?_ hEpi
            dsimp only [stackAndCtx]
            ipm enter; ipm frame!

/-- End-to-end MidProg `wpProgCall` proof for `merge_tracking_child_edge` (Blocks 0–13). -/
private theorem btreeMerge_wp_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    (entryAddr memmoveAddr memcpyAddr deallocAddr : BitVec 64)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B)
    (hEdge : edgeIdx ≤ (if isRight then right.entries.length else left.entries.length))
    (hCap : left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY)
    (hPLps : pLps.length = pLks.length) (hPLcs : pLcs.length = pLks.length)
    (hPRps : pRps.length = pRks.length) (hPRcs : pRcs.length = pRks.length)
    (hLeaf0 : childH = 0 → left.isLeaf = true ∧ right.isLeaf = true)
    (hIntPos : 0 < childH → left.isLeaf = false ∧ right.isLeaf = false)
    (hHlt : childH + 1 < 2 ^ 64) :
    (ctx ∗
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
      ptsToUninit sretPtr 24 ∗
      RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr gp gpi
        (pLks ++ (sep, ()) :: pRks)
        (pLps ++ leftPtr :: rightPtr :: pRps)
        (pLcs ++ left :: right :: pRcs) ∗
      deallocOps.pool b) ⊢
    wpProgCall arm64V4Arch .erased btreeMergeProg
      (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr memmoveAddr memcpyAddr deallocAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
      [.int .w64 ctxPtr, .int .w64 (if isRight then 1#64 else 0#64),
       .int .w64 (BitVec.ofNat 64 edgeIdx), .int .w64 sretPtr]
      (fun rets => matchGprList 0 rets fun _ =>
        (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
          pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b).post
          default default) := by
  let ext := btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
    entryAddr memmoveAddr memcpyAddr deallocAddr
  let postFn : List Val → SepProp := fun rets => matchGprList 0 rets fun _ =>
    (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
      pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b).post
      default default
  change _ ⊢ wpProgCall arm64V4Arch .erased btreeMergeProg ext
    { tlsBase := 0#64 } (fun o _ => onExit o) 3 0 _ postFn
  -- Open `parent`, split its children into `pLcs`, `left`, `right`, `pRcs`,
  -- and open `BTreeNodeDataAt` for `parent`, `left`, and `right`.
  rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_opt_eq]
  rw [rustBTreeChildrenAt_append deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    parentPtr 0 pLps (leftPtr :: rightPtr :: pRps) pLcs (left :: right :: pRcs) (by omega)]
  rw [show 0 + pLps.length = pLks.length by omega]
  rw [rustBTreeChildrenAt_cons, rustBTreeChildrenAt_cons]
  rw [rustBTreeNodeAt_usize_eq_data_extra deallocOps.block leftPtr parentPtr (some pLks.length) left]
  rw [rustBTreeNodeAt_usize_eq_data_extra deallocOps.block rightPtr parentPtr (some (pLks.length + 1)) right]
  rw [btreeNodeDataAt_usize_eq leftPtr, btreeNodeDataAt_usize_eq rightPtr]
  dsimp only [BTreeBalancingCtxHdrAt]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pLps ++ leftPtr :: rightPtr :: pRps).length = (pLcs ++ left :: right :: pRcs).length ∧
      (pLcs ++ left :: right :: pRcs).length = (pLks ++ (sep, ()) :: pRks).length + 1 ∧
      parentPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
    ⌜parentPtr ≠ 0#64 ∧ parentPtr.toNat % 8 = 0 ∧
      parentPtr.toNat + 104 ≤ 2 ^ 64 ∧ (pLks ++ (sep, ()) :: pRks).length ≤ BTREE_CAPACITY⌝ ∗
    ⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧
      leftPtr.toNat + 104 ≤ 2 ^ 64 ∧ left.entries.length ≤ BTREE_CAPACITY⌝ ∗
    ⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧
      rightPtr.toNat + 104 ≤ 2 ^ 64 ∧ right.entries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, _, hPar200⟩ =>
    pure_sepConj_elim_left fun ⟨hParNe, hParMod, hPar104, hParLen⟩ =>
    pure_sepConj_elim_left fun ⟨hLeftNe, hLeftMod, hLeft104, hLeftLen⟩ =>
    pure_sepConj_elim_left fun ⟨hRightNe, hRightMod, hRight104, hRightLen⟩ => ?_
  have hParLen11 : pLks.length + 1 + pRks.length ≤ 11 := by
    simp [BTREE_CAPACITY, BTREE_B] at hParLen; omega
  have hCap11 : left.entries.length + 1 + right.entries.length ≤ 11 := by
    simp [BTREE_CAPACITY, BTREE_B] at hCap; omega
  -- Split `parent` keys into `pLks`, `sep`, `pRks` and `parent` edges into `pLps ++ [leftPtr]` and `rightPtr :: pRps`.
  have hParKeysSplit :
      ptsTo (parentPtr + 8#64) .full (usizeListBytes ((pLks ++ (sep, ()) :: pRks).map Prod.fst)) =
      (ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
         (usizeListBytes (pRks.map Prod.fst))) := by
    rw [List.map_append, List.map_cons,
      ptsTo_usizeListBytes_append (parentPtr + 8#64) (pLks.map Prod.fst) (sep :: pRks.map Prod.fst)
        (by simp; omega),
      List.length_map,
      ptsTo_usizeListBytes_cons (parentPtr + 8#64 + BitVec.ofNat 64 (8 * pLks.length)) sep
        (pRks.map Prod.fst) (by simp; omega)]
    have ha1 : parentPtr + 8#64 + BitVec.ofNat 64 (8 * pLks.length) =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha2 : parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64 =
        parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    rw [ha1, ha2]
  have hParEdgesSplit :
      ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ leftPtr :: rightPtr :: pRps)) =
      (ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
         (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps)) := by
    have heq : pLps ++ leftPtr :: rightPtr :: pRps = (pLps ++ [leftPtr]) ++ (rightPtr :: pRps) := by
      simp [List.append_assoc]
    rw [heq, ptsTo_usizeListBytes_append (parentPtr + 104#64) (pLps ++ [leftPtr]) (rightPtr :: pRps)
      (by simp; omega)]
    have ha : parentPtr + 104#64 + BitVec.ofNat 64 (8 * (pLps ++ [leftPtr]).length) =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; simp [hPLps]
    rw [ha, usizeListBytes_cons]
  have hLeftUninitSplit :
      ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length))
        (8 * (BTREE_CAPACITY - left.entries.length)) =
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length)) 8 ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1)))
         (8 * right.entries.length) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1 + right.entries.length)))
         (8 * (BTREE_CAPACITY - (left.entries.length + 1 + right.entries.length)))) := by
    have hsum1 : 8 * (BTREE_CAPACITY - left.entries.length) =
        8 + (8 * right.entries.length + 8 * (BTREE_CAPACITY - (left.entries.length + 1 + right.entries.length))) := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    rw [hsum1, ptsToUninit_split_tail _ 8 _ (by simp [BTREE_CAPACITY, BTREE_B]; omega),
      ptsToUninit_split_tail _ (8 * right.entries.length) _ (by simp [BTREE_CAPACITY, BTREE_B]; omega)]
    have ha1 : leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length) + BitVec.ofNat 64 8 =
        leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
    have ha2 : leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1)) +
          BitVec.ofNat 64 (8 * right.entries.length) =
        leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1 + right.entries.length)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
    rw [ha1, ha2]
  rw [hParKeysSplit, hParEdgesSplit, hLeftUninitSplit,
    show pLks.length + 1 + 1 = pLks.length + 2 by omega]
  let parData : SepProp :=
    deallocOps.block parentPtr 200 ∗
    ptsToU64 parentPtr .full gp ∗
    optParentIdxAt parentPtr gpi ∗
    ptsToUninit (parentPtr + 100#64) 4 ∗
    ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
      (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length)) ∗
    ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
      (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)) ∗
    RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr 0 pLps pLcs
  let leftRest : SepProp :=
    ptsToU64 leftPtr .full parentPtr ∗
    ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
    ptsToUninit (leftPtr + 100#64) 4 ∗
    ptsTo (leftPtr + 8#64) .full (usizeListBytes (left.entries.map Prod.fst)) ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1 + right.entries.length)))
      (8 * (BTREE_CAPACITY - (left.entries.length + 1 + right.entries.length))) ∗
    RustBTreeNodeExtraAt deallocOps.block leftPtr left
  let rightRest : SepProp :=
    ptsToU64 rightPtr .full parentPtr ∗
    ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (pLks.length + 1)) ∗
    ptsToUninit (rightPtr + 100#64) 4 ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * right.entries.length))
      (8 * (BTREE_CAPACITY - right.entries.length)) ∗
    RustBTreeNodeExtraAt deallocOps.block rightPtr right
  let liveHdr : SepProp :=
    ptsToU64 ctxPtr .full parentPtr ∗
    ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
    ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 pLks.length) ∗
    ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
    ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
    ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
    ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH)
  let activeMem : SepProp :=
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pRks).length) ∗
    ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
      (usizeListBytes (pRks.map Prod.fst)) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
      (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps) ∗
    ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 left.entries.length) ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length)) 8 ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1)))
      (8 * right.entries.length) ∗
    ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 right.entries.length) ∗
    ptsTo (rightPtr + 8#64) .full (usizeListBytes (right.entries.map Prod.fst)) ∗
    RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr (pLks.length + 2) pRps pRcs ∗
    ptsToUninit sretPtr 24 ∗
    deallocOps.pool b
  refine Entails.trans (by
    dsimp only [parData, leftRest, rightRest, liveHdr, activeMem]
    ipm enter
    ipm frame! : _ ⊢
      ctx ∗ liveHdr ∗ activeMem ∗ parData ∗ leftRest ∗ rightRest) ?_
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8]
  let bctx : MidBlockCtx arm64V4Arch .erased :=
    { prog := btreeMergeProg, ext := ext, cfg := { tlsBase := 0#64 }
      onExit := fun o _ => onExit o, fn := btreeMergeTrackingUsize_l2, ab := ab
      post := fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeMergeTrackingUsize_l2.allocas ab ∗ postFn rets)
      tailPost := fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeMergeTrackingUsize_l2.allocas ab ∗ postFn rets) }
  let abSlots : SepProp :=
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
    ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
    ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8
  refine Entails.trans (by
    dsimp only [abSlots]
    sep_perm : _ ⊢
      ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ liveHdr ∗ activeMem ∗ abSlots ∗ parData ∗ leftRest ∗ rightRest)) ?_
  refine pure_sepConj_elim_left fun hAb48 => ?_
  have hBlk2 :
      (ctx ∗ liveHdr ∗ activeMem ∗ abSlots ∗ parData ∗ leftRest ∗ rightRest) ⊢
      bctx.wpBlk 2
        [.int .w64 ctxPtr, .int .w64 (if isRight then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 edgeIdx), .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 (if isRight then right.entries.length else left.entries.length)),
         .int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 left.entries.length),
         .int .w64 (ab 0 + 48#64)] := by
    dsimp only [liveHdr, activeMem, abSlots]
    prog_steps_block
    have hNotHi : (BitVec.ofNat 64 (if isRight then right.entries.length else left.entries.length)).ult
        (BitVec.ofNat 64 edgeIdx) = false := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by split <;> omega), Nat.mod_eq_of_lt (by split at hEdge <;> omega)]
      exact decide_eq_false (by omega)
    rw [hNotHi]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [zext64_ofNat16 (by omega : right.entries.length < 2 ^ 16)]
    have hNewLeftLen :
        BitVec.ofNat 64 left.entries.length + 1#64 + BitVec.ofNat 64 right.entries.length =
          BitVec.ofNat 64 (left.entries.length + 1 + right.entries.length) := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rw [hNewLeftLen]
    have hNotHs : (12#64).ule (BitVec.ofNat 64 (left.entries.length + 1 + right.entries.length)) = false := by
      rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [hNotHs]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Normalize `parentPtr + (pL <<< 3) + 8` and `parent.len` after stepping block 4 to Call 1.
    have hSepAddr : parentPtr + (BitVec.ofNat 64 pLks.length <<< 3) + 8#64 =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) := by
      rw [bv64_shl3_eq_mul8 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    have hSepAddr16 : parentPtr + (BitVec.ofNat 64 pLks.length <<< 3) + 16#64 =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64 := by
      rw [bv64_shl3_eq_mul8 (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    have hParLenEq : (pLks ++ (sep, ()) :: pRks).length = pLks.length + 1 + pRks.length := by
      simp; omega
    have hParLenZext :
        BitVec.zeroExtend 64 (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pRks).length) =
          BitVec.ofNat 64 (pLks.length + 1 + pRks.length) := by
      rw [hParLenEq]; exact zext64_ofNat16 (by omega)
    have hRemShift :
        (BitVec.ofNat 64 (pLks.length + 1 + pRks.length) + ~~~BitVec.ofNat 64 pLks.length) <<< 3 =
          BitVec.ofNat 64 (8 * pRks.length) :=
      btree_rem_keys_shift hParLen11
    prog_steps_block
    rw [hSepAddr, hSepAddr16, hParLenZext, hRemShift]
    -- Call 1 (`+0x9c`): `memmove` shifting `pRks` left over `sep`.
    have hParTailJoin :
        (ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
         ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
           (usizeListBytes (pRks.map Prod.fst))) =
        ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
          (Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst)) := by
      have ha : parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64 =
          parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
      rw [← ha, ← usizeListBytes_cons, ptsTo_usizeListBytes_cons _ _ _ (by simp; omega)]
    refine Entails.trans (by
      sep_perm : _ ⊢
        (ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
         ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
           (usizeListBytes (pRks.map Prod.fst))) ∗ _) ?_
    rw [hParTailJoin]
    have hMemmove1Call := btreeMergeExt_call_memmove deallocOps.pool deallocOps.block
      deallocOps.deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr
      (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length),
       Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst), 0, 8)
    prog_ext_call! hMemmove1Call => _
    · dsimp only [btreeMergeMemmovePre]
      have hLen8 : (Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst)).length =
          8 + 8 * pRks.length := by simp
      have hN8 : (BitVec.ofNat 64 (8 * pRks.length)).toNat = 8 * pRks.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hBaseVa : (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)).toNat +
          (8 + 8 * pRks.length) ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨by simp, rfl, by omega, by omega, by omega, by rw [hLen8]; exact hBaseVa⟩
    -- Rewrite memmove #1 result: `pRks ++ staleKeys8`.
    obtain ⟨staleKeys, hStaleKeysLen, hWsKeys⟩ :=
      writeSlice_readSlice_shiftLeft8 (Arm64.leBytes64 sep) (usizeListBytes (pRks.map Prod.fst))
        (by simp)
    have hN8Keys : (BitVec.ofNat 64 (8 * pRks.length)).toNat =
        (usizeListBytes (pRks.map Prod.fst)).length := by
      simp [Nat.mod_eq_of_lt (by omega : 8 * pRks.length < 2 ^ 64)]
    dsimp only [btreeMergeMemmovePost]
    rw [hN8Keys, hWsKeys]
    -- Step store `left.len + 1` to `[ab 0]`, store `sep` to `left.keys[leftLen]`, and `memcpy` #1.
    prog_steps_block
    have hLeftSepAddr : leftPtr + 8#64 + (BitVec.ofNat 64 left.entries.length <<< 3) =
        leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length) := by
      rw [bv64_shl3_eq_mul8 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hLeftRksAddr : leftPtr + 8#64 + ((BitVec.ofNat 64 left.entries.length + 1#64) <<< 3) =
        leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1)) := by
      rw [← BitVec.ofNat_add, bv64_shl3_eq_mul8 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hRightLenShift : BitVec.ofNat 64 right.entries.length <<< 3 =
        BitVec.ofNat 64 (8 * right.entries.length) := bv64_shl3_eq_mul8 (by omega)
    rw [hLeftSepAddr, hLeftRksAddr, hRightLenShift]
    prog_steps_block
    -- Call 2 (`+0xc0`): `memcpy` copying `right.keys` into `left.keys[leftLen+1..]`.
    have hMemcpy1Call := btreeMergeExt_call_memcpy deallocOps.pool deallocOps.block
      deallocOps.deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr
      (.full, usizeListBytes (right.entries.map Prod.fst))
    have hRightN8 : (BitVec.ofNat 64 (8 * right.entries.length)).toNat = 8 * right.entries.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hRightUninitEq :
        ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1)))
          (8 * right.entries.length) =
        ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1)))
          (BitVec.ofNat 64 (8 * right.entries.length)).toNat := by
      rw [hRightN8]
    rw [hRightUninitEq]
    prog_ext_call! hMemcpy1Call => _
    · dsimp only [btreeMergeMemcpyPre]
      have hDstVa : (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1))).toNat +
          8 * right.entries.length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hSrcVa : (rightPtr + 8#64).toNat + 8 * right.entries.length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨by simp [hRightN8], by rw [hRightN8]; exact hDstVa, by rw [hRightN8]; exact hSrcVa⟩
    -- Step to Call 3 (`+0xd8`): `memmove` shifting `parent.edges[pL+2..]` left over `rightPtr`.
    dsimp only [btreeMergeMemcpyPost]
    prog_steps_block
    have hParEdgeDst : parentPtr + ((BitVec.ofNat 64 pLks.length + 1#64) <<< 3) + 104#64 =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) := by
      rw [← BitVec.ofNat_add, bv64_shl3_eq_mul8 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    have hParEdgeSrc : parentPtr + ((BitVec.ofNat 64 pLks.length + 1#64) <<< 3) + 112#64 =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) + 8#64 := by
      rw [← BitVec.ofNat_add, bv64_shl3_eq_mul8 (by omega), BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    rw [hParEdgeDst, hParEdgeSrc]
    have hMemmove2Call := btreeMergeExt_call_memmove deallocOps.pool deallocOps.block
      deallocOps.deallocStep entryAddr memmoveAddr memcpyAddr deallocAddr
      (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)),
       Arm64.leBytes64 rightPtr ++ usizeListBytes pRps, 0, 8)
    prog_ext_call! hMemmove2Call => _
    · dsimp only [btreeMergeMemmovePre]
      have hLen8 : (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps).length =
          8 + 8 * pRks.length := by simp [hPRps]
      have hN8 : (BitVec.ofNat 64 (8 * pRks.length)).toNat = 8 * pRks.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hBaseVa : (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))).toNat +
          (8 + 8 * pRks.length) ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨by simp, rfl, by omega, by omega, by omega, by rw [hLen8]; exact hBaseVa⟩
    obtain ⟨staleEdges, hStaleEdgesLen, hWsEdges⟩ :=
      writeSlice_readSlice_shiftLeft8 (Arm64.leBytes64 rightPtr) (usizeListBytes pRps) (by simp)
    have hN8Edges : (BitVec.ofNat 64 (8 * pRks.length)).toNat = (usizeListBytes pRps).length := by
      simp [hPRps, Nat.mod_eq_of_lt (by omega : 8 * pRks.length < 2 ^ 64)]
    dsimp only [btreeMergeMemmovePost]
    rw [hN8Edges, hWsEdges]
    prog_steps_block
    have hBlk7 := btreeMerge_blk7_ok deallocOps entryAddr memmoveAddr memcpyAddr deallocAddr
      ab hAb48 ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
      left sep right childH isRight edgeIdx sretPtr b staleKeys staleEdges
      hStaleKeysLen hStaleEdgesLen hCap11 hParLen11 hPLps hPLcs hPRps hPRcs
      hLeaf0 hIntPos hHlt hParNe hParMod hPar200 hLeftNe hLeftMod hLeft104 hRightNe hRightMod hRight104
    dsimp only [bctx, ext]
    by_cases hPR : pRks.length = 0
    · -- No shifted right siblings (`pRks = []`): branch directly to Block 7.
      have hUle : (BitVec.ofNat 64 (pLks.length + 1 + pRks.length)).ule
          (BitVec.ofNat 64 pLks.length + 1#64) = true := by
        rw [hPR, ← BitVec.ofNat_add, BitVec.ule, BitVec.toNat_ofNat]
        exact decide_eq_true (by omega)
      rw [hUle]; simp only [↓reduceIte]
      have hPRpsNil : pRps = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hPRcsNil : pRcs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hPRpsNil; subst hPRcsNil
      refine Entails.trans ?_ hBlk7
      rw [rustBTreeChildrenAt_nil, rustBTreeChildrenAt_nil]
      dsimp only [parData, leftRest, rightRest, BTreeBalancingCtxHdrAt]
      simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w16]
      ipm enter; ipm frame!
    · -- At least one shifted right sibling (`1 ≤ pRks.length`): Block 5 -> Block 6 (Loop 1) -> Block 7.
      have hUle : (BitVec.ofNat 64 (pLks.length + 1 + pRks.length)).ule
          (BitVec.ofNat 64 pLks.length + 1#64) = false := by
        rw [← BitVec.ofNat_add, BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : pLks.length + 1 + pRks.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : pLks.length + 1 < 2 ^ 64)]
        exact decide_eq_false (by omega)
      rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hP14 : BitVec.ofNat 64 pLks.length + 14#64 = BitVec.ofNat 64 (pLks.length + 14 + 0) := by
        rw [← BitVec.ofNat_add]
      have hParNeg : 1#64 - BitVec.ofNat 64 (pLks.length + 1 + pRks.length) =
          1#64 - BitVec.ofNat 64 (pLks.length + 1 + 0 + pRps.length) := by
        exact congrArg (1#64 - BitVec.ofNat 64 ·) (by omega)
      rw [hP14, hParNeg]
      have hEdgeSplit :
          ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
            (usizeListBytes pRps ++ staleEdges) =
          (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
             (usizeListBytes pRps) ∗
           ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) +
             BitVec.ofNat 64 (usizeListBytes pRps).length) .full staleEdges) :=
        ptsTo_append (addr := parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)))
          (dq := .full) (by simp [hStaleEdgesLen]; omega)
      let F1 : SepProp :=
        ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) +
          BitVec.ofNat 64 (usizeListBytes pRps).length) .full staleEdges ∗
        ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
          (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
        ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pRks).length) ∗
        ptsTo (leftPtr + 98#64) .full
          (Val.encodeLE MemW.w16 (.int .w16
            (BitVec.truncate 16 (BitVec.ofNat 64 (left.entries.length + 1 + right.entries.length))))) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * left.entries.length)) .full
          (Val.encodeLE MemW.w64 (.int .w64 sep)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (left.entries.length + 1))) .full
          (usizeListBytes (right.entries.map Prod.fst)) ∗
        ptsTo (rightPtr + 8#64) .full (usizeListBytes (right.entries.map Prod.fst)) ∗
        ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 right.entries.length) ∗
        ptsTo (ab 0) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 left.entries.length + 1#64))) ∗
        ptsTo (ab 0 + 8#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 childH))) ∗
        ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (.int .w64 (if isRight then 1#64 else 0#64))) ∗
        ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (.int .w64 sretPtr)) ∗
        ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 edgeIdx))) ∗
        ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (childH + 1)))) ∗
        BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
        ptsToUninit sretPtr 24 ∗ deallocOps.pool b ∗ parData ∗ leftRest ∗ rightRest
      have hLoop1 := btreeMerge_loop1_ok (onExit := onExit)
        deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr memmoveAddr memcpyAddr deallocAddr ab
        (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeMergeTrackingUsize_l2.allocas ab ∗ postFn rets))
        leftPtr rightPtr parentPtr left.entries.length (left.entries.length + 1 + right.entries.length)
        right.entries.length pLks.length F1 pRps pRcs [] []
        (by omega) rfl (by omega) (by simp; omega)
      refine Entails.trans (Q :=
        ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full (usizeListBytes ([] ++ pRps)) ∗
        RustBTreeChildrenAt (V := Unit) deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pLks.length + 1) [] [] ∗
        RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pLks.length + 2 + ([] : List (BitVec 64)).length) pRps pRcs ∗ F1) ?_ ?_
      · rw [hEdgeSplit, List.nil_append, rustBTreeChildrenAt_nil, emp_sepConj, List.length_nil, Nat.add_zero]
        dsimp only [F1, BTreeBalancingCtxHdrAt]
        simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w16]
        ipm enter; ipm frame!
      refine hLoop1 ?_
      rw [List.nil_append, List.nil_append]
      refine Entails.trans ?_ hBlk7
      rw [hEdgeSplit]
      dsimp only [F1, parData, leftRest, rightRest]
      ipm enter; ipm frame!
  dsimp only [liveHdr, activeMem, abSlots]
  prog_steps_block
  cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq]
    rw [zext64_ofNat16 (by omega : left.entries.length < 2 ^ 16)]
    exact hBlk2
  · simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
    prog_steps_block
    rw [zext64_ofNat16 (by omega : left.entries.length < 2 ^ 16),
      zext64_ofNat16 (by omega : right.entries.length < 2 ^ 16)]
    exact hBlk2

/-! ## 5. Core `AbiCallOk` Assembly & Public Exports -/

private theorem btree_merge_tracking_usize_core_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeMergeTrackingUsizeCanonAtom
      (pullPlacementBTree pl btreeMergeTrackingUsizeCanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomLiveVeneersLoaded btreeMergeTrackingUsizeCanonAtom btreeMergeTrackingUsize_hints
      (pullPlacementBTree pl btreeMergeTrackingUsizeCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
        pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b) := by
  by_cases hvalid :
      edgeIdx ≤ (if isRight then right.entries.length else left.entries.length) ∧
      left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY ∧
      pLps.length = pLks.length ∧ pLcs.length = pLks.length ∧
      pRps.length = pRks.length ∧ pRcs.length = pRks.length ∧
      (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
      (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
      childH + 1 < 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64
  · rcases hvalid with ⟨hEdge, hCap, hPLps, hPLcs, hPRps, hPRcs, hLeaf0, hIntPos, hHlt, _, _, _⟩
    have hLinked := btreeMergeLinked memOps deallocOps targets atom hcode hven
      hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
    have hRes := abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 3)
      (abiSpec := btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
        pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b)
      hLinked
      btreeMerge_cc0_eq
      (by simp [btreeMergeStackOf, btreeMergeTrackingUsizeSpec])
      (fun x8 xs =>
        ⌜x8 = sretPtr ∧ xs = [ctxPtr, if isRight then 1#64 else 0#64, BitVec.ofNat 64 edgeIdx]⌝ ∗
        BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
        ptsToUninit sretPtr 24 ∗
        RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr gp gpi
          (pLks ++ (sep, ()) :: pRks)
          (pLps ++ leftPtr :: rightPtr :: pRps)
          (pLcs ++ left :: right :: pRcs) ∗
        deallocOps.pool b)
      (fun _ _ =>
        (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
          pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b).post
          default default)
      (fun rb => by
        dsimp only [btreeMergeTrackingUsizeSpec, aapcs64GprVals]
        refine pure_sepConj_elim_left fun h => ?_
        exact pure_sepConj_intro_left ⟨h.2.2.2.1, by simp [h.1, h.2.1, h.2.2.1]⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (fun x8 xs _ => by
        match xs with
        | [a0, a1, a2] =>
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜x8 = sretPtr ∧ [a0, a1, a2] = [ctxPtr, if isRight then 1#64 else 0#64, BitVec.ofNat 64 edgeIdx]⌝ ∗
            (ctx ∗
             BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
             ptsToUninit sretPtr 24 ∗
             RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               parentPtr gp gpi
               (pLks ++ (sep, ()) :: pRks)
               (pLps ++ leftPtr :: rightPtr :: pRps)
               (pLcs ++ left :: right :: pRcs) ∗
             deallocOps.pool b)) ?_
          refine pure_sepConj_elim_left fun ⟨hx8, hxs⟩ => ?_
          injection hxs with ha0 hxs1
          injection hxs1 with ha1 hxs2
          injection hxs2 with ha2 _
          subst x8; subst a0; subst a1; subst a2
          exact btreeMerge_wp_ok deallocOps
            (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
            (pl.symAddr memOps.memcpySym) (pl.symAddr deallocOps.deallocSym)
            ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
            left sep right childH isRight edgeIdx sretPtr b
            hEdge hCap hPLps hPLcs hPRps hPRcs hLeaf0 hIntPos hHlt)
    have hSym3 :
        (btreeMergeExt deallocOps.pool deallocOps.block deallocOps.deallocStep
          (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
          (pl.symAddr memOps.memcpySym) (pl.symAddr deallocOps.deallocSym)).symAddr 3 =
        pl.atomAddr atom.id := by
      simp [btreeMergeExt, btreeMergeBaseEnv, btreeMergeSymAddr, Arm64EnvCtx.withCallFam_symAddr]
    rw [hSym3] at hRes
    exact hRes
  · -- Precondition pure guard is false: vacuously true.
    refine AbiCallOk.def_iff.mpr fun rb spCap _ _ => ?_
    dsimp only [btreeMergeTrackingUsizeSpec]
    refine Reaches.mono_pre (by
      sep_perm : _ ⊢
        ⌜rb.x0 = ctxPtr ∧
          rb.x1 = (if isRight then 1#64 else 0#64) ∧
          rb.x2 = BitVec.ofNat 64 edgeIdx ∧
          rb.x8 = sretPtr ∧
          edgeIdx ≤ (if isRight then right.entries.length else left.entries.length) ∧
          left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY ∧
          pLps.length = pLks.length ∧ pLcs.length = pLks.length ∧
          pRps.length = pRks.length ∧ pRcs.length = pRks.length ∧
          (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
          (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
          childH + 1 < 2 ^ 64 ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine Reaches.pure_left fun h => False.elim (hvalid h.2.2.2.2)

public section

/-- `AbiCallOk` verification of any concrete `CodeAtom` matching `btreeMergeTrackingUsizeCanonAtom`
    (`BalancingContext<usize, SetValZST>::merge_tracking_child_edge`, `133i`), accepting general
    `AtomVeneersLoaded atom pl`. -/
theorem btree_merge_tracking_usize_atom_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMergeTrackingUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
        pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b) :=
  btree_merge_tracking_usize_core_ok memOps deallocOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeMergeTrackingUsizeAtom hmatch))
    (Entails.trans hven
      (Entails.trans (atomVeneersLoaded_of_isBTreeMergeTrackingUsizeAtom hmatch)
        atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
    ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
    left sep right childH isRight edgeIdx sretPtr b

/-- Veneer-free convenience variant of `btree_merge_tracking_usize_atom_ok`. -/
theorem btree_merge_tracking_usize_atom_ok_no_veneers
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMergeTrackingUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
        pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b) :=
  btree_merge_tracking_usize_core_ok memOps deallocOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeMergeTrackingUsizeAtom hmatch))
    (atomLiveVeneersLoaded_of_isBTreeMergeTrackingUsize_no_veneers ctx hven)
    hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
    ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
    left sep right childH isRight edgeIdx sretPtr b

/-- V2 `FnSpecAt` counterpart of `btree_merge_tracking_usize_atom_ok` against
    `btreeMergeTrackingUsizeCallSpec`. -/
theorem btree_merge_tracking_usize_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMergeTrackingUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64)
    (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMergeTrackingUsizeCallSpec deallocOps ctxPtr parentPtr gp gpi pLks pRks pLps pRps
        pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (btree_merge_tracking_usize_atom_ok memOps deallocOps targets atom hmatch hcode hven
      hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
      ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
      left sep right childH isRight edgeIdx sretPtr b)

end

end VerifiedLibraries.RustStd.Collections
