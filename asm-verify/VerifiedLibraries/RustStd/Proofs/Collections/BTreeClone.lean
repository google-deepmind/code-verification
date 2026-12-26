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
import ProofLib.Arm64.IPM
import VerifiedLibraries.RustStd.Generated.Collections.BTreeCloneSubtreeU16Decomp

/-!
# ProofLib V5 Verification of `BTreeMap::clone::clone_subtree<u16, SetValZST>`

Tier-0 `MidProg` self-recursive verification of Rust 1.98.1's
`alloc::collections::btree::map::clone::clone_subtree<u16, SetValZST>`
(`btreeCloneSubtreeU16CanonAtom`, `178` instructions, `frameSize = 160`, `24`-byte `sret` in `x8`):
- Preserves the borrowed source `RustBTreeNodeAt` unchanged.
- Allocates `node.nodeCount` fresh nodes (`40`-byte leaves and `136`-byte internal nodes) in
  exact runtime order, reparents every cloned child to its new parent and edge index, and
  returns `(newNodePtr, height, node.size)` via `RustBTreeCloneOutAt`.
- Exports placement-generic `AbiCallOk` (`btree_clone_subtree_u16_atom_ok`,
  `btree_clone_subtree_u16_atom_ok_no_veneers`) and V2 `FnSpecAt`
  (`btree_clone_subtree_u16_fnSpecAt`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Generated.Collections.BTreeCloneSubtreeU16Decomp

/-! ## 1. Pure Allocation Budget & Reachability -/

public section

mutual
  /-- Sequence of node allocation sizes (`40` for leaves, `136` for internal nodes) performed
      by `clone_subtree<u16, SetValZST>` in exact runtime order:
      - leaf: `[40]`
      - internal `c0 :: cs`: `c0`'s sizes, then `136` for the internal node, then `cs`'s sizes. -/
  @[expose] def btreeCloneU16Sizes {K V : Type} : BTreeNode K V → List Nat
    | .leaf _ => [40]
    | .internal _ [] => [136]
    | .internal _ (c0 :: cs) => btreeCloneU16Sizes c0 ++ 136 :: btreeCloneU16SizesList cs

  /-- Concatenated allocation-size sequences for a list of child subtrees. -/
  @[expose] def btreeCloneU16SizesList {K V : Type} : List (BTreeNode K V) → List Nat
    | [] => []
    | c :: rest => btreeCloneU16Sizes c ++ btreeCloneU16SizesList rest
end

@[simp] theorem btreeCloneU16Sizes_leaf {K V : Type} (es : List (K × V)) :
    btreeCloneU16Sizes (BTreeNode.leaf es) = [40] := by
  simp [btreeCloneU16Sizes]

@[simp] theorem btreeCloneU16Sizes_internal_cons {K V : Type}
    (es : List (K × V)) (c0 : BTreeNode K V) (cs : List (BTreeNode K V)) :
    btreeCloneU16Sizes (BTreeNode.internal es (c0 :: cs)) =
      btreeCloneU16Sizes c0 ++ 136 :: btreeCloneU16SizesList cs := by
  simp [btreeCloneU16Sizes]

@[simp] theorem btreeCloneU16SizesList_nil {K V : Type} :
    btreeCloneU16SizesList ([] : List (BTreeNode K V)) = [] := by
  simp [btreeCloneU16SizesList]

@[simp] theorem btreeCloneU16SizesList_cons {K V : Type}
    (c : BTreeNode K V) (cs : List (BTreeNode K V)) :
    btreeCloneU16SizesList (c :: cs) = btreeCloneU16Sizes c ++ btreeCloneU16SizesList cs := by
  simp [btreeCloneU16SizesList]

mutual
  theorem btreeCloneU16Sizes_length {K V : Type} :
      ∀ (t : BTreeNode K V), (btreeCloneU16Sizes t).length = t.nodeCount
    | .leaf _ => by simp [btreeCloneU16Sizes]
    | .internal _ [] => by simp [btreeCloneU16Sizes]
    | .internal _ (c0 :: cs) => by
        simp only [btreeCloneU16Sizes, BTreeNode.nodeCount_internal, List.length_append,
          List.length_cons, List.map_cons, List.sum_cons]
        rw [btreeCloneU16Sizes_length c0, btreeCloneU16SizesList_length cs]
        omega

  theorem btreeCloneU16SizesList_length {K V : Type} :
      ∀ (cs : List (BTreeNode K V)), (btreeCloneU16SizesList cs).length = (cs.map BTreeNode.nodeCount).sum
    | [] => by simp [btreeCloneU16SizesList]
    | c :: rest => by
        simp only [btreeCloneU16SizesList, List.length_append, List.map_cons, List.sum_cons]
        rw [btreeCloneU16Sizes_length c, btreeCloneU16SizesList_length rest]
end

mutual
  theorem btreeCloneU16Sizes_mem {K V : Type} :
      ∀ (t : BTreeNode K V) {sz : Nat}, sz ∈ btreeCloneU16Sizes t → sz = 40 ∨ sz = 136
    | .leaf _, sz, h => by simp [btreeCloneU16Sizes] at h; exact Or.inl h
    | .internal _ [], sz, h => by simp [btreeCloneU16Sizes] at h; exact Or.inr h
    | .internal _ (c0 :: cs), sz, h => by
        simp only [btreeCloneU16Sizes, List.mem_append, List.mem_cons] at h
        rcases h with h0 | rfl | hr
        · exact btreeCloneU16Sizes_mem c0 h0
        · exact Or.inr rfl
        · exact btreeCloneU16SizesList_mem cs hr

  theorem btreeCloneU16SizesList_mem {K V : Type} :
      ∀ (cs : List (BTreeNode K V)) {sz : Nat}, sz ∈ btreeCloneU16SizesList cs → sz = 40 ∨ sz = 136
    | [], _, h => by simp [btreeCloneU16SizesList] at h
    | c :: rest, sz, h => by
        simp only [btreeCloneU16SizesList, List.mem_append] at h
        rcases h with hc | hr
        · exact btreeCloneU16Sizes_mem c hc
        · exact btreeCloneU16SizesList_mem rest hr
end

/-- Allocation-sequence budget predicate: every step in `sizes` satisfies `canAlloc` along all
    reachable `allocStep` transitions starting from pool state `b`. -/
@[expose] def BTreeAllocSeqBudget {B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop) :
    List Nat → B → Prop
  | [], _ => True
  | sz :: rest, b => canAlloc b sz ∧ ∀ b', allocStep b sz b' → BTreeAllocSeqBudget canAlloc allocStep rest b'

/-- Exact sequence of `allocStep` transitions matching `sizes`. -/
@[expose] def BTreeAllocSeqReach {B : Type}
    (allocStep : B → Nat → B → Prop) :
    List Nat → B → B → Prop
  | [], b0, b1 => b1 = b0
  | sz :: rest, b0, b1 => ∃ b', allocStep b0 sz b' ∧ BTreeAllocSeqReach allocStep rest b' b1

theorem btreeAllocSeqReach_append {B : Type} {allocStep : B → Nat → B → Prop} :
    ∀ {xs ys : List Nat} {b0 b2 : B},
      BTreeAllocSeqReach allocStep (xs ++ ys) b0 b2 ↔
        ∃ b1, BTreeAllocSeqReach allocStep xs b0 b1 ∧ BTreeAllocSeqReach allocStep ys b1 b2
  | [], _, _, _ => by
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨_, rfl, h⟩; exact h
  | _ :: xs, ys, _, _ => by
      simp only [List.cons_append, BTreeAllocSeqReach]
      constructor
      · rintro ⟨b', hstep, hrest⟩
        obtain ⟨b1, h1, h2⟩ := (btreeAllocSeqReach_append (xs := xs) (ys := ys)).mp hrest
        exact ⟨b1, ⟨b', hstep, h1⟩, h2⟩
      · rintro ⟨b1, ⟨b', hstep, h1⟩, h2⟩
        exact ⟨b', hstep, (btreeAllocSeqReach_append (xs := xs) (ys := ys)).mpr ⟨b1, h1, h2⟩⟩

theorem btreeAllocSeqBudget_append {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop} :
    ∀ {xs ys : List Nat} {b0 : B},
      BTreeAllocSeqBudget canAlloc allocStep (xs ++ ys) b0 ↔
        BTreeAllocSeqBudget canAlloc allocStep xs b0 ∧
        ∀ b1, BTreeAllocSeqReach allocStep xs b0 b1 → BTreeAllocSeqBudget canAlloc allocStep ys b1
  | [], _, _ => by
      simp [BTreeAllocSeqBudget, BTreeAllocSeqReach]
  | _ :: xs, ys, _ => by
      simp only [List.cons_append, BTreeAllocSeqBudget, BTreeAllocSeqReach]
      constructor
      · rintro ⟨hcan, hnext⟩
        refine ⟨⟨hcan, fun b' hs => ((btreeAllocSeqBudget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).1⟩,
          fun b1 ⟨b', hs, hreach⟩ =>
            ((btreeAllocSeqBudget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).2 b1 hreach⟩
      · rintro ⟨⟨hcan, hnext⟩, hafter⟩
        refine ⟨hcan, fun b' hs =>
          (btreeAllocSeqBudget_append (xs := xs) (ys := ys)).mpr
            ⟨hnext b' hs, fun b1 hreach => hafter b1 ⟨b', hs, hreach⟩⟩⟩

/-- Pure allocation budget sufficient for `clone_subtree<u16, SetValZST>` on `node` from pool
    state `b0`. -/
@[expose] def BTreeCloneBudget {B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop)
    (b0 : B) {K V : Type} (node : BTreeNode K V) : Prop :=
  BTreeAllocSeqBudget canAlloc allocStep (btreeCloneU16Sizes node) b0

/-- Pure allocation transition relation witnessed by `clone_subtree<u16, SetValZST>` on `node`
    from initial pool state `b0` to final pool state `b1`. -/
@[expose] def BTreeCloneReach {B : Type}
    (allocStep : B → Nat → B → Prop)
    (b0 : B) {K V : Type} (node : BTreeNode K V) (b1 : B) : Prop :=
  BTreeAllocSeqReach allocStep (btreeCloneU16Sizes node) b0 b1

theorem BTreeCloneReach.toDeallocN {B : Type} {allocStep : B → Nat → B → Prop}
    {b0 b1 : B} {K V : Type} {node : BTreeNode K V}
    (h : BTreeCloneReach allocStep b0 node b1) :
    BTreeDeallocN allocStep node.nodeCount b0 b1 := by
  have hlen : (btreeCloneU16Sizes node).length = node.nodeCount := btreeCloneU16Sizes_length node
  rw [← hlen]
  unfold BTreeCloneReach at h
  generalize btreeCloneU16Sizes node = sizes at h
  induction sizes generalizing b0 with
  | nil => cases h; exact .zero _
  | cons sz rest ih =>
      rcases h with ⟨b', hstep, hrest⟩
      exact .succ hstep (ih hrest)

theorem BTreeCloneReach.toFreeReach {B : Type} {allocStep : B → Nat → B → Prop}
    {b0 b1 : B} {K V : Type} {node : BTreeNode K V}
    (h : BTreeCloneReach allocStep b0 node b1) :
    BTreeFreeReach allocStep b0 b1 :=
  h.toDeallocN.toFreeReach

private theorem btreeAllocSeqBudget_of_nodeInv {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (inv : Nat → B → Prop)
    (hCan : ∀ k b sz, (sz = 40 ∨ sz = 136) → inv (k + 1) b → canAlloc b sz)
    (hStep : ∀ k b sz b', (sz = 40 ∨ sz = 136) → inv (k + 1) b → allocStep b sz b' → inv k b') :
    ∀ (sizes : List Nat) (b : B),
      (∀ sz ∈ sizes, sz = 40 ∨ sz = 136) → inv sizes.length b →
      BTreeAllocSeqBudget canAlloc allocStep sizes b
  | [], _, _, _ => trivial
  | sz :: rest, b, hmem, hinv => by
      have hsz : sz = 40 ∨ sz = 136 := hmem sz List.mem_cons_self
      refine ⟨hCan rest.length b sz hsz hinv, fun b' hs => ?_⟩
      exact btreeAllocSeqBudget_of_nodeInv inv hCan hStep rest b'
        (fun s hs' => hmem s (List.mem_cons_of_mem _ hs'))
        (hStep rest.length b sz b' hsz hinv hs)

/-- Construct `BTreeCloneBudget` from a countdown invariant `inv k b` witnessing room for `k`
    B-tree node allocations (`40` B or `136` B). -/
theorem BTreeCloneBudget.of_nodeInv {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    {K V : Type} {node : BTreeNode K V} {b0 : B}
    (inv : Nat → B → Prop)
    (hCan : ∀ k b sz, (sz = 40 ∨ sz = 136) → inv (k + 1) b → canAlloc b sz)
    (hStep : ∀ k b sz b', (sz = 40 ∨ sz = 136) → inv (k + 1) b → allocStep b sz b' → inv k b')
    (h0 : inv node.nodeCount b0) :
    BTreeCloneBudget canAlloc allocStep b0 node := by
  unfold BTreeCloneBudget
  refine btreeAllocSeqBudget_of_nodeInv inv hCan hStep (btreeCloneU16Sizes node) b0
    (fun sz hsz => btreeCloneU16Sizes_mem node hsz) ?_
  rw [btreeCloneU16Sizes_length]
  exact h0

/-- Construct `BTreeCloneBudget` from a uniform remaining-byte capacity function `rem : B → Nat`
    with `136 * node.nodeCount ≤ rem b0`. -/
theorem BTreeCloneBudget.of_uniform {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    {K V : Type} {node : BTreeNode K V} {b0 : B}
    (rem : B → Nat)
    (hCan : ∀ b sz, (sz = 40 ∨ sz = 136) → sz ≤ rem b → canAlloc b sz)
    (hStep : ∀ b sz b', (sz = 40 ∨ sz = 136) → sz ≤ rem b → allocStep b sz b' →
      rem b - sz ≤ rem b')
    (h0 : 136 * node.nodeCount ≤ rem b0) :
    BTreeCloneBudget canAlloc allocStep b0 node := by
  refine BTreeCloneBudget.of_nodeInv (fun k b => 136 * k ≤ rem b) ?_ ?_ h0
  · intro k b sz hsz hk
    exact hCan b sz hsz (by rcases hsz with rfl | rfl <;> omega)
  · intro k b sz b' hsz hk hs
    have hge : sz ≤ rem b := by rcases hsz with rfl | rfl <;> omega
    have hrem := hStep b sz b' hsz hge hs
    rcases hsz with rfl | rfl <;> omega

/-- Construct `BTreeCloneBudget` when `canAlloc` holds unconditionally for `40` B and `136` B. -/
theorem BTreeCloneBudget.of_always {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    {K V : Type} {node : BTreeNode K V} {b0 : B}
    (hAlways : ∀ b sz, (sz = 40 ∨ sz = 136) → canAlloc b sz) :
    BTreeCloneBudget canAlloc allocStep b0 node :=
  BTreeCloneBudget.of_nodeInv (fun _ _ => True)
    (fun _ b sz hsz _ => hAlways b sz hsz)
    (fun _ _ _ _ _ _ _ => trivial)
    trivial

/-- Transparent uniform-height invariant for `BTreeNode`: leaves sit at height `0`, and every
    child of an internal node at height `h + 1` sits at height `h`. -/
@[expose] def BTreeUniformHeight {K V : Type} : Nat → BTreeNode K V → Prop
  | 0, .leaf _ => True
  | 0, .internal _ _ => False
  | _ + 1, .leaf _ => False
  | h + 1, .internal _ cs => ∀ c ∈ cs, BTreeUniformHeight h c

theorem BTreeUniformHeight.toBTreeHeightWf {K V : Type} :
    ∀ {h : Nat} {t : BTreeNode K V}, BTreeUniformHeight h t → BTreeHeightWf h t
  | 0, .leaf es, _ => btreeHeightWf_leaf es
  | 0, .internal _ _, hh => False.elim hh
  | _ + 1, .leaf _, hh => False.elim hh
  | h + 1, .internal es cs, hh =>
      (btreeHeightWf_internal_iff h es cs).mpr fun c hc => (hh c hc).toBTreeHeightWf

/-- Exact stack requirement of `clone_subtree<u16, SetValZST>` at subtree height `h`. -/
@[expose] def btreeCloneSubtreeU16StackNeed (h allocStackNeed : Nat) : Nat :=
  160 * (h + 1) + allocStackNeed

/-! ## 2. Public `AbiSpec` and V2 `CallSpec` -/

/-- `AbiSpec` for `BTreeMap::clone::clone_subtree<u16, SetValZST>(x0 = nodePtr, x1 = height,
    x8 = outPtr)` (`178` insns, `24`-byte `sret` in `x8`).

    Preserves the source `RustBTreeNodeAt` unchanged, allocates `node.nodeCount` fresh nodes
    using `allocOps`, constructs an identical owned `RustBTreeNodeAt` rooted at `(newNodePtr,
    0#64, none)`, and writes `(newNodePtr, h, node.size)` to `outPtr`. -/
@[expose] def btreeCloneSubtreeU16Spec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (node : BTreeNode (BitVec 16) Unit)
    (outPtr : BitVec 64) (b0 : B) : AbiSpec where
  stackNeed := btreeCloneSubtreeU16StackNeed h allocOps.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = nodePtr ∧ rb.x1 = BitVec.ofNat 64 h ∧ rb.x8 = outPtr ∧
      BTreeUniformHeight h node ∧ h < 2 ^ 64 ∧
      BTreeCloneBudget allocOps.canAlloc allocOps.allocStep b0 node⌝ ∗
    RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? node ∗
    ptsToUninit outPtr 24 ∗
    allocOps.pool b0
  post := fun _ _ =>
    RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? node ∗
    ∃ₛ (newNodePtr : BitVec 64) (b1 : B),
      ⌜BTreeCloneReach allocOps.allocStep b0 node b1⌝ ∗
      RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        newNodePtr 0#64 none node ∗
      RustBTreeCloneOutAt outPtr newNodePtr h node.size ∗
      allocOps.pool b1

#derive_abi_frames btreeCloneSubtreeU16Spec

/-- V2 `CallSpec` (`CallSig.sret 2`: `x8 = outPtr`, `x0 = nodePtr`, `x1 = height`) counterpart of
    `btreeCloneSubtreeU16Spec`. -/
@[expose] def btreeCloneSubtreeU16CallSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (node : BTreeNode (BitVec 16) Unit)
    (outPtr : BitVec 64) (b0 : B) : CallSpec :=
  CallSpec.sret2 (btreeCloneSubtreeU16StackNeed h allocOps.allocStackNeed)
    (pre := fun x8 x0 x1 =>
      ⌜x0 = nodePtr ∧ x1 = BitVec.ofNat 64 h ∧ x8 = outPtr ∧
        BTreeUniformHeight h node ∧ h < 2 ^ 64 ∧
        BTreeCloneBudget allocOps.canAlloc allocOps.allocStep b0 node⌝ ∗
      RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr parentPtr parentIdx? node ∗
      ptsToUninit outPtr 24 ∗
      allocOps.pool b0)
    (post := fun _ _ _ =>
      RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr parentPtr parentIdx? node ∗
      ∃ₛ (newNodePtr : BitVec 64) (b1 : B),
        ⌜BTreeCloneReach allocOps.allocStep b0 node b1⌝ ∗
        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          newNodePtr 0#64 none node ∗
        RustBTreeCloneOutAt outPtr newNodePtr h node.size ∗
        allocOps.pool b1)

end

/-! ## 3. Private Spatial & Pure Helpers -/

private theorem ptsToUninit_136_split_u16Internal (nodePtr : BitVec 64) :
    ptsToUninit nodePtr 136 =
      (ptsToUninit nodePtr 8 ∗
       ptsToUninit (nodePtr + 8#64) 2 ∗
       ptsToUninit (nodePtr + 10#64) 2 ∗
       ptsToUninit (nodePtr + 12#64) 22 ∗
       ptsToUninit (nodePtr + 34#64) 6 ∗
       ptsToUninit (nodePtr + 40#64) 96) := by
  have h1 := ptsToUninit_split nodePtr 40 96 (by decide)
  rw [h1, ptsToUninit_40_split_u16Leaf]
  apply Entails.antisymm <;> sep_perm

private theorem ptsToUninit_split2 (p : BitVec 64) (k : Nat) (hk : 2 * (k + 1) ≤ 2 ^ 64) :
    ptsToUninit p (2 * (k + 1)) =
      (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) (2 * k)) := by
  have h := ptsToUninit_split p 2 (2 * k) (by omega)
  simpa [Nat.mul_succ, Nat.add_comm] using h

private theorem ptsToUninit_split8 (p : BitVec 64) (k : Nat) (hk : 8 * (k + 1) ≤ 2 ^ 64) :
    ptsToUninit p (8 * (k + 1)) =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) (8 * k)) := by
  have h := ptsToUninit_split p 8 (8 * k) (by omega)
  simpa [Nat.mul_succ, Nat.add_comm] using h

private theorem ptsToUninit_merge24_at40 (a : BitVec 64) :
    (ptsToUninit (a + 40#64) 8 ∗ ptsToUninit (a + 48#64) 8 ∗ ptsToUninit (a + 56#64) 8) ⊢
      ptsToUninit (a + 40#64) 24 := by
  have h1 := ptsToUninit_split (a + 40#64) 8 16 (by decide)
  have h2 := ptsToUninit_split (a + 40#64 + 8#64) 8 8 (by decide)
  have h48 : a + 40#64 + 8#64 = a + 48#64 := by bv_omega
  have h56 : a + 48#64 + 8#64 = a + 56#64 := by bv_omega
  rw [h1, h2, h48, h56]
  sep_perm

private theorem ptsTo_u16ListBytes_snoc (base : BitVec 64) (ks : List (BitVec 16))
    (k : BitVec 16) (hw : 2 * ks.length + 2 ≤ 2 ^ 64) :
    (ptsTo base .full (u16ListBytes ks) ∗
     ptsToU16 (base + BitVec.ofNat 64 (2 * ks.length)) .full k) ⊢
      ptsTo base .full (u16ListBytes (ks ++ [k])) := by
  rw [u16ListBytes_append,
    ptsTo_append (addr := base) (dq := .full) (by simp; omega)]
  simp only [u16ListBytes_length, u16ListBytes_cons, u16ListBytes_nil, List.append_nil]
  exact Entails.rfl

private theorem ptsTo_usizeListBytes_snoc (base : BitVec 64) (ps : List (BitVec 64))
    (p : BitVec 64) (hw : 8 * ps.length + 8 ≤ 2 ^ 64) :
    (ptsTo base .full (usizeListBytes ps) ∗
     ptsToU64 (base + BitVec.ofNat 64 (8 * ps.length)) .full p) ⊢
      ptsTo base .full (usizeListBytes (ps ++ [p])) := by
  rw [usizeListBytes_append,
    ptsTo_append (addr := base) (dq := .full) (by simp; omega)]
  simp only [usizeListBytes_length, usizeListBytes_cons, usizeListBytes_nil, List.append_nil]
  exact Entails.rfl

private theorem ptsTo_u64_pair_eq_leBytes128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (Arm64.leBytes128 (b ++ a)) := by
  unfold ptsToU64
  rw [leBytes128_append64, ptsTo_append (addr := p) (dq := .full) (by simp)]
  simp

private theorem rustBTreeChildrenAt_snoc {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (parentPtr : BitVec 64) (ps : List (BitVec 64)) (cs : List (BTreeNode K V))
    (p : BitVec 64) (c : BTreeNode K V) (hlen : ps.length = cs.length) :
    (RustBTreeChildrenAt block L keyRep valRep parentPtr 0 ps cs ∗
     RustBTreeNodeAt block L keyRep valRep p parentPtr (some ps.length) c) ⊢
      RustBTreeChildrenAt block L keyRep valRep parentPtr 0 (ps ++ [p]) (cs ++ [c]) := by
  rw [rustBTreeChildrenAt_append block L keyRep valRep parentPtr 0 ps [p] cs [c] hlen,
    Nat.zero_add, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil, sepConj_emp]
  exact Entails.rfl

/-- Node body without the 10-byte `(parent, parent_idx)` header, allowing uniform reparenting
    of freshly cloned leaf or internal child subtrees without height case-splits. -/
private def RustBTreeNodeBodyU16 (block : BitVec 64 → Nat → SepProp) (nodePtr : BitVec 64) :
    BTreeNode (BitVec 16) Unit → SepProp
  | .leaf entries =>
      ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
        nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
      block nodePtr 40 ∗
      ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 entries.length) ∗
      ptsToUninit (nodePtr + 34#64) 6 ∗
      ptsTo (nodePtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * entries.length))
        (2 * (BTREE_CAPACITY - entries.length))
  | .internal entries children =>
      ∃ₛ childPtrs : List (BitVec 64),
        ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
          nodePtr.toNat + 136 ≤ 2 ^ 64 ∧
          nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
        block nodePtr 136 ∗
        ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 entries.length) ∗
        ptsToUninit (nodePtr + 34#64) 6 ∗
        ptsTo (nodePtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * entries.length))
          (2 * (BTREE_CAPACITY - entries.length)) ∗
        ptsTo (nodePtr + 40#64) .full (usizeListBytes childPtrs) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * childPtrs.length))
          (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
        RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          nodePtr 0 childPtrs children

private theorem rustBTreeNodeAt_u16_split_root_hdr (block : BitVec 64 → Nat → SepProp)
    (nodePtr : BitVec 64) (t : BTreeNode (BitVec 16) Unit) :
    RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr 0#64 none t ⊢
      (ptsToU64 nodePtr .full 0#64 ∗ ptsToUninit (nodePtr + 8#64) 2 ∗
       RustBTreeNodeBodyU16 block nodePtr t) := by
  cases t with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
      dsimp only [RustBTreeNodeBodyU16]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun h => ?_
      refine Entails.trans (pure_sepConj_intro_left h Entails.rfl) ?_
      sep_perm
  | internal entries children =>
      rw [rustBTreeNodeAt_internal_eq]
      refine sepExists_elim fun childPtrs => ?_
      rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
      dsimp only [RustBTreeNodeBodyU16]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨h4, h5, h6, h7⟩ => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 nodePtr .full 0#64 ∗ ptsToUninit (nodePtr + 8#64) 2 ∗ _) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ childPtrs)
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ ?_
      sep_perm

private theorem rustBTreeNodeAt_u16_join_child_hdr (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (idx : Nat) (t : BTreeNode (BitVec 16) Unit) :
    (ptsToU64 nodePtr .full parentPtr ∗
     ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
     RustBTreeNodeBodyU16 block nodePtr t) ⊢
      RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr parentPtr (some idx) t := by
  cases t with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
      dsimp only [RustBTreeNodeBodyU16]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun h => ?_
      refine Entails.trans (pure_sepConj_intro_left h Entails.rfl) ?_
      sep_perm
  | internal entries children =>
      rw [rustBTreeNodeAt_internal_eq]
      dsimp only [RustBTreeNodeBodyU16]
      ipm enter as [hPar, hIdx, ⟨childPtrs, pure hPure, hBlk, hLen, hPad, hKs, hKUn, hEs, hEUn, hCh⟩]
      ipm goal exists childPtrs
      rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
      ipm frame!
      exact ⟨hPure.2.2.2.1, hPure.2.2.2.2.1, by omega, hPure.2.2.2.2.2.2⟩

/-! ## 4. Depth-Indexed `MidProg`, External Env, & `Arm64ProgLinkedDepth` -/

private def cloneStackOf (allocStack d : Nat) : SymId → Nat
  | 0 => 160 * d + allocStack
  | 1 => 0
  | 2 => allocStack
  | _ => 0

private def cloneSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr btreeCloneSubtreeU16CanonAtom.id
  | 1 => pl.symAddr btreeSymNoAllocShim
  | 2 => pl.symAddr btreeSymAlloc
  | _ => 0#64

private def cloneExtCalls {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) : SymId → CallConvId → V4CallSpec SepProp → Prop
  | 1, 1, spec =>
      spec = V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec
  | 2, 2, spec =>
      ∃ (b : B) (req : Nat), allocOps.canAlloc b req ∧
        spec = V4CallSpec.ofCallSpecExact 2 2 1
          (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc
            allocOps.allocStep b req allocOps.allocStackNeed)
  | _, _, _ => False

private def cloneExt {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) : Arm64EnvCtx where
  symAddr := cloneSymAddr pl
  calls := cloneExtCalls allocOps
  callsInd := fun _ _ _ => False
  callConvs := btreeCloneSubtreeU16_ccTable

private def cloneProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := btreeCloneSubtreeU16_l2, cc := 0 }

private theorem clone_callees_eq :
    btreeCloneSubtreeU16_hints.callees =
      [{ sym := 0, target := .atom btreeCloneSubtreeU16CanonId 0, addend := 0,
         ccId := 0, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 1, target := .sym btreeSymNoAllocShim false, addend := 0,
         ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
       { sym := 2, target := .sym btreeSymAlloc false, addend := 0,
         ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] }] := rfl

private theorem clone_cc0_eq :
    btreeCloneSubtreeU16_ccTable.lookup 0 = some (aapcs64Sret 2) := rfl

private theorem clone_cc1_eq :
    btreeCloneSubtreeU16_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := rfl

private theorem clone_cc2_eq :
    btreeCloneSubtreeU16_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := rfl

private theorem clone_cc_eq_sret2 :
    btreeCloneSubtreeU16_cc = aapcs64Sret 2 := rfl

private theorem clone_linked {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (hCode : ctx ⊢ CodeAtomLoaded btreeCloneSubtreeU16CanonAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded btreeCloneSubtreeU16CanonAtom btreeCloneSubtreeU16_hints pl)
    (hAllocCtx : ctx ⊢ allocOps.Ctx)
    (hNoAlloc : pl.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (hAlloc : pl.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym) :
    Arm64ProgLinkedDepth onExit ctx cloneProg (cloneExt allocOps)
      (cloneStackOf allocOps.allocStackNeed) .sysv := by
  refine arm64ProgLinkedDepth_single (sym := 0) (ccId := 0) (cc := btreeCloneSubtreeU16_cc)
    (fn := btreeCloneSubtreeU16_l2) ?_ rfl ?_
  · intro d s cId c sig sp hCall hLk hSig
    match s, cId with
    | 1, 1 =>
        subst hCall
        change btreeCloneSubtreeU16_ccTable.lookup 1 = some c at hLk
        rw [clone_cc1_eq] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 0 0 0 .sysv := by
          change callConvToCallSig? (aapcs64CallConv 0 0 0 0 false) 0 .sysv = some sig at hSig
          have h : callConvToCallSig? (aapcs64CallConv 0 0 0 0 false) 0 .sysv =
              some (CallSig.c 0 0 0 .sysv) := rfl
          rw [h] at hSig; cases hSig; rfl
        subst hSigEq
        have hFn : ctx ⊢ FnSpecAt onExit (pl.symAddr allocOps.noAllocSym) btreeNoAllocShimCallSpec :=
          Entails.trans hAllocCtx allocOps.no_alloc_shim_fnSpecAt
        simpa [cloneExt, cloneSymAddr, hNoAlloc] using
          fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) hFn
    | 2, 2 =>
        rcases hCall with ⟨b, req, hcan, rfl⟩
        change btreeCloneSubtreeU16_ccTable.lookup 2 = some c at hLk
        rw [clone_cc2_eq] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 2 1 allocOps.allocStackNeed .sysv := by
          change callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) allocOps.allocStackNeed .sysv =
            some sig at hSig
          have h : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) allocOps.allocStackNeed .sysv =
              some (CallSig.c 2 1 allocOps.allocStackNeed .sysv) := rfl
          rw [h] at hSig; cases hSig; rfl
        subst hSigEq
        have hFn : ctx ⊢ FnSpecAt onExit (pl.symAddr allocOps.allocSym)
            (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc
              allocOps.allocStep b req allocOps.allocStackNeed) :=
          Entails.trans hAllocCtx (allocOps.rust_alloc_fnSpecAt b req hcan)
        simpa [cloneExt, cloneSymAddr, hAlloc] using
          fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) hFn
    | 0, _ | 1, 0 | 1, _ + 2 | 2, 0 | 2, 1 | 2, _ + 3 | _ + 3, _ => cases hCall
  · intro d envCtx hSym hInd hConv hEnv
    have hStackEq :
        btreeCloneSubtreeU16_hints.frameSize + (160 * d + allocOps.allocStackNeed) =
          cloneStackOf allocOps.allocStackNeed (d + 1) 0 := by
      change 160 + (160 * d + allocOps.allocStackNeed) =
        160 * (d + 1) + allocOps.allocStackNeed
      omega
    rw [← hStackEq]
    have hL2 :=
      btreeCloneSubtreeU16_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        (160 * d + allocOps.allocStackNeed)
        (fun desc => cloneStackOf allocOps.allocStackNeed d desc.sym)
        hCode hVen
        (by
          intro desc hmem
          rw [clone_callees_eq] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact Nat.le_refl _
          · dsimp only [cloneStackOf]; exact Nat.zero_le _
          · dsimp only [cloneStackOf]; exact Nat.le_add_left _ _)
        (by
          intro desc calleeCc sig spec hmem hLk hSig hCall
          rw [clone_callees_eq] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · refine ⟨rfl, ?_⟩
            have hid : btreeCloneSubtreeU16CanonAtom.id = btreeCloneSubtreeU16CanonId := rfl
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, cloneExt, cloneSymAddr,
              hid] using
              hEnv 0 0 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, cloneExt, cloneSymAddr] using
              hEnv 1 1 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, cloneExt, cloneSymAddr] using
              hEnv 2 2 calleeCc sig spec hLk hSig hCall)
    simpa [cloneExt, cloneSymAddr] using hL2.forget

/-! ## 5. Tier-0 `MidProg` Proofs -/

private theorem ptsTo_u16_cons (p : BitVec 64) (k : BitVec 16) (ks : List (BitVec 16))
    (hw : 2 + 2 * ks.length ≤ 2 ^ 64) :
    ptsTo p .full (u16ListBytes (k :: ks)) =
      (ptsToU16 p .full k ∗ ptsTo (p + 2#64) .full (u16ListBytes ks)) := by
  rw [u16ListBytes_cons, ptsTo_append (addr := p) (dq := .full) (by simp; omega)]
  simp [ptsToU16]

private theorem ptsTo_usize_cons (p : BitVec 64) (x : BitVec 64) (xs : List (BitVec 64))
    (hw : 8 + 8 * xs.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (x :: xs)) =
      (ptsToU64 p .full x ∗ ptsTo (p + 8#64) .full (usizeListBytes xs)) := by
  rw [usizeListBytes_cons, ptsTo_append (addr := p) (dq := .full) (by simp; omega)]
  simp [ptsToU64]

private theorem bv64_ne_zero_of_lt {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]
  intro heq
  have htn := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at htn
  rw [Nat.mod_eq_of_lt hlt] at htn
  omega

private theorem bv32_eq_ofNat_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 32 a == BitVec.ofNat 32 b) = true) ↔ a = b := by
  simp only [beq_iff_eq]
  constructor
  · intro h
    have htn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn
    exact htn
  · intro h; subst h; rfl

private theorem bv16_zext64_ofNat {n : Nat} (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv64_trunc16_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem bv64_trunc32_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem rustBTreeNodeAt_leaf_u16_open (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 16 × Unit)) :
    RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? (.leaf entries) =
    (block nodePtr 40 ∗
     ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
       nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
     (ptsToU64 nodePtr .full parentPtr ∗
      (match parentIdx? with
       | none => ptsToUninit (nodePtr + 8#64) 2
       | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
      ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 entries.length) ∗
      ptsToUninit (nodePtr + 34#64) 6) ∗
     ptsTo (nodePtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * entries.length))
       (2 * (BTREE_CAPACITY - entries.length))) := by
  rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
  rfl

private theorem rustBTreeNodeAt_internal_u16_open (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 16 × Unit)) (children : List (BTreeNode (BitVec 16) Unit)) :
    RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? (.internal entries children) =
    ∃ₛ childPtrs : List (BitVec 64),
      ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
        nodePtr.toNat + 136 ≤ 2 ^ 64⌝ ∗
      block nodePtr 136 ∗
      (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
        nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
       (ptsToU64 nodePtr .full parentPtr ∗
        (match parentIdx? with
         | none => ptsToUninit (nodePtr + 8#64) 2
         | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
        ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 entries.length) ∗
        ptsToUninit (nodePtr + 34#64) 6) ∗
       ptsTo (nodePtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * entries.length))
         (2 * (BTREE_CAPACITY - entries.length))) ∗
      ptsTo (nodePtr + 40#64) .full (usizeListBytes childPtrs) ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * childPtrs.length))
        (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
      RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr 0 childPtrs children := by
  rw [rustBTreeNodeAt_internal_eq]
  congr 1; funext cps
  rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
  rfl

private theorem bv16_zext32_ofNat {n : Nat} (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

private theorem rustBTreeCloneOutAt_open (sretPtr newNodePtr : BitVec 64)
    (height size : Nat) :
    RustBTreeCloneOutAt sretPtr newNodePtr height size =
      (⌜newNodePtr ≠ 0#64⌝ ∗
       ptsToU64 sretPtr .full newNodePtr ∗
       ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 height) ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 size)) := rfl

private theorem bv64_leaf_len_csel {n : Nat} (h1 : 1 ≤ n) (h11 : n ≤ 11) :
    ((if ((BitVec.ofNat 64 n - 1#64).ult 11#64) = true
      then BitVec.ofNat 64 n - 1#64 else 11#64) + 1#64) = BitVec.ofNat 64 n := by
  have hlt : (BitVec.ofNat 64 n - 1#64).ult 11#64 = true := by
    simp only [BitVec.ult, decide_eq_true_eq]
    have hsub : (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
      rw [BitVec.toNat_sub]; simp [BitVec.toNat_ofNat]; omega
    rw [hsub]; simp; omega
  simp only [hlt, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem ptsTo_u16_cons_off (base : BitVec 64) (off : Nat) (k : BitVec 16)
    (ks : List (BitVec 16)) (hw : 2 + 2 * ks.length ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 off) .full (u16ListBytes (k :: ks)) =
      (ptsToU16 (base + BitVec.ofNat 64 off) .full k ∗
       ptsTo (base + BitVec.ofNat 64 (off + 2)) .full (u16ListBytes ks)) := by
  rw [ptsTo_u16_cons _ k ks hw, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsToUninit_split2_off (base : BitVec 64) (off k : Nat)
    (hk : 2 * (k + 1) ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) (2 * (k + 1)) =
      (ptsToUninit (base + BitVec.ofNat 64 off) 2 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 2)) (2 * k)) := by
  rw [ptsToUninit_split2 _ k hk, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv32_ne_ofNat_of_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = false := by
  simp only [beq_eq_false_iff_ne]
  intro h; exact hne ((bv32_eq_ofNat_iff ha hb).mp (beq_iff_eq.mpr h))

local macro "leaf_done" hF:ident es:term : tactic => `(tactic| (
  ipm exit
  refine Entails.trans ?_ ($hF $es rfl)
  ipm enter
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    BTREE_CAPACITY, BTREE_B, Val.encodeLE, Val.asInt]
  repeat rw [ptsTo_u16_cons _ _ _ (by simp)]
  simp only [u16ListBytes_nil, ptsTo_nil, sepConj_emp, BitVec.add_assoc,
    show (12#64 : BitVec 64) + 2#64 = 14#64 from rfl,
    show (14#64 : BitVec 64) + 2#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 2#64 = 18#64 from rfl,
    show (18#64 : BitVec 64) + 2#64 = 20#64 from rfl,
    show (20#64 : BitVec 64) + 2#64 = 22#64 from rfl,
    show (22#64 : BitVec 64) + 2#64 = 24#64 from rfl,
    show (24#64 : BitVec 64) + 2#64 = 26#64 from rfl,
    show (26#64 : BitVec 64) + 2#64 = 28#64 from rfl,
    show (28#64 : BitVec 64) + 2#64 = 30#64 from rfl,
    show (30#64 : BitVec 64) + 2#64 = 32#64 from rfl]
  unfold ptsToU16 ptsToU64
  ipm frame!))

private theorem clone_internal_finish_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg}
    (allocOps : BTreeAllocOps B onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    {h' : Nat} {ab : AllocaId → BitVec 64}
    {nodePtr parentPtr outPtr newNode : BitVec 64} {parentIdx? : Option Nat}
    {entries : List (BitVec 16 × Unit)} {children : List (BTreeNode (BitVec 16) Unit)}
    {b0 bFinal : B} {P8 : SepProp}
    (hnew_nz : newNode ≠ 0#64)
    (hreach : BTreeCloneReach allocOps.allocStep b0 (.internal entries children) bFinal)
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64)
    (hP8 : P8 ⊢ |==> ptsToUninit (ab 0 + 8#64) 8) :
    (RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr parentPtr parentIdx? (.internal entries children) ∗
      RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        newNode 0#64 none (.internal entries children) ∗
      ptsToUninit outPtr 24 ∗
      allocOps.pool bFinal ∗
      ptsToUninit (ab 0) 8 ∗
      P8 ∗
      ptsToU64 (ab 0 + 16#64) .full newNode ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (h' + 1)) ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 (BTreeNode.internal entries children).size) ∗
      ptsToUninit (ab 0 + 40#64) 24) ⊢
      let Q : List Val → SepProp := fun rets =>
        |==> (midAllocaRes arm64V4Arch.logic btreeCloneSubtreeU16_l2.allocas ab ∗
          (⌜rets = []⌝ ∗
           RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
             nodePtr parentPtr parentIdx? (.internal entries children) ∗
           ∃ₛ (newNodePtr : BitVec 64) (b1 : B),
             ⌜BTreeCloneReach allocOps.allocStep b0 (.internal entries children) b1⌝ ∗
             RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
               newNodePtr 0#64 none (.internal entries children) ∗
             RustBTreeCloneOutAt outPtr newNodePtr (h' + 1)
               (BTreeNode.internal entries children).size ∗
             allocOps.pool b1))
      wpBlockTerm (progArchN arm64V4Arch .erased cloneProg (cloneExt allocOps) cfg
        (fun o _ => onExit o) (h' + 1)) .erased (cloneExt allocOps) cfg btreeCloneSubtreeU16_l2 ab
        Q Q (fun o _ => onExit o)
        14 [.int .w64 outPtr] := by
  have hout : ptsToUninit outPtr 24 =
      (ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 8) :=
    ptsToUninit_split outPtr 16 8 (by decide)
  have h128 : (ptsToU64 (ab 0 + 16#64) .full newNode ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (h' + 1))) =
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes128 ((BitVec.ofNat 64 (h' + 1)) ++ newNode)) := by
    simpa [BitVec.add_assoc] using ptsTo_u64_pair_eq_leBytes128 (ab 0 + 16#64) newNode (BitVec.ofNat 64 (h' + 1))
  refine Entails.trans (by
    rw [hout]
    sep_perm : _ ⊢
      RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr parentPtr parentIdx? (.internal entries children) ∗
      RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        newNode 0#64 none (.internal entries children) ∗
      ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 8 ∗
      allocOps.pool bFinal ∗
      ptsToUninit (ab 0) 8 ∗ P8 ∗
      (ptsToU64 (ab 0 + 16#64) .full newNode ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (h' + 1))) ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 (BTreeNode.internal entries children).size) ∗
      ptsToUninit (ab 0 + 40#64) 24) ?_
  rw [h128]
  prog_steps
  -- Reclaim `P8` and `ab 0` (goal is `|==> ...` at `ret`)
  ipm enter
  ipm update hA8Un by hP8
  ipm exit
  have hRec16 : ptsTo (ab 0 + 16#64) .full
      (Arm64.leBytes128 ((BitVec.ofNat 64 (h' + 1)) ++ newNode)) ⊢
      |==> ptsToUninit (ab 0 + 16#64) 16 := by
    simpa using ptsTo_uninit_of_full (ab 0 + 16#64)
      (Arm64.leBytes128 ((BitVec.ofNat 64 (h' + 1)) ++ newNode))
  prog_reclaim
  ipm enter
  ipm frame!
  ipm goal exists newNode
  ipm goal exists bFinal
  unfold RustBTreeCloneOutAt
  simp only [Val.encodeLE]
  rw [← ptsTo_u64_pair_eq_leBytes128 outPtr newNode (BitVec.ofNat 64 (h' + 1))]
  unfold ptsToU64
  ipm frame!

private theorem clone_leaf_finish_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg}
    (allocOps : BTreeAllocOps B onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    {ab : AllocaId → BitVec 64}
    {nodePtr parentPtr outPtr newPtr : BitVec 64} {parentIdx? : Option Nat}
    {entries : List (BitVec 16 × Unit)} {b0 b1 : B}
    (hlen : entries.length ≤ BTREE_CAPACITY)
    (hnew_nz : newPtr ≠ 0#64) (hnew_al : newPtr.toNat % 8 = 0)
    (hnew_w : newPtr.toNat + 40 ≤ 2 ^ 64)
    (hstep : allocOps.allocStep b0 40 b1)
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64) :
    (RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr parentPtr parentIdx? (.leaf entries) ∗
      allocOps.block newPtr 40 ∗
      ptsToU64 newPtr .full 0#64 ∗
      ptsToUninit (newPtr + 8#64) 2 ∗
      ptsToUninit (newPtr + 10#64) 2 ∗
      ptsTo (newPtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (12 + 2 * entries.length))
        (2 * (BTREE_CAPACITY - entries.length)) ∗
      ptsToUninit (newPtr + 34#64) 6 ∗
      ptsToUninit outPtr 24 ∗
      allocOps.pool b1 ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToUninit (ab 0 + 16#64) 24 ∗ ptsToUninit (ab 0 + 40#64) 24) ⊢
      let Q : List Val → SepProp := fun rets =>
        |==> (midAllocaRes arm64V4Arch.logic btreeCloneSubtreeU16_l2.allocas ab ∗
          (⌜rets = []⌝ ∗
           RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
             nodePtr parentPtr parentIdx? (.leaf entries) ∗
           ∃ₛ (newNodePtr : BitVec 64) (b' : B),
             ⌜BTreeCloneReach allocOps.allocStep b0 (.leaf entries) b'⌝ ∗
             RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
               newNodePtr 0#64 none (.leaf entries) ∗
             RustBTreeCloneOutAt outPtr newNodePtr 0 (BTreeNode.leaf entries).size ∗
             allocOps.pool b'))
      wpBlockTerm (progArchN arm64V4Arch .erased cloneProg (cloneExt allocOps) cfg
        (fun o _ => onExit o) 0) .erased (cloneExt allocOps) cfg btreeCloneSubtreeU16_l2 ab
        Q Q (fun o _ => onExit o)
        29 [.int .w64 newPtr, .int .w64 (BitVec.ofNat 64 entries.length),
            .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 entries.length)] := by
  have hout : ptsToUninit outPtr 24 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    have h1 := ptsToUninit_split outPtr 8 16 (by decide)
    have h2 := ptsToUninit_split (outPtr + 8#64) 8 8 (by decide)
    rw [h1, h2, BitVec.add_assoc]; rfl
  rw [hout]
  prog_steps
  prog_reclaim
  simp only [Val.encodeLE, bv64_trunc16_ofNat]
  ipm enter
  ipm frame!
  ipm goal exists newPtr
  ipm goal exists b1
  rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq,
    BTreeNode.size_leaf]
  unfold RustBTreeCloneOutAt ptsToU64 ptsToU16
  ipm frame!
  exact ⟨b1, hstep, rfl⟩

/-- Leaf branch (`h = 0`, blocks `15..30`) for `clone_subtree<u16, SetValZST>`. -/
private theorem clone_leaf_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg}
    (allocOps : BTreeAllocOps B onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr outPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 16 × Unit)) (b0 : B)
    (hbud : BTreeCloneBudget allocOps.canAlloc allocOps.allocStep b0 (.leaf entries)) :
    (RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr parentPtr parentIdx? (.leaf entries) ∗
      ptsToUninit outPtr 24 ∗
      allocOps.pool b0) ⊢
      wpProgCallN arm64V4Arch .erased cloneProg (cloneExt allocOps) cfg (fun o _ => onExit o)
        1 0 0 [.int .w64 nodePtr, .int .w64 0#64, .int .w64 outPtr]
        (fun rets =>
          ⌜rets = []⌝ ∗
          RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
            nodePtr parentPtr parentIdx? (.leaf entries) ∗
          ∃ₛ (newNodePtr : BitVec 64) (b1 : B),
            ⌜BTreeCloneReach allocOps.allocStep b0 (.leaf entries) b1⌝ ∗
            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              newNodePtr 0#64 none (.leaf entries) ∗
            RustBTreeCloneOutAt outPtr newNodePtr 0 (BTreeNode.leaf entries).size ∗
            allocOps.pool b1) := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8, 24, 24]
  prog_steps_block
  prog_steps_block
  have hShim : (cloneExt allocOps).calls 1 1
      (V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec) := rfl
  prog_ext_call! hShim => _
  prog_steps_block
  have hCan40 : allocOps.canAlloc b0 40 := by
    simpa [BTreeCloneBudget, BTreeAllocSeqBudget] using hbud.1
  have hAlloc40 : (cloneExt allocOps).calls 2 2
      (V4CallSpec.ofCallSpecExact 2 2 1
        (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc
          allocOps.allocStep b0 40 allocOps.allocStackNeed)) :=
    ⟨b0, 40, hCan40, rfl⟩
  prog_ext_call! hAlloc40 => newPtr
  simp only [CallSpec.a64, List.map, CallSpec.listGetD, AbiVal.as64]
  ipm enter as [⟨b1, pure hvs, hNBlk, hNUn, hPool⟩, hE1,
    [hSrc, hOut], pure hab, [hA0, hA8, hA16, hA40], hE2]
  rcases hvs with ⟨hval, hstep⟩
  have ⟨hnew_nz, hnew_al, _, hnew_w⟩ := allocOps.validAlloc_basic newPtr 40 hval
  have hnew_ne : (newPtr == 0#64) = false := beq_false_of_ne hnew_nz
  have hab64 : (ab 0).toNat + 64 ≤ 2 ^ 64 := by simpa using hab
  v5_ipm_do prog_steps_block
  simp only [hnew_ne, Bool.false_eq_true, ↓reduceIte]
  ipm have [hSBlk, pure hsPure, [hSPar, hSPIdx, hSLen, hSPad], hSKs, hSKUn] consuming hSrc by
    rustBTreeNodeAt_leaf_u16_open srcBlock nodePtr parentPtr parentIdx? entries
  rcases hsPure with ⟨hs_nz, hs_al, hs_w, hlen⟩
  have hcap : entries.length ≤ 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hlen
  ipm have [hN0, hN8, hN10, hN12, hN34] consuming hNUn by
    ptsToUninit_40_split_u16Leaf newPtr
  v5_ipm_do prog_steps_block
  rw [bv16_zext32_ofNat (by omega)]
  cases entries with
  | nil =>
      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      ipm exit
      refine Entails.trans ?_
        (clone_leaf_finish_wp allocOps srcBlock hlen hnew_nz hnew_al hnew_w hstep hab64)
      ipm enter
      rw [rustBTreeNodeAt_leaf_u16_open]
      simp only [List.length_nil, List.map_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
        BTREE_CAPACITY, BTREE_B, u16ListBytes_nil, ptsTo_nil]
      ipm frame!
  | cons e0 r0 =>
      rcases e0 with ⟨k0, ⟨⟩⟩
      simp only [List.length_cons] at hcap hlen ⊢
      have hne0 : (BitVec.ofNat 32 (r0.length + 1) == 0#32) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h0; have := (bv32_eq_ofNat_iff (by omega) (by decide)).mp (beq_iff_eq.mpr h0); omega
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      ipm have [hSK0, hSKr] consuming hSKs by
        ptsTo_u16_cons_off nodePtr 12 k0 (r0.map Prod.fst) (by simp; omega)
      ipm have [hNK0, hNKr] consuming hN12 by
        ptsToUninit_split2_off newPtr 12 10 (by decide)
      v5_ipm_do prog_steps_block
      rw [bv16_zext64_ofNat (by omega), bv64_leaf_len_csel (by omega) hcap,
        bv64_trunc32_ofNat]
      let Qleaf : List Val → SepProp := fun rets =>
        |==> (midAllocaRes arm64V4Arch.logic btreeCloneSubtreeU16_l2.allocas ab ∗
          (⌜rets = []⌝ ∗
           RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
             nodePtr parentPtr parentIdx? (.leaf ((k0, ()) :: r0)) ∗
           ∃ₛ (newNodePtr : BitVec 64) (b' : B),
             ⌜BTreeCloneReach allocOps.allocStep b0 (.leaf ((k0, ()) :: r0)) b'⌝ ∗
             RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
               newNodePtr 0#64 none (.leaf ((k0, ()) :: r0)) ∗
             RustBTreeCloneOutAt outPtr newNodePtr 0 (BTreeNode.leaf ((k0, ()) :: r0)).size ∗
             allocOps.pool b'))
      have hFinish : ∀ (es : List (BitVec 16 × Unit)), es = (k0, ()) :: r0 →
          (srcBlock nodePtr 40 ∗
           ptsToU64 nodePtr .full parentPtr ∗
           (match parentIdx? with
            | none => ptsToUninit (nodePtr + 8#64) 2
            | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
           ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
           ptsToUninit (nodePtr + 34#64) 6 ∗
           ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
           ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length))
             (2 * (BTREE_CAPACITY - es.length)) ∗
           allocOps.block newPtr 40 ∗
           ptsToU64 newPtr .full 0#64 ∗
           ptsToUninit (newPtr + 8#64) 2 ∗
           ptsToUninit (newPtr + 10#64) 2 ∗
           ptsTo (newPtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (12 + 2 * es.length))
             (2 * (BTREE_CAPACITY - es.length)) ∗
           ptsToUninit (newPtr + 34#64) 6 ∗
           ptsToUninit outPtr 24 ∗
           allocOps.pool b1 ∗
           ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
           ptsToUninit (ab 0 + 16#64) 24 ∗ ptsToUninit (ab 0 + 40#64) 24) ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased cloneProg (cloneExt allocOps) cfg
            (fun o _ => onExit o) 0) .erased (cloneExt allocOps) cfg btreeCloneSubtreeU16_l2 ab
            Qleaf Qleaf (fun o _ => onExit o)
            29 [.int .w64 newPtr, .int .w64 (BitVec.ofNat 64 es.length),
                .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 es.length)] := by
        intro es hEq; subst hEq
        refine Entails.trans ?_
          (clone_leaf_finish_wp allocOps srcBlock hlen hnew_nz hnew_al hnew_w hstep hab64)
        ipm enter; rw [rustBTreeNodeAt_leaf_u16_open]; ipm frame!
      cases r0 with
      | nil =>
          simp only [List.length_nil, Nat.zero_add, beq_self_eq_true, ↓reduceIte]
          leaf_done hFinish [(k0, ())]
      | cons e1 r1 =>
        rcases e1 with ⟨k1, ⟨⟩⟩
        simp only [List.length_cons] at hcap hlen ⊢
        rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
        ipm have [hSK1, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 14 k1 (r1.map Prod.fst) (by simp; omega)
        ipm have [hNK1, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 14 9 (by decide)
        v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
        cases r1 with
        | nil =>
            simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
            leaf_done hFinish [(k0, ()), (k1, ())]
        | cons e2 r2 =>
          rcases e2 with ⟨k2, ⟨⟩⟩
          simp only [List.length_cons] at hcap hlen ⊢
          rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
          ipm have [hSK2, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 16 k2 (r2.map Prod.fst) (by simp; omega)
          ipm have [hNK2, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 16 8 (by decide)
          v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
          cases r2 with
          | nil =>
              simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
              leaf_done hFinish [(k0, ()), (k1, ()), (k2, ())]
          | cons e3 r3 =>
            rcases e3 with ⟨k3, ⟨⟩⟩
            simp only [List.length_cons] at hcap hlen ⊢
            rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            ipm have [hSK3, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 18 k3 (r3.map Prod.fst) (by simp; omega)
            ipm have [hNK3, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 18 7 (by decide)
            v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
            cases r3 with
            | nil =>
                simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                leaf_done hFinish [(k0, ()), (k1, ()), (k2, ()), (k3, ())]
            | cons e4 r4 =>
              rcases e4 with ⟨k4, ⟨⟩⟩
              simp only [List.length_cons] at hcap hlen ⊢
              rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
              ipm have [hSK4, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 20 k4 (r4.map Prod.fst) (by simp; omega)
              ipm have [hNK4, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 20 6 (by decide)
              v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
              cases r4 with
              | nil =>
                  simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                  leaf_done hFinish [(k0, ()), (k1, ()), (k2, ()), (k3, ()), (k4, ())]
              | cons e5 r5 =>
                rcases e5 with ⟨k5, ⟨⟩⟩
                simp only [List.length_cons] at hcap hlen ⊢
                rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
                ipm have [hSK5, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 22 k5 (r5.map Prod.fst) (by simp; omega)
                ipm have [hNK5, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 22 5 (by decide)
                v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
                cases r5 with
                | nil =>
                    simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                    leaf_done hFinish [(k0, ()), (k1, ()), (k2, ()), (k3, ()), (k4, ()), (k5, ())]
                | cons e6 r6 =>
                  rcases e6 with ⟨k6, ⟨⟩⟩
                  simp only [List.length_cons] at hcap hlen ⊢
                  rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
                  ipm have [hSK6, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 24 k6 (r6.map Prod.fst) (by simp; omega)
                  ipm have [hNK6, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 24 4 (by decide)
                  v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
                  cases r6 with
                  | nil =>
                      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                      leaf_done hFinish [(k0, ()), (k1, ()), (k2, ()), (k3, ()), (k4, ()), (k5, ()), (k6, ())]
                  | cons e7 r7 =>
                    rcases e7 with ⟨k7, ⟨⟩⟩
                    simp only [List.length_cons] at hcap hlen ⊢
                    rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
                    ipm have [hSK7, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 26 k7 (r7.map Prod.fst) (by simp; omega)
                    ipm have [hNK7, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 26 3 (by decide)
                    v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
                    cases r7 with
                    | nil =>
                        simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                        leaf_done hFinish [(k0, ()), (k1, ()), (k2, ()), (k3, ()), (k4, ()), (k5, ()), (k6, ()), (k7, ())]
                    | cons e8 r8 =>
                      rcases e8 with ⟨k8, ⟨⟩⟩
                      simp only [List.length_cons] at hcap hlen ⊢
                      rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
                      ipm have [hSK8, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 28 k8 (r8.map Prod.fst) (by simp; omega)
                      ipm have [hNK8, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 28 2 (by decide)
                      v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
                      cases r8 with
                      | nil =>
                          simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                          leaf_done hFinish [(k0, ()), (k1, ()), (k2, ()), (k3, ()), (k4, ()), (k5, ()), (k6, ()), (k7, ()), (k8, ())]
                      | cons e9 r9 =>
                        rcases e9 with ⟨k9, ⟨⟩⟩
                        simp only [List.length_cons] at hcap hlen ⊢
                        rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
                        ipm have [hSK9, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 30 k9 (r9.map Prod.fst) (by simp; omega)
                        ipm have [hNK9, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 30 1 (by decide)
                        v5_ipm_do prog_steps_block; rw [bv64_trunc32_ofNat]
                        cases r9 with
                        | nil =>
                            simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                            leaf_done hFinish [(k0, ()), (k1, ()), (k2, ()), (k3, ()), (k4, ()), (k5, ()), (k6, ()), (k7, ()), (k8, ()), (k9, ())]
                        | cons e10 r10 =>
                          rcases e10 with ⟨k10, ⟨⟩⟩
                          simp only [List.length_cons] at hcap hlen ⊢
                          cases r10 with
                          | cons _ _ => simp at hcap
                          | nil =>
                              simp only [List.length_nil] at hcap hlen ⊢
                              rw [bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
                              ipm have [hSK10, hSKr] consuming hSKr by ptsTo_u16_cons_off nodePtr 32 k10 [] (by decide)
                              ipm have [hNK10, hNKr] consuming hNKr by ptsToUninit_split2_off newPtr 32 0 (by decide)
                              v5_ipm_do prog_steps_block
                              leaf_done hFinish [(k0, ()), (k1, ()), (k2, ()), (k3, ()), (k4, ()), (k5, ()), (k6, ()), (k7, ()), (k8, ()), (k9, ()), (k10, ())]

private theorem bv64_add12_lsl1 (base : BitVec 64) (i : Nat) :
    base + 12#64 + (BitVec.ofNat 64 i <<< 1) =
      base + BitVec.ofNat 64 (12 + 2 * i) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega

private theorem bv64_add40_lsl3 (base : BitVec 64) (i : Nat) :
    base + 40#64 + (BitVec.ofNat 64 (i + 1) <<< 3) =
      base + BitVec.ofNat 64 (40 + 8 * (i + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega

private theorem btreeCloneU16SizesList_append {K V : Type} :
    ∀ (xs ys : List (BTreeNode K V)),
      btreeCloneU16SizesList (xs ++ ys) =
        btreeCloneU16SizesList xs ++ btreeCloneU16SizesList ys
  | [], _ => by simp [btreeCloneU16SizesList]
  | c :: rest, ys => by
      simp only [List.cons_append, btreeCloneU16SizesList_cons,
        btreeCloneU16SizesList_append rest ys, List.append_assoc]

private theorem ptsTo_u16_cons_at (base : BitVec 64) (i : Nat) (k : BitVec 16)
    (ks : List (BitVec 16)) (hw : 2 + 2 * ks.length ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 (12 + 2 * i)) .full (u16ListBytes (k :: ks)) =
      (ptsToU16 (base + BitVec.ofNat 64 (12 + 2 * i)) .full k ∗
       ptsTo (base + BitVec.ofNat 64 (12 + 2 * (i + 1))) .full (u16ListBytes ks)) := by
  rw [ptsTo_u16_cons _ k ks hw, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h : 12 + 2 * i + 2 = 12 + 2 * (i + 1) := by omega
  rw [h]

private theorem ptsTo_usize_cons_at (base : BitVec 64) (i : Nat) (x : BitVec 64)
    (xs : List (BitVec 64)) (hw : 8 + 8 * xs.length ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 (40 + 8 * i)) .full (usizeListBytes (x :: xs)) =
      (ptsToU64 (base + BitVec.ofNat 64 (40 + 8 * i)) .full x ∗
       ptsTo (base + BitVec.ofNat 64 (40 + 8 * (i + 1))) .full (usizeListBytes xs)) := by
  rw [ptsTo_usize_cons _ x xs hw, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h : 40 + 8 * i + 8 = 40 + 8 * (i + 1) := by omega
  rw [h]

private theorem ptsToUninit_split2_at (base : BitVec 64) (i : Nat) (hi : i < BTREE_CAPACITY) :
    ptsToUninit (base + BitVec.ofNat 64 (12 + 2 * i)) (2 * (BTREE_CAPACITY - i)) =
      (ptsToUninit (base + BitVec.ofNat 64 (12 + 2 * i)) 2 ∗
       ptsToUninit (base + BitVec.ofNat 64 (12 + 2 * (i + 1))) (2 * (BTREE_CAPACITY - (i + 1)))) := by
  have hk : BTREE_CAPACITY - i = (BTREE_CAPACITY - (i + 1)) + 1 := by omega
  rw [hk, ptsToUninit_split2 _ (BTREE_CAPACITY - (i + 1)) (by simp [BTREE_CAPACITY, BTREE_B]; omega),
    BitVec.add_assoc, ← BitVec.ofNat_add]
  have h : 12 + 2 * i + 2 = 12 + 2 * (i + 1) := by omega
  rw [h]

private theorem ptsToUninit_split8_at (base : BitVec 64) (i : Nat) (hi : i < BTREE_MAX_EDGES) :
    ptsToUninit (base + BitVec.ofNat 64 (40 + 8 * i)) (8 * (BTREE_MAX_EDGES - i)) =
      (ptsToUninit (base + BitVec.ofNat 64 (40 + 8 * i)) 8 ∗
       ptsToUninit (base + BitVec.ofNat 64 (40 + 8 * (i + 1))) (8 * (BTREE_MAX_EDGES - (i + 1)))) := by
  have hk : BTREE_MAX_EDGES - i = (BTREE_MAX_EDGES - (i + 1)) + 1 := by omega
  rw [hk, ptsToUninit_split8 _ (BTREE_MAX_EDGES - (i + 1)) (by simp [BTREE_MAX_EDGES, BTREE_B]; omega),
    BitVec.add_assoc, ← BitVec.ofNat_add]
  have h : 40 + 8 * i + 8 = 40 + 8 * (i + 1) := by omega
  rw [h]

private theorem bv64_add_one_ofNat (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv64_sub5_add6 (i : Nat) (hi : i < 16) :
    BitVec.ofNat 64 (6 + i) - 5#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 6 + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
  omega

private theorem bv64_size_step (acc sz : Nat) :
    BitVec.ofNat 64 sz + BitVec.ofNat 64 acc + 1#64 = BitVec.ofNat 64 (acc + sz + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem evalOvfPred_addU_w64_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    evalOvfPred .addU .w64 (BitVec.ofNat 64 n) 1#64 = false := by
  simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    decide_eq_false_iff_not]
  omega

/-- Recursive `MidProg` specification proof for `clone_subtree<u16, SetValZST>`. -/
private theorem clone_subtree_wp_rec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg}
    (allocOps : BTreeAllocOps B onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp) :
    ∀ (h : Nat) (nodePtr parentPtr outPtr : BitVec 64) (parentIdx? : Option Nat)
      (node : BTreeNode (BitVec 16) Unit) (b0 : B),
      BTreeUniformHeight h node → h < 2 ^ 64 →
      BTreeCloneBudget allocOps.canAlloc allocOps.allocStep b0 node →
      (RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          nodePtr parentPtr parentIdx? node ∗
        ptsToUninit outPtr 24 ∗
        allocOps.pool b0) ⊢
        wpProgCallN arm64V4Arch .erased cloneProg (cloneExt allocOps) cfg (fun o _ => onExit o)
          (h + 1) 0 0 [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 h), .int .w64 outPtr]
          (fun rets =>
            ⌜rets = []⌝ ∗
            RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              nodePtr parentPtr parentIdx? node ∗
            ∃ₛ (newNodePtr : BitVec 64) (b1 : B),
              ⌜BTreeCloneReach allocOps.allocStep b0 node b1⌝ ∗
              RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                newNodePtr 0#64 none node ∗
              RustBTreeCloneOutAt outPtr newNodePtr h node.size ∗
              allocOps.pool b1) := by
  intro h
  induction h with
  | zero =>
      intro nodePtr parentPtr outPtr parentIdx? node b0 hhwf _ hbud
      cases node with
      | internal _ _ => exact False.elim hhwf
      | leaf entries =>
          exact clone_leaf_wp allocOps srcBlock nodePtr parentPtr outPtr parentIdx? entries b0 hbud
  | succ h' ih =>
      intro nodePtr parentPtr outPtr parentIdx? node b0 hhwf hh64 hbud
      cases node with
      | leaf _ => exact False.elim hhwf
      | internal entries children =>
          prog_inline
          intro ab _
          prog_alloca_split (ab 0) into [8, 8, 24, 24]
          prog_steps_block
          have hne : (BitVec.ofNat 64 (h' + 1) == 0#64) = false :=
            bv64_ne_zero_of_lt (by omega) hh64
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          ipm enter as [[hSrc, hOut, hPool], pure hab, [hA0, hA8, hA16, hA40], hE]
          have hab64 : (ab 0).toNat + 64 ≤ 2 ^ 64 := by simpa using hab
          ipm have ⟨childPtrs, pure hIntPure, hSBlk, [pure hDataPure, [hSPar, hSPIdx, hSLen, hSPad], hSKs, hSKUn], hSEdges, hSEUn, hSCh⟩ consuming hSrc by
            rustBTreeNodeAt_internal_u16_open srcBlock nodePtr parentPtr parentIdx? entries children
          rcases hIntPure with ⟨hcpLen, hchLen, hnw136⟩
          rcases hDataPure with ⟨hs_nz, hs_al, hs_w, hlen⟩
          have hcap : entries.length ≤ 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hlen
          cases children with
          | nil => simp at hchLen
          | cons c0 cRest =>
            cases childPtrs with
            | nil => simp at hcpLen
            | cons p0 pRest =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hcpLen hchLen
              ipm have [hSE0, hSERest] consuming hSEdges by
                ptsTo_usize_cons (nodePtr + 40#64) p0 pRest (by omega)
              ipm have [hSC0, hSCRest] consuming hSCh by
                rustBTreeChildrenAt_cons srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr 0 p0 pRest c0 cRest
              v5_ipm_do prog_steps_block
              have hc0_hwf : BTreeUniformHeight h' c0 := hhwf c0 List.mem_cons_self
              have hbudSplit :
                  BTreeCloneBudget allocOps.canAlloc allocOps.allocStep b0 c0 ∧
                  ∀ b1, BTreeCloneReach allocOps.allocStep b0 c0 b1 →
                    BTreeAllocSeqBudget allocOps.canAlloc allocOps.allocStep
                      (136 :: btreeCloneU16SizesList cRest) b1 := by
                simpa [BTreeCloneBudget, BTreeCloneReach, btreeCloneU16Sizes_internal_cons] using
                  (btreeAllocSeqBudget_append (xs := btreeCloneU16Sizes c0)
                    (ys := 136 :: btreeCloneU16SizesList cRest) (b0 := b0)).mp hbud
              have hsub1 : BitVec.ofNat 64 (h' + 1) - 1#64 = BitVec.ofNat 64 h' := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64,
                  Nat.mod_eq_of_lt (by omega : h' < 2 ^ 64)]
                omega
              rw [hsub1]
              have hCall0 := ih p0 nodePtr (ab 0 + 16#64) (some 0) c0 b0
                hc0_hwf (by omega) hbudSplit.1
              ipm exit
              prog_call! hCall0 => _
              ipm enter as [[hSC0, ⟨newC0, b1, pure hReach0, hNewC0, hOutC0, hPool⟩], hRest0]
              ipm have [pure hnewC0_nz, hOutC0_0, hOutC0_8, hOutC0_16] consuming hOutC0 by
                rustBTreeCloneOutAt_open (ab 0 + 16#64) newC0 h' c0.size
              have hnewC0_ne : (newC0 == 0#64) = false := beq_false_of_ne hnewC0_nz
              v5_ipm_do prog_steps_block
              simp only [hnewC0_ne, Bool.false_eq_true, ↓reduceIte]
              v5_ipm_do prog_steps_block
              have hShim : (cloneExt allocOps).calls 1 1
                  (V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec) := rfl
              v5_ipm_do (prog_ext_call! hShim => _)
              v5_ipm_do prog_steps_block
              have hBudAfter0 := hbudSplit.2 b1 hReach0
              have hCan136 : allocOps.canAlloc b1 136 := hBudAfter0.1
              have hAlloc136 : (cloneExt allocOps).calls 2 2
                  (V4CallSpec.ofCallSpecExact 2 2 1
                    (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc
                      allocOps.allocStep b1 136 allocOps.allocStackNeed)) :=
                ⟨b1, 136, hCan136, rfl⟩
              ipm exit
              prog_ext_call! hAlloc136 => newNode
              simp only [CallSpec.a64, List.map, CallSpec.listGetD, AbiVal.as64]
              ipm enter as [⟨b2, pure hvs2, hNBlk, hNUn, hPool⟩, hRest1]
              rcases hvs2 with ⟨hval2, hstep2⟩
              have ⟨hnn_nz, hnn_al, _, hnn_w⟩ := allocOps.validAlloc_basic newNode 136 hval2
              have hnn_ne : (newNode == 0#64) = false := beq_false_of_ne hnn_nz
              v5_ipm_do prog_steps_block
              simp only [hnn_ne, Bool.false_eq_true, ↓reduceIte]
              ipm have [hN0, hN8, hN10, hN12, hN34, hN40] consuming hNUn by
                ptsToUninit_136_split_u16Internal newNode
              ipm have [hNE0, hNERest] consuming hN40 by
                ptsToUninit_split8 (newNode + 40#64) 11 (by decide)
              v5_ipm_do prog_steps_block
              rw [evalOvfPred_addU_w64_one hh64]; simp only [Bool.false_eq_true, ↓reduceIte]
              -- Split `newC0`'s header for reparenting in block 4
              ipm have [hNC0Par, hNC0PIdx, hNC0Body] by
                rustBTreeNodeAt_u16_split_root_hdr allocOps.block newC0 c0
              v5_ipm_do prog_steps_block
              -- Join `newC0`'s header back with `(newNode, some 0)`!
              have hAddH : BitVec.ofNat 64 h' + 1#64 = BitVec.ofNat 64 (h' + 1) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : h' < 2 ^ 64), Nat.mod_eq_of_lt hh64]
              rw [hAddH, bv16_zext32_ofNat (by omega)]
              cases entries with
              | nil =>
                  cases cRest with
                  | cons _ _ => simp at hchLen
                  | nil =>
                    cases pRest with
                    | cons _ _ => simp at hcpLen
                    | nil =>
                      simp only [List.length_nil, beq_self_eq_true, ↓reduceIte]
                      have hReachAll : BTreeCloneReach allocOps.allocStep b0 (.internal [] [c0]) b2 := by
                        unfold BTreeCloneReach
                        rw [btreeCloneU16Sizes_internal_cons, btreeAllocSeqReach_append]
                        exact ⟨b1, hReach0, b2, hstep2, rfl⟩
                      have hsz0 : (BTreeNode.internal ([] : List (BitVec 16 × Unit)) [c0]).size = c0.size := by
                        rw [BTreeNode.size_internal _ _ rfl]; simp
                      ipm exit
                      refine Entails.trans ?_
                        (clone_internal_finish_wp allocOps srcBlock hnn_nz hReachAll hab64 (bupd_intro _))
                      rw [hsz0]
                      have hPackSrc :
                          (srcBlock nodePtr 136 ∗
                           ptsToU64 nodePtr .full parentPtr ∗
                           (match parentIdx? with
                            | none => ptsToUninit (nodePtr + 8#64) 2
                            | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
                           ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 0) ∗
                           ptsToUninit (nodePtr + 34#64) 6 ∗
                           ptsTo (nodePtr + 12#64) .full (u16ListBytes []) ∗
                           ptsToUninit (nodePtr + 12#64) 22 ∗
                           ptsToU64 (nodePtr + 40#64) .full p0 ∗
                           ptsToUninit (nodePtr + 48#64) 88 ∗
                           RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                             p0 nodePtr (some 0) c0) ⊢
                            RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                              nodePtr parentPtr parentIdx? (.internal [] [c0]) := by
                        rw [rustBTreeNodeAt_internal_u16_open]
                        ipm enter; ipm goal exists [p0]
                        simp only [List.length_cons, List.length_nil, List.map_nil,
                          ptsTo_usize_cons (nodePtr + 40#64) p0 [] (by decide),
                          usizeListBytes_nil, ptsTo_nil, sepConj_emp,
                          rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil,
                          BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B]
                        ipm frame!
                      have hPackNew :
                          (allocOps.block newNode 136 ∗
                           ptsTo newNode .full (Arm64.leBytes64 0#64) ∗
                           ptsToUninit (newNode + 8#64) 2 ∗
                           ptsTo (newNode + 10#64) .full (Arm64.leBytes16 0#16) ∗
                           ptsToUninit (newNode + 34#64) 6 ∗
                           ptsToUninit (newNode + 12#64) 22 ∗
                           ptsTo (newNode + 40#64) .full (Arm64.leBytes64 newC0) ∗
                           ptsToUninit (newNode + 40#64 + 8#64) 88 ∗
                           ptsTo newC0 .full (Arm64.leBytes64 newNode) ∗
                           ptsTo (newC0 + 8#64) .full (Arm64.leBytes16 0#16) ∗
                           RustBTreeNodeBodyU16 allocOps.block newC0 c0) ⊢
                            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                              newNode 0#64 none (.internal [] [c0]) := by
                        have hJ := rustBTreeNodeAt_u16_join_child_hdr allocOps.block newC0 newNode 0 c0
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToU64 newC0 .full newNode ∗ ptsToU16 (newC0 + 8#64) .full 0#16 ∗
                            RustBTreeNodeBodyU16 allocOps.block newC0 c0) ∗
                          (allocOps.block newNode 136 ∗
                           ptsTo newNode .full (Arm64.leBytes64 0#64) ∗
                           ptsToUninit (newNode + 8#64) 2 ∗
                           ptsTo (newNode + 10#64) .full (Arm64.leBytes16 0#16) ∗
                           ptsToUninit (newNode + 34#64) 6 ∗
                           ptsToUninit (newNode + 12#64) 22 ∗
                           ptsTo (newNode + 40#64) .full (Arm64.leBytes64 newC0) ∗
                           ptsToUninit (newNode + 40#64 + 8#64) 88))
                          (Entails.trans (sepConj_mono_left _ hJ) ?_)
                        rw [rustBTreeNodeAt_internal_u16_open]
                        ipm enter; ipm goal exists [newC0]
                        simp only [List.length_cons, List.length_nil, List.map_nil,
                          u16ListBytes_nil, ptsTo_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
                          ptsTo_usize_cons (newNode + 40#64) newC0 [] (by decide),
                          usizeListBytes_nil, sepConj_emp,
                          rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil,
                          BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B, BitVec.add_assoc]
                        unfold ptsToU64 ptsToU16
                        ipm frame!
                        exact ⟨hnn_nz, hnn_al, by omega⟩
                      refine Entails.trans ?_
                        (sepConj_mono hPackSrc (sepConj_mono hPackNew Entails.rfl))
                      ipm enter
                      simp only [List.length_nil, List.length_cons, List.map_nil,
                        Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
                        BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B,
                        BitVec.add_assoc,
                        show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
                        show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
                        show (16#64 : BitVec 64) + 16#64 = 32#64 from rfl]
                      unfold ptsToU64 ptsToU16
                      ipm frame!
              | cons e0 eRest =>
                  simp only [List.length_cons] at hcap hlen hchLen ⊢
                  have hneLen : (BitVec.ofNat 32 (eRest.length + 1) == 0#32) = false :=
                    bv32_ne_ofNat_of_lt (by omega) (by decide) (by omega)
                  simp only [hneLen, Bool.false_eq_true, ↓reduceIte]
                  v5_ipm_do prog_steps_block
                  -- Reparent `newC0` to `(newNode, some 0)` before entering the loop.
                  have hJoinC0 :
                      (ptsTo newC0 .full (Arm64.leBytes64 newNode) ∗
                       ptsTo (newC0 + 8#64) .full (Arm64.leBytes16 0#16) ∗
                       RustBTreeNodeBodyU16 allocOps.block newC0 c0) ⊢
                        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                          newC0 newNode (some 0) c0 :=
                    rustBTreeNodeAt_u16_join_child_hdr allocOps.block newC0 newNode 0 c0
                  let fullEntries := e0 :: eRest
                  let fullPtrs := p0 :: pRest
                  let fullChildren := c0 :: cRest
                  let Qint : List Val → SepProp := fun rets =>
                    |==> (midAllocaRes arm64V4Arch.logic btreeCloneSubtreeU16_l2.allocas ab ∗
                      (⌜rets = []⌝ ∗
                       RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                         nodePtr parentPtr parentIdx? (.internal fullEntries fullChildren) ∗
                       ∃ₛ (newNodePtr : BitVec 64) (b1 : B),
                         ⌜BTreeCloneReach allocOps.allocStep b0 (.internal fullEntries fullChildren) b1⌝ ∗
                         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                           newNodePtr 0#64 none (.internal fullEntries fullChildren) ∗
                         RustBTreeCloneOutAt outPtr newNodePtr (h' + 1)
                           (BTreeNode.internal fullEntries fullChildren).size ∗
                         allocOps.pool b1))
                  let srcPIdxSlot : SepProp :=
                    match parentIdx? with
                    | none => ptsToUninit (nodePtr + 8#64) 2
                    | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)
                  have hLoop6 :
                      ∀ (remEntries : List (BitVec 16 × Unit))
                        (doneEntries : List (BitVec 16 × Unit))
                        (doneSrcPtrs doneNewPtrs remPtrs : List (BitVec 64))
                        (doneRestCh remCh : List (BTreeNode (BitVec 16) Unit))
                        (bCur : B),
                        remEntries ≠ [] →
                        doneEntries ++ remEntries = fullEntries →
                        doneSrcPtrs ++ remPtrs = fullPtrs →
                        (c0 :: doneRestCh) ++ remCh = fullChildren →
                        doneSrcPtrs.length = doneEntries.length + 1 →
                        doneNewPtrs.length = doneEntries.length + 1 →
                        doneRestCh.length = doneEntries.length →
                        remPtrs.length = remEntries.length →
                        remCh.length = remEntries.length →
                        BTreeAllocSeqReach allocOps.allocStep
                          (btreeCloneU16Sizes c0 ++ 136 :: btreeCloneU16SizesList doneRestCh) b0 bCur →
                        BTreeAllocSeqBudget allocOps.canAlloc allocOps.allocStep
                          (btreeCloneU16SizesList remCh) bCur →
                        (srcBlock nodePtr 136 ∗
                         ptsToU64 nodePtr .full parentPtr ∗
                         srcPIdxSlot ∗
                         ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 fullEntries.length) ∗
                         ptsToUninit (nodePtr + 34#64) 6 ∗
                         ptsTo (nodePtr + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                         ptsTo (nodePtr + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full
                           (u16ListBytes (remEntries.map Prod.fst)) ∗
                         ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * fullEntries.length))
                           (2 * (BTREE_CAPACITY - fullEntries.length)) ∗
                         ptsTo (nodePtr + 40#64) .full (usizeListBytes doneSrcPtrs) ∗
                         ptsTo (nodePtr + BitVec.ofNat 64 (40 + 8 * doneSrcPtrs.length)) .full
                           (usizeListBytes remPtrs) ∗
                         ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * fullPtrs.length))
                           (8 * (BTREE_MAX_EDGES - fullPtrs.length)) ∗
                         RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                           nodePtr 0 doneSrcPtrs (c0 :: doneRestCh) ∗
                         RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                           nodePtr (doneEntries.length + 1) remPtrs remCh ∗
                         allocOps.block newNode 136 ∗
                         ptsToU64 newNode .full 0#64 ∗
                         ptsToUninit (newNode + 8#64) 2 ∗
                         ptsToU16 (newNode + 10#64) .full (BitVec.ofNat 16 doneEntries.length) ∗
                         ptsToUninit (newNode + 34#64) 6 ∗
                         ptsTo (newNode + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                         ptsToUninit (newNode + BitVec.ofNat 64 (12 + 2 * doneEntries.length))
                           (2 * (BTREE_CAPACITY - doneEntries.length)) ∗
                         ptsTo (newNode + 40#64) .full (usizeListBytes doneNewPtrs) ∗
                         ptsToUninit (newNode + BitVec.ofNat 64 (40 + 8 * doneNewPtrs.length))
                           (8 * (BTREE_MAX_EDGES - doneNewPtrs.length)) ∗
                         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                           newNode 0 doneNewPtrs (c0 :: doneRestCh) ∗
                         ptsToUninit outPtr 24 ∗
                         allocOps.pool bCur ∗
                         ptsToUninit (ab 0) 8 ∗
                         ptsToU64 (ab 0 + 8#64) .full outPtr ∗
                         ptsToU64 (ab 0 + 16#64) .full newNode ∗
                         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (h' + 1)) ∗
                         ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 c0.size) ∗
                         ptsToUninit (ab 0 + 40#64) 24) ⊢
                        wpBlockTerm (progArchN arm64V4Arch .erased cloneProg (cloneExt allocOps) cfg
                          (fun o _ => onExit o) (h' + 1)) .erased (cloneExt allocOps) cfg
                          btreeCloneSubtreeU16_l2 ab Qint Qint (fun o _ => onExit o)
                          6 [.int .w64 nodePtr,
                             .int .w64 (newNode + 12#64),
                             .int .w64 (ab 0 + 64#64),
                             .int .w64 (BitVec.ofNat 64 h'),
                             .int .w64 (BitVec.ofNat 64 h'),
                             .int .w64 newNode,
                             .int .w64 (newNode + 40#64),
                             .int .w64 (BitVec.ofNat 64
                               (doneEntries.length + ((c0 :: doneRestCh).map BTreeNode.size).sum)),
                             .int .w64 (BitVec.ofNat 64 (6 + doneEntries.length))] := by
                    intro remEntries
                    induction remEntries with
                    | nil => intro _ _ _ _ _ _ _ hne; exact False.elim (hne rfl)
                    | cons curE remE' ihL =>
                      intro doneEntries doneSrcPtrs doneNewPtrs remPtrs doneRestCh remCh bCur
                        _ hEqE hEqP hEqC hLdp hLdn hLdc hLrp hLrc hReachCur hBudCur
                      rcases curE with ⟨curK, ⟨⟩⟩
                      cases remPtrs with
                      | nil => simp at hLrp
                      | cons curP remP' =>
                        cases remCh with
                        | nil => simp at hLrc
                        | cons curC remC' =>
                          simp only [List.length_cons, Nat.add_right_cancel_iff] at hLrp hLrc
                          have hiLt : doneEntries.length < fullEntries.length := by
                            have := congrArg List.length hEqE; simp at this; omega
                          have hremLen : remE'.length ≤ 11 := by
                            have := congrArg List.length hEqE; dsimp only [fullEntries] at this; simp at this; omega
                          have hi11 : doneEntries.length < 11 := by
                            dsimp only [fullEntries] at hiLt; simp only [List.length_cons] at hiLt; omega
                          have hcurC_mem : curC ∈ fullChildren := by
                            rw [← hEqC]; exact List.mem_append_right _ List.mem_cons_self
                          have hcurC_hwf : BTreeUniformHeight h' curC := hhwf curC hcurC_mem
                          have hBudStep :
                              BTreeCloneBudget allocOps.canAlloc allocOps.allocStep bCur curC ∧
                              ∀ bNext, BTreeCloneReach allocOps.allocStep bCur curC bNext →
                                BTreeAllocSeqBudget allocOps.canAlloc allocOps.allocStep
                                  (btreeCloneU16SizesList remC') bNext := by
                            simpa [BTreeCloneBudget, BTreeCloneReach, btreeCloneU16SizesList_cons] using
                              (btreeAllocSeqBudget_append (xs := btreeCloneU16Sizes curC)
                                (ys := btreeCloneU16SizesList remC') (b0 := bCur)).mp hBudCur
                          rw [hLdp, hLdn]
                          ipm enter as [hSBlkL, hSParL, hSPIdxL, hSLenL, hSPadL, hSDoneKs, hSRemKs, hSKUnL,
                            hSDoneEs, hSRemEs, hSEUnL, hSDoneCh, hSRemCh,
                            hNBlkL, hNParL, hNPIdxL, hNLenL, hNPadL, hNDoneKs, hNKUnL,
                            hNDoneEs, hNEUnL, hNDoneCh,
                            hOutL, hPoolL, hA0L, hA8L, hA16L, hA24L, hA32L, hA40L]
                          ipm have [hCurK, hRemKs'] consuming hSRemKs by
                            ptsTo_u16_cons_at nodePtr doneEntries.length curK (remE'.map Prod.fst) (by simp; omega)
                          ipm have [hCurP, hRemPs'] consuming hSRemEs by
                            ptsTo_usize_cons_at nodePtr (doneEntries.length + 1) curP remP' (by omega)
                          ipm have [hCurSC, hRemSC'] consuming hSRemCh by
                            rustBTreeChildrenAt_cons srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                              nodePtr (doneEntries.length + 1) curP remP' curC remC'
                          v5_ipm_do prog_steps_block
                          -- Recursive call `clone_subtree(curP, h', ab 0 + 40#64)`!
                          have hCallI := ih curP nodePtr (ab 0 + 40#64) (some (doneEntries.length + 1))
                            curC bCur hcurC_hwf (by omega) hBudStep.1
                          ipm exit
                          prog_call! hCallI => _
                          ipm enter as [[hCurSC, ⟨newCi, bNext, pure hReachI, hNewCi, hOutCi, hPoolL⟩], hRestLoop]
                          ipm have [pure hnewCi_nz, hOutCi_0, hOutCi_8, hOutCi_16] consuming hOutCi by
                            rustBTreeCloneOutAt_open (ab 0 + 40#64) newCi h' curC.size
                          have hnewCi_ne : (newCi == 0#64) = false := beq_false_of_ne hnewCi_nz
                          have h40_16 : ab 0 + 40#64 + 16#64 = ab 0 + 56#64 := by
                            rw [BitVec.add_assoc]; rfl
                          have h40_8 : ab 0 + 40#64 + 8#64 = ab 0 + 48#64 := by
                            rw [BitVec.add_assoc]; rfl
                          ipm have hOutCi_16' consuming hOutCi_16 by
                            (Entails.of_eq (congrArg (fun a => ptsToU64 a .full (BitVec.ofNat 64 curC.size)) h40_16))
                          ipm have hOutCi_8' consuming hOutCi_8 by
                            (Entails.of_eq (congrArg (fun a => ptsToU64 a .full (BitVec.ofNat 64 h')) h40_8))
                          v5_ipm_do prog_steps_block
                          simp only [hnewCi_ne, Bool.false_eq_true, ↓reduceIte]
                          v5_ipm_do prog_steps_block
                          simp only [beq_self_eq_true, ↓reduceIte]
                          v5_ipm_do prog_steps_block
                          -- Block 11 branch (`doneEntries.length < 11`):
                          have hUlt11 : (BitVec.zeroExtend 32 (BitVec.ofNat 16 doneEntries.length)).ult 11#32 = true := by
                            rw [bv16_zext32_ofNat (by omega)]
                            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; omega
                          have hUle11 : (11#32 : BitVec 32).ule (BitVec.zeroExtend 32 (BitVec.ofNat 16 doneEntries.length)) = false := by
                            rw [bv16_zext32_ofNat (by omega)]
                            simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
                          -- Unpack `hRestLoop` so we can split dest slots cleanly
                          ipm exit; ipm enter
                          -- Split dest key/edge uninit slots and `newCi` header for block 12 stores
                          ipm have [hDstK, hDstKRest] by
                            ptsToUninit_split2_at newNode doneEntries.length (by simp [BTREE_CAPACITY, BTREE_B]; omega)
                          ipm have [hDstE, hDstERest] by
                            ptsToUninit_split8_at newNode (doneEntries.length + 1) (by simp [BTREE_MAX_EDGES, BTREE_B]; omega)
                          ipm have [hNCiPar, hNCiPIdx, hNCiBody] by
                            rustBTreeNodeAt_u16_split_root_hdr allocOps.block newCi curC
                          -- Check block 11 condition & step block 12!
                          simp only [hUle11, Bool.false_eq_true, ↓reduceIte]
                          v5_ipm_do prog_steps_block
                          -- Reclaim `[ab 0 + 40..+64)` while at `.store` in block 12
                          ipm goal apply by ((instElimBupdWpOpsStore _ _ _ _ _ _ _ _ _ _ _).elim_bupd)
                          ipm update hU40 by AtomSep.ptsToU64_to_uninit (ab 0 + 40#64) newCi
                          ipm update hU48 by AtomSep.ptsToU64_to_uninit (ab 0 + 48#64) (BitVec.ofNat 64 h')
                          ipm update hU56 by AtomSep.ptsToU64_to_uninit (ab 0 + 56#64) (BitVec.ofNat 64 curC.size)
                          ipm update intro
                          ipm have hA40New consuming [hU40, hU48, hU56] by ptsToUninit_merge24_at40 (ab 0)
                          -- Normalize address expressions in block 12
                          rw [bv16_zext64_ofNat (by omega), bv64_add12_lsl1]
                          v5_ipm_do prog_steps_block
                          rw [bv64_add_one_ofNat doneEntries.length, bv64_add40_lsl3,
                            bv64_sub5_add6 doneEntries.length (by omega)]
                          v5_ipm_do prog_steps_block
                          rw [bv16_zext64_ofNat (by dsimp only [fullEntries]; simp; omega),
                            bv64_size_step _ curC.size]
                          -- Now at `if (BitVec.ofNat 64 (doneEntries.length + 1)).ult (BitVec.ofNat 64 fullEntries.length)`
                          -- Prepare updated invariants and packed slices for `doneEntries ++ [(curK, ())]`
                          have hDoneLen1 : (doneEntries ++ [(curK, ())]).length = doneEntries.length + 1 := by simp
                          have hDoneSrc1 : (doneSrcPtrs ++ [curP]).length = (doneEntries ++ [(curK, ())]).length + 1 := by simp [hLdp]
                          have hDoneNew1 : (doneNewPtrs ++ [newCi]).length = (doneEntries ++ [(curK, ())]).length + 1 := by simp [hLdn]
                          have hDoneCh1 : (doneRestCh ++ [curC]).length = (doneEntries ++ [(curK, ())]).length := by simp [hLdc]
                          have hEqE1 : (doneEntries ++ [(curK, ())]) ++ remE' = fullEntries := by
                            simpa [List.append_assoc] using hEqE
                          have hEqP1 : (doneSrcPtrs ++ [curP]) ++ remP' = fullPtrs := by
                            simpa [List.append_assoc] using hEqP
                          have hEqC1 : (c0 :: (doneRestCh ++ [curC])) ++ remC' = fullChildren := by
                            simpa [List.append_assoc] using hEqC
                          have hReachNext :
                              BTreeAllocSeqReach allocOps.allocStep
                                (btreeCloneU16Sizes c0 ++ 136 :: btreeCloneU16SizesList (doneRestCh ++ [curC]))
                                b0 bNext := by
                            rw [btreeCloneU16SizesList_append, btreeCloneU16SizesList_cons,
                              btreeCloneU16SizesList_nil, List.append_nil]
                            have hcat :
                                btreeCloneU16Sizes c0 ++ 136 :: (btreeCloneU16SizesList doneRestCh ++ btreeCloneU16Sizes curC) =
                                  (btreeCloneU16Sizes c0 ++ 136 :: btreeCloneU16SizesList doneRestCh) ++
                                    btreeCloneU16Sizes curC := by
                              simp [List.append_assoc]
                            rw [hcat, btreeAllocSeqReach_append]
                            exact ⟨bCur, hReachCur, hReachI⟩
                          have hSizeStep :
                              doneEntries.length + ((c0 :: doneRestCh).map BTreeNode.size).sum + curC.size + 1 =
                                (doneEntries ++ [(curK, ())]).length +
                                  ((c0 :: (doneRestCh ++ [curC])).map BTreeNode.size).sum := by
                            simp only [List.length_append, List.length_cons, List.length_nil,
                              List.map_cons, List.map_append, List.sum_cons, List.sum_append,
                              List.map_nil, List.sum_nil]
                            omega
                          have hAdd6Step : BitVec.ofNat 64 (6 + doneEntries.length) + 1#64 =
                              BitVec.ofNat 64 (6 + (doneEntries ++ [(curK, ())]).length) := by
                            rw [bv64_add_one_ofNat, hDoneLen1]; congr 1
                          have hNewLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 doneEntries.length) + 1#32) =
                              BitVec.ofNat 16 (doneEntries ++ [(curK, ())]).length := by
                            rw [hDoneLen1]
                            apply BitVec.eq_of_toNat_eq
                            simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
                          have hPIdx16 : BitVec.truncate 16 (BitVec.ofNat 64 (doneEntries.length + 1)) =
                              BitVec.ofNat 16 (doneEntries.length + 1) :=
                            bv64_trunc16_ofNat _
                          have hJoinNewCi :
                              (ptsTo newCi .full (Arm64.leBytes64 newNode) ∗
                               ptsTo (newCi + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (doneEntries.length + 1))) ∗
                               RustBTreeNodeBodyU16 allocOps.block newCi curC) ⊢
                                RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                  newCi newNode (some (doneEntries.length + 1)) curC :=
                            rustBTreeNodeAt_u16_join_child_hdr allocOps.block newCi newNode (doneEntries.length + 1) curC
                          -- Branch on `remE'`: `nil` -> exit (block 13 -> 14), `cons` -> loop (block 6)
                          cases remE' with
                          | nil =>
                              cases remP' with
                              | cons _ _ => simp at hLrp
                              | nil =>
                                cases remC' with
                                | cons _ _ => simp at hLrc
                                | nil =>
                                  have hFullEqE : doneEntries ++ [(curK, ())] = fullEntries := by simpa using hEqE1
                                  have hFullEqP : doneSrcPtrs ++ [curP] = fullPtrs := by simpa using hEqP1
                                  have hFullEqC : c0 :: (doneRestCh ++ [curC]) = fullChildren := by simpa using hEqC1
                                  have hLenDoneFull : doneEntries.length + 1 = fullEntries.length := by
                                    rw [← hFullEqE]; simp
                                  have hUltFalse :
                                      ((BitVec.ofNat 64 (doneEntries.length + 1)).ult (BitVec.ofNat 64 fullEntries.length)) = false := by
                                    rw [hLenDoneFull]; simp [BitVec.ult]
                                  simp only [hUltFalse, Bool.false_eq_true, ↓reduceIte]
                                  -- Block 13: loads `outPtr` from `[ab 0 + 8]`, stores `totalSize` to `[ab 0 + 32]`, `br 14`
                                  v5_ipm_do prog_steps_block
                                  have hTotalSize :
                                      doneEntries.length + ((c0 :: doneRestCh).map BTreeNode.size).sum + curC.size + 1 =
                                        (BTreeNode.internal fullEntries fullChildren).size := by
                                    rw [hSizeStep, hFullEqE, hFullEqC,
                                      BTreeNode.size_internal fullEntries fullChildren (by simp [fullEntries, fullChildren, hchLen])]
                                  have hReachAll :
                                      BTreeCloneReach allocOps.allocStep b0 (.internal fullEntries fullChildren) bNext := by
                                    unfold BTreeCloneReach
                                    have hcRestEq : doneRestCh ++ [curC] = cRest := by
                                      have := hFullEqC; dsimp only [fullChildren] at this
                                      exact List.cons.inj this |>.2
                                    rw [btreeCloneU16Sizes_internal_cons, ← hcRestEq]
                                    exact hReachNext
                                  rw [hTotalSize]
                                  ipm exit
                                  refine Entails.trans ?_
                                    (clone_internal_finish_wp allocOps srcBlock hnn_nz hReachAll hab64
                                      (AtomSep.ptsToU64_to_uninit (ab 0 + 8#64) outPtr))
                                  -- Pack `src` and `newNode` from their completed prefix + final item!
                                  have hSrcKsFull :
                                      (ptsTo (nodePtr + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                                       ptsToU16 (nodePtr + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full curK) ⊢
                                        ptsTo (nodePtr + 12#64) .full (u16ListBytes (fullEntries.map Prod.fst)) := by
                                    rw [← hFullEqE, List.map_append, List.map_cons, List.map_nil]
                                    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using
                                      ptsTo_u16ListBytes_snoc (nodePtr + 12#64) (doneEntries.map Prod.fst) curK (by simp; omega)
                                  have hSrcEsFull :
                                      (ptsTo (nodePtr + 40#64) .full (usizeListBytes doneSrcPtrs) ∗
                                       ptsToU64 (nodePtr + BitVec.ofNat 64 (40 + 8 * (doneEntries.length + 1))) .full curP) ⊢
                                        ptsTo (nodePtr + 40#64) .full (usizeListBytes fullPtrs) := by
                                    rw [← hFullEqP, ← hLdp]
                                    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using
                                      ptsTo_usizeListBytes_snoc (nodePtr + 40#64) doneSrcPtrs curP (by omega)
                                  have hSrcChFull :
                                      (RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                         nodePtr 0 doneSrcPtrs (c0 :: doneRestCh) ∗
                                       RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                         curP nodePtr (some (doneEntries.length + 1)) curC) ⊢
                                        RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                          nodePtr 0 fullPtrs fullChildren := by
                                    rw [← hFullEqP, ← hFullEqC, ← hLdp]
                                    exact rustBTreeChildrenAt_snoc srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                      nodePtr doneSrcPtrs (c0 :: doneRestCh) curP curC (by simp [hLdp, hLdc])
                                  have hNewKsFull :
                                      (ptsTo (newNode + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                                       ptsToU16 (newNode + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full curK) ⊢
                                        ptsTo (newNode + 12#64) .full (u16ListBytes (fullEntries.map Prod.fst)) := by
                                    rw [← hFullEqE, List.map_append, List.map_cons, List.map_nil]
                                    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using
                                      ptsTo_u16ListBytes_snoc (newNode + 12#64) (doneEntries.map Prod.fst) curK (by simp; omega)
                                  have hNewEsFull :
                                      (ptsTo (newNode + 40#64) .full (usizeListBytes doneNewPtrs) ∗
                                       ptsToU64 (newNode + BitVec.ofNat 64 (40 + 8 * (doneEntries.length + 1))) .full newCi) ⊢
                                        ptsTo (newNode + 40#64) .full (usizeListBytes (doneNewPtrs ++ [newCi])) := by
                                    rw [← hLdn]
                                    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using
                                      ptsTo_usizeListBytes_snoc (newNode + 40#64) doneNewPtrs newCi (by omega)
                                  have hNewChFull :
                                      (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                         newNode 0 doneNewPtrs (c0 :: doneRestCh) ∗
                                       (ptsTo newCi .full (Arm64.leBytes64 newNode) ∗
                                        ptsTo (newCi + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (doneEntries.length + 1))) ∗
                                        RustBTreeNodeBodyU16 allocOps.block newCi curC)) ⊢
                                        RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                          newNode 0 (doneNewPtrs ++ [newCi]) fullChildren := by
                                    refine Entails.trans (sepConj_mono_right _ hJoinNewCi) ?_
                                    rw [← hFullEqC, ← hLdn]
                                    exact rustBTreeChildrenAt_snoc allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                      newNode doneNewPtrs (c0 :: doneRestCh) newCi curC (by simp [hLdn, hLdc])
                                  have hPackSrcF :
                                      (srcBlock nodePtr 136 ∗
                                       ptsToU64 nodePtr .full parentPtr ∗
                                       srcPIdxSlot ∗
                                       ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 fullEntries.length) ∗
                                       ptsToUninit (nodePtr + 34#64) 6 ∗
                                       (ptsTo (nodePtr + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                                        ptsToU16 (nodePtr + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full curK) ∗
                                       ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * fullEntries.length))
                                         (2 * (BTREE_CAPACITY - fullEntries.length)) ∗
                                       (ptsTo (nodePtr + 40#64) .full (usizeListBytes doneSrcPtrs) ∗
                                        ptsToU64 (nodePtr + BitVec.ofNat 64 (40 + 8 * (doneEntries.length + 1))) .full curP) ∗
                                       ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * fullPtrs.length))
                                         (8 * (BTREE_MAX_EDGES - fullPtrs.length)) ∗
                                       (RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                          nodePtr 0 doneSrcPtrs (c0 :: doneRestCh) ∗
                                        RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                          curP nodePtr (some (doneEntries.length + 1)) curC)) ⊢
                                        RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                          nodePtr parentPtr parentIdx? (.internal fullEntries fullChildren) := by
                                    refine Entails.trans
                                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                        (sepConj_mono_right _ (sepConj_mono_right _
                                          (sepConj_mono hSrcKsFull (sepConj_mono_right _
                                            (sepConj_mono hSrcEsFull (sepConj_mono_right _ hSrcChFull))))))))) ?_
                                    rw [rustBTreeNodeAt_internal_u16_open]
                                    ipm enter; ipm goal exists fullPtrs
                                    dsimp only [srcPIdxSlot]
                                    ipm frame!
                                    · exact ⟨by dsimp only [fullPtrs, fullChildren]; simp [hcpLen],
                                        by dsimp only [fullEntries, fullChildren]; simp [hchLen], by omega⟩
                                    · exact ⟨hs_nz, hs_al, by omega, by dsimp only [fullEntries]; simp [hlen]⟩
                                  have hPackNewF :
                                      (allocOps.block newNode 136 ∗
                                       ptsToU64 newNode .full 0#64 ∗
                                       ptsToUninit (newNode + 8#64) 2 ∗
                                       ptsToU16 (newNode + 10#64) .full (BitVec.ofNat 16 fullEntries.length) ∗
                                       ptsToUninit (newNode + 34#64) 6 ∗
                                       (ptsTo (newNode + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                                        ptsToU16 (newNode + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full curK) ∗
                                       ptsToUninit (newNode + BitVec.ofNat 64 (12 + 2 * (doneEntries.length + 1)))
                                         (2 * (BTREE_CAPACITY - (doneEntries.length + 1))) ∗
                                       (ptsTo (newNode + 40#64) .full (usizeListBytes doneNewPtrs) ∗
                                        ptsToU64 (newNode + BitVec.ofNat 64 (40 + 8 * (doneEntries.length + 1))) .full newCi) ∗
                                       ptsToUninit (newNode + BitVec.ofNat 64 (40 + 8 * (doneNewPtrs ++ [newCi]).length))
                                         (8 * (BTREE_MAX_EDGES - (doneNewPtrs ++ [newCi]).length)) ∗
                                       (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                          newNode 0 doneNewPtrs (c0 :: doneRestCh) ∗
                                        (ptsTo newCi .full (Arm64.leBytes64 newNode) ∗
                                         ptsTo (newCi + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (doneEntries.length + 1))) ∗
                                         RustBTreeNodeBodyU16 allocOps.block newCi curC))) ⊢
                                        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                          newNode 0#64 none (.internal fullEntries fullChildren) := by
                                    refine Entails.trans
                                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                        (sepConj_mono_right _ (sepConj_mono_right _
                                          (sepConj_mono hNewKsFull (sepConj_mono_right _
                                            (sepConj_mono hNewEsFull (sepConj_mono_right _ hNewChFull))))))))) ?_
                                    rw [hLenDoneFull, rustBTreeNodeAt_internal_u16_open]
                                    ipm enter; ipm goal exists (doneNewPtrs ++ [newCi]); ipm frame!
                                    · exact ⟨by rw [← hFullEqC]; simp [hLdn, hLdc],
                                        by dsimp only [fullEntries, fullChildren]; simp [hchLen], by omega⟩
                                    · exact ⟨hnn_nz, hnn_al, by omega, by dsimp only [fullEntries]; simp [hlen]⟩
                                  refine Entails.trans ?_
                                    (sepConj_mono hPackSrcF (sepConj_mono hPackNewF Entails.rfl))
                                  ipm enter
                                  rw [hNewLen16, hPIdx16, hFullEqE]
                                  have hNewPtrsLen : (doneNewPtrs ++ [newCi]).length = doneEntries.length + 1 + 1 := by
                                    simp [hLdn]
                                  have hFullPtrsLen : fullPtrs.length = doneEntries.length + 1 + 1 := by
                                    rw [← hFullEqP]; simp [hLdp]
                                  rw [hNewPtrsLen, hFullPtrsLen]
                                  simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte,
                                    List.map_nil, u16ListBytes_nil,
                                    usizeListBytes_nil, ptsTo_nil, rustBTreeChildrenAt_nil]
                                  unfold ptsToU64 ptsToU16
                                  ipm frame!
                          | cons nextE nextRemE =>
                              have hLtNext : doneEntries.length + 1 < fullEntries.length := by
                                have := congrArg List.length hEqE1; simp at this; omega
                              have hUltTrue :
                                  ((BitVec.ofNat 64 (doneEntries.length + 1)).ult (BitVec.ofNat 64 fullEntries.length)) = true := by
                                simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
                                have hfe64 : fullEntries.length < 2 ^ 64 := by
                                  dsimp only [fullEntries]; simp; omega
                                rw [Nat.mod_eq_of_lt (by omega : doneEntries.length + 1 < 2 ^ 64),
                                  Nat.mod_eq_of_lt hfe64]
                                exact hLtNext
                              simp only [hUltTrue, ↓reduceIte]
                              rw [hSizeStep, hAdd6Step]
                              ipm exit
                              refine Entails.trans ?_
                                (ihL (doneEntries ++ [(curK, ())]) (doneSrcPtrs ++ [curP])
                                  (doneNewPtrs ++ [newCi]) remP' (doneRestCh ++ [curC]) remC' bNext
                                  (by simp) hEqE1 hEqP1 hEqC1 hDoneSrc1 hDoneNew1 hDoneCh1
                                  (by simpa using hLrp) (by simpa using hLrc) hReachNext
                                  (hBudStep.2 bNext hReachI))
                              -- Pack the updated `done*` slices for the recursive call to `ihL`!
                              have hSrcKsStep :
                                  (ptsTo (nodePtr + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                                   ptsToU16 (nodePtr + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full curK) ⊢
                                    ptsTo (nodePtr + 12#64) .full (u16ListBytes ((doneEntries ++ [(curK, ())]).map Prod.fst)) := by
                                rw [List.map_append, List.map_cons, List.map_nil]
                                simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using
                                  ptsTo_u16ListBytes_snoc (nodePtr + 12#64) (doneEntries.map Prod.fst) curK (by simp; omega)
                              have hSrcEsStep :
                                  (ptsTo (nodePtr + 40#64) .full (usizeListBytes doneSrcPtrs) ∗
                                   ptsToU64 (nodePtr + BitVec.ofNat 64 (40 + 8 * (doneEntries.length + 1))) .full curP) ⊢
                                    ptsTo (nodePtr + 40#64) .full (usizeListBytes (doneSrcPtrs ++ [curP])) := by
                                rw [← hLdp]
                                simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using
                                  ptsTo_usizeListBytes_snoc (nodePtr + 40#64) doneSrcPtrs curP (by omega)
                              have hSrcChStep :
                                  (RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                     nodePtr 0 doneSrcPtrs (c0 :: doneRestCh) ∗
                                   RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                     curP nodePtr (some (doneEntries.length + 1)) curC) ⊢
                                    RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                      nodePtr 0 (doneSrcPtrs ++ [curP]) (c0 :: (doneRestCh ++ [curC])) := by
                                rw [← hLdp]
                                exact rustBTreeChildrenAt_snoc srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                  nodePtr doneSrcPtrs (c0 :: doneRestCh) curP curC (by simp [hLdp, hLdc])
                              have hNewKsStep :
                                  (ptsTo (newNode + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                                   ptsToU16 (newNode + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full curK) ⊢
                                    ptsTo (newNode + 12#64) .full (u16ListBytes ((doneEntries ++ [(curK, ())]).map Prod.fst)) := by
                                rw [List.map_append, List.map_cons, List.map_nil]
                                simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using
                                  ptsTo_u16ListBytes_snoc (newNode + 12#64) (doneEntries.map Prod.fst) curK (by simp; omega)
                              have hNewEsStep :
                                  (ptsTo (newNode + 40#64) .full (usizeListBytes doneNewPtrs) ∗
                                   ptsToU64 (newNode + BitVec.ofNat 64 (40 + 8 * (doneEntries.length + 1))) .full newCi) ⊢
                                    ptsTo (newNode + 40#64) .full (usizeListBytes (doneNewPtrs ++ [newCi])) := by
                                rw [← hLdn]
                                simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using
                                  ptsTo_usizeListBytes_snoc (newNode + 40#64) doneNewPtrs newCi (by omega)
                              have hNewChStep :
                                  (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                     newNode 0 doneNewPtrs (c0 :: doneRestCh) ∗
                                   (ptsTo newCi .full (Arm64.leBytes64 newNode) ∗
                                    ptsTo (newCi + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (doneEntries.length + 1))) ∗
                                    RustBTreeNodeBodyU16 allocOps.block newCi curC)) ⊢
                                    RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                      newNode 0 (doneNewPtrs ++ [newCi]) (c0 :: (doneRestCh ++ [curC])) := by
                                refine Entails.trans (sepConj_mono_right _ hJoinNewCi) ?_
                                rw [← hLdn]
                                exact rustBTreeChildrenAt_snoc allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                  newNode doneNewPtrs (c0 :: doneRestCh) newCi curC (by simp [hLdn, hLdc])
                              -- Apply the 6 snoc rules via a single `sepConj_mono` chain
                              have hCombine6 :
                                  ((ptsTo (nodePtr + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                                    ptsToU16 (nodePtr + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full curK) ∗
                                   (ptsTo (nodePtr + 40#64) .full (usizeListBytes doneSrcPtrs) ∗
                                    ptsToU64 (nodePtr + BitVec.ofNat 64 (40 + 8 * (doneEntries.length + 1))) .full curP) ∗
                                   (RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                      nodePtr 0 doneSrcPtrs (c0 :: doneRestCh) ∗
                                    RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                      curP nodePtr (some (doneEntries.length + 1)) curC) ∗
                                   (ptsTo (newNode + 12#64) .full (u16ListBytes (doneEntries.map Prod.fst)) ∗
                                    ptsToU16 (newNode + BitVec.ofNat 64 (12 + 2 * doneEntries.length)) .full curK) ∗
                                   (ptsTo (newNode + 40#64) .full (usizeListBytes doneNewPtrs) ∗
                                    ptsToU64 (newNode + BitVec.ofNat 64 (40 + 8 * (doneEntries.length + 1))) .full newCi) ∗
                                   (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                      newNode 0 doneNewPtrs (c0 :: doneRestCh) ∗
                                    (ptsTo newCi .full (Arm64.leBytes64 newNode) ∗
                                     ptsTo (newCi + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (doneEntries.length + 1))) ∗
                                     RustBTreeNodeBodyU16 allocOps.block newCi curC))) ⊢
                                  (ptsTo (nodePtr + 12#64) .full (u16ListBytes ((doneEntries ++ [(curK, ())]).map Prod.fst)) ∗
                                   ptsTo (nodePtr + 40#64) .full (usizeListBytes (doneSrcPtrs ++ [curP])) ∗
                                   RustBTreeChildrenAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                     nodePtr 0 (doneSrcPtrs ++ [curP]) (c0 :: (doneRestCh ++ [curC])) ∗
                                   ptsTo (newNode + 12#64) .full (u16ListBytes ((doneEntries ++ [(curK, ())]).map Prod.fst)) ∗
                                   ptsTo (newNode + 40#64) .full (usizeListBytes (doneNewPtrs ++ [newCi])) ∗
                                   RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                                     newNode 0 (doneNewPtrs ++ [newCi]) (c0 :: (doneRestCh ++ [curC]))) :=
                                sepConj_mono hSrcKsStep (sepConj_mono hSrcEsStep (sepConj_mono hSrcChStep
                                  (sepConj_mono hNewKsStep (sepConj_mono hNewEsStep hNewChStep))))
                              ipm enter
                              rw [hNewLen16, hPIdx16, hDoneLen1, hDoneSrc1, hDoneNew1, hDoneLen1]
                              simp only [Val.encodeLE, Val.asInt, Val.as64, ↓reduceDIte]
                              unfold ptsToU64 ptsToU16
                              ipm frame!
                              ipm exit
                              unfold ptsToU64 ptsToU16 at hCombine6
                              exact Entails.trans (by sep_perm) hCombine6
                  -- Invoke `hLoop6` at the initial state (`doneEntries = []`, `doneSrcPtrs = [p0]`, `doneNewPtrs = [newC0]`)!
                  have hReach2 :
                      BTreeAllocSeqReach allocOps.allocStep
                        (btreeCloneU16Sizes c0 ++ 136 :: btreeCloneU16SizesList ([] : List (BTreeNode (BitVec 16) Unit)))
                        b0 b2 := by
                    rw [btreeAllocSeqReach_append]
                    exact ⟨b1, hReach0, b2, hstep2, rfl⟩
                  have hBud2 :
                      BTreeAllocSeqBudget allocOps.canAlloc allocOps.allocStep
                        (btreeCloneU16SizesList cRest) b2 :=
                    hBudAfter0.2 b2 hstep2
                  have hInitLoop :=
                    hLoop6 fullEntries [] [p0] [newC0] pRest [] cRest b2
                      (by simp [fullEntries]) rfl rfl rfl rfl rfl rfl
                      (by simpa [fullEntries] using hcpLen.trans hchLen)
                      (by simpa [fullEntries] using hchLen)
                      hReach2 hBud2
                  simp only [List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, Nat.zero_add, Nat.add_zero] at hInitLoop
                  ipm exit
                  refine Entails.trans ?_ hInitLoop
                  ipm enter
                  dsimp only [fullEntries, fullPtrs, fullChildren, srcPIdxSlot]
                  simp only [List.length_cons, List.length_nil, Val.encodeLE,
                    u16ListBytes_nil, ptsTo_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
                    ptsTo_usize_cons (nodePtr + 40#64) p0 [] (by decide),
                    ptsTo_usize_cons (newNode + 40#64) newC0 [] (by decide),
                    usizeListBytes_nil, sepConj_emp,
                    rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil,
                    BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B, BitVec.add_assoc,
                    show (40#64 : BitVec 64) + 8#64 = 48#64 from rfl,
                    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl,
                    show (16#64 : BitVec 64) + 16#64 = 32#64 from rfl]
                  unfold ptsToU64 ptsToU16
                  ipm frame!
                  ipm exit
                  exact Entails.trans (by sep_perm) hJoinC0

/-! ## 6. Public Exports (`FnSpecAt` & `AbiCallOk`) -/

private theorem clone_subtree_core_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded btreeCloneSubtreeU16CanonAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded btreeCloneSubtreeU16CanonAtom btreeCloneSubtreeU16_hints pl)
    (hAllocCtx : ctx ⊢ allocOps.Ctx)
    (hNoAlloc : pl.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (hAlloc : pl.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (node : BTreeNode (BitVec 16) Unit)
    (outPtr : BitVec 64) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr btreeCloneSubtreeU16CanonAtom.id)
      (btreeCloneSubtreeU16CallSpec allocOps srcBlock nodePtr parentPtr parentIdx? h node outPtr b0) := by
  have hLinked := clone_linked allocOps hCode hVen hAllocCtx hNoAlloc hAlloc
  have hAbi := abiCallOk_of_wpProgCallN_noTpidr hLinked (h + 1)
    (sym := 0) (ccId := 0) (cc := aapcs64Sret 2)
    (sig := aapcs64SretCallSig 2 (cloneStackOf allocOps.allocStackNeed (h + 1) 0) .sysv)
    (spec := V4CallSpec.ofCallSpecSret 0 2
      (btreeCloneSubtreeU16CallSpec allocOps srcBlock nodePtr parentPtr parentIdx? h node outPtr b0))
    clone_cc0_eq
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64Sret 2 _ .sysv (by decide))
    (fun args => by
      dsimp only [V4CallSpec.ofCallSpecSret, mkV4SretSpec,
        ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
      refine ProofLib.Arm64.V4.Bridges.matchGprList_elim3
        (Q := fun a =>
          wpProgCallN arm64V4Arch .erased cloneProg (cloneExt allocOps)
            { tlsBase := 0#64 } (fun o _ => onExit o) (h + 1) 0 0 a
            ((V4CallSpec.ofCallSpecSret 0 2
              (btreeCloneSubtreeU16CallSpec allocOps srcBlock nodePtr parentPtr parentIdx?
                h node outPtr b0)).post a))
        (fun a0 a1 a2 => ?_)
      change (⌜a0 = nodePtr ∧ a1 = BitVec.ofNat 64 h ∧ a2 = outPtr ∧
          BTreeUniformHeight h node ∧ h < 2 ^ 64 ∧
          BTreeCloneBudget allocOps.canAlloc allocOps.allocStep b0 node⌝ ∗
        RustBTreeNodeAt srcBlock btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          nodePtr parentPtr parentIdx? node ∗
        ptsToUninit outPtr 24 ∗
        allocOps.pool b0) ⊢ _
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8, hhwf, hh64, hbud⟩ => ?_
      subst hx0 hx1 hx8
      refine Entails.trans
        (clone_subtree_wp_rec allocOps srcBlock (cfg := { tlsBase := 0#64 })
          h a0 parentPtr a2 parentIdx? node b0 hhwf hh64 hbud) ?_
      refine wpProgCallN_mono_k arm64V4Arch .erased cloneProg _ _ _ (h + 1) (fun rets => ?_) _ _ _
      refine pure_sepConj_elim_left fun hrets => ?_
      subst hrets
      exact Entails.refl _)
  exact fnSpecAt_of_abiCallOk_ofCallSpecSret rfl (Nat.le_refl _) hAbi

private theorem pullPlacementBTree_symAddr_noAllocShim (pl : LinkPlacement)
    (atom : CodeAtom) (targets : BTreeAllocTargets) {allocSym : String}
    (hno : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocSym) :
    (pullPlacementBTree pl btreeCloneSubtreeU16CanonAtom atom targets.symMap).symAddr
      btreeSymNoAllocShim = pl.symAddr allocSym := by
  rw [pullPlacementBTree_symAddr_live pl btreeCloneSubtreeU16CanonAtom atom targets.symMap
    btreeSymNoAllocShim]
  have hmap : targets.symMap btreeSymNoAllocShim = targets.noAllocShim := by
    simp [BTreeAllocTargets.symMap]
  rw [hmap]
  simpa [LinkPlacement.resolveTarget] using hno

private theorem pullPlacementBTree_symAddr_alloc (pl : LinkPlacement)
    (atom : CodeAtom) (targets : BTreeAllocTargets) {allocSym : String}
    (hal : pl.resolveTarget targets.alloc 0 = pl.symAddr allocSym) :
    (pullPlacementBTree pl btreeCloneSubtreeU16CanonAtom atom targets.symMap).symAddr
      btreeSymAlloc = pl.symAddr allocSym := by
  rw [pullPlacementBTree_symAddr_live pl btreeCloneSubtreeU16CanonAtom atom targets.symMap
    btreeSymAlloc]
  have hmap : targets.symMap btreeSymAlloc = targets.alloc := by
    simp [BTreeAllocTargets.symMap, btreeSymAlloc, btreeSymNoAllocShim]
  rw [hmap]
  simpa [LinkPlacement.resolveTarget] using hal

public section

/-- Placement-generic V2 `FnSpecAt` export for any code atom matching
    `BTreeMap::clone::clone_subtree<u16, SetValZST>`. -/
theorem btree_clone_subtree_u16_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (targets : BTreeAllocTargets) (atom : CodeAtom)
    (hmatch : isBTreeCloneSubtreeU16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (node : BTreeNode (BitVec 16) Unit)
    (outPtr : BitVec 64) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeCloneSubtreeU16CallSpec allocOps srcBlock nodePtr parentPtr parentIdx? h node outPtr b0) := by
  let pl' := pullPlacementBTree pl btreeCloneSubtreeU16CanonAtom atom targets.symMap
  have hno' : pl'.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym :=
    pullPlacementBTree_symAddr_noAllocShim pl atom targets hno_alloc_tgt
  have hal' : pl'.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym :=
    pullPlacementBTree_symAddr_alloc pl atom targets halloc_tgt
  let allocOps' := allocOps.rebind btreeSymNoAllocShim btreeSymAlloc hno' hal'
  have hCode' : ctx ⊢ CodeAtomLoaded btreeCloneSubtreeU16CanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeCloneSubtreeU16Atom hmatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded btreeCloneSubtreeU16CanonAtom
      btreeCloneSubtreeU16_hints pl' :=
    Entails.trans hven
      (Entails.trans (atomVeneersLoaded_of_isBTreeCloneSubtreeU16Atom hmatch)
        atomLiveVeneersLoaded_of_atomVeneersLoaded)
  have hRes := clone_subtree_core_fnSpecAt allocOps' srcBlock hCode' hVen' halloc_ctx
    rfl rfl nodePtr parentPtr parentIdx? h node outPtr b0
  have haddr : pl'.atomAddr btreeCloneSubtreeU16CanonAtom.id = pl.atomAddr atom.id :=
    pullPlacementBTree_atomAddr_self pl btreeCloneSubtreeU16CanonAtom atom targets.symMap
  rw [haddr] at hRes
  exact hRes

/-- Placement-generic V2 `FnSpecAt` export for `clone_subtree<u16, SetValZST>` when the linked
    placement has no veneers on `atom`. -/
theorem btree_clone_subtree_u16_fnSpecAt_no_veneers {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (targets : BTreeAllocTargets) (atom : CodeAtom)
    (hmatch : isBTreeCloneSubtreeU16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (node : BTreeNode (BitVec 16) Unit)
    (outPtr : BitVec 64) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeCloneSubtreeU16CallSpec allocOps srcBlock nodePtr parentPtr parentIdx? h node outPtr b0) := by
  let pl' := pullPlacementBTree pl btreeCloneSubtreeU16CanonAtom atom targets.symMap
  have hno' : pl'.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym :=
    pullPlacementBTree_symAddr_noAllocShim pl atom targets hno_alloc_tgt
  have hal' : pl'.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym :=
    pullPlacementBTree_symAddr_alloc pl atom targets halloc_tgt
  let allocOps' := allocOps.rebind btreeSymNoAllocShim btreeSymAlloc hno' hal'
  have hCode' : ctx ⊢ CodeAtomLoaded btreeCloneSubtreeU16CanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeCloneSubtreeU16Atom hmatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded btreeCloneSubtreeU16CanonAtom
      btreeCloneSubtreeU16_hints pl' :=
    atomLiveVeneersLoaded_of_isBTreeCloneSubtreeU16_no_veneers ctx hven
  have hRes := clone_subtree_core_fnSpecAt allocOps' srcBlock hCode' hVen' halloc_ctx
    rfl rfl nodePtr parentPtr parentIdx? h node outPtr b0
  have haddr : pl'.atomAddr btreeCloneSubtreeU16CanonAtom.id = pl.atomAddr atom.id :=
    pullPlacementBTree_atomAddr_self pl btreeCloneSubtreeU16CanonAtom atom targets.symMap
  rw [haddr] at hRes
  exact hRes

/-- Placement-generic `AbiCallOk` export for any code atom matching
    `BTreeMap::clone::clone_subtree<u16, SetValZST>`. -/
theorem btree_clone_subtree_u16_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (targets : BTreeAllocTargets) (atom : CodeAtom)
    (hmatch : isBTreeCloneSubtreeU16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (node : BTreeNode (BitVec 16) Unit)
    (outPtr : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeCloneSubtreeU16Spec allocOps srcBlock nodePtr parentPtr parentIdx? h node outPtr b0) :=
  (abiCallOk_of_fnSpecAt
    (btree_clone_subtree_u16_fnSpecAt allocOps targets atom hmatch hcode hven halloc_ctx
      hno_alloc_tgt halloc_tgt srcBlock nodePtr parentPtr parentIdx? h node outPtr b0)).conseq
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-- Placement-generic `AbiCallOk` export for `clone_subtree<u16, SetValZST>` when the linked
    placement has no veneers on `atom`. -/
theorem btree_clone_subtree_u16_atom_ok_no_veneers {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (targets : BTreeAllocTargets) (atom : CodeAtom)
    (hmatch : isBTreeCloneSubtreeU16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (node : BTreeNode (BitVec 16) Unit)
    (outPtr : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeCloneSubtreeU16Spec allocOps srcBlock nodePtr parentPtr parentIdx? h node outPtr b0) :=
  (abiCallOk_of_fnSpecAt
    (btree_clone_subtree_u16_fnSpecAt_no_veneers allocOps targets atom hmatch hcode hven halloc_ctx
      hno_alloc_tgt halloc_tgt srcBlock nodePtr parentPtr parentIdx? h node outPtr b0)).conseq
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

end

end VerifiedLibraries.RustStd.Collections
