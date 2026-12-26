/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeBulkSteal
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMerge
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeRemoveLeafKvLoop

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.RustStd.Generated.Collections.BTreeRemoveLeafKvUsizeDecomp

/-!
# Verified `Handle<NodeRef<Mut, usize, SetValZST, Leaf>, KV>::remove_leaf_kv` (`250i`)

Proves functional correctness and memory safety for the canonical `250`-instruction (`1000` B)
AArch64 `alloc::collections::btree::remove::Handle<NodeRef<Mut, usize, SetValZST, Leaf>, KV>::remove_leaf_kv`
monomorphization (`x0 = handlePtr`, `x1 = flagPtr`, `sret x8 = outPtr`) using ProofLib V5
Tier-0 `MidProg`, polymorphic over `BTreeMemOps`, `BTreeDeallocOps`, and callee contracts.

## Public Exports (`VerifiedLibraries.RustStd.Collections`)
- `btreeRemoveLeafKvUsizeSpec`: `AbiSpec` contract over `RustBTreeRemoveCtxAt`,
  `RustBTreeRemoveOutAt`, `BTreeRemovePostWf`, and `BTreeFreeReach`.
- `btreeRemoveLeafKvUsizeCallSpec`: V2 `CallSpec.sret2` counterpart.
- `btree_remove_leaf_kv_usize_atom_ok`: modular `AbiCallOk` taking callee `AbiCallOk`s for
  `bulk_steal_left`, `bulk_steal_right`, and `merge_tracking_child_edge`.
- `btree_remove_leaf_kv_usize_atom_ok_no_veneers`: veneer-free convenience variant.
- `btree_remove_leaf_kv_usize_fnSpecAt`: V2 `FnSpecAt` counterpart.
- `btree_remove_leaf_kv_usize_bundled_ok`: turnkey bundle linking the canonical
  `bulk_steal_left`, `bulk_steal_right`, and `merge_tracking_child_edge` atom proofs automatically.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Generated.Collections.BTreeRemoveLeafKvUsizeDecomp

/-! ## 1. Public Specifications (`AbiSpec` & V2 `CallSpec`) -/

public section

/-- Postcondition for `remove_leaf_kv<usize, SetValZST>`:
    writes `(removedKey, newLeafPtr, 0, newEdgeIdx)` into `sretPtr`, updates `*flagPtr` to `1#8`
    iff an internal root dropped to `0` keys (`rootEmpty = true`, leaving `t' = .internal [] [soleChild]`
    ready for caller root-collapse), preserves the exact in-order sequence after erasing `idx`
    and decrements `size` by `1`, and threads node deallocations via `BTreeFreeReach`. -/
@[expose] def btreeRemoveLeafKvUsizePost {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) : SepProp :=
  ∃ₛ (t' : BTreeNode (BitVec 64) Unit) (newLeafPtr : BitVec 64) (newEdgeIdx : Nat)
     (rootEmpty : Bool) (b' : B),
    ⌜t'.toList =
        (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))).toList ∧
      t'.size + 1 =
        (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size ∧
      BTreeRemovePostWf z.length rootEmpty t' ∧
      newLeafPtr ≠ 0#64 ∧
      newEdgeIdx ≤ BTREE_CAPACITY ∧
      BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗
    RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
    ptsToU8 flagPtr .full (if rootEmpty then 1#8 else flagByte) ∗
    RustBTreeRemoveOutAt sretPtr (leafEntries.getD idx (0#64, ())).1 newLeafPtr 0 newEdgeIdx ∗
    RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rootPtr 0#64 none t' ∗
    deallocOps.pool b'

/-- AAPCS64 `sret` contract for
    `Handle<NodeRef<Mut, usize, SetValZST, Leaf>, KV>::remove_leaf_kv(handlePtr, flagPtr)`
    (`x0 = handlePtr`, `x1 = flagPtr`, `x8 = sretPtr`). -/
@[expose] def btreeRemoveLeafKvUsizeSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) : AbiSpec where
  stackNeed := 464 + deallocOps.deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = handlePtr ∧ rb.x1 = flagPtr ∧ rb.x8 = sretPtr ∧
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
      BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
      (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
       else BTreeLenWf false (.leaf leafEntries))⌝ ∗
    RustBTreeRemoveCtxAt deallocOps.block handlePtr flagPtr sretPtr rootPtr leafPtr
      leafEntries z idx flagByte ∗
    deallocOps.pool b0
  post := fun _ _ =>
    btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
      leafEntries z idx flagByte b0

#derive_abi_frames btreeRemoveLeafKvUsizeSpec

/-- V2 `CallSpec.sret2` counterpart of `btreeRemoveLeafKvUsizeSpec`. -/
@[expose] def btreeRemoveLeafKvUsizeCallSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) : CallSpec :=
  CallSpec.sret2 (464 + deallocOps.deallocStackNeed)
    (pre := fun x8 x0 x1 =>
      ⌜x0 = handlePtr ∧ x1 = flagPtr ∧ x8 = sretPtr ∧
        BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
        BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
        (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
         else BTreeLenWf false (.leaf leafEntries))⌝ ∗
      RustBTreeRemoveCtxAt deallocOps.block handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte ∗
      deallocOps.pool b0)
    (post := fun _ _ _ =>
      btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte b0)

end

/-! ## 2. Decompiler Metadata, Tier-0 `MidProg` Environment, & Linking -/

private theorem rem_cc_eq : btreeRemoveLeafKvUsize_cc = aapcs64Sret 2 := by decide
private theorem rem_cc0_eq :
    btreeRemoveLeafKvUsize_ccTable.lookup 0 = some (aapcs64Sret 2) := by decide
private theorem rem_cc1_eq :
    btreeRemoveLeafKvUsize_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
private theorem rem_cc2_eq :
    btreeRemoveLeafKvUsize_ccTable.lookup 2 = some (aapcs64Sret 3) := by decide
private theorem rem_cc3_eq :
    btreeRemoveLeafKvUsize_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide
private theorem rem_frameSize_eq : btreeRemoveLeafKvUsize_hints.frameSize = 320 := rfl

private theorem rem_ab0_align {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout btreeRemoveLeafKvUsize_hints.frameSize
      btreeRemoveLeafKvUsize_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hLay with ⟨sp0, hsp16, rfl⟩
  have hOff : (frameChunkAllocaOffAux (-(btreeRemoveLeafKvUsize_hints.frameSize : Int)) 0
      btreeRemoveLeafKvUsize_hints.chunks).getD (-(btreeRemoveLeafKvUsize_hints.frameSize : Int)) =
      -320 := by decide
  have hEq : frameChunksAb sp0 btreeRemoveLeafKvUsize_hints.frameSize
      btreeRemoveLeafKvUsize_hints.chunks 0 = sp0 - 320#64 := by
    simp only [frameChunksAb, hOff]
    rw [show L1.intToBv64 (-320) = -320#64 by decide]
    bv_omega
  rw [hEq]; bv_omega

private theorem ptsToU64_to_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p (Arm64.leBytes64 v)
  have h8 : (Arm64.leBytes64 v).length = 8 := by simp [Arm64.leBytes64]
  rwa [h8] at h

private structure RemBulkStealArg where
  ctxPtr      : BitVec 64
  parentPtr   : BitVec 64
  leftEdgeIdx : Nat
  childH      : Nat
  leftPtr     : BitVec 64
  rightPtr    : BitVec 64
  sep         : BitVec 64
  left        : BTreeNode (BitVec 64) Unit
  right       : BTreeNode (BitVec 64) Unit
  count       : Nat

private structure RemMergeTrackArg (B : Type) where
  ctxPtr    : BitVec 64
  parentPtr : BitVec 64
  gp        : BitVec 64
  gpi       : Option Nat
  pLks      : List (BitVec 64 × Unit)
  pRks      : List (BitVec 64 × Unit)
  pLps      : List (BitVec 64)
  pRps      : List (BitVec 64)
  pLcs      : List (BTreeNode (BitVec 64) Unit)
  pRcs      : List (BTreeNode (BitVec 64) Unit)
  leftPtr   : BitVec 64
  rightPtr  : BitVec 64
  left      : BTreeNode (BitVec 64) Unit
  sep       : BitVec 64
  right     : BTreeNode (BitVec 64) Unit
  childH    : Nat
  isRight   : Bool
  edgeIdx   : Nat
  sretPtr   : BitVec 64
  b         : B

private def remSymAddr (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64) :
    SymId → BitVec 64
  | 0 => memmoveAddr
  | 1 => mergeAddr
  | 2 => stealLAddr
  | 3 => stealRAddr
  | 4 => deallocAddr
  | 5 => memcpyAddr
  | 6 => entryAddr
  | _ => 0#64

private def remStackOf (deallocStack : Nat) : SymId → Nat
  | 0 => 0
  | 1 => 144 + deallocStack
  | 2 => 96
  | 3 => 96
  | 4 => deallocStack
  | 5 => 0
  | 6 => 464 + deallocStack
  | _ => 0

private def remMemmovePre (x : BitVec 64 × List (BitVec 8) × Nat × Nat)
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

private def remMemmovePost (x : BitVec 64 × List (BitVec 8) × Nat × Nat)
    (xs _ : List (BitVec 64)) : SepProp :=
  match xs with
  | [_, _, x2] =>
      ptsTo x.1 .full
        (AtomSep.Pure.writeSlice x.2.1 x.2.2.1
          (AtomSep.Pure.readSlice x.2.1 x.2.2.2 x2.toNat))
  | _ => ⌜False⌝

private def remMemcpyPre (x : Dfrac × List (BitVec 8)) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
      ⌜x.2.length = x2.toNat ∧
        x0.toNat + x2.toNat ≤ 2 ^ 64 ∧
        x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 x2.toNat ∗
      ptsTo x1 x.1 x.2
  | _ => ⌜False⌝

private def remMemcpyPost (x : Dfrac × List (BitVec 8)) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, _] => ptsTo x0 .full x.2 ∗ ptsTo x1 x.1 x.2
  | _ => ⌜False⌝

private def remDeallocPre {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (x : B × BitVec 64 × Bool)
    (xs : List (BitVec 64)) : SepProp :=
  let req := if x.2.2 then 200 else 104
  match xs with
  | [x0, x1, x2] =>
      ⌜x0 = x.2.1 ∧ x1 = BitVec.ofNat 64 req ∧ x2 = 8#64⌝ ∗
      ptsToUninit x.2.1 req ∗ block x.2.1 req ∗ pool x.1
  | _ => ⌜False⌝

private def remDeallocPost {B : Type} (pool : B → SepProp)
    (deallocStep : B → Nat → B → Prop) (x : B × BitVec 64 × Bool)
    (_ _ : List (BitVec 64)) : SepProp :=
  let req := if x.2.2 then 200 else 104
  ∃ₛ b' : B, ⌜deallocStep x.1 req b'⌝ ∗ pool b'

private def remStealLeftPre (block : BitVec 64 → Nat → SepProp) (a : RemBulkStealArg)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
      ⌜x0 = a.ctxPtr ∧ x1 = BitVec.ofNat 64 a.count ∧
        1 ≤ a.count ∧ a.count ≤ a.left.entries.length ∧
        a.right.entries.length + a.count ≤ BTREE_CAPACITY⌝ ∗
      RustBTreeBalancingCtxAt block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
        a.leftPtr a.rightPtr a.sep a.left a.right
  | _ => ⌜False⌝

private def remStealLeftPost (block : BitVec 64 → Nat → SepProp) (a : RemBulkStealArg)
    (_ _ : List (BitVec 64)) : SepProp :=
  match stealFromLeft a.count a.left (a.sep, ()) a.right with
  | some (left', sep', right') =>
      RustBTreeBalancingCtxAt block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
        a.leftPtr a.rightPtr sep'.1 left' right'
  | none => ⌜False⌝

private def remStealRightPre (block : BitVec 64 → Nat → SepProp) (a : RemBulkStealArg)
    (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
      ⌜x0 = a.ctxPtr ∧ x1 = BitVec.ofNat 64 a.count ∧
        1 ≤ a.count ∧ (a.childH = 0 ∨ a.count ≤ 5) ∧
        a.count ≤ a.right.entries.length ∧
        a.left.entries.length + a.count ≤ BTREE_CAPACITY⌝ ∗
      RustBTreeBalancingCtxAt block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
        a.leftPtr a.rightPtr a.sep a.left a.right
  | _ => ⌜False⌝

private def remStealRightPost (block : BitVec 64 → Nat → SepProp) (a : RemBulkStealArg)
    (_ _ : List (BitVec 64)) : SepProp :=
  match stealFromRight a.count a.left (a.sep, ()) a.right with
  | some (left', sep', right') =>
      RustBTreeBalancingCtxAt block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
        a.leftPtr a.rightPtr sep'.1 left' right'
  | none => ⌜False⌝

private def remMergeTrackPre {B : Type} (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (a : RemMergeTrackArg B) (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
      ⌜x0 = a.ctxPtr ∧
        x1 = (if a.isRight then 1#64 else 0#64) ∧
        x2 = BitVec.ofNat 64 a.edgeIdx ∧
        x8 = a.sretPtr ∧
        a.edgeIdx ≤ (if a.isRight then a.right.entries.length else a.left.entries.length) ∧
        a.left.entries.length + 1 + a.right.entries.length ≤ BTREE_CAPACITY ∧
        a.pLps.length = a.pLks.length ∧ a.pLcs.length = a.pLks.length ∧
        a.pRps.length = a.pRks.length ∧ a.pRcs.length = a.pRks.length ∧
        (a.childH = 0 → a.left.isLeaf = true ∧ a.right.isLeaf = true) ∧
        (0 < a.childH → a.left.isLeaf = false ∧ a.right.isLeaf = false) ∧
        a.childH + 1 < 2 ^ 64 ∧
        a.sretPtr ≠ 0#64 ∧ a.sretPtr.toNat % 8 = 0 ∧ a.sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      BTreeBalancingCtxHdrAt a.ctxPtr a.parentPtr (a.childH + 1) a.pLks.length
        a.leftPtr a.childH a.rightPtr a.childH ∗
      ptsToUninit a.sretPtr 24 ∗
      RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        a.parentPtr a.gp a.gpi
        (a.pLks ++ (a.sep, ()) :: a.pRks)
        (a.pLps ++ a.leftPtr :: a.rightPtr :: a.pRps)
        (a.pLcs ++ a.left :: a.right :: a.pRcs) ∗
      pool a.b
  | _ => ⌜False⌝

private def remMergeTrackPost {B : Type} (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop) (a : RemMergeTrackArg B)
    (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ∃ₛ (merged : BTreeNode (BitVec 64) Unit) (newEdgeIdx : Nat) (b' : B),
    ⌜mergeTrackingChildEdge a.left (a.sep, ()) a.right a.isRight a.edgeIdx = some (merged, newEdgeIdx) ∧
      deallocStep a.b (if a.childH = 0 then 104 else 200) b'⌝ ∗
    BTreeBalancingCtxHdrAt a.ctxPtr a.parentPtr (a.childH + 1) a.pLks.length
      a.leftPtr a.childH a.rightPtr a.childH ∗
    BTreeMergeTrackingSretAt a.sretPtr a.leftPtr a.childH newEdgeIdx ∗
    RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      a.parentPtr a.gp a.gpi
      (a.pLks ++ a.pRks)
      (a.pLps ++ a.leftPtr :: a.pRps)
      (a.pLcs ++ merged :: a.pRcs) ∗
    pool b'

private def remBaseEnv (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64) :
    Arm64EnvCtx where
  symAddr := remSymAddr entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := btreeRemoveLeafKvUsize_ccTable

private def remExt {B : Type} (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64) :
    Arm64EnvCtx :=
  ((((((remBaseEnv entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr).withCallFam 0 1
      (fun x : BitVec 64 × List (BitVec 8) × Nat × Nat =>
        mkV4GprSpec 1 3 0 (remMemmovePre x) (remMemmovePost x))).withCallFam 1 2
      (fun a : RemMergeTrackArg B =>
        mkV4SretSpec 2 3 (remMergeTrackPre pool block a)
          (remMergeTrackPost pool block deallocStep a))).withCallFam 2 3
      (fun a : RemBulkStealArg =>
        mkV4GprSpec 3 2 0 (remStealLeftPre block a) (remStealLeftPost block a))).withCallFam 3 3
      (fun a : RemBulkStealArg =>
        mkV4GprSpec 3 2 0 (remStealRightPre block a) (remStealRightPost block a))).withCallFam 4 1
      (fun x : B × BitVec 64 × Bool =>
        mkV4GprSpec 1 3 0 (remDeallocPre pool block x) (remDeallocPost pool deallocStep x))).withCallFam 5 1
      (fun x : Dfrac × List (BitVec 8) =>
        mkV4GprSpec 1 3 0 (remMemcpyPre x) (remMemcpyPost x))

private theorem remExt_call_memmove {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (x : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr).calls 0 1 (mkV4GprSpec 1 3 0 (remMemmovePre x) (remMemmovePost x)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 0 1 _ x)))))

private theorem remExt_call_mergeTrack {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (a : RemMergeTrackArg B) :
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr).calls 1 2
      (mkV4SretSpec 2 3 (remMergeTrackPre pool block a) (remMergeTrackPost pool block deallocStep a)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 1 2 _ a))))

private theorem remExt_call_stealLeft {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (a : RemBulkStealArg) :
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr).calls 2 3
      (mkV4GprSpec 3 2 0 (remStealLeftPre block a) (remStealLeftPost block a)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 2 3 _ a)))

private theorem remExt_call_stealRight {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (a : RemBulkStealArg) :
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr).calls 3 3
      (mkV4GprSpec 3 2 0 (remStealRightPre block a) (remStealRightPost block a)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 3 3 _ a))

private theorem remExt_call_dealloc {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (x : B × BitVec 64 × Bool) :
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr).calls 4 1
      (mkV4GprSpec 1 3 0 (remDeallocPre pool block x) (remDeallocPost pool deallocStep x)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 4 1 _ x)

private theorem remExt_call_memcpy {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (x : Dfrac × List (BitVec 8)) :
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr).calls 5 1
      (mkV4GprSpec 1 3 0 (remMemcpyPre x) (remMemcpyPost x)) :=
  Arm64EnvCtx.withCallFam_self _ 5 1 _ x

private def remProg : MidProg :=
  MidProg.add MidProg.empty 6
    { fn := btreeRemoveLeafKvUsize_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeRemoveLeafKvUsize_hints.frameSize
        btreeRemoveLeafKvUsize_hints.chunks }

private abbrev remCtx {B : Type} (onExit : ProcessOutcome → Prop)
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := remProg
  ext := remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
    deallocAddr memcpyAddr
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := btreeRemoveLeafKvUsize_l2
  ab := ab
  post := fun rets =>
    |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeRemoveLeafKvUsize_l2.allocas ab ∗ postFn rets)
  tailPost := fun rets =>
    |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeRemoveLeafKvUsize_l2.allocas ab ∗ postFn rets)

private theorem remExtSound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (entryAddr mergeAddr stealLAddr stealRAddr : BitVec 64)
    (hstealL_ok : ∀ (a : RemBulkStealArg),
      AbiCallOk onExit stealLAddr ctx
        (btreeBulkStealLeftUsizeSpec deallocOps.block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
          a.leftPtr a.rightPtr a.sep a.left a.right a.count))
    (hstealR_ok : ∀ (a : RemBulkStealArg),
      AbiCallOk onExit stealRAddr ctx
        (btreeBulkStealRightUsizeSpec deallocOps.block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
          a.leftPtr a.rightPtr a.sep a.left a.right a.count))
    (hmerge_ok : ∀ (a : RemMergeTrackArg B),
      AbiCallOk onExit mergeAddr ctx
        (btreeMergeTrackingUsizeSpec deallocOps a.ctxPtr a.parentPtr a.gp a.gpi
          a.pLks a.pRks a.pLps a.pRps a.pLcs a.pRcs a.leftPtr a.rightPtr
          a.left a.sep a.right a.childH a.isRight a.edgeIdx a.sretPtr a.b)) :
    Arm64ExtSound onExit ctx
      (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr (pl.symAddr memOps.memmoveSym) mergeAddr stealLAddr stealRAddr
        (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym))
      (remStackOf deallocOps.deallocStackNeed) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (remBaseEnv entryAddr (pl.symAddr memOps.memmoveSym) mergeAddr stealLAddr stealRAddr
        (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym))
      (remStackOf deallocOps.deallocStackNeed) .sysv := by
    intro _ _ _ _ _ h; exact False.elim h
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x : BitVec 64 × List (BitVec 8) × Nat × Nat =>
      memmoveInBufSpec x.1 x.2.1 x.2.2.1 x.2.2.2)
    (preFn := remMemmovePre) (postFn := remMemmovePost)
    h0 rem_cc1_eq (fun _ => Nat.le_refl _)
    (fun x rb => by dsimp only [aapcs64GprVals, remMemmovePre, memmoveInBufSpec]; exact Entails.rfl)
    (fun x rb _ => by
      dsimp only [aapcs64GprVals, remMemmovePost, memmoveInBufSpec]
      exact sepConj_elim_left _ _)
    (fun x => (memOps.memmove_in_buf_ok x.1 x.2.1 x.2.2.1 x.2.2.2).mono_ctx hmem_ctx)
  have h2 := arm64ExtSound_withCallFam_sret (sym := 1) (ccId := 2) (nArgs := 3)
    (abiSpec := fun a : RemMergeTrackArg B =>
      btreeMergeTrackingUsizeSpec deallocOps a.ctxPtr a.parentPtr a.gp a.gpi
        a.pLks a.pRks a.pLps a.pRps a.pLcs a.pRcs a.leftPtr a.rightPtr
        a.left a.sep a.right a.childH a.isRight a.edgeIdx a.sretPtr a.b)
    (preFn := remMergeTrackPre deallocOps.pool deallocOps.block)
    (postFn := remMergeTrackPost deallocOps.pool deallocOps.block deallocOps.deallocStep)
    h1 rem_cc2_eq (fun _ => Nat.le_refl _)
    (fun a rb => by
      dsimp only [aapcs64GprVals, remMergeTrackPre, btreeMergeTrackingUsizeSpec]; exact Entails.rfl)
    (fun a rb _ => by
      dsimp only [aapcs64GprVals, remMergeTrackPost, btreeMergeTrackingUsizeSpec]; exact Entails.rfl)
    (fun a => hmerge_ok a)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 0)
    (abiSpec := fun a : RemBulkStealArg =>
      btreeBulkStealLeftUsizeSpec deallocOps.block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
        a.leftPtr a.rightPtr a.sep a.left a.right a.count)
    (preFn := remStealLeftPre deallocOps.block) (postFn := remStealLeftPost deallocOps.block)
    h2 rem_cc3_eq (fun _ => Nat.le_refl _)
    (fun a rb => by
      dsimp only [aapcs64GprVals, remStealLeftPre, btreeBulkStealLeftUsizeSpec]; exact Entails.rfl)
    (fun a rb _ => by
      dsimp only [aapcs64GprVals, remStealLeftPost, btreeBulkStealLeftUsizeSpec]; exact Entails.rfl)
    (fun a => hstealL_ok a)
  have h4 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 3) (nArgs := 2) (nRets := 0)
    (abiSpec := fun a : RemBulkStealArg =>
      btreeBulkStealRightUsizeSpec deallocOps.block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
        a.leftPtr a.rightPtr a.sep a.left a.right a.count)
    (preFn := remStealRightPre deallocOps.block) (postFn := remStealRightPost deallocOps.block)
    h3 rem_cc3_eq (fun _ => Nat.le_refl _)
    (fun a rb => by
      dsimp only [aapcs64GprVals, remStealRightPre, btreeBulkStealRightUsizeSpec]; exact Entails.rfl)
    (fun a rb _ => by
      dsimp only [aapcs64GprVals, remStealRightPost, btreeBulkStealRightUsizeSpec]; exact Entails.rfl)
    (fun a => hstealR_ok a)
  have h5 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x : B × BitVec 64 × Bool =>
      btreeDeallocSpec deallocOps.pool deallocOps.block deallocOps.deallocStep
        x.1 x.2.1 (if x.2.2 then 200 else 104) deallocOps.deallocStackNeed)
    (preFn := remDeallocPre deallocOps.pool deallocOps.block)
    (postFn := remDeallocPost deallocOps.pool deallocOps.deallocStep)
    h4 rem_cc1_eq (fun _ => Nat.le_refl _)
    (fun x rb => by dsimp only [aapcs64GprVals, remDeallocPre, btreeDeallocSpec]; exact Entails.rfl)
    (fun x rb _ => by dsimp only [aapcs64GprVals, remDeallocPost, btreeDeallocSpec]; exact Entails.rfl)
    (fun x => (deallocOps.rust_dealloc_ok x.1 x.2.1 (if x.2.2 then 200 else 104)
      (by cases x.2.2 <;> decide)).mono_ctx hdealloc_ctx)
  have h6 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 5) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun x : Dfrac × List (BitVec 8) => memcpyUninitSpec x.1 x.2)
    (preFn := remMemcpyPre) (postFn := remMemcpyPost)
    h5 rem_cc1_eq (fun _ => Nat.le_refl _)
    (fun x rb => by dsimp only [aapcs64GprVals, remMemcpyPre, memcpyUninitSpec]; exact Entails.rfl)
    (fun x rb _ => by
      dsimp only [aapcs64GprVals, remMemcpyPost, memcpyUninitSpec]
      exact Entails.trans (by sep_perm : _ ⊢ (ptsTo rb.x0 .full x.2 ∗ ptsTo rb.x1 x.1 x.2) ∗ _)
        (sepConj_elim_left _ _))
    (fun x => (memOps.memcpy_uninit_ok x.1 x.2).mono_ctx hmem_ctx)
  exact h6

private theorem remLinked {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeRemoveLeafKvUsizeCanonAtom
      (pullPlacementBTree pl btreeRemoveLeafKvUsizeCanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomLiveVeneersLoaded btreeRemoveLeafKvUsizeCanonAtom btreeRemoveLeafKvUsize_hints
      (pullPlacementBTree pl btreeRemoveLeafKvUsizeCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL_ok : ∀ (a : RemBulkStealArg),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeBulkStealLeftUsizeSpec deallocOps.block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
          a.leftPtr a.rightPtr a.sep a.left a.right a.count))
    (hstealR_ok : ∀ (a : RemBulkStealArg),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeBulkStealRightUsizeSpec deallocOps.block a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
          a.leftPtr a.rightPtr a.sep a.left a.right a.count))
    (hmerge_ok : ∀ (a : RemMergeTrackArg B),
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMergeTrackingUsizeSpec deallocOps a.ctxPtr a.parentPtr a.gp a.gpi
          a.pLks a.pRks a.pLps a.pRps a.pLcs a.pRcs a.leftPtr a.rightPtr
          a.left a.sep a.right a.childH a.isRight a.edgeIdx a.sretPtr a.b)) :
    Arm64ProgLinked onExit ctx remProg
      (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
        (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
        (pl.resolveTarget targets.mergeTracking 0)
        (pl.resolveTarget targets.bulkStealLeft 0)
        (pl.resolveTarget targets.bulkStealRight 0)
        (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym))
      (remStackOf deallocOps.deallocStackNeed) .sysv := by
  let pl' := pullPlacementBTree pl btreeRemoveLeafKvUsizeCanonAtom atom targets.symMap
  have hExt := remExtSound memOps deallocOps hmem_ctx hdealloc_ctx (pl.atomAddr atom.id)
    (pl.resolveTarget targets.mergeTracking 0)
    (pl.resolveTarget targets.bulkStealLeft 0)
    (pl.resolveTarget targets.bulkStealRight 0)
    hstealL_ok hstealR_ok hmerge_ok
  refine (arm64ProgLinked_empty hExt).add (by exact rem_cc0_eq) ?_
  intro envCtx hSym _ _ hEnvCalls
  have hLower := btreeRemoveLeafKvUsize_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
    (144 + deallocOps.deallocStackNeed)
    (fun d => remStackOf deallocOps.deallocStackNeed d.sym)
    hcode hven
    (by
      intro d hd
      simp only [btreeRemoveLeafKvUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [remStackOf] <;> omega)
    (by
      intro d calleeCc sig spec hd hLk hSig hCall
      simp only [btreeRemoveLeafKvUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · have hFn := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymMemmove false) 0 =
            (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
              (pl.resolveTarget targets.mergeTracking 0)
              (pl.resolveTarget targets.bulkStealLeft 0)
              (pl.resolveTarget targets.bulkStealRight 0)
              (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym)).symAddr 0 := by
          simp only [pl', pullPlacementBTree_resolveTarget_memmove, BTreeRemoveLeafKvTargets.symMap,
            beq_self_eq_true, ↓reduceIte, hmm_tgt, remExt, remBaseEnv, remSymAddr,
            Arm64EnvCtx.withCallFam_symAddr]
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemmove false) 0) _
        rw [hAddr]; exact hFn
      · have hFn := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymMergeTracking false) 0 =
            (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
              (pl.resolveTarget targets.mergeTracking 0)
              (pl.resolveTarget targets.bulkStealLeft 0)
              (pl.resolveTarget targets.bulkStealRight 0)
              (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym)).symAddr 1 := by
          simp only [pl', pullPlacementBTree_resolveTarget_mergeTracking, BTreeRemoveLeafKvTargets.symMap,
            remExt, remBaseEnv, remSymAddr, Arm64EnvCtx.withCallFam_symAddr]
          simp [btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc, btreeSymBulkStealLeft,
            btreeSymBulkStealRight, btreeSymMergeTracking]
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMergeTracking false) 0) _
        rw [hAddr]; exact hFn
      · have hFn := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymBulkStealLeft false) 0 =
            (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
              (pl.resolveTarget targets.mergeTracking 0)
              (pl.resolveTarget targets.bulkStealLeft 0)
              (pl.resolveTarget targets.bulkStealRight 0)
              (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym)).symAddr 2 := by
          simp only [pl', pullPlacementBTree_resolveTarget_bulkStealLeft, BTreeRemoveLeafKvTargets.symMap,
            remExt, remBaseEnv, remSymAddr, Arm64EnvCtx.withCallFam_symAddr]
          simp [btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc, btreeSymBulkStealLeft]
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymBulkStealLeft false) 0) _
        rw [hAddr]; exact hFn
      · have hFn := hEnvCalls 3 3 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymBulkStealRight false) 0 =
            (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
              (pl.resolveTarget targets.mergeTracking 0)
              (pl.resolveTarget targets.bulkStealLeft 0)
              (pl.resolveTarget targets.bulkStealRight 0)
              (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym)).symAddr 3 := by
          simp only [pl', pullPlacementBTree_resolveTarget_bulkStealRight, BTreeRemoveLeafKvTargets.symMap,
            remExt, remBaseEnv, remSymAddr, Arm64EnvCtx.withCallFam_symAddr]
          simp [btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc, btreeSymBulkStealLeft,
            btreeSymBulkStealRight]
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymBulkStealRight false) 0) _
        rw [hAddr]; exact hFn
      · have hFn := hEnvCalls 4 1 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymDealloc false) 0 =
            (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
              (pl.resolveTarget targets.mergeTracking 0)
              (pl.resolveTarget targets.bulkStealLeft 0)
              (pl.resolveTarget targets.bulkStealRight 0)
              (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym)).symAddr 4 := by
          simp only [pl', pullPlacementBTree_resolveTarget_dealloc, BTreeRemoveLeafKvTargets.symMap,
            remExt, remBaseEnv, remSymAddr, Arm64EnvCtx.withCallFam_symAddr]
          simpa [btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc] using hde_tgt
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymDealloc false) 0) _
        rw [hAddr]; exact hFn
      · have hFn := hEnvCalls 5 1 calleeCc sig spec hLk hSig hCall
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have hAddr : pl'.resolveTarget (.sym btreeSymMemcpy false) 0 =
            (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
              (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
              (pl.resolveTarget targets.mergeTracking 0)
              (pl.resolveTarget targets.bulkStealLeft 0)
              (pl.resolveTarget targets.bulkStealRight 0)
              (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym)).symAddr 5 := by
          simp only [pl', pullPlacementBTree_resolveTarget_memcpy, BTreeRemoveLeafKvTargets.symMap,
            remExt, remBaseEnv, remSymAddr, Arm64EnvCtx.withCallFam_symAddr]
          simpa [btreeSymMemmove, btreeSymMemcpy] using hmc_tgt
        dsimp only []; change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemcpy false) 0) _
        rw [hAddr]; exact hFn)
  dsimp only [pl'] at hLower
  rw [pullPlacementBTree_atomAddr_self, rem_cc_eq, rem_frameSize_eq] at hLower
  have hStk : 320 + (144 + deallocOps.deallocStackNeed) =
      remStackOf deallocOps.deallocStackNeed 6 := by
    simp [remStackOf]; omega
  rw [hStk] at hLower
  exact hLower

/-! ## 3. Epilogue (Blocks `15` & `14`) & Inner Reparenting Loops (Blocks `28` & `32`) -/

/-- Block `15` (`+0x16c .. +0x190`): write `32`-byte `sret` output `[removedKey, newLeafPtr, 0, newEdgeIdx]`,
    reclaim the `224`-byte local alloca, and return. -/
private theorem rem_blk15_ok {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp)
    (hAb224 : (ab 0).toNat + 224 ≤ 2 ^ 64)
    (sretPtr removedKey newLeafPtr : BitVec 64) (newEdgeIdx : Nat)
    (allocaRest F : SepProp)
    (hReclaim : allocaRest ⊢ |==> ptsToUninit (ab 0) 224)
    (hDone : (RustBTreeRemoveOutAt sretPtr removedKey newLeafPtr 0 newEdgeIdx ∗ F) ⊢ |==> postFn []) :
    (ptsToUninit sretPtr 32 ∗ allocaRest ∗ F) ⊢
      (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
        deallocAddr memcpyAddr ab postFn).wpBlk 15
        [.int .w64 sretPtr, .int .w64 0#64, .int .w64 removedKey,
         .int .w64 (BitVec.ofNat 64 newEdgeIdx), .int .w64 newLeafPtr] := by
  refine Entails.trans (sepConj_mono_left _ (ptsToUninit_split4_u64 sretPtr)) ?_
  prog_steps_block
  have hOut :
      (ptsTo sretPtr .full (Val.encodeLE MemW.w64 (.int .w64 removedKey)) ∗
       ptsTo (sretPtr + 8#64) .full (Val.encodeLE MemW.w64 (.int .w64 newLeafPtr)) ∗
       ptsTo (sretPtr + 16#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
       ptsTo (sretPtr + 24#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 newEdgeIdx)))) =
      RustBTreeRemoveOutAt sretPtr removedKey newLeafPtr 0 newEdgeIdx := rfl
  refine Entails.trans (Q :=
    allocaRest ∗
    ((ptsTo sretPtr .full (Val.encodeLE MemW.w64 (.int .w64 removedKey)) ∗
      ptsTo (sretPtr + 8#64) .full (Val.encodeLE MemW.w64 (.int .w64 newLeafPtr)) ∗
      ptsTo (sretPtr + 16#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
      ptsTo (sretPtr + 24#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 newEdgeIdx)))) ∗ F))
    (by ipm enter; ipm frame!) ?_
  rw [hOut]
  refine Entails.trans (bupd_pair hReclaim hDone) (bupd_mono ?_)
  refine sepConj_mono ?_ Entails.rfl
  have halloc : midAllocaRes «IPM».instIpmLogicAtomSep btreeRemoveLeafKvUsize_l2.allocas ab =
      (⌜(ab 0).toNat + 224 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 224 ∗ emp) := rfl
  rw [halloc, sepConj_emp]
  exact pure_sepConj_intro_left hAb224 Entails.rfl

/-- Block `14` (`+0x160 .. +0x168`): reload `(removedKey, sretPtr, 0, newLeafPtr, newEdgeIdx)` from
    `[ab 0 + 16 .. + 56)` and jump to Block `15`. -/
private theorem rem_blk14_ok {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp)
    (hAb224 : (ab 0).toNat + 224 ≤ 2 ^ 64)
    (sretPtr removedKey newLeafPtr : BitVec 64) (newEdgeIdx : Nat)
    (otherAlloca F : SepProp)
    (hReclaimOther :
      (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsToUninit (ab 0 + 48#64) 8 ∗ otherAlloca) ⊢ |==> ptsToUninit (ab 0) 224)
    (hDone : (RustBTreeRemoveOutAt sretPtr removedKey newLeafPtr 0 newEdgeIdx ∗ F) ⊢ |==> postFn []) :
    (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
     ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
     ptsToU64 (ab 0 + 32#64) .full removedKey ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
     ptsToUninit sretPtr 32 ∗ otherAlloca ∗ F) ⊢
      (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
        deallocAddr memcpyAddr ab postFn).wpBlk 14 [] := by
  have ha1 : ab 0 + 32#64 + 8#64 = ab 0 + 40#64 := by bv_omega
  have ha2 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := by bv_omega
  rw [← ha1, ← ha2]
  prog_steps_block
  rw [ha1, ha2]
  have hReclaimAll :
      (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
       ptsToU64 (ab 0 + 32#64) .full removedKey ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 48#64) .full 0#64 ∗ otherAlloca) ⊢ |==> ptsToUninit (ab 0) 224 := by
    refine Entails.trans
      (bupd_pair (ptsToU64_to_uninit _ newLeafPtr)
        (bupd_pair (ptsToU64_to_uninit _ _)
          (bupd_pair (ptsToU64_to_uninit _ removedKey)
            (bupd_pair (ptsToU64_to_uninit _ sretPtr)
              (bupd_pair (ptsToU64_to_uninit _ 0#64) (bupd_intro _))))))
      (bupd_bind hReclaimOther)
  have h15 := rem_blk15_ok (onExit := onExit) pool block deallocStep
    entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab postFn
    hAb224 sretPtr removedKey newLeafPtr newEdgeIdx _ F hReclaimAll hDone
  refine Entails.trans (by sep_perm) h15

/-- Block `28` (`+0x2d8 .. +0x2f4`): parent-sibling reparenting loop in the inlined internal merge,
    updating `parent` and `parent_idx` for shifted right-sibling children `(pLks.length + 1 ..)`. -/
private theorem rem_inline_loop1_ok {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp)
    (leftPtr rightPtr parentPtr fp : BitVec 64)
    (leftLen newLeftLen pLksLen : Nat)
    (F : SepProp) :
    ∀ (remPs : List (BitVec 64)) (remCs : List (BTreeNode (BitVec 64) Unit))
      (donePs : List (BitVec 64)) (doneCs : List (BTreeNode (BitVec 64) Unit)),
      remPs.length = remCs.length →
      donePs.length = doneCs.length →
      0 < remPs.length →
      pLksLen + 1 + (donePs.length + remPs.length) ≤ BTREE_MAX_EDGES →
      parentPtr.toNat + 200 ≤ 2 ^ 64 →
      ((ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1))) .full
          (usizeListBytes (donePs ++ remPs)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pLksLen + 1) (donePs ++ remPs) (doneCs ++ remCs) ∗ F) ⊢
        (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
          deallocAddr memcpyAddr ab postFn).wpBlk 29
          [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 (leftLen + 1)),
           .int .w64 rightPtr, .int .w64 fp,
           .int .w64 (BitVec.ofNat 64 leftLen), .int .w64 parentPtr,
           .int .w64 (BitVec.ofNat 64 newLeftLen)]) →
      (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1))) .full
          (usizeListBytes (donePs ++ remPs)) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr (pLksLen + 1) donePs doneCs ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr (pLksLen + 2 + donePs.length) remPs remCs ∗ F) ⊢
      (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
        deallocAddr memcpyAddr ab postFn).wpBlk 28
        [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 (leftLen + 1)),
         .int .w64 (BitVec.ofNat 64 (pLksLen + 1 + donePs.length)),
         .int .w64 rightPtr, .int .w64 fp,
         .int .w64 (BitVec.ofNat 64 leftLen), .int .w64 parentPtr,
         .int .w64 (BitVec.ofNat 64 newLeftLen),
         .int .w64 (BitVec.ofNat 64 (pLksLen + 1 + (donePs.length + remPs.length)))] := by
  intro remPs
  induction remPs with
  | nil => intro _ _ _ _ _ hpos; simp at hpos
  | cons p ps ih =>
      intro remCs donePs doneCs hRL hDL _ hBound hP200 hCont
      cases remCs with
      | nil => simp at hRL
      | cons c cs =>
          have hIdxLt : donePs.length < (donePs ++ p :: ps).length := by simp
          have hGetP : (donePs ++ p :: ps)[donePs.length]'hIdxLt = p := by simp
          have hFocus := ptsTo_usizeListBytes_focus
            (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)))
            (donePs ++ p :: ps) donePs.length hIdxLt
            (by simp [BTREE_MAX_EDGES, BTREE_B] at hBound ⊢; bv_omega)
          rw [hGetP] at hFocus
          have hAddr :
              parentPtr + (BitVec.ofNat 64 (pLksLen + 1 + donePs.length) <<< 3) + 104#64 =
              parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                BitVec.ofNat 64 (8 * donePs.length) := by
            rw [bv64_shl3_ofNat]; bv_omega
          rw [hFocus, ← hAddr, rustBTreeChildrenAt_cons]
          refine Entails.trans (by
            sep_perm : _ ⊢
              RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                p parentPtr (some (pLksLen + 2 + donePs.length)) c ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (rustBTreeNodeAt_usize_reparent_focus block p parentPtr (pLksLen + 2 + donePs.length) c)) ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun rest => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRepack => ?_
          prog_steps_block
          rw [hAddr]
          have hPIdx :
              ptsTo (p + 96#64) .full
                (Val.encodeLE MemW.w16 (.int .w16
                  (BitVec.truncate 16 (BitVec.ofNat 64 (pLksLen + 1 + donePs.length))))) =
              ptsToU16 (p + 96#64) .full (BitVec.ofNat 16 (pLksLen + 1 + donePs.length)) := by
            rw [bv16_trunc64_ofNat]; rfl
          have hPar :
              ptsTo p .full (Val.encodeLE MemW.w64 (.int .w64 parentPtr)) =
              ptsToU64 p .full parentPtr := rfl
          rw [hPIdx, hPar]
          have hNext :
              BitVec.ofNat 64 (pLksLen + 1 + donePs.length) + 1#64 =
              BitVec.ofNat 64 (pLksLen + 1 + (donePs.length + 1)) := by
            rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
          rw [hNext]
          have hDoneJoin :
              (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 parentPtr (pLksLen + 1) donePs doneCs ∗
               RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 p parentPtr (some (pLksLen + 1 + donePs.length)) c) =
              RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                parentPtr (pLksLen + 1) (donePs ++ [p]) (doneCs ++ [c]) := by
            rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              parentPtr (pLksLen + 1) donePs [p] doneCs [c] hDL,
              rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil, sepConj_emp]
          have hEdgeRejoin :
              (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1))) .full
                 (usizeListBytes ((donePs ++ p :: ps).take donePs.length)) ∗
               ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                 BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
               ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                 BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                 (usizeListBytes ((donePs ++ p :: ps).drop (donePs.length + 1)))) =
              ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1))) .full
                (usizeListBytes (donePs ++ p :: ps)) := hFocus.symm
          have hListEq : (donePs ++ [p]) ++ ps = donePs ++ p :: ps := by simp [List.append_assoc]
          have hListEqC : (doneCs ++ [c]) ++ cs = doneCs ++ c :: cs := by simp [List.append_assoc]
          cases ps with
          | nil =>
              cases cs with
              | cons _ _ => simp at hRL
              | nil =>
                  have hEqEnd :
                      (BitVec.ofNat 64 (pLksLen + 1 + (donePs.length + 1)) !=
                       BitVec.ofNat 64 (pLksLen + 1 + (donePs.length + 1))) = false := by simp
                  simp only [List.length_singleton, hEqEnd, Bool.false_eq_true, ↓reduceIte]
                  refine Entails.trans (Q :=
                      (ptsToU64 p .full parentPtr ∗
                       ptsToU16 (p + 96#64) .full (BitVec.ofNat 16 (pLksLen + 1 + donePs.length)) ∗ rest) ∗
                      (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1))) .full
                         (usizeListBytes ((donePs ++ [p]).take donePs.length)) ∗
                       ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                         BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
                       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                         BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                         (usizeListBytes ((donePs ++ [p]).drop (donePs.length + 1)))) ∗
                      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        parentPtr (pLksLen + 1) donePs doneCs ∗
                      RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        parentPtr (pLksLen + 2 + donePs.length + 1) [] [] ∗ F)
                    (by sep_perm) ?_
                  refine Entails.trans (sepConj_mono_left _ (hRepack parentPtr (pLksLen + 1 + donePs.length))) ?_
                  refine Entails.trans (Q :=
                      (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1))) .full
                         (usizeListBytes ((donePs ++ [p]).take donePs.length)) ∗
                       ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                         BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
                       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                         BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                         (usizeListBytes ((donePs ++ [p]).drop (donePs.length + 1)))) ∗
                      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         parentPtr (pLksLen + 1) donePs doneCs ∗
                       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         p parentPtr (some (pLksLen + 1 + donePs.length)) c) ∗
                      RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        parentPtr (pLksLen + 2 + donePs.length + 1) [] [] ∗ F)
                    (by sep_perm) ?_
                  rw [hEdgeRejoin, hDoneJoin, rustBTreeChildrenAt_nil, emp_sepConj]
                  simpa only [List.append_nil] using hCont
          | cons p2 ps2 =>
              have hNeEnd :
                  (BitVec.ofNat 64 (pLksLen + 1 + (donePs.length + (p2 :: ps2).length + 1)) !=
                   BitVec.ofNat 64 (pLksLen + 1 + (donePs.length + 1))) = true := by
                simp only [bne_iff_ne, ne_eq]
                intro heq
                have hnat := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat] at hnat
                simp [BTREE_MAX_EDGES, BTREE_B] at hBound
                have hb1 : pLksLen + 1 + (donePs.length + (p2 :: ps2).length + 1) < 2 ^ 64 := by simp; omega
                have hb2 : pLksLen + 1 + (donePs.length + 1) < 2 ^ 64 := by omega
                rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hnat
                simp at hnat
              have hLenRe :
                  pLksLen + 1 + (donePs.length + (p :: p2 :: ps2).length) =
                  pLksLen + 1 + (donePs.length + (p2 :: ps2).length + 1) := by simp; omega
              rw [hLenRe, hNeEnd]; simp only [↓reduceIte]
              have hStep := ih cs (donePs ++ [p]) (doneCs ++ [c])
                (by simp at hRL; exact hRL) (by simp [hDL]) (by simp)
                (by simp at hBound ⊢; omega) hP200
                (by rw [hListEq, hListEqC]; exact hCont)
              have he1 : pLksLen + 1 + (donePs ++ [p]).length = pLksLen + 1 + (donePs.length + 1) := by
                simp
              have he2 : pLksLen + 1 + ((donePs ++ [p]).length + (p2 :: ps2).length) =
                  pLksLen + 1 + (donePs.length + (p2 :: ps2).length + 1) := by simp; omega
              have he3 : pLksLen + 2 + (donePs ++ [p]).length = pLksLen + 2 + donePs.length + 1 := by
                simp; omega
              rw [hListEq, he1, he2, he3] at hStep
              refine Entails.trans (Q :=
                  (ptsToU64 p .full parentPtr ∗
                   ptsToU16 (p + 96#64) .full (BitVec.ofNat 16 (pLksLen + 1 + donePs.length)) ∗ rest) ∗
                  (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1))) .full
                     (usizeListBytes ((donePs ++ p :: p2 :: ps2).take donePs.length)) ∗
                   ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                     BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
                   ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                     BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                     (usizeListBytes ((donePs ++ p :: p2 :: ps2).drop (donePs.length + 1)))) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    parentPtr (pLksLen + 1) donePs doneCs ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    parentPtr (pLksLen + 2 + donePs.length + 1) (p2 :: ps2) cs ∗ F)
                (by ipm enter; ipm frame!) ?_
              refine Entails.trans (sepConj_mono_left _ (hRepack parentPtr (pLksLen + 1 + donePs.length))) ?_
              refine Entails.trans (Q :=
                  (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1))) .full
                     (usizeListBytes ((donePs ++ p :: p2 :: ps2).take donePs.length)) ∗
                   ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                     BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
                   ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLksLen + 1)) +
                     BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                     (usizeListBytes ((donePs ++ p :: p2 :: ps2).drop (donePs.length + 1)))) ∗
                  (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     parentPtr (pLksLen + 1) donePs doneCs ∗
                   RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     p parentPtr (some (pLksLen + 1 + donePs.length)) c) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    parentPtr (pLksLen + 2 + donePs.length + 1) (p2 :: ps2) cs ∗ F)
                (by ipm enter; ipm frame!) ?_
              rw [hEdgeRejoin, hDoneJoin]
              exact hStep

/-- Block `32` (`+0x33c .. +0x358`): right-children reparenting loop in the inlined internal merge,
    updating `parent := leftPtr` and `parent_idx := leftLen + 1 + j` for moved right children. -/
private theorem rem_inline_loop2_ok {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp)
    (leftPtr rightPtr parentPtr fp : BitVec 64)
    (leftLen parentH : Nat) (F : SepProp) :
    ∀ (remPs : List (BitVec 64)) (remCs : List (BTreeNode (BitVec 64) Unit))
      (donePs : List (BitVec 64)) (doneCs : List (BTreeNode (BitVec 64) Unit)),
      remPs.length = remCs.length →
      donePs.length = doneCs.length →
      0 < remPs.length →
      leftLen + 1 + (donePs.length + remPs.length) ≤ BTREE_MAX_EDGES →
      leftPtr.toNat + 200 ≤ 2 ^ 64 →
      ((ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
          (usizeListBytes (donePs ++ remPs)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr (leftLen + 1) (donePs ++ remPs) (doneCs ++ remCs) ∗ F) ⊢
        (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
          deallocAddr memcpyAddr ab postFn).wpBlk 33
          [.int .w64 (BitVec.ofNat 64 parentH), .int .w64 rightPtr,
           .int .w64 fp, .int .w64 parentPtr]) →
      (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
          (usizeListBytes (donePs ++ remPs)) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr (leftLen + 1) donePs doneCs ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr donePs.length remPs remCs ∗ F) ⊢
      (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
        deallocAddr memcpyAddr ab postFn).wpBlk 32
        [.int .w64 (BitVec.ofNat 64 (leftLen + 1 + (donePs.length + remPs.length))),
         .int .w64 (BitVec.ofNat 64 parentH), .int .w64 leftPtr,
         .int .w64 (BitVec.ofNat 64 (leftLen + 1 + donePs.length)),
         .int .w64 rightPtr, .int .w64 fp, .int .w64 parentPtr] := by
  intro remPs
  induction remPs with
  | nil => intro _ _ _ _ _ hpos; simp at hpos
  | cons p ps ih =>
      intro remCs donePs doneCs hRL hDL _ hBound hL200 hCont
      cases remCs with
      | nil => simp at hRL
      | cons c cs =>
          have hIdxLt : donePs.length < (donePs ++ p :: ps).length := by simp
          have hGetP : (donePs ++ p :: ps)[donePs.length]'hIdxLt = p := by simp
          have hFocus := ptsTo_usizeListBytes_focus
            (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)))
            (donePs ++ p :: ps) donePs.length hIdxLt
            (by simp [BTREE_MAX_EDGES, BTREE_B] at hBound ⊢; bv_omega)
          rw [hGetP] at hFocus
          have hAddr :
              leftPtr + (BitVec.ofNat 64 (leftLen + 1 + donePs.length) <<< 3) + 104#64 =
              leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                BitVec.ofNat 64 (8 * donePs.length) := by
            rw [bv64_shl3_ofNat]; bv_omega
          rw [hFocus, ← hAddr, rustBTreeChildrenAt_cons]
          refine Entails.trans (by
            sep_perm : _ ⊢
              RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                p rightPtr (some donePs.length) c ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (rustBTreeNodeAt_usize_reparent_focus block p rightPtr donePs.length c)) ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun rest => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRepack => ?_
          prog_steps_block
          rw [hAddr]
          have hPIdx :
              ptsTo (p + 96#64) .full
                (Val.encodeLE MemW.w16 (.int .w16
                  (BitVec.truncate 16 (BitVec.ofNat 64 (leftLen + 1 + donePs.length))))) =
              ptsToU16 (p + 96#64) .full (BitVec.ofNat 16 (leftLen + 1 + donePs.length)) := by
            rw [bv16_trunc64_ofNat]; rfl
          have hPar :
              ptsTo p .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) =
              ptsToU64 p .full leftPtr := rfl
          rw [hPIdx, hPar]
          have hNext :
              BitVec.ofNat 64 (leftLen + 1 + donePs.length) + 1#64 =
              BitVec.ofNat 64 (leftLen + 1 + (donePs.length + 1)) := by
            rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
          rw [hNext]
          have hDoneJoin :
              (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 leftPtr (leftLen + 1) donePs doneCs ∗
               RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 p leftPtr (some (leftLen + 1 + donePs.length)) c) =
              RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr (leftLen + 1) (donePs ++ [p]) (doneCs ++ [c]) := by
            rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              leftPtr (leftLen + 1) donePs [p] doneCs [c] hDL,
              rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil, sepConj_emp]
          have hEdgeRejoin :
              (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
                 (usizeListBytes ((donePs ++ p :: ps).take donePs.length)) ∗
               ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                 BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
               ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                 BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                 (usizeListBytes ((donePs ++ p :: ps).drop (donePs.length + 1)))) =
              ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
                (usizeListBytes (donePs ++ p :: ps)) := hFocus.symm
          have hListEq : (donePs ++ [p]) ++ ps = donePs ++ p :: ps := by simp [List.append_assoc]
          have hListEqC : (doneCs ++ [c]) ++ cs = doneCs ++ c :: cs := by simp [List.append_assoc]
          cases ps with
          | nil =>
              cases cs with
              | cons _ _ => simp at hRL
              | nil =>
                  have hEqEnd :
                      (BitVec.ofNat 64 (leftLen + 1 + (donePs.length + 1)) !=
                       BitVec.ofNat 64 (leftLen + 1 + (donePs.length + 1))) = false := by simp
                  simp only [List.length_singleton, hEqEnd, Bool.false_eq_true, ↓reduceIte]
                  refine Entails.trans (Q :=
                      (ptsToU64 p .full leftPtr ∗
                       ptsToU16 (p + 96#64) .full (BitVec.ofNat 16 (leftLen + 1 + donePs.length)) ∗ rest) ∗
                      (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
                         (usizeListBytes ((donePs ++ [p]).take donePs.length)) ∗
                       ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                         BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
                       ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                         BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                         (usizeListBytes ((donePs ++ [p]).drop (donePs.length + 1)))) ∗
                      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        leftPtr (leftLen + 1) donePs doneCs ∗
                      RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        rightPtr (donePs.length + 1) [] [] ∗ F)
                    (by sep_perm) ?_
                  refine Entails.trans (sepConj_mono_left _ (hRepack leftPtr (leftLen + 1 + donePs.length))) ?_
                  refine Entails.trans (Q :=
                      (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
                         (usizeListBytes ((donePs ++ [p]).take donePs.length)) ∗
                       ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                         BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
                       ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                         BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                         (usizeListBytes ((donePs ++ [p]).drop (donePs.length + 1)))) ∗
                      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         leftPtr (leftLen + 1) donePs doneCs ∗
                       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         p leftPtr (some (leftLen + 1 + donePs.length)) c) ∗
                      RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        rightPtr (donePs.length + 1) [] [] ∗ F)
                    (by sep_perm) ?_
                  rw [hEdgeRejoin, hDoneJoin, rustBTreeChildrenAt_nil, emp_sepConj]
                  simpa only [List.append_nil, List.length_singleton] using hCont
          | cons p2 ps2 =>
              have hNeEnd :
                  (BitVec.ofNat 64 (leftLen + 1 + (donePs.length + (p2 :: ps2).length + 1)) !=
                   BitVec.ofNat 64 (leftLen + 1 + (donePs.length + 1))) = true := by
                simp only [bne_iff_ne, ne_eq]
                intro heq
                have hnat := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat] at hnat
                simp [BTREE_MAX_EDGES, BTREE_B] at hBound
                have hb1 : leftLen + 1 + (donePs.length + (p2 :: ps2).length + 1) < 2 ^ 64 := by simp; omega
                have hb2 : leftLen + 1 + (donePs.length + 1) < 2 ^ 64 := by omega
                rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hnat
                simp at hnat
              have hLenRe :
                  leftLen + 1 + (donePs.length + (p :: p2 :: ps2).length) =
                  leftLen + 1 + (donePs.length + (p2 :: ps2).length + 1) := by simp; omega
              rw [hLenRe, hNeEnd]; simp only [↓reduceIte]
              have hStep := ih cs (donePs ++ [p]) (doneCs ++ [c])
                (by simp at hRL; exact hRL) (by simp [hDL]) (by simp)
                (by simp at hBound ⊢; omega) hL200
                (by rw [hListEq, hListEqC]; exact hCont)
              have he1 : leftLen + 1 + (donePs ++ [p]).length = leftLen + 1 + (donePs.length + 1) := by
                simp
              have he2 : leftLen + 1 + ((donePs ++ [p]).length + (p2 :: ps2).length) =
                  leftLen + 1 + (donePs.length + (p2 :: ps2).length + 1) := by simp; omega
              have he3 : (donePs ++ [p]).length = donePs.length + 1 := by simp
              rw [hListEq, he1, he2, he3] at hStep
              refine Entails.trans (Q :=
                  (ptsToU64 p .full leftPtr ∗
                   ptsToU16 (p + 96#64) .full (BitVec.ofNat 16 (leftLen + 1 + donePs.length)) ∗ rest) ∗
                  (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
                     (usizeListBytes ((donePs ++ p :: p2 :: ps2).take donePs.length)) ∗
                   ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                     BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
                   ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                     BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                     (usizeListBytes ((donePs ++ p :: p2 :: ps2).drop (donePs.length + 1)))) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    leftPtr (leftLen + 1) donePs doneCs ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rightPtr (donePs.length + 1) (p2 :: ps2) cs ∗ F)
                (by ipm enter; ipm frame!) ?_
              refine Entails.trans (sepConj_mono_left _ (hRepack leftPtr (leftLen + 1 + donePs.length))) ?_
              refine Entails.trans (Q :=
                  (ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1))) .full
                     (usizeListBytes ((donePs ++ p :: p2 :: ps2).take donePs.length)) ∗
                   ptsToU64 (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                     BitVec.ofNat 64 (8 * donePs.length)) .full p ∗
                   ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (leftLen + 1)) +
                     BitVec.ofNat 64 (8 * (donePs.length + 1))) .full
                     (usizeListBytes ((donePs ++ p :: p2 :: ps2).drop (donePs.length + 1)))) ∗
                  (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leftPtr (leftLen + 1) donePs doneCs ∗
                   RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     p leftPtr (some (leftLen + 1 + donePs.length)) c) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rightPtr (donePs.length + 1) (p2 :: ps2) cs ∗ F)
                (by ipm enter; ipm frame!) ?_
              rw [hEdgeRejoin, hDoneJoin]
              exact hStep

/-! ## 4. Inlined Internal Merge (Blocks `27 → 28 → 29 → 30 → 31 → 32 → 33 → 18`) -/

private theorem bv64_add_no_wrap_200 (p : BitVec 64) (a b : Nat)
    (h200 : p.toNat + 200 ≤ 2 ^ 64) (hab : a + b ≤ 200) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by bv_omega

private theorem bv64_add_shl3_add (p : BitVec 64) (k c : Nat) :
    p + (BitVec.ofNat 64 k <<< 3) + BitVec.ofNat 64 c = p + BitVec.ofNat 64 (c + 8 * k) := by
  rw [bv64_shl3_ofNat]; bv_omega

private theorem bv64_add_const_shl3 (p : BitVec 64) (c k : Nat) :
    p + BitVec.ofNat 64 c + (BitVec.ofNat 64 k <<< 3) = p + BitVec.ofNat 64 (c + 8 * k) := by
  rw [bv64_shl3_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_toNat_ofNat_small (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Post-Loop-1 continuation of the inlined internal merge (Blocks `29 → 30 → 31 → 32 → 33 → 18`):
    decrements `parent.len`, copies `right.edges` into `left.edges`, reparents `right`'s children
    to `left` via `rem_inline_loop2_ok`, reclaims & deallocates `right` (`200` B), repacks
    `parent`, and dispatches either to Block `14` (`parentLen' > 4`) or Block `19` (`parentLen' ≤ 4`). -/
private theorem rem_inline_blk29_ok {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp)
    (parentPtr gp leftPtr rightPtr : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (lEs rEs : List (BitVec 64 × Unit))
    (lChildPtrs rChildPtrs : List (BitVec 64))
    (lCs rCs : List (BTreeNode (BitVec 64) Unit))
    (sep : BitVec 64) (curH : Nat) (b : B)
    (staleKeys staleEdges : List (BitVec 8)) (F F' : SepProp)
    (hReclaimF : F ⊢ |==> F')
    (hCurH : 1 ≤ curH) (hCurH64 : curH + 1 < 2 ^ 64)
    (hParNe : parentPtr ≠ 0#64) (hParMod : parentPtr.toNat % 8 = 0)
    (hPar200 : parentPtr.toNat + 200 ≤ 2 ^ 64)
    (hParCap : pLks.length + 1 + pRks.length ≤ BTREE_CAPACITY)
    (hPLps : pLps.length = pLks.length) (hPLcs : pLcs.length = pLks.length)
    (hPRps : pRps.length = pRks.length) (hPRcs : pRcs.length = pRks.length)
    (hLNe : leftPtr ≠ 0#64) (hLMod : leftPtr.toNat % 8 = 0)
    (hL200 : leftPtr.toNat + 200 ≤ 2 ^ 64)
    (hR200 : rightPtr.toNat + 200 ≤ 2 ^ 64)
    (hMergeFit : lEs.length + 1 + rEs.length ≤ BTREE_CAPACITY)
    (hLPs : lChildPtrs.length = lEs.length + 1) (hLCs : lCs.length = lEs.length + 1)
    (hRPs : rChildPtrs.length = rEs.length + 1) (hRCs : rCs.length = rEs.length + 1)
    (hSK : staleKeys.length = 8) (hSE : staleEdges.length = 8)
    (hDone14 : ∀ (b' : B), deallocStep b 200 b' →
      pLks.length + pRks.length > 4 →
      (RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps)
         (pLcs ++ (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)) :: pRcs) ∗
       pool b' ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
       F') ⊢
        (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
          deallocAddr memcpyAddr ab postFn).wpBlk 14 [])
    (hLoop19 : ∀ (b' : B), deallocStep b 200 b' →
      pLks.length + pRks.length ≤ 4 →
      (RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps)
         (pLcs ++ (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)) :: pRcs) ∗
       pool b' ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
       F') ⊢
        (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
          deallocAddr memcpyAddr ab postFn).wpBlk 19
          [.int .w64 (BitVec.ofNat 64 (pLks.length + pRks.length)),
           .int .w64 parentPtr, .int .w64 (ab 0 + 224#64),
           .int .w64 (BitVec.ofNat 64 (curH + 1))]) :
    (block parentPtr 200 ∗
     ptsToU64 parentPtr .full gp ∗
     remOptParentIdxAt parentPtr gpi ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) ∗
     ptsToUninit (parentPtr + 100#64) 4 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
       (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)))
       (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length))) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
       (usizeListBytes pRps ++ staleEdges) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)))
       (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length))) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr 0 pLps pLcs ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr (pLks.length + 1) pRps pRcs ∗
     block leftPtr 200 ∗
     ptsToU64 leftPtr .full parentPtr ∗
     ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
     ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (lEs.length + 1 + rEs.length)) ∗
     ptsToUninit (leftPtr + 100#64) 4 ∗
     ptsTo (leftPtr + 8#64) .full (usizeListBytes ((lEs ++ (sep, ()) :: rEs).map Prod.fst)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
       (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length))) ∗
     ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) (8 * (rEs.length + 1)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
       (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1)))) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr 0 lChildPtrs lCs ∗
     block rightPtr 200 ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
     ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
       (8 * (BTREE_MAX_EDGES - rChildPtrs.length)) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0 rChildPtrs rCs ∗
     pool b ∗
     ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rEs.length) ∗
     ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗ F) ⊢
      (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
        deallocAddr memcpyAddr ab postFn).wpBlk 29
        [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 (lEs.length + 1)),
         .int .w64 rightPtr, .int .w64 (ab 0 + 224#64),
         .int .w64 (BitVec.ofNat 64 lEs.length), .int .w64 parentPtr,
         .int .w64 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))] := by
  -- Block 29: decrement `parent.len`, load `parentH = curH + 1`, branch `parentH < 2` (false).
  prog_steps_block
  have hParLenDec :
      ptsTo (parentPtr + 98#64) .full
        (Val.encodeLE MemW.w16 (.int .w16
          (BitVec.truncate 16
            (BitVec.zeroExtend 32 (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) - 1#32)))) =
      ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) := by
    simp [BTREE_CAPACITY, BTREE_B] at hParCap
    rw [bv32_zext16_ofNat _ (by omega), bv32_sub1_ofNat _ (by omega) (by omega),
      bv16_trunc32_ofNat, show pLks.length + 1 + pRks.length - 1 = pLks.length + pRks.length by omega]
    rfl
  have hParHGe2 : BitVec.ult (BitVec.ofNat 64 (curH + 1)) 2#64 = false := by
    rw [BitVec.ult_eq_decide]; exact decide_eq_false (by bv_omega)
  rw [hParLenDec, hParHGe2]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 30: load `rEs.length` from `[ab 0 + 56]`, verify `rEs.length + 1 == newLeftLen - leftLen`.
  prog_steps_block
  have hLenChk :
      (BitVec.ofNat 64 rEs.length + 1#64 !=
        BitVec.ofNat 64 (lEs.length + 1 + rEs.length) - BitVec.ofNat 64 lEs.length) = false := by
    simp [BTREE_CAPACITY, BTREE_B] at hMergeFit
    rw [bv64_sub_ofNat_eq _ _ (by omega) (by omega), ← BitVec.ofNat_add,
      show lEs.length + 1 + rEs.length - lEs.length = rEs.length + 1 by omega]
    simp
  rw [hLenChk]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show BitVec.ofNat 64 rEs.length + 1#64 = BitVec.ofNat 64 (rEs.length + 1) by
    rw [← BitVec.ofNat_add]]
  -- Block 31: `memcpy` copies `right.edges` (`8 * (rEs.length + 1)` B) to `left.edges[lEs.length + 1 ..]`.
  prog_steps_block
  have hDstE : leftPtr + 104#64 + (BitVec.ofNat 64 (lEs.length + 1) <<< 3) =
      leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)) := by
    rw [bv64_shl3_ofNat]; bv_omega
  have hCntE : BitVec.ofNat 64 (rEs.length + 1) <<< 3 =
      BitVec.ofNat 64 (8 * (rEs.length + 1)) := bv64_shl3_ofNat _
  rw [hDstE, hCntE]
  have hMemcpyE := remExt_call_memcpy pool block deallocStep entryAddr memmoveAddr mergeAddr
    stealLAddr stealRAddr deallocAddr memcpyAddr (.full, usizeListBytes rChildPtrs)
  have hREToNat : (BitVec.ofNat 64 (8 * (rEs.length + 1))).toNat = 8 * (rEs.length + 1) := by
    simp [BTREE_CAPACITY, BTREE_B] at hMergeFit; bv_omega
  have hREUnEq : ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) (8 * (rEs.length + 1)) =
      ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)))
        (BitVec.ofNat 64 (8 * (rEs.length + 1))).toNat := by rw [hREToNat]
  rw [hREUnEq]
  have hMemcpyEPure :
      (usizeListBytes rChildPtrs).length = (BitVec.ofNat 64 (8 * (rEs.length + 1))).toNat ∧
      (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))).toNat +
        (BitVec.ofNat 64 (8 * (rEs.length + 1))).toNat ≤ 2 ^ 64 ∧
      (rightPtr + 104#64).toNat + (BitVec.ofNat 64 (8 * (rEs.length + 1))).toNat ≤ 2 ^ 64 :=
    ⟨by rw [hREToNat]; simp [hRPs],
     by rw [hREToNat]; simp [BTREE_CAPACITY, BTREE_B] at hMergeFit; bv_omega,
     by rw [hREToNat]; simp [BTREE_CAPACITY, BTREE_B] at hMergeFit; bv_omega⟩
  refine Entails.trans (pure_sepConj_intro_left hMemcpyEPure Entails.rfl) ?_
  prog_ext_call! hMemcpyE => _
  dsimp only [remMemcpyPost]
  prog_steps_block
  rw [show BitVec.ofNat 64 (lEs.length + 1 + rEs.length) + 1#64 =
      BitVec.ofNat 64 (lEs.length + 1 + (0 + rChildPtrs.length)) by
    rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)]
  -- Block 32: reparent `rChildPtrs` / `rCs` from `rightPtr` to `leftPtr` via `rem_inline_loop2_ok`.
  have hLoop2 := rem_inline_loop2_ok (onExit := onExit) pool block deallocStep
    entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab postFn
    leftPtr rightPtr parentPtr (ab 0 + 224#64) lEs.length (curH + 1)
    (block parentPtr 200 ∗
     ptsToU64 parentPtr .full gp ∗
     remOptParentIdxAt parentPtr gpi ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
     ptsToUninit (parentPtr + 100#64) 4 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
       (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)))
       (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length))) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
       (usizeListBytes pRps ++ staleEdges) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)))
       (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length))) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr 0 pLps pLcs ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr (pLks.length + 1) pRps pRcs ∗
     block leftPtr 200 ∗
     ptsToU64 leftPtr .full parentPtr ∗
     ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
     ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (lEs.length + 1 + rEs.length)) ∗
     ptsToUninit (leftPtr + 100#64) 4 ∗
     ptsTo (leftPtr + 8#64) .full (usizeListBytes ((lEs ++ (sep, ()) :: rEs).map Prod.fst)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
       (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length))) ∗
     ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
       (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1)))) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr 0 lChildPtrs lCs ∗
     block rightPtr 200 ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
     ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
       (8 * (BTREE_MAX_EDGES - rChildPtrs.length)) ∗
     pool b ∗
     ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rEs.length) ∗
     ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗ F)
    rChildPtrs rCs [] [] (by omega) rfl (by omega)
    (by simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; omega) hL200
  refine Entails.trans (Q :=
    ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full (usizeListBytes ([] ++ rChildPtrs)) ∗
    RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      leftPtr (lEs.length + 1) [] [] ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rightPtr [].length rChildPtrs rCs ∗ _) ?_ (hLoop2 ?_)
  · rw [rustBTreeChildrenAt_nil, List.nil_append]
    simp only [List.length_nil]
    rw [emp_sepConj]
    sep_perm
  -- Block 33 → Block 18 (`dealloc(rightPtr, 200, 8)`): reclaim `right`, `[ab 0 + 56..+80)`, and
  -- pack merged `left` + `parent` in a single `wpProgOps_call_ext_bupd` before `dealloc`.
  simp only [List.nil_append]
  prog_steps_block
  prog_steps_block
  have hRightReclaim :
      (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
       ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
         (8 * (BTREE_MAX_EDGES - rChildPtrs.length))) ⊢ |==> ptsToUninit rightPtr 200 :=
    btreeInternalData_usize_reclaim rightPtr parentPtr (some (pLks.length + 1)) rEs rChildPtrs
      (by simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; omega)
  have hLeftPack :
      (block leftPtr 200 ∗
       ptsToU64 leftPtr .full parentPtr ∗
       ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
       ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (lEs.length + 1 + rEs.length)) ∗
       ptsToUninit (leftPtr + 100#64) 4 ∗
       ptsTo (leftPtr + 8#64) .full (usizeListBytes ((lEs ++ (sep, ()) :: rEs).map Prod.fst)) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
         (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length))) ∗
       ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full (usizeListBytes rChildPtrs) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
         (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1)))) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr 0 lChildPtrs lCs ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr (lEs.length + 1) rChildPtrs rCs) ⊢
      RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        leftPtr parentPtr (some pLks.length) (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)) := by
    rw [rustBTreeNodeAt_internal_eq]
    refine Entails.trans ?_ (sepExists_intro _ (lChildPtrs ++ rChildPtrs))
    rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
    have hELen : (lEs ++ (sep, ()) :: rEs).length = lEs.length + 1 + rEs.length := by
      simp only [List.length_append, List.length_cons]; omega
    have hPLen : (lChildPtrs ++ rChildPtrs).length = lEs.length + 1 + (rEs.length + 1) := by
      simp [hLPs, hRPs]
    have hEJoin :
        (ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
         ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full (usizeListBytes rChildPtrs)) =
        ptsTo (leftPtr + 104#64) .full (usizeListBytes (lChildPtrs ++ rChildPtrs)) := by
      symm
      rw [ptsTo_usizeListBytes_append (leftPtr + 104#64) lChildPtrs rChildPtrs
        (by simp [hLPs, hRPs, BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; bv_omega)]
      have ha : leftPtr + 104#64 + BitVec.ofNat 64 (8 * lChildPtrs.length) =
          leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)) := by
        rw [hLPs]; bv_omega
      rw [ha]
    have hCJoin :
        (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leftPtr 0 lChildPtrs lCs ∗
         RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leftPtr (lEs.length + 1) rChildPtrs rCs) =
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr 0 (lChildPtrs ++ rChildPtrs) (lCs ++ rCs) := by
      symm
      rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        leftPtr 0 lChildPtrs rChildPtrs lCs rCs (by omega), show 0 + lChildPtrs.length = lEs.length + 1 by omega]
    rw [hELen, hPLen]
    refine pure_sepConj_intro_left ⟨by simp; omega, by simp; omega, hL200⟩ ?_
    refine Entails.trans (Q :=
      block leftPtr 200 ∗
      (ptsToU64 leftPtr .full parentPtr ∗
       ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
       ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (lEs.length + 1 + rEs.length)) ∗
       ptsToUninit (leftPtr + 100#64) 4 ∗
       ptsTo (leftPtr + 8#64) .full (usizeListBytes ((lEs ++ (sep, ()) :: rEs).map Prod.fst)) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
         (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length)))) ∗
      (ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full (usizeListBytes rChildPtrs)) ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
        (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1)))) ∗
      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr 0 lChildPtrs lCs ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr (lEs.length + 1) rChildPtrs rCs))
      (by sep_perm) ?_
    rw [hEJoin, hCJoin]
    exact sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hLNe, hLMod, by omega, hMergeFit⟩ (by dsimp only; sep_perm)))
  have hParPack := rustBTreeInternalAt_usize_repack_merged_parent block
    parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr
    (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)) staleKeys staleEdges
    hParNe hParMod hPar200 hParCap hPLps hPLcs hPRps hPRcs hSK hSE
  let parLeftRaw : SepProp :=
    block parentPtr 200 ∗
    ptsToU64 parentPtr .full gp ∗
    remOptParentIdxAt parentPtr gpi ∗
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
    ptsToUninit (parentPtr + 100#64) 4 ∗
    ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
      (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)))
      (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length))) ∗
    ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
      (usizeListBytes pRps ++ staleEdges) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)))
      (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length))) ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 pLps pLcs ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr (pLks.length + 1) pRps pRcs ∗
    (block leftPtr 200 ∗
     ptsToU64 leftPtr .full parentPtr ∗
     ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
     ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (lEs.length + 1 + rEs.length)) ∗
     ptsToUninit (leftPtr + 100#64) 4 ∗
     ptsTo (leftPtr + 8#64) .full (usizeListBytes ((lEs ++ (sep, ()) :: rEs).map Prod.fst)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
       (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length))) ∗
     ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) .full (usizeListBytes rChildPtrs) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
       (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1)))) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr 0 lChildPtrs lCs ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr (lEs.length + 1) rChildPtrs rCs)
  have hParPackAll :
      parLeftRaw ⊢
      |==> RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps)
        (pLcs ++ (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)) :: pRcs) := by
    dsimp only [parLeftRaw]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ hLeftPack))))))))))))) ?_
    exact Entails.trans (by sep_perm) hParPack
  have hDeallocCall := remExt_call_dealloc pool block deallocStep entryAddr memmoveAddr mergeAddr
    stealLAddr stealRAddr deallocAddr memcpyAddr (b, rightPtr, true)
  let F18 : SepProp :=
    RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps)
      (pLcs ++ (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)) :: pRcs) ∗
    ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗ F'
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (F := F18) (by rfl) hDeallocCall ?_ ?_
  · refine Entails.trans (Q :=
      (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
       ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
         (8 * (BTREE_MAX_EDGES - rChildPtrs.length))) ∗
      parLeftRaw ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rEs.length) ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
      ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
      F ∗
      (block rightPtr 200 ∗ pool b)) ?_ ?_
    · dsimp only [parLeftRaw]; ipm enter; ipm frame!
    refine Entails.trans
      (bupd_pair hRightReclaim
        (bupd_pair hParPackAll
          (bupd_pair (ptsToU64_to_uninit _ _)
            (bupd_pair (ptsToU64_to_uninit _ _)
              (bupd_pair (ptsToU64_to_uninit _ _)
                (bupd_pair hReclaimF (bupd_intro _)))))))
      (bupd_mono ?_)
    change _ ⊢ (remDeallocPre pool block (b, rightPtr, true) [rightPtr, 200#64, 8#64] ∗ F18)
    dsimp only [remDeallocPre, F18]
    refine Entails.trans (pure_sepConj_intro_left (⟨rfl, rfl, rfl⟩ :
      rightPtr = rightPtr ∧ (200#64 : BitVec 64) = BitVec.ofNat 64 200 ∧ (8#64 : BitVec 64) = 8#64)
      Entails.rfl) ?_
    ipm enter; ipm frame!
  intro rets
  cases rets with
  | cons _ _ =>
      dsimp only [mkV4GprSpec, matchGprList]
      exact pure_sepConj_elim_left False.elim
  | nil => ?_
  change (remDeallocPost pool deallocStep (b, rightPtr, true) [rightPtr, 200#64, 8#64] [] ∗ F18) ⊢ _
  dsimp only [remDeallocPost, F18, List.reverse_nil, List.nil_append]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun b' => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hStep => ?_
  -- Expose `parent.len` (`pLks.length + pRks.length`), step remainder of Block 18, then refold!
  have hParLenApp : (pLks ++ pRks).length = pLks.length + pRks.length := List.length_append
  rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq, hParLenApp]
  prog_steps_block
  rw [← hParLenApp, ← btreeNodeDataAt_usize_eq, ← rustBTreeInternalAt_usize_eq]
  rw [hParLenApp]
  have hParLenZ32 :
      BitVec.zeroExtend 32 (BitVec.ofNat 16 (pLks.length + pRks.length)) =
      BitVec.ofNat 32 (pLks.length + pRks.length) :=
    bv32_zext16_ofNat _ (by simp [BTREE_CAPACITY, BTREE_B] at hParCap; omega)
  have hParLenZ64 :
      BitVec.zeroExtend 64 (BitVec.ofNat 16 (pLks.length + pRks.length)) =
      BitVec.ofNat 64 (pLks.length + pRks.length) :=
    bv64_zext16_ofNat _ (by simp [BTREE_CAPACITY, BTREE_B] at hParCap; omega)
  rw [hParLenZ32, hParLenZ64]
  by_cases hGt4 : pLks.length + pRks.length > 4
  · have hCmp : BitVec.ult 4#32 (BitVec.ofNat 32 (pLks.length + pRks.length)) = true := by
      simp [BTREE_CAPACITY, BTREE_B] at hParCap
      rw [BitVec.ult_eq_decide]; exact decide_eq_true (by bv_omega)
    rw [hCmp]; simp only [↓reduceIte]
    exact Entails.trans (by sep_perm) (hDone14 b' hStep hGt4)
  · have hLe4 : pLks.length + pRks.length ≤ 4 := by omega
    have hCmp : BitVec.ult 4#32 (BitVec.ofNat 32 (pLks.length + pRks.length)) = false := by
      rw [BitVec.ult_eq_decide]; exact decide_eq_false (by bv_omega)
    rw [hCmp]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans (by sep_perm) (hLoop19 b' hStep hLe4)

/-- Complete inlined internal merge (Block `27 → 28? → 29 → 30 → 31 → 32 → 33 → 18`):
    merges two internal children `(.internal lEs lCs)` at `leftPtr` and `(.internal rEs rCs)` at
    `rightPtr` under `parentPtr` across separator `sep` at index `pLks.length`, deallocating
    `rightPtr` (`200` B) and continuing either to Block `14` or Block `19`. -/
private theorem rem_inline_merge_ok {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp)
    (parentPtr gp leftPtr rightPtr : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (lEs rEs : List (BitVec 64 × Unit))
    (lCs rCs : List (BTreeNode (BitVec 64) Unit))
    (sep : BitVec 64) (curH : Nat) (b : B) (F F' : SepProp)
    (hReclaimF : F ⊢ |==> F')
    (hCurH : 1 ≤ curH) (hCurH64 : curH + 1 < 2 ^ 64)
    (hPLps : pLps.length = pLks.length) (hPLcs : pLcs.length = pLks.length)
    (hPRps : pRps.length = pRks.length) (hPRcs : pRcs.length = pRks.length)
    (hMergeFit : lEs.length + 1 + rEs.length ≤ BTREE_CAPACITY)
    (hDone14 : ∀ (b' : B), deallocStep b 200 b' →
      pLks.length + pRks.length > 4 →
      (RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps)
         (pLcs ++ (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)) :: pRcs) ∗
       pool b' ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
       F') ⊢
        (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
          deallocAddr memcpyAddr ab postFn).wpBlk 14 [])
    (hLoop19 : ∀ (b' : B), deallocStep b 200 b' →
      pLks.length + pRks.length ≤ 4 →
      (RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps)
         (pLcs ++ (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs)) :: pRcs) ∗
       pool b' ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
       F') ⊢
        (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
          deallocAddr memcpyAddr ab postFn).wpBlk 19
          [.int .w64 (BitVec.ofNat 64 (pLks.length + pRks.length)),
           .int .w64 parentPtr, .int .w64 (ab 0 + 224#64),
           .int .w64 (BitVec.ofNat 64 (curH + 1))]) :
    (RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr gp gpi (pLks ++ (sep, ()) :: pRks) (pLps ++ leftPtr :: rightPtr :: pRps)
       (pLcs ++ (.internal lEs lCs) :: (.internal rEs rCs) :: pRcs) ∗
     pool b ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗
     ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
     ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗ F) ⊢
      (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
        deallocAddr memcpyAddr ab postFn).wpBlk 27
        [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 (lEs.length + 1)),
         .int .w64 (BitVec.ofNat 64 pLks.length), .int .w64 (BitVec.ofNat 64 rEs.length),
         .int .w64 rightPtr, .int .w64 (ab 0 + 224#64),
         .int .w64 parentPtr, .int .w64 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))] := by
  -- Unpack `parent`, `left`, and `right`.
  rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, hPar200⟩ => ?_
  refine Entails.trans (by
    sep_perm : _ ⊢
      ⌜parentPtr ≠ 0#64 ∧ parentPtr.toNat % 8 = 0 ∧ parentPtr.toNat + 104 ≤ 2 ^ 64 ∧
        (pLks ++ (sep, ()) :: pRks).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hParNe, hParMod, _, hParCapRaw⟩ => ?_
  have hParCap : pLks.length + 1 + pRks.length ≤ BTREE_CAPACITY := by
    simp at hParCapRaw; omega
  have hParLenEq : (pLks ++ (sep, ()) :: pRks).length = pLks.length + 1 + pRks.length := by
    simp; omega
  have hParPtrsLenEq : (pLps ++ leftPtr :: rightPtr :: pRps).length = pLks.length + 2 + pRks.length := by
    simp [hPLps, hPRps]; omega
  rw [hParLenEq, hParPtrsLenEq]
  -- Split `parent` children into `pLcs`, `left`, `right`, `pRcs`.
  rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    parentPtr 0 pLps (leftPtr :: rightPtr :: pRps) pLcs ((.internal lEs lCs) :: (.internal rEs rCs) :: pRcs)
    (by omega),
    show 0 + pLps.length = pLks.length by omega,
    rustBTreeChildrenAt_cons, rustBTreeChildrenAt_cons,
    rustBTreeNodeAt_internal_eq, rustBTreeNodeAt_internal_eq]
  refine Entails.trans (by
    sep_perm : _ ⊢
      (sepExists fun lChildPtrs => RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        leftPtr parentPtr (some pLks.length) lEs lChildPtrs lCs) ∗
      (sepExists fun rChildPtrs => RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rightPtr parentPtr (some (pLks.length + 1)) rEs rChildPtrs rCs) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun lChildPtrs => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (sepExists fun rChildPtrs => RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rightPtr parentPtr (some (pLks.length + 1)) rEs rChildPtrs rCs) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rChildPtrs => ?_
  -- Unpack `left` (`RustBTreeInternalAt`).
  rw [rustBTreeInternalAt_usize_eq (nodePtr := leftPtr),
      btreeNodeDataAt_usize_eq (nodePtr := leftPtr)]
  refine Entails.trans (by
    sep_perm : _ ⊢
      ⌜lChildPtrs.length = lCs.length ∧ lCs.length = lEs.length + 1 ∧ leftPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
      ⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 104 ≤ 2 ^ 64 ∧ lEs.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hLPsEq, hLCs, hL200⟩ => ?_
  have hLPs : lChildPtrs.length = lEs.length + 1 := by omega
  refine pure_sepConj_elim_left fun ⟨hLNe, hLMod, _, _⟩ => ?_
  -- Unpack `right` (`RustBTreeInternalAt`, keeping `BTreeNodeDataAt` intact except while exposing keys).
  rw [rustBTreeInternalAt_usize_eq (nodePtr := rightPtr)]
  refine Entails.trans (by
    sep_perm : _ ⊢
      ⌜rChildPtrs.length = rCs.length ∧ rCs.length = rEs.length + 1 ∧ rightPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hRPsEq, hRCs, hR200⟩ => ?_
  have hRPs : rChildPtrs.length = rEs.length + 1 := by omega
  -- Split `parent` keys at `pLks.length` (exposing `sep` + `pRks`) and `parent` edges at `pLks.length + 1`.
  have hParKSplit :
      ptsTo (parentPtr + 8#64) .full (usizeListBytes ((pLks ++ (sep, ()) :: pRks).map Prod.fst)) =
      (ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
         (usizeListBytes (pRks.map Prod.fst))) := by
    rw [List.map_append, List.map_cons,
      ptsTo_usizeListBytes_append (parentPtr + 8#64) _ _
        (by simp [BTREE_CAPACITY, BTREE_B] at hParCap ⊢; bv_omega)]
    simp only [List.length_map]
    have ha1 : parentPtr + 8#64 + BitVec.ofNat 64 (8 * pLks.length) =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) := by bv_omega
    rw [ha1, ptsTo_usizeListBytes_cons _ sep _
      (by simp [BTREE_CAPACITY, BTREE_B] at hParCap ⊢; bv_omega)]
    have ha2 : parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64 =
        parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    rw [ha2]
  have hParESplit :
      ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ leftPtr :: rightPtr :: pRps)) =
      (ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
         (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps)) := by
    have hre : pLps ++ leftPtr :: rightPtr :: pRps = (pLps ++ [leftPtr]) ++ rightPtr :: pRps := by
      simp [List.append_assoc]
    rw [hre, ptsTo_usizeListBytes_append (parentPtr + 104#64) _ _
      (by simp [hPLps, hPRps, BTREE_CAPACITY, BTREE_B] at hParCap ⊢; bv_omega)]
    have ha : parentPtr + 104#64 + BitVec.ofNat 64 (8 * (pLps ++ [leftPtr]).length) =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) := by
      simp only [List.length_append, List.length_singleton, hPLps]; bv_omega
    rw [ha, usizeListBytes_cons]
  -- Split `left` uninit keys into `8` (for `sep`) + `8 * rEs.length` (for `right.keys`) + remainder.
  have hLeftKUninit :
      ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) (8 * (BTREE_CAPACITY - lEs.length)) =
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) 8 ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) (8 * rEs.length) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
         (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length)))) := by
    have h1 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length))
      8 (8 * (BTREE_CAPACITY - (lEs.length + 1)))
      (by simp [BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; bv_omega)
    have h2 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1)))
      (8 * rEs.length) (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length)))
      (by simp [BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; bv_omega)
    have ha1 : leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length) + 8#64 =
        leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
    have ha2 : leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1)) + BitVec.ofNat 64 (8 * rEs.length) =
        leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
    have hs1 : 8 + 8 * (BTREE_CAPACITY - (lEs.length + 1)) = 8 * (BTREE_CAPACITY - lEs.length) := by
      simp [BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; omega
    have hs2 : 8 * rEs.length + 8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length)) =
        8 * (BTREE_CAPACITY - (lEs.length + 1)) := by
      simp [BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; omega
    rw [ha1, hs1] at h1; rw [ha2, hs2] at h2; rw [h1, h2]
  -- Split `left` uninit edges into `8 * (rEs.length + 1)` + remainder.
  have hLeftEUninit :
      ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lChildPtrs.length))
        (8 * (BTREE_MAX_EDGES - lChildPtrs.length)) =
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) (8 * (rEs.length + 1)) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
         (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1))))) := by
    rw [hLPs]
    have h1 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)))
      (8 * (rEs.length + 1)) (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1))))
      (by simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; bv_omega)
    have ha : leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1)) +
          BitVec.ofNat 64 (8 * (rEs.length + 1)) =
        leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
    have hs : 8 * (rEs.length + 1) + 8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1))) =
        8 * (BTREE_MAX_EDGES - (lEs.length + 1)) := by
      simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hMergeFit ⊢; omega
    rw [ha, hs] at h1; exact h1
  rw [hParKSplit, hParESplit, hLeftKUninit, hLeftEUninit]
  -- Bundle everything untouched during Block 27 into `F27` so `prog_steps_block` & `prog_ext_call!`
  -- only carry the ~9 active memory cells of Block 27.
  let F27 : SepProp :=
    block parentPtr 200 ∗
    ptsToU64 parentPtr .full gp ∗
    remOptParentIdxAt parentPtr gpi ∗
    ptsToUninit (parentPtr + 100#64) 4 ∗
    ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)))
      (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length))) ∗
    ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)))
      (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length))) ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 pLps pLcs ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr (pLks.length + 1 + 1) pRps pRcs ∗
    block leftPtr 200 ∗
    ptsToU64 leftPtr .full parentPtr ∗
    ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
    ptsToUninit (leftPtr + 100#64) 4 ∗
    ptsTo (leftPtr + 8#64) .full (usizeListBytes (lEs.map Prod.fst)) ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
      (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length))) ∗
    ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) (8 * (rEs.length + 1)) ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
      (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1)))) ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr 0 lChildPtrs lCs ∗
    block rightPtr 200 ∗
    ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
      (8 * (BTREE_MAX_EDGES - rChildPtrs.length)) ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) rightPtr 0 rChildPtrs rCs ∗
    pool b ∗
    ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗ F
  refine Entails.trans (Q :=
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) ∗
    ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 lEs.length) ∗
    ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full (usizeListBytes (pRks.map Prod.fst)) ∗
    ptsToUninit (ab 0 + 56#64) 8 ∗
    ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) 8 ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) (8 * rEs.length) ∗
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
      (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps) ∗ F27) ?_ ?_
  · dsimp only [F27, remOptParentIdxAt]
    cases gpi <;> (dsimp only; ipm enter; ipm frame!)
  generalize hF27 : F27 = F27'
  have hSepAddr : parentPtr + (BitVec.ofNat 64 pLks.length <<< 3) + 8#64 =
      parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) := by
    rw [bv64_shl3_ofNat]; bv_omega
  rw [← hSepAddr]
  -- Step Block 27 up to 1st `call` (`memmove` on `parent.keys`).
  prog_steps_block
  rw [hSepAddr]
  have hParKSrc : parentPtr + (BitVec.ofNat 64 pLks.length <<< 3) + 16#64 =
      parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64 := by
    rw [bv64_shl3_ofNat]; bv_omega
  have hParKJoin :
      (ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
         (usizeListBytes (pRks.map Prod.fst))) =
      ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
        (Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst)) := by
    rw [← usizeListBytes_cons, ptsTo_usizeListBytes_cons _ sep _
      (by simp [BTREE_CAPACITY, BTREE_B] at hParCap ⊢; bv_omega)]
    have ha : parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64 =
        parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    rw [ha]
  have hParKLen :
      (BitVec.zeroExtend 64 (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) +
        ~~~BitVec.ofNat 64 pLks.length) <<< 3 =
      BitVec.ofNat 64 (8 * pRks.length) := by
    simp [BTREE_CAPACITY, BTREE_B] at hParCap
    rw [bv64_zext16_ofNat _ (by omega),
      bv64_add_not_eq_sub_sub1 _ _ (by omega) (by omega),
      show pLks.length + 1 + pRks.length - 1 - pLks.length = pRks.length by omega,
      bv64_shl3_ofNat]
  rw [hParKSrc, hParKLen]
  have hMemmoveK := remExt_call_memmove pool block deallocStep entryAddr memmoveAddr mergeAddr
    stealLAddr stealRAddr deallocAddr memcpyAddr
    (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length),
     Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst), 0, 8)
  have hParKToNat : (BitVec.ofNat 64 (8 * pRks.length)).toNat = 8 * pRks.length := by
    simp [BTREE_CAPACITY, BTREE_B] at hParCap; bv_omega
  refine Entails.trans (Q :=
    (ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
       (usizeListBytes (pRks.map Prod.fst))) ∗ _) (by sep_perm) ?_
  rw [hParKJoin]
  have hMemmoveKPure :
      parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + BitVec.ofNat 64 0 ∧
      parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64 =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + BitVec.ofNat 64 8 ∧
      0 + (BitVec.ofNat 64 (8 * pRks.length)).toNat ≤
        (Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst)).length ∧
      8 + (BitVec.ofNat 64 (8 * pRks.length)).toNat ≤
        (Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst)).length ∧
      (BitVec.ofNat 64 (8 * pRks.length)).toNat < 2 ^ 63 ∧
      (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)).toNat +
        (Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst)).length ≤ 2 ^ 64 :=
    ⟨by simp, rfl,
     by simp [hParKToNat, Arm64.leBytes64]; omega,
     by simp [hParKToNat, Arm64.leBytes64]; omega,
     by simp [BTREE_CAPACITY, BTREE_B] at hParCap; omega,
     by simp [Arm64.leBytes64, BTREE_CAPACITY, BTREE_B] at hParCap ⊢; bv_omega⟩
  let FMK : SepProp :=
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) ∗
    ptsTo (leftPtr + 98#64) .full
      (Val.encodeLE MemW.w16 (.int .w16
        (BitVec.truncate 16 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))))) ∗
    ptsToUninit (ab 0 + 56#64) 8 ∗
    ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) 8 ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) (8 * rEs.length) ∗
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
      (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps) ∗ F27'
  refine wpProgOps_call_ext (A := arm64V4Arch) (F := FMK) (by rfl) hMemmoveK ?_ ?_
  · change _ ⊢ (remMemmovePre
      (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length),
       Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst), 0, 8)
      [parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length),
       parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64,
       BitVec.ofNat 64 (8 * pRks.length)] ∗ FMK)
    dsimp only [remMemmovePre, FMK]
    refine Entails.trans (pure_sepConj_intro_left hMemmoveKPure Entails.rfl) ?_
    ipm enter; ipm frame!
  intro retsMK
  cases retsMK with
  | cons _ _ =>
      dsimp only [mkV4GprSpec, matchGprList]
      exact pure_sepConj_elim_left False.elim
  | nil => ?_
  change (remMemmovePost
    (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length),
     Arm64.leBytes64 sep ++ usizeListBytes (pRks.map Prod.fst), 0, 8)
    [parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length),
     parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64,
     BitVec.ofNat 64 (8 * pRks.length)] [] ∗ FMK) ⊢ _
  dsimp only [remMemmovePost, FMK, List.reverse_nil, List.nil_append]
  obtain ⟨staleKeys, hSK, hParKShift⟩ := writeSlice_readSlice_shiftLeft8
    (Arm64.leBytes64 sep) (usizeListBytes (pRks.map Prod.fst)) (by simp [Arm64.leBytes64])
  have hRksLen : (BitVec.ofNat 64 (8 * pRks.length)).toNat = (usizeListBytes (pRks.map Prod.fst)).length := by
    rw [hParKToNat]; simp
  rw [hRksLen, hParKShift]
  -- Continue Block 27: store `rEs.length` at `[ab 0 + 56]`, store `sep` at `left.keys[lEs.length]`,
  -- then stop at 2nd `call` (`memcpy` of `right.keys`).
  have hLeftSepAddr : leftPtr + 8#64 + (BitVec.ofNat 64 lEs.length <<< 3) =
      leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length) :=
    bv64_add_const_shl3 leftPtr 8 lEs.length
  rw [← hLeftSepAddr]
  prog_steps_block
  rw [hLeftSepAddr]
  -- Expose `right`'s keys for `memcpy`, then fold `BTreeNodeDataAt rightPtr` right back.
  rw [btreeNodeDataAt_usize_eq (nodePtr := rightPtr)]
  have hLeftRKAddr : leftPtr + 8#64 + (BitVec.ofNat 64 (lEs.length + 1) <<< 3) =
      leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1)) :=
    bv64_add_const_shl3 leftPtr 8 (lEs.length + 1)
  have hRKCnt : BitVec.ofNat 64 rEs.length <<< 3 = BitVec.ofNat 64 (8 * rEs.length) :=
    bv64_shl3_ofNat _
  rw [hLeftRKAddr, hRKCnt]
  have hMemcpyK := remExt_call_memcpy pool block deallocStep entryAddr memmoveAddr mergeAddr
    stealLAddr stealRAddr deallocAddr memcpyAddr (.full, usizeListBytes (rEs.map Prod.fst))
  have hRKToNat : (BitVec.ofNat 64 (8 * rEs.length)).toNat = 8 * rEs.length :=
    bv64_toNat_ofNat_small _ (by simp [BTREE_CAPACITY, BTREE_B] at hMergeFit; omega)
  have hMemcpyKPure :
      (usizeListBytes (rEs.map Prod.fst)).length = (BitVec.ofNat 64 (8 * rEs.length)).toNat ∧
      (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))).toNat +
        (BitVec.ofNat 64 (8 * rEs.length)).toNat ≤ 2 ^ 64 ∧
      (rightPtr + 8#64).toNat + (BitVec.ofNat 64 (8 * rEs.length)).toNat ≤ 2 ^ 64 :=
    ⟨by rw [hRKToNat]; simp,
     by rw [hRKToNat]; exact bv64_add_no_wrap_200 leftPtr _ _ hL200
          (by simp [BTREE_CAPACITY, BTREE_B] at hMergeFit; omega),
     by rw [hRKToNat]; exact bv64_add_no_wrap_200 rightPtr 8 _ hR200
          (by simp [BTREE_CAPACITY, BTREE_B] at hMergeFit; omega)⟩
  let FMCK : SepProp :=
    ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full (Val.encodeLE MemW.w64 (.int .w64 sep)) ∗
    ptsTo (ab 0 + 56#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 rEs.length))) ∗
    ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
      (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
    ptsTo (leftPtr + 98#64) .full
      (Val.encodeLE MemW.w16 (.int .w16
        (BitVec.truncate 16 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))))) ∗
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
      (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps) ∗
    (⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 104 ≤ 2 ^ 64 ∧ rEs.length ≤ BTREE_CAPACITY⌝ ∗
     (ptsToU64 rightPtr .full parentPtr ∗
      (match some (pLks.length + 1) with
       | none => ptsToUninit (rightPtr + 96#64) 2
       | some idx => ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
      ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rEs.length) ∗
      ptsToUninit (rightPtr + 100#64) 4) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * rEs.length)) (8 * (BTREE_CAPACITY - rEs.length))) ∗ F27'
  refine wpProgOps_call_ext (A := arm64V4Arch) (F := FMCK) (by rfl) hMemcpyK ?_ ?_
  · change _ ⊢ (remMemcpyPre (.full, usizeListBytes (rEs.map Prod.fst))
      [leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1)),
       rightPtr + 8#64, BitVec.ofNat 64 (8 * rEs.length)] ∗ FMCK)
    dsimp only [remMemcpyPre, FMCK]
    rw [hRKToNat] at hMemcpyKPure ⊢
    refine Entails.trans (pure_sepConj_intro_left hMemcpyKPure Entails.rfl) ?_
    ipm enter; ipm frame!
  intro retsMCK
  cases retsMCK with
  | cons _ _ =>
      dsimp only [mkV4GprSpec, matchGprList]
      exact pure_sepConj_elim_left False.elim
  | nil => ?_
  change (remMemcpyPost (.full, usizeListBytes (rEs.map Prod.fst))
    [leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1)),
     rightPtr + 8#64, BitVec.ofNat 64 (8 * rEs.length)] [] ∗ FMCK) ⊢ _
  dsimp only [remMemcpyPost, FMCK, List.reverse_nil, List.nil_append]
  -- Refold `right`'s `BTreeNodeDataAt` immediately after `memcpy` of `right.keys`.
  refine Entails.trans (Q :=
    ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) .full (usizeListBytes (rEs.map Prod.fst)) ∗
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full (Val.encodeLE MemW.w64 (.int .w64 sep)) ∗
    ptsTo (ab 0 + 56#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 rEs.length))) ∗
    ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
      (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
    ptsTo (leftPtr + 98#64) .full
      (Val.encodeLE MemW.w16 (.int .w16
        (BitVec.truncate 16 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))))) ∗
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
      (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps) ∗ F27') ?_ ?_
  · rw [btreeNodeDataAt_usize_eq (nodePtr := rightPtr)]
    ipm enter; ipm frame!
  -- Continue Block 27 to 3rd `call` (`memmove` on `parent.edges`).
  prog_steps_block
  have hParEDst : parentPtr + ((BitVec.ofNat 64 pLks.length + 1#64) <<< 3) + 104#64 =
      parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) := by
    rw [← BitVec.ofNat_add]; exact bv64_add_shl3_add parentPtr (pLks.length + 1) 104
  have hParESrc : parentPtr + ((BitVec.ofNat 64 pLks.length + 1#64) <<< 3) + 112#64 =
      parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) + 8#64 := by
    rw [← BitVec.ofNat_add, bv64_add_shl3_add parentPtr (pLks.length + 1) 112,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
  rw [hParEDst, hParESrc]
  have hMemmoveE := remExt_call_memmove pool block deallocStep entryAddr memmoveAddr mergeAddr
    stealLAddr stealRAddr deallocAddr memcpyAddr
    (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)),
     Arm64.leBytes64 rightPtr ++ usizeListBytes pRps, 0, 8)
  have hMemmoveEPure :
      parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) + BitVec.ofNat 64 0 ∧
      parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) + 8#64 =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) + BitVec.ofNat 64 8 ∧
      0 + (BitVec.ofNat 64 (8 * pRks.length)).toNat ≤
        (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps).length ∧
      8 + (BitVec.ofNat 64 (8 * pRks.length)).toNat ≤
        (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps).length ∧
      (BitVec.ofNat 64 (8 * pRks.length)).toNat < 2 ^ 63 ∧
      (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))).toNat +
        (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps).length ≤ 2 ^ 64 :=
    ⟨by simp, rfl,
     by simp [hParKToNat, Arm64.leBytes64, hPRps]; omega,
     by simp [hParKToNat, Arm64.leBytes64, hPRps]; omega,
     by simp [BTREE_CAPACITY, BTREE_B] at hParCap; omega,
     by
       have hlen : (Arm64.leBytes64 rightPtr ++ usizeListBytes pRps).length = 8 + 8 * pRps.length := by
         simp [Arm64.leBytes64]; omega
       rw [hlen]
       exact bv64_add_no_wrap_200 parentPtr _ _ hPar200
         (by simp [BTREE_CAPACITY, BTREE_B] at hParCap; omega)⟩
  let FME : SepProp :=
    ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) .full (usizeListBytes (rEs.map Prod.fst)) ∗
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full (Val.encodeLE MemW.w64 (.int .w64 sep)) ∗
    ptsTo (ab 0 + 56#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 rEs.length))) ∗
    ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
      (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
    ptsTo (leftPtr + 98#64) .full
      (Val.encodeLE MemW.w16 (.int .w16
        (BitVec.truncate 16 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))))) ∗
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) ∗ F27'
  refine wpProgOps_call_ext (A := arm64V4Arch) (F := FME) (by rfl) hMemmoveE ?_ ?_
  · change _ ⊢ (remMemmovePre
      (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)),
       Arm64.leBytes64 rightPtr ++ usizeListBytes pRps, 0, 8)
      [parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)),
       parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) + 8#64,
       BitVec.ofNat 64 (8 * pRks.length)] ∗ FME)
    dsimp only [remMemmovePre, FME]
    refine Entails.trans (pure_sepConj_intro_left hMemmoveEPure Entails.rfl) ?_
    ipm enter; ipm frame!
  intro retsME
  cases retsME with
  | cons _ _ =>
      dsimp only [mkV4GprSpec, matchGprList]
      exact pure_sepConj_elim_left False.elim
  | nil => ?_
  change (remMemmovePost
    (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)),
     Arm64.leBytes64 rightPtr ++ usizeListBytes pRps, 0, 8)
    [parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)),
     parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) + 8#64,
     BitVec.ofNat 64 (8 * pRks.length)] [] ∗ FME) ⊢ _
  dsimp only [remMemmovePost, FME, List.reverse_nil, List.nil_append]
  obtain ⟨staleEdges, hSE, hParEShift⟩ := writeSlice_readSlice_shiftLeft8
    (Arm64.leBytes64 rightPtr) (usizeListBytes pRps) (by simp [Arm64.leBytes64])
  have hRpsLen : (BitVec.ofNat 64 (8 * pRks.length)).toNat = (usizeListBytes pRps).length := by
    rw [hParKToNat]; simp [hPRps]
  rw [hRpsLen, hParEShift]
  -- Finish Block 27!
  prog_steps_block
  -- Rejoin `left`'s keys (`lEs ++ (sep, ()) :: rEs`) and `right`'s `BTreeNodeDataAt`.
  have hLeftLenStore :
      ptsTo (leftPtr + 98#64) .full
        (Val.encodeLE MemW.w16 (.int .w16
          (BitVec.truncate 16 (BitVec.ofNat 64 (lEs.length + 1 + rEs.length))))) =
      ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (lEs.length + 1 + rEs.length)) := by
    rw [bv16_trunc64_ofNat]; rfl
  have hLeftSepStore :
      ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full
        (Val.encodeLE MemW.w64 (.int .w64 sep)) =
      ptsToU64 (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full sep := rfl
  have hSlot56 :
      ptsTo (ab 0 + 56#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 rEs.length))) =
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rEs.length) := rfl
  rw [hLeftLenStore, hLeftSepStore, hSlot56]
  have hLeftKeysJoin :
      (ptsTo (leftPtr + 8#64) .full (usizeListBytes (lEs.map Prod.fst)) ∗
       ptsToU64 (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full sep ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) .full
         (usizeListBytes (rEs.map Prod.fst))) =
      ptsTo (leftPtr + 8#64) .full (usizeListBytes ((lEs ++ (sep, ()) :: rEs).map Prod.fst)) := by
    symm
    rw [List.map_append, List.map_cons,
      ptsTo_usizeListBytes_append (leftPtr + 8#64) _ _
        (by
          have h1 : ((lEs.map Prod.fst).length + (sep :: rEs.map Prod.fst).length) = lEs.length + 1 + rEs.length := by
            simp; omega
          rw [h1]
          exact bv64_add_no_wrap_200 leftPtr 8 _ hL200
            (by simp [BTREE_CAPACITY, BTREE_B] at hMergeFit; omega))]
    simp only [List.length_map]
    have ha1 : leftPtr + 8#64 + BitVec.ofNat 64 (8 * lEs.length) =
        leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha1, ptsTo_usizeListBytes_cons _ sep _
      (by
        simp only [List.length_map]
        exact bv64_add_no_wrap_200 leftPtr _ _ hL200
          (by simp [BTREE_CAPACITY, BTREE_B] at hMergeFit; omega))]
    have ha2 : leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length) + 8#64 =
        leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (leftPtr + BitVec.ofNat 64 ·) (by omega)
    rw [ha2]
  have hParLenZ64 :
      BitVec.zeroExtend 64 (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) =
      BitVec.ofNat 64 (pLks.length + 1 + pRks.length) :=
    bv64_zext16_ofNat _ (by simp [BTREE_CAPACITY, BTREE_B] at hParCap; omega)
  have hPLksPlus1 : BitVec.ofNat 64 pLks.length + 1#64 = BitVec.ofNat 64 (pLks.length + 1) := by
    rw [← BitVec.ofNat_add]
  rw [hParLenZ64, hPLksPlus1]
  -- Prepare `rem_inline_blk29_ok` continuation (shared by both `pRps = []` and `pRps = _ :: _`!).
  have hBlk29 := rem_inline_blk29_ok (onExit := onExit) pool block deallocStep
    entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab postFn
    parentPtr gp leftPtr rightPtr gpi pLks pRks pLps pRps pLcs pRcs
    lEs rEs lChildPtrs rChildPtrs lCs rCs sep curH b staleKeys staleEdges F F' hReclaimF
    hCurH hCurH64 hParNe hParMod hPar200 hParCap hPLps hPLcs hPRps hPRcs
    hLNe hLMod hL200 hR200 hMergeFit hLPs hLCs hRPs hRCs hSK hSE hDone14 hLoop19
  -- Case split on `pRps = []` vs `pRps = p :: ps`.
  cases pRps with
  | nil =>
      cases pRks with
      | cons _ _ => simp at hPRps
      | nil =>
          cases pRcs with
          | cons _ _ => simp at hPRcs
          | nil =>
              have hGe : BitVec.ule (BitVec.ofNat 64 (pLks.length + 1 + 0)) (BitVec.ofNat 64 (pLks.length + 1)) = true := by
                simp [BitVec.ule_eq_decide]
              simp only [List.length_nil, hGe, ↓reduceIte]
              refine Entails.trans (Q :=
                block parentPtr 200 ∗
                ptsToU64 parentPtr .full gp ∗
                remOptParentIdxAt parentPtr gpi ∗
                ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + 1 + 0)) ∗
                ptsToUninit (parentPtr + 100#64) 4 ∗
                ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
                ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
                  (usizeListBytes (([] : List (BitVec 64 × Unit)).map Prod.fst) ++ staleKeys) ∗
                ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + 0)))
                  (8 * (BTREE_CAPACITY - (pLks.length + 1 + 0))) ∗
                ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
                ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
                  (usizeListBytes [] ++ staleEdges) ∗
                ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + 0)))
                  (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + 0))) ∗
                RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 pLps pLcs ∗
                RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  parentPtr (pLks.length + 1) [] [] ∗
                block leftPtr 200 ∗
                ptsToU64 leftPtr .full parentPtr ∗
                ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
                ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (lEs.length + 1 + rEs.length)) ∗
                ptsToUninit (leftPtr + 100#64) 4 ∗
                (ptsTo (leftPtr + 8#64) .full (usizeListBytes (lEs.map Prod.fst)) ∗
                 ptsToU64 (leftPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) .full sep ∗
                 ptsTo (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1))) .full
                   (usizeListBytes (rEs.map Prod.fst))) ∗
                ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
                  (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length))) ∗
                ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
                ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) (8 * (rEs.length + 1)) ∗
                ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
                  (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1)))) ∗
                RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr 0 lChildPtrs lCs ∗
                block rightPtr 200 ∗
                BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
                ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
                ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
                  (8 * (BTREE_MAX_EDGES - rChildPtrs.length)) ∗
                RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) rightPtr 0 rChildPtrs rCs ∗
                pool b ∗
                ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rEs.length) ∗
                ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
                ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗ F) ?_ ?_
              · rw [← hF27]; dsimp only [F27]
                rw [rustBTreeChildrenAt_nil, rustBTreeChildrenAt_nil]
                ipm enter; ipm frame!
              rw [hLeftKeysJoin]
              exact hBlk29
  | cons rp rps =>
      have hNotGe : BitVec.ule (BitVec.ofNat 64 (pLks.length + 1 + pRks.length)) (BitVec.ofNat 64 (pLks.length + 1)) = false := by
        simp [BTREE_CAPACITY, BTREE_B] at hParCap
        have hpos : 0 < pRks.length := by simp at hPRps; omega
        simp only [BitVec.ule_eq_decide, decide_eq_false_iff_not,
          bv64_toNat_ofNat_small _ (by omega : pLks.length + 1 + pRks.length < 2 ^ 64),
          bv64_toNat_ofNat_small _ (by omega : pLks.length + 1 < 2 ^ 64)]
        omega
      rw [hNotGe]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Split `usizeListBytes (rp :: rps) ++ staleEdges` so `rem_inline_loop1_ok` receives clean `usizeListBytes (rp :: rps)`.
      have hESplitStale :
          ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
            (usizeListBytes (rp :: rps) ++ staleEdges) =
          (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
             (usizeListBytes (rp :: rps)) ∗
           ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + (rp :: rps).length))) .full staleEdges) := by
        rw [ptsTo_append (dq := .full) (by
          simp only [usizeListBytes_length, hSE]
          simp [BTREE_CAPACITY, BTREE_B] at hParCap; omega)]
        have ha : parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) +
              BitVec.ofNat 64 (usizeListBytes (rp :: rps)).length =
            parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + (rp :: rps).length)) := by
          simp only [usizeListBytes_length]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
        rw [ha]
      rw [hESplitStale]
      let FLoop1Rest : SepProp :=
        block parentPtr 200 ∗
        ptsToU64 parentPtr .full gp ∗
        remOptParentIdxAt parentPtr gpi ∗
        ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + 1 + pRks.length)) ∗
        ptsToUninit (parentPtr + 100#64) 4 ∗
        ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
        ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
          (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)))
          (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length))) ∗
        ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)))
          (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length))) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 pLps pLcs ∗
        block leftPtr 200 ∗
        ptsToU64 leftPtr .full parentPtr ∗
        ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pLks.length) ∗
        ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (lEs.length + 1 + rEs.length)) ∗
        ptsToUninit (leftPtr + 100#64) 4 ∗
        ptsTo (leftPtr + 8#64) .full (usizeListBytes ((lEs ++ (sep, ()) :: rEs).map Prod.fst)) ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (lEs.length + 1 + rEs.length)))
          (8 * (BTREE_CAPACITY - (lEs.length + 1 + rEs.length))) ∗
        ptsTo (leftPtr + 104#64) .full (usizeListBytes lChildPtrs) ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1))) (8 * (rEs.length + 1)) ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lEs.length + 1 + (rEs.length + 1))))
          (8 * (BTREE_MAX_EDGES - (lEs.length + 1 + (rEs.length + 1)))) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr 0 lChildPtrs lCs ∗
        block rightPtr 200 ∗
        BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rightPtr parentPtr (some (pLks.length + 1)) rEs ∗
        ptsTo (rightPtr + 104#64) .full (usizeListBytes rChildPtrs) ∗
        ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rChildPtrs.length))
          (8 * (BTREE_MAX_EDGES - rChildPtrs.length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) rightPtr 0 rChildPtrs rCs ∗
        pool b ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 rEs.length) ∗
        ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 lEs.length) ∗
        ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗ F
      have hLoop1 := rem_inline_loop1_ok (onExit := onExit) pool block deallocStep
        entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab postFn
        leftPtr rightPtr parentPtr (ab 0 + 224#64) lEs.length (lEs.length + 1 + rEs.length) pLks.length
        (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + (rp :: rps).length))) .full staleEdges ∗
         FLoop1Rest)
        (rp :: rps) pRcs [] [] (by omega) rfl (by simp)
        (by simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hParCap hPRps ⊢; omega) hPar200
      have hArgEq : pLks.length + 1 + pRks.length = pLks.length + 1 + (0 + (rp :: rps).length) := by
        omega
      rw [hArgEq]
      refine Entails.trans (Q :=
        ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full (usizeListBytes ([] ++ rp :: rps)) ∗
        RustBTreeChildrenAt (V := Unit) block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pLks.length + 1) [] [] ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr (pLks.length + 2 + [].length) (rp :: rps) pRcs ∗
        ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + (rp :: rps).length))) .full staleEdges ∗
        FLoop1Rest) ?_ (hLoop1 ?_)
      · rw [rustBTreeChildrenAt_nil, List.nil_append, emp_sepConj]
        simp only [List.length_nil, Nat.add_zero]
        dsimp only [FLoop1Rest]
        rw [← hArgEq, ← hLeftKeysJoin, ← hF27]
        dsimp only [F27]
        ipm enter; ipm frame!
      · simp only [List.nil_append]
        refine Entails.trans (Q :=
          (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full (usizeListBytes (rp :: rps)) ∗
           ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + (rp :: rps).length))) .full staleEdges) ∗
          RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            parentPtr (pLks.length + 1) (rp :: rps) pRcs ∗ FLoop1Rest)
          (by sep_perm) ?_
        rw [← hESplitStale]
        refine Entails.trans ?_ hBlk29
        dsimp only [FLoop1Rest]; ipm enter; ipm frame!

/-! ## 5. Upward Internal Rebalance Loop (Blocks `19 .. 37`) -/

private theorem bv64_zext32_trunc32_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  bv_omega

private theorem bv32_trunc64_ofNat (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by bv_omega

private theorem bv64_add_const_eq (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_224_c0 (base : BitVec 64) :
    base + 224#64 + 0xffffffffffffffc0#64 = base + 160#64 := by bv_omega

private theorem bv64_add_224_d0 (base : BitVec 64) :
    base + 224#64 + 0xffffffffffffffd0#64 = base + 176#64 := by bv_omega

private theorem bv64_add_224_e0 (base : BitVec 64) :
    base + 224#64 + 0xffffffffffffffe0#64 = base + 192#64 := by bv_omega

private theorem bv64_add_224_f0 (base : BitVec 64) :
    base + 224#64 + 0xfffffffffffffff0#64 = base + 208#64 := by bv_omega

private theorem bv64_ctx1_repack (ab0 parentPtr leftPtr rightPtr : BitVec 64)
    (parentH leftEdgeIdx leftH rightH : Nat) :
    (ptsTo (ab0 + 104#64) .full (Val.encodeLE MemW.w64 (.int .w64 parentPtr)) ∗
     ptsTo (ab0 + 112#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 parentH))) ∗
     ptsTo (ab0 + 120#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 leftEdgeIdx))) ∗
     ptsTo (ab0 + 128#64) .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗
     ptsTo (ab0 + 136#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 leftH))) ∗
     ptsTo (ab0 + 144#64) .full (Val.encodeLE MemW.w64 (.int .w64 rightPtr)) ∗
     ptsTo (ab0 + 152#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 rightH)))) =
    BTreeBalancingCtxHdrAt (ab0 + 104#64) parentPtr parentH leftEdgeIdx leftPtr leftH rightPtr rightH := by
  unfold BTreeBalancingCtxHdrAt
  have a1 : ab0 + 104#64 + 8#64 = ab0 + 112#64 := by bv_omega
  have a2 : ab0 + 104#64 + 16#64 = ab0 + 120#64 := by bv_omega
  have a3 : ab0 + 104#64 + 24#64 = ab0 + 128#64 := by bv_omega
  have a4 : ab0 + 104#64 + 32#64 = ab0 + 136#64 := by bv_omega
  have a5 : ab0 + 104#64 + 40#64 = ab0 + 144#64 := by bv_omega
  have a6 : ab0 + 104#64 + 48#64 = ab0 + 152#64 := by bv_omega
  rw [a1, a2, a3, a4, a5, a6]; rfl

private theorem bv64_ctx2_repack (ab0 parentPtr leftPtr rightPtr : BitVec 64)
    (parentH leftEdgeIdx leftH rightH : Nat) :
    (ptsTo (ab0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 parentPtr)) ∗
     ptsTo (ab0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 parentH))) ∗
     ptsTo (ab0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 leftEdgeIdx))) ∗
     ptsTo (ab0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗
     ptsTo (ab0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 leftH))) ∗
     ptsTo (ab0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 rightPtr)) ∗
     ptsTo (ab0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 rightH)))) =
    BTreeBalancingCtxHdrAt (ab0 + 160#64) parentPtr parentH leftEdgeIdx leftPtr leftH rightPtr rightH := by
  unfold BTreeBalancingCtxHdrAt
  have a1 : ab0 + 160#64 + 8#64 = ab0 + 168#64 := by bv_omega
  have a2 : ab0 + 160#64 + 16#64 = ab0 + 176#64 := by bv_omega
  have a3 : ab0 + 160#64 + 24#64 = ab0 + 184#64 := by bv_omega
  have a4 : ab0 + 160#64 + 32#64 = ab0 + 192#64 := by bv_omega
  have a5 : ab0 + 160#64 + 40#64 = ab0 + 200#64 := by bv_omega
  have a6 : ab0 + 160#64 + 48#64 = ab0 + 208#64 := by bv_omega
  rw [a1, a2, a3, a4, a5, a6]; rfl

private theorem ptsToUninit_split_ctx1 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 104#64) 56 =
      (ptsToUninit (ab0 + 104#64) 8 ∗ ptsToUninit (ab0 + 112#64) 8 ∗
       ptsToUninit (ab0 + 120#64) 8 ∗ ptsToUninit (ab0 + 128#64) 8 ∗
       ptsToUninit (ab0 + 136#64) 8 ∗ ptsToUninit (ab0 + 144#64) 8 ∗
       ptsToUninit (ab0 + 152#64) 8) := by
  rw [ptsToUninit_split7_u64 (ab0 + 104#64)]
  have a1 : ab0 + 104#64 + 8#64 = ab0 + 112#64 := by bv_omega
  have a2 : ab0 + 104#64 + 16#64 = ab0 + 120#64 := by bv_omega
  have a3 : ab0 + 104#64 + 24#64 = ab0 + 128#64 := by bv_omega
  have a4 : ab0 + 104#64 + 32#64 = ab0 + 136#64 := by bv_omega
  have a5 : ab0 + 104#64 + 40#64 = ab0 + 144#64 := by bv_omega
  have a6 : ab0 + 104#64 + 48#64 = ab0 + 152#64 := by bv_omega
  rw [a1, a2, a3, a4, a5, a6]

private theorem ptsToUninit_split_ctx2 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 160#64) 56 =
      (ptsToUninit (ab0 + 160#64) 8 ∗ ptsToUninit (ab0 + 168#64) 8 ∗
       ptsToUninit (ab0 + 176#64) 8 ∗ ptsToUninit (ab0 + 184#64) 8 ∗
       ptsToUninit (ab0 + 192#64) 8 ∗ ptsToUninit (ab0 + 200#64) 8 ∗
       ptsToUninit (ab0 + 208#64) 8) := by
  rw [ptsToUninit_split7_u64 (ab0 + 160#64)]
  have a1 : ab0 + 160#64 + 8#64 = ab0 + 168#64 := by bv_omega
  have a2 : ab0 + 160#64 + 16#64 = ab0 + 176#64 := by bv_omega
  have a3 : ab0 + 160#64 + 24#64 = ab0 + 184#64 := by bv_omega
  have a4 : ab0 + 160#64 + 32#64 = ab0 + 192#64 := by bv_omega
  have a5 : ab0 + 160#64 + 40#64 = ab0 + 200#64 := by bv_omega
  have a6 : ab0 + 160#64 + 48#64 = ab0 + 208#64 := by bv_omega
  rw [a1, a2, a3, a4, a5, a6]

private theorem rem_alloca224_reclaim_clean (ab0 flagPtr newLeafPtr : BitVec 64) (newEdgeIdx : Nat) :
    (ptsToUninit (ab0 + 16#64) 8 ∗ ptsToUninit (ab0 + 24#64) 8 ∗
     ptsToUninit (ab0 + 32#64) 8 ∗ ptsToUninit (ab0 + 40#64) 8 ∗
     ptsToUninit (ab0 + 48#64) 8 ∗
     (ptsToUninit ab0 8 ∗ ptsToU64 (ab0 + 8#64) .full flagPtr ∗
      ptsToUninit (ab0 + 56#64) 8 ∗ ptsToUninit (ab0 + 64#64) 8 ∗
      ptsToUninit (ab0 + 72#64) 8 ∗
      BTreeMergeTrackingSretAt (ab0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
      ptsToUninit (ab0 + 104#64) 56 ∗ ptsToUninit (ab0 + 160#64) 56 ∗
      ptsToUninit (ab0 + 216#64) 8)) ⊢ |==> ptsToUninit ab0 224 := by
  refine Entails.trans (Q :=
    ptsToU64 (ab0 + 8#64) .full flagPtr ∗
    BTreeMergeTrackingSretAt (ab0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
    (ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 16#64) 8 ∗ ptsToUninit (ab0 + 24#64) 8 ∗
     ptsToUninit (ab0 + 32#64) 8 ∗ ptsToUninit (ab0 + 40#64) 8 ∗ ptsToUninit (ab0 + 48#64) 8 ∗
     ptsToUninit (ab0 + 56#64) 8 ∗ ptsToUninit (ab0 + 64#64) 8 ∗ ptsToUninit (ab0 + 72#64) 8 ∗
     ptsToUninit (ab0 + 104#64) 56 ∗ ptsToUninit (ab0 + 160#64) 56 ∗ ptsToUninit (ab0 + 216#64) 8))
    (by ipm enter; ipm frame!) ?_
  refine Entails.trans
    (bupd_pair (ptsToU64_to_uninit _ flagPtr)
      (bupd_pair (btreeMergeTrackingSretAt_to_uninit _ newLeafPtr 0 newEdgeIdx) (bupd_intro _)))
    (bupd_mono ?_)
  rw [ptsToUninit_split_224 ab0]
  ipm enter; ipm frame!

private theorem rem_internal_to_node (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (pIdx? : Option Nat)
    (es : List (BitVec 64 × Unit)) (ps : List (BitVec 64)) (cs : List (BTreeNode (BitVec 64) Unit)) :
    RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr pIdx? es ps cs ⊢
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr pIdx? (.internal es cs) := by
  rw [rustBTreeNodeAt_internal_eq]
  exact sepExists_intro (fun childPtrs =>
    RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr pIdx? es childPtrs cs) ps

/-- Shared postcondition closure helper for `remove_leaf_kv`. -/
private theorem rem_post_intro {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx newEdgeIdx : Nat) (flagByte : BitVec 8) (b0 b' : B)
    (rootEmpty : Bool) (t' : BTreeNode (BitVec 64) Unit)
    (hToList : t'.toList =
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))).toList)
    (hSize : t'.size + 1 =
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size)
    (hWf : BTreeRemovePostWf z.length rootEmpty t')
    (hNewNe : newLeafPtr ≠ 0#64)
    (hEdgeLe : newEdgeIdx ≤ BTREE_CAPACITY)
    (hReach : BTreeFreeReach deallocOps.deallocStep b0 b') :
    (RustBTreeRemoveOutAt sretPtr (leafEntries.getD idx (0#64, ())).1 newLeafPtr 0 newEdgeIdx ∗
     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     ptsToU8 flagPtr .full (if rootEmpty then 1#8 else flagByte) ∗
     RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none t' ∗
     deallocOps.pool b') ⊢
      |==> btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte b0 := by
  refine Entails.trans ?_ (bupd_intro _)
  unfold btreeRemoveLeafKvUsizePost
  refine Entails.trans ?_ (sepExists_intro _ t')
  refine Entails.trans ?_ (sepExists_intro _ newLeafPtr)
  refine Entails.trans ?_ (sepExists_intro _ newEdgeIdx)
  refine Entails.trans ?_ (sepExists_intro _ rootEmpty)
  refine Entails.trans ?_ (sepExists_intro _ b')
  refine pure_sepConj_intro_left ⟨hToList, hSize, hWf, hNewNe, hEdgeLe, hReach⟩ ?_
  ipm enter; ipm frame!

/-- Block `19` (`+0x1b4 .. +0x38c`): upward internal rebalance loop over the remaining ancestor
    zipper `remZ`. At each underflowing internal node `cur` (`1 ≤ curH`, `cur.entries.length ≤ 4`):
    - If `remZ = []` (at root): returns with `rootEmpty = false` when `cur.entries.length ≠ 0`,
      or writes `*flagPtr := 1#8` and returns with `rootEmpty = true` when `cur.entries.length = 0`.
    - Otherwise picks the left sibling (`pf.holeIdx > 0`) or right sibling (`pf.holeIdx = 0`),
      either calling `bulk_steal_{left,right}` (`count = 5 - cur.entries.length ≤ 5`) and exiting
      via Block `14`, or executing `rem_inline_merge_ok` (deallocating the right sibling, `200` B)
      and exiting or continuing upward on `restZ`. -/
private theorem rem_upward_loop_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z0 : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx newEdgeIdx : Nat) (flag0 : BitVec 8) (b0 : B)
    (hAb224 : (ab 0).toNat + 224 ≤ 2 ^ 64)
    (hNewNe : newLeafPtr ≠ 0#64) (hEdgeLe : newEdgeIdx ≤ BTREE_CAPACITY)
    (hZ0H : z0.length + 1 < 2 ^ 64)
    (hOrigSize :
      (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))).size + 1 =
      (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size) :
    ∀ (remZ : List (BTreeZipPtrFrame (BitVec 64) Unit))
      (curPtr : BitVec 64) (cur : BTreeNode (BitVec 64) Unit) (curH : Nat) (b : B),
      1 ≤ curH →
      curH + remZ.length = z0.length →
      cur.entries.length ≤ 4 →
      BTreeChildrenLenWf cur →
      BTreeHeightWf curH cur →
      BTreeZipper.LenWf (remZ.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf curH (remZ.map BTreeZipPtrFrame.toPure) →
      BTreeFreeReach deallocOps.deallocStep b0 b →
      (BTreeZipper.plug (remZ.map BTreeZipPtrFrame.toPure) cur).toList =
        (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))).toList →
      (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none curPtr remZ ∗
       RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         curPtr (zipHoleParent 0#64 remZ) (zipHoleParentIdx none remZ) cur ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
       ptsToU8 flagPtr .full flag0 ∗
       deallocOps.pool b ∗
       ptsToUninit sretPtr 32 ∗
       ptsToUninit (ab 0) 8 ∗
       ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
       ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗
       ptsToUninit (ab 0 + 64#64) 8 ∗
       ptsToUninit (ab 0 + 72#64) 8 ∗
       BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
       ptsToUninit (ab 0 + 104#64) 56 ∗
       ptsToUninit (ab 0 + 160#64) 56 ∗
       ptsToUninit (ab 0 + 216#64) 8) ⊢
        (remCtx onExit deallocOps.pool deallocOps.block deallocOps.deallocStep
          entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab
          (fun rets => matchGprList 0 rets fun _ =>
            btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
              leafEntries z0 idx flag0 b0)).wpBlk 19
          [.int .w64 (BitVec.ofNat 64 cur.entries.length), .int .w64 curPtr,
           .int .w64 (ab 0 + 224#64), .int .w64 (BitVec.ofNat 64 curH)] := by
  let postFn : List Val → SepProp := fun rets => matchGprList 0 rets fun _ =>
    btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
      leafEntries z0 idx flag0 b0
  intro remZ
  induction remZ with
  | nil =>
      intro curPtr cur curH b hCurH hSumH hCurLe4 hCurCh hCurHt _ _ hReach hToList
      simp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx, List.map_nil, BTreeZipper.plug,
        List.length_nil, Nat.add_zero] at hSumH hToList ⊢
      refine pure_sepConj_elim_left fun hCurEqRoot => ?_
      subst hCurEqRoot
      -- Expose `cur`'s header (`parent = 0#64`) for Block 19.
      refine Entails.trans (sepConj_mono_left _
        (rustBTreeNodeAt_usize_hdr_focus deallocOps.block curPtr 0#64 none cur)) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun curRest => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, _, hCloseCur⟩ => ?_
      -- Step Block 19 → Block 34 (`gpPtr = 0#64`).
      let F19Base : SepProp :=
        remOptParentIdxAt curPtr none ∗
        ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 cur.entries.length) ∗
        curRest ∗
        RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
        deallocOps.pool b ∗
        ptsToUninit sretPtr 32 ∗
        ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
        ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
        ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗
        ptsToUninit (ab 0 + 72#64) 8 ∗
        BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
        ptsToUninit (ab 0 + 104#64) 56 ∗
        ptsToUninit (ab 0 + 160#64) 56 ∗
        ptsToUninit (ab 0 + 216#64) 8
      refine Entails.trans (Q :=
        ptsToU64 curPtr .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
        ptsToU8 flagPtr .full flag0 ∗ F19Base)
        (by dsimp only [F19Base]; ipm enter; ipm frame!) ?_
      generalize hF19 : F19Base = F19Base'
      prog_steps_block
      rw [bv64_zext32_trunc32_ofNat cur.entries.length (by omega)]
      -- Block 34: test `cur.entries.length != 0`.
      prog_steps_block
      rw [bv32_trunc64_ofNat cur.entries.length]
      have hCurInt : cur.isLeaf = false := by
        cases hCurH' : curH with
        | zero => omega
        | succ h' => exact btreeHeightWf_succ_isInternal (hCurH' ▸ hCurHt)
      have hSize : cur.size + 1 =
          (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size := by
        rw [btreeZipper_plug_size_eq_toList_length cur, hToList,
          ← btreeZipper_plug_size_eq_toList_length]
        exact hOrigSize
      by_cases hNe0 : cur.entries.length ≠ 0
      · have hBne : (BitVec.ofNat 32 cur.entries.length != 0#32) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq
          have hn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at hn
          rw [Nat.mod_eq_of_lt (by omega : cur.entries.length < 2 ^ 32)] at hn
          exact hNe0 hn
        rw [hBne]; simp only [↓reduceIte]
        have hPostWf : BTreeRemovePostWf z0.length false cur := by
          unfold BTreeRemovePostWf
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, hSumH ▸ hCurHt⟩
          cases cur with
          | leaf _ => simp [BTreeNode.isLeaf] at hCurInt
          | internal es cs =>
              rw [btreeLenWf_internal_iff]
              rw [btreeChildrenLenWf_internal] at hCurCh
              simp only [BTreeNode.entries] at hCurLe4 hNe0
              exact ⟨by simp; omega, by simp [BTREE_CAPACITY, BTREE_B]; omega, hCurCh.1, hCurCh.2⟩
        have h14 := rem_blk14_ok (onExit := onExit) deallocOps.pool deallocOps.block
          deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
          deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
          newLeafPtr newEdgeIdx
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
           ptsToUninit (ab 0 + 72#64) 8 ∗
           BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
           ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
           ptsToUninit (ab 0 + 216#64) 8)
          (RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
           ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
           RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             curPtr 0#64 none cur ∗
           deallocOps.pool b)
          (rem_alloca224_reclaim_clean (ab 0) flagPtr newLeafPtr newEdgeIdx)
          (rem_post_intro deallocOps handlePtr flagPtr sretPtr curPtr leafPtr newLeafPtr
            leafEntries z0 idx newEdgeIdx flag0 b0 b false cur hToList hSize hPostWf
            hNewNe hEdgeLe hReach)
        refine Entails.trans ?_ h14
        rw [← hF19]; dsimp only [F19Base]
        refine Entails.trans (Q :=
          (ptsToU64 curPtr .full 0#64 ∗ remOptParentIdxAt curPtr none ∗
           ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 cur.entries.length) ∗ curRest) ∗
          (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
           ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
           ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
           ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
           ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
           ptsToUninit sretPtr 32 ∗
           (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
            ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToUninit (ab 0 + 72#64) 8 ∗
            BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
            ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
            ptsToUninit (ab 0 + 216#64) 8) ∗
           RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
           ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
           deallocOps.pool b))
          (by ipm enter; ipm frame!) ?_
        refine Entails.trans (sepConj_mono_left _ hCloseCur) ?_
        ipm enter; ipm frame!
      · have hEq0 : cur.entries.length = 0 := Classical.not_not.mp hNe0
        have hBne : (BitVec.ofNat 32 cur.entries.length != 0#32) = false := by
          rw [hEq0]; rfl
        rw [hBne]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 35: load `flagPtr` from `[ab 0 + 8]`, store `1#8` at `[flagPtr]`, jump to Block 14!
        prog_steps_block
        have hFlag1 : ptsTo flagPtr .full (Val.encodeLE MemW.w8 (.int .w8 1#8)) =
            ptsToU8 flagPtr .full (if true then 1#8 else flag0) := rfl
        rw [hFlag1]
        have hPostWf : BTreeRemovePostWf z0.length true cur := by
          unfold BTreeRemovePostWf
          simp only [↓reduceIte]
          cases cur with
          | leaf _ => simp [BTreeNode.isLeaf] at hCurInt
          | internal es cs =>
              simp only [BTreeNode.entries] at hEq0
              rw [btreeChildrenLenWf_internal] at hCurCh
              cases es with
              | cons _ _ => simp at hEq0
              | nil =>
                  cases cs with
                  | nil => simp at hCurCh
                  | cons sole restCs =>
                      cases restCs with
                      | cons _ _ => simp at hCurCh
                      | nil =>
                          refine ⟨sole, rfl, by omega, hCurCh.2 sole (by simp), ?_⟩
                          cases hCurH' : curH with
                          | zero => omega
                          | succ h' =>
                              rw [hCurH'] at hCurHt
                              rw [btreeHeightWf_internal_iff] at hCurHt
                              have hsub : z0.length - 1 = h' := by omega
                              rw [hsub]
                              exact hCurHt sole (by simp)
        have h14 := rem_blk14_ok (onExit := onExit) deallocOps.pool deallocOps.block
          deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
          deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
          newLeafPtr newEdgeIdx
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
           ptsToUninit (ab 0 + 72#64) 8 ∗
           BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
           ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
           ptsToUninit (ab 0 + 216#64) 8)
          (RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
           ptsToU8 flagPtr .full (if true then 1#8 else flag0) ∗
           RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             curPtr 0#64 none cur ∗
           deallocOps.pool b)
          (rem_alloca224_reclaim_clean (ab 0) flagPtr newLeafPtr newEdgeIdx)
          (rem_post_intro deallocOps handlePtr flagPtr sretPtr curPtr leafPtr newLeafPtr
            leafEntries z0 idx newEdgeIdx flag0 b0 b true cur hToList hSize hPostWf
            hNewNe hEdgeLe hReach)
        refine Entails.trans ?_ h14
        rw [← hF19]; dsimp only [F19Base]
        refine Entails.trans (Q :=
          (ptsToU64 curPtr .full 0#64 ∗ remOptParentIdxAt curPtr none ∗
           ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 cur.entries.length) ∗ curRest) ∗
          (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
           ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
           ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
           ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
           ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
           ptsToUninit sretPtr 32 ∗
           (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
            ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToUninit (ab 0 + 72#64) 8 ∗
            BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
            ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
            ptsToUninit (ab 0 + 216#64) 8) ∗
           RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
           ptsToU8 flagPtr .full (if true then 1#8 else flag0) ∗
           deallocOps.pool b))
          (by ipm enter; ipm frame!) ?_
        refine Entails.trans (sepConj_mono_left _ hCloseCur) ?_
        ipm enter; ipm frame!
  | cons pf restZ ih =>
      intro curPtr cur curH b hCurH hSumH hCurLe4 hCurCh hCurHt hLenZ hHtZ hReach hToList
      simp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx, List.map_cons,
        BTreeZipper.plug, List.length_cons] at hSumH hLenZ hHtZ hToList ⊢
      rw [btreeZipper_lenWf_cons_iff] at hLenZ
      rcases hLenZ with ⟨hPfLen, hRestLen⟩
      rcases hHtZ with ⟨hPfHt, hRestHt⟩
      have hRestEmpty : (restZ.map BTreeZipPtrFrame.toPure).isEmpty = restZ.isEmpty := by
        cases restZ <;> rfl
      rw [hRestEmpty] at hPfLen
      -- Extract `pf.nodePtr ≠ 0#64` and `pf` length equalities before stepping Block 19 → 20.
      have hPfLensEnt :
          RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) curPtr pf ⊢
          ⌜pf.nodePtr ≠ 0#64 ∧
            pf.leftChildPtrs.length = pf.leftChildren.length ∧
            pf.leftChildren.length = pf.leftEntries.length ∧
            pf.rightChildPtrs.length = pf.rightChildren.length ∧
            pf.rightChildren.length = pf.rightEntries.length ∧
            pf.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
          RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) curPtr pf := by
        refine Entails.trans (rustBTreeZipFrameAt_nodePtr_ne_zero deallocOps.block
          (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) curPtr pf) ?_
        refine pure_sepConj_elim_left fun hne => ?_
        rw [rustBTreeZipFrameAt_usize_eq]
        refine pure_sepConj_elim_left fun h => ?_
        exact pure_sepConj_intro_left ⟨hne, h⟩ (pure_sepConj_intro_left h Entails.rfl)
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hPfLensEnt)) ?_
      rw [sepConj_assoc, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hPfNe0, hPfLpsC, hPfLcsE, hPfRpsC, hPfRcsE, _⟩ => ?_
      -- Focus `cur` header (`parent = pf.nodePtr`, `parentIdx = some pf.holeIdx`) for Block 19 → 20.
      refine Entails.trans (Q :=
        RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          curPtr pf.nodePtr (some pf.holeIdx) cur ∗
        RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) curPtr pf ∗
        RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rootPtr 0#64 none pf.nodePtr restZ ∗
        RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
        ptsToU8 flagPtr .full flag0 ∗
        deallocOps.pool b ∗
        ptsToUninit sretPtr 32 ∗
        ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
        ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
        ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
        ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗
        ptsToUninit (ab 0 + 72#64) 8 ∗
        BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
        ptsToUninit (ab 0 + 104#64) 56 ∗
        ptsToUninit (ab 0 + 160#64) 56 ∗
        ptsToUninit (ab 0 + 216#64) 8)
        (by ipm enter; ipm frame!) ?_
      refine Entails.trans (sepConj_mono_left _
        (rustBTreeNodeAt_usize_hdr_focus deallocOps.block curPtr pf.nodePtr (some pf.holeIdx) cur)) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun curRest => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, _, hCloseCur⟩ => ?_
      dsimp only [remOptParentIdxAt] at hCloseCur ⊢
      let F19Step : SepProp :=
        ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 cur.entries.length) ∗
        curRest ∗
        RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) curPtr pf ∗
        RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rootPtr 0#64 none pf.nodePtr restZ ∗
        RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
        ptsToU8 flagPtr .full flag0 ∗
        deallocOps.pool b ∗
        ptsToUninit sretPtr 32 ∗
        ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
        ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
        ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
        ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗
        BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
        ptsToUninit (ab 0 + 104#64) 56 ∗
        ptsToUninit (ab 0 + 160#64) 56 ∗
        ptsToUninit (ab 0 + 216#64) 8
      refine Entails.trans (Q :=
        ptsToU64 curPtr .full pf.nodePtr ∗
        ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 pf.holeIdx) ∗
        ptsToUninit (ab 0 + 72#64) 8 ∗ F19Step)
        (by dsimp only [F19Step]; ipm enter; ipm frame!) ?_
      generalize hF19S : F19Step = F19Step'
      -- Step Block 19 (`gpPtr = pf.nodePtr ≠ 0#64` → Block 20).
      prog_steps_block
      have hGpNe0 : (pf.nodePtr == 0#64) = false := beq_false_of_ne hPfNe0
      rw [hGpNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bv64_zext32_trunc32_ofNat cur.entries.length (by omega)]
      -- Step Block 20: load `pIdx`, store `curH + 1` at `[ab 0 + 72]`, branch on `pIdx == 0`.
      prog_steps_block
      have hSlot72 :
          ptsTo (ab 0 + 72#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH + 1#64))) =
          ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) := by
        rw [← BitVec.ofNat_add]; rfl
      rw [hSlot72]
      have hCurHPlus1 : BitVec.ofNat 64 curH + 1#64 = BitVec.ofNat 64 (curH + 1) := by
        rw [← BitVec.ofNat_add]
      have hPfTotMax : pf.leftEntries.length + pf.rightEntries.length ≤ BTREE_CAPACITY := hPfLen.2.1
      have hHoleIdxEq : pf.holeIdx = pf.leftEntries.length := rfl
      have hHoleLt16 : pf.holeIdx < 2 ^ 16 := by
        simp [BTREE_CAPACITY, BTREE_B] at hPfTotMax; omega
      rw [hCurHPlus1, bv64_zext16_ofNat pf.holeIdx hHoleLt16, bv32_zext16_ofNat pf.holeIdx hHoleLt16]
      -- Refold `cur` and plug `pf` + `cur` into `RustBTreeInternalAt` for `pf.nodePtr`!
      have hPlugParent :
          (ptsToU64 curPtr .full pf.nodePtr ∗
           ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 pf.holeIdx) ∗
           ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗ F19Step') ⊢
          (RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
             (pf.leftEntries ++ pf.rightEntries)
             (pf.leftChildPtrs ++ curPtr :: pf.rightChildPtrs)
             (pf.leftChildren ++ cur :: pf.rightChildren) ∗
           RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             rootPtr 0#64 none pf.nodePtr restZ ∗
           RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
           ptsToU8 flagPtr .full flag0 ∗
           deallocOps.pool b ∗
           ptsToUninit sretPtr 32 ∗
           ptsToUninit (ab 0) 8 ∗
           ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
           ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
           ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
           ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
           ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
           ptsToUninit (ab 0 + 56#64) 8 ∗
           ptsToUninit (ab 0 + 64#64) 8 ∗
           ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
           ptsToUninit (ab 0 + 104#64) 56 ∗
           ptsToUninit (ab 0 + 160#64) 56 ∗
           ptsToUninit (ab 0 + 216#64) 8) := by
        rw [← hF19S]; dsimp only [F19Step]
        refine Entails.trans (Q :=
          (ptsToU64 curPtr .full pf.nodePtr ∗
           ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 pf.holeIdx) ∗
           ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 cur.entries.length) ∗ curRest) ∗
          RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) curPtr pf ∗
          (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             rootPtr 0#64 none pf.nodePtr restZ ∗
           RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
           ptsToU8 flagPtr .full flag0 ∗
           deallocOps.pool b ∗
           ptsToUninit sretPtr 32 ∗
           ptsToUninit (ab 0) 8 ∗
           ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
           ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
           ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
           ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
           ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
           ptsToUninit (ab 0 + 56#64) 8 ∗
           ptsToUninit (ab 0 + 64#64) 8 ∗
           ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
           ptsToUninit (ab 0 + 104#64) 56 ∗
           ptsToUninit (ab 0 + 160#64) 56 ∗
           ptsToUninit (ab 0 + 216#64) 8))
          (by ipm enter; ipm frame!) ?_
        refine Entails.trans (sepConj_mono_left _ hCloseCur) ?_
        refine Entails.trans (Q :=
          (RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) curPtr pf ∗
           RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             curPtr pf.nodePtr (some pf.holeIdx) cur) ∗ _)
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _
          (rustBTreeZipFrameAt_plug_internal deallocOps.block
            (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) curPtr pf cur)) ?_
        ipm enter; ipm frame!
      refine Entails.trans (by sep_perm) (Entails.trans hPlugParent ?_)
      have hRestLenEach : ∀ f ∈ restZ.map BTreeZipPtrFrame.toPure,
          f.leftChildren.length = f.leftEntries.length := fun f hf =>
        (BTreeZipper.frame_lengths_of_lenWf hRestLen f hf).1
      -- Case split on `pf.leftEntries = []` (right sibling, Block 24) vs non-empty (left sibling, Block 21).
      cases hPfLeft : pf.leftEntries with
      | nil =>
          have hHole0 : pf.holeIdx = 0 := by rw [hHoleIdxEq, hPfLeft]; rfl
          rw [hHole0]; simp only [beq_self_eq_true, ↓reduceIte]
          have hPfLpsNil : pf.leftChildPtrs = [] := List.eq_nil_of_length_eq_zero (by rw [hPfLpsC, hPfLcsE, hPfLeft]; rfl)
          have hPfLcsNil : pf.leftChildren = [] := List.eq_nil_of_length_eq_zero (by rw [hPfLcsE, hPfLeft]; rfl)
          have hRightPos : 0 < pf.rightEntries.length := by
            have hmin := hPfLen.1
            simp only [BTreeZipFrame.totalEntries, BTreeZipPtrFrame.toPure, hPfLeft, List.length_nil,
              Nat.zero_add] at hmin
            cases restZ <;> simp [BTREE_MIN_LEN, BTREE_B] at hmin <;> omega
          cases hPfRight : pf.rightEntries with
          | nil => simp [hPfRight] at hRightPos
          | cons sepPair pRks =>
              rcases sepPair with ⟨sep, ⟨⟩⟩
              cases hPfRps : pf.rightChildPtrs with
              | nil => simp [hPfRps, hPfRight] at hPfRpsC hPfRcsE; omega
              | cons rightPtr pRps =>
                  cases hPfRcs : pf.rightChildren with
                  | nil => simp [hPfRcs, hPfRight] at hPfRcsE
                  | cons rightSib pRcs =>
                      have hPRpsLen : pRps.length = pRks.length := by
                        simp [hPfRps, hPfRcs, hPfRight] at hPfRpsC hPfRcsE; omega
                      have hPRcsLen : pRcs.length = pRks.length := by
                        simp [hPfRcs, hPfRight] at hPfRcsE; exact hPfRcsE
                      rw [hPfLpsNil, hPfLcsNil]
                      -- Focus `(cur, sep, rightSib)` inside `pf.nodePtr` (`pLks = []`).
                      refine Entails.trans (sepConj_mono_left _
                        (rustBTreeInternalAt_focus_pair deallocOps.block pf.nodePtr
                          (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                          [] pRks [] pRps [] pRcs curPtr rightPtr sep cur rightSib rfl rfl)) ?_
                      rw [sepExists_sepConj_left]; refine sepExists_elim fun parFrame => ?_
                      rw [sepConj_assoc]
                      refine pure_sepConj_elim_left fun ⟨_, hParMod, hPar200, hParIdxLt, hClosePair⟩ => ?_
                      -- Focus `rightSib` header to expose `rightSib.entries.length`.
                      refine Entails.trans (by
                        simp only [List.length_nil, Nat.zero_add]; sep_perm : _ ⊢
                        RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          rightPtr pf.nodePtr (some 1) rightSib ∗ _) ?_
                      refine Entails.trans (sepConj_mono_left _
                        (rustBTreeNodeAt_usize_hdr_focus deallocOps.block rightPtr pf.nodePtr (some 1) rightSib)) ?_
                      rw [sepExists_sepConj_left]; refine sepExists_elim fun rightRest => ?_
                      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, hRightCap, hCloseRight⟩ => ?_
                      -- Bundle untouched resources into `F24` before stepping Blocks 24 & 25.
                      rw [ptsToUninit_split_ctx2 (ab 0)]
                      let F24 : SepProp :=
                        ptsToU64 rightPtr .full pf.nodePtr ∗
                        remOptParentIdxAt rightPtr (some 1) ∗
                        rightRest ∗
                        ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                        ptsToU64 (pf.nodePtr + 104#64) .full curPtr ∗
                        RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          curPtr pf.nodePtr (some 0) cur ∗
                        parFrame ∗
                        RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          rootPtr 0#64 none pf.nodePtr restZ ∗
                        RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                        ptsToU8 flagPtr .full flag0 ∗
                        deallocOps.pool b ∗
                        ptsToUninit sretPtr 32 ∗
                        ptsToUninit (ab 0) 8 ∗
                        ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                        ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
                        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
                        ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
                        ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
                        ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                        ptsToUninit (ab 0 + 56#64) 8 ∗
                        ptsToUninit (ab 0 + 64#64) 8 ∗
                        ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                        BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                        ptsToUninit (ab 0 + 104#64) 56 ∗
                        ptsToUninit (ab 0 + 216#64) 8
                      refine Entails.trans (Q :=
                        ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                        ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                        ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rightSib.entries.length) ∗
                        ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
                        ptsToUninit (ab 0 + 176#64) 8 ∗ ptsToUninit (ab 0 + 184#64) 8 ∗
                        ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 8 ∗
                        ptsToUninit (ab 0 + 208#64) 8 ∗ F24) ?_ ?_
                      · dsimp only [F24]
                        simp only [List.nil_append, List.length_cons]
                        ipm enter; ipm frame!
                      generalize hF24 : F24 = F24'
                      -- Block 24: `parentLen = pRks.length + 1 ≠ 0` → Block 25.
                      prog_steps_block
                      have hParLenLt : pRks.length + 1 < 2 ^ 16 := by
                        simp [hPfLeft, hPfRight, BTREE_CAPACITY, BTREE_B] at hPfTotMax; omega
                      rw [bv32_zext16_ofNat _ hParLenLt]
                      have hParNe0 : (BitVec.ofNat 32 (pRks.length + 1) == 0#32) = false := by
                        refine beq_false_of_ne fun heq => ?_
                        have hn := congrArg BitVec.toNat heq
                        simp only [BitVec.toNat_ofNat] at hn
                        rw [Nat.mod_eq_of_lt (by omega : pRks.length + 1 < 2 ^ 32)] at hn
                        omega
                      rw [hParNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
                      -- Block 25: write `ctx2` at `ab 0 + 160..+216`, test `curLen + 1 + rightLen ≥ 12`.
                      have ha_c0 := bv64_add_224_c0 (ab 0)
                      have ha_d0 := bv64_add_224_d0 (ab 0)
                      have ha_e0 := bv64_add_224_e0 (ab 0)
                      have ha_f0 := bv64_add_224_f0 (ab 0)
                      have ha_168 : ab 0 + 160#64 + 8#64 = ab 0 + 168#64 := bv64_add_const_eq (ab 0) 160 8
                      have ha_184 : ab 0 + 176#64 + 8#64 = ab 0 + 184#64 := bv64_add_const_eq (ab 0) 176 8
                      have ha_200 : ab 0 + 192#64 + 8#64 = ab 0 + 200#64 := bv64_add_const_eq (ab 0) 192 8
                      rw [← ha_c0, ← ha_d0, ← ha_e0, ← ha_f0, ← ha_168, ← ha_184, ← ha_200]
                      prog_steps_block
                      rw [ha_168, ha_184, ha_200, ha_c0, ha_d0, ha_e0, ha_f0]
                      have hRightLt16 : rightSib.entries.length < 2 ^ 16 := by
                        simp [BTREE_CAPACITY, BTREE_B] at hRightCap; omega
                      rw [bv64_zext16_ofNat rightSib.entries.length hRightLt16]
                      have hCurPlus1 : BitVec.ofNat 64 cur.entries.length + 1#64 =
                          BitVec.ofNat 64 (cur.entries.length + 1) := by rw [← BitVec.ofNat_add]
                      have hSumBV : BitVec.ofNat 64 (cur.entries.length + 1) +
                          BitVec.ofNat 64 rightSib.entries.length =
                          BitVec.ofNat 64 (cur.entries.length + 1 + rightSib.entries.length) := by
                        rw [← BitVec.ofNat_add]
                      rw [hCurPlus1, hSumBV]
                      have hCtx2Join :
                          (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                           ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (curH + 1)))) ∗
                           ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                           ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 curPtr)) ∗
                           ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH))) ∗
                           ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 rightPtr)) ∗
                           ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH)))) =
                          BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH :=
                        bv64_ctx2_repack (ab 0) pf.nodePtr curPtr rightPtr (curH + 1) 0 curH curH
                      have hPfPureEq : pf.toPure =
                          { leftEntries := [], rightEntries := (sep, ()) :: pRks,
                            leftChildren := [], rightChildren := rightSib :: pRcs } := by
                        unfold BTreeZipPtrFrame.toPure
                        rw [hPfLeft, hPfRight, hPfLcsNil, hPfRcs]
                      have hRightHt : BTreeHeightWf curH rightSib := by
                        rw [hPfPureEq] at hPfHt
                        exact hPfHt.2 rightSib (by simp)
                      have hCurIsInt : cur.isLeaf = false := by
                        cases hCH : curH with | zero => omega | succ h' => exact btreeHeightWf_succ_isInternal (hCH ▸ hCurHt)
                      have hRightIsInt : rightSib.isLeaf = false := by
                        cases hCH : curH with | zero => omega | succ h' => exact btreeHeightWf_succ_isInternal (hCH ▸ hRightHt)
                      by_cases hSteal : 12 ≤ cur.entries.length + 1 + rightSib.entries.length
                      · -- Right sibling has enough keys to steal (`Block 37 → bulk_steal_right → Block 14`).
                        have hUleTrue : BitVec.ule 12#64 (BitVec.ofNat 64 (cur.entries.length + 1 + rightSib.entries.length)) = true := by
                          rw [BitVec.ule_eq_decide]
                          simp only [decide_eq_true_eq,
                            bv64_toNat_ofNat_small 12 (by decide),
                            bv64_toNat_ofNat_small _ (by omega : cur.entries.length + 1 + rightSib.entries.length < 2 ^ 64)]
                          omega
                        rw [hUleTrue]; simp only [↓reduceIte]
                        have hStep := btree_stealRight_step_ok pRks (sep, ()) pRcs cur rightSib
                          (hPfPureEq ▸ hPfLen) (hPfPureEq ▸ hPfHt) hCurCh hCurHt
                          (by simp [BTREE_MIN_LEN, BTREE_B]; omega)
                          (by simp [BTREE_CAPACITY, BTREE_B]; omega)
                        rcases hStep with ⟨hCntPos, hCntLe5, hCntLeR, hCurCap, cur', sep', right', hSR, hParWf', hParHt', hParToList⟩
                        let count := BTREE_MIN_LEN - cur.entries.length
                        have hCountEq : 5 - cur.entries.length = count := rfl
                        -- Step Block 37 up to `call 3 3` (`bulk_steal_right`).
                        prog_steps_block
                        rw [bv64_sub_ofNat_eq 5 cur.entries.length (by omega) (by decide),
                            hCountEq]
                        let srArg : RemBulkStealArg :=
                          { ctxPtr := ab 0 + 160#64, parentPtr := pf.nodePtr, leftEdgeIdx := 0,
                            childH := curH, leftPtr := curPtr, rightPtr := rightPtr,
                            sep := sep, left := cur, right := rightSib, count := count }
                        have hSRCall := remExt_call_stealRight deallocOps.pool deallocOps.block
                          deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
                          deallocAddr memcpyAddr srArg
                        let F37 : SepProp :=
                          ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                          ptsToU64 (pf.nodePtr + 104#64) .full curPtr ∗
                          ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                          parFrame ∗
                          RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            rootPtr 0#64 none pf.nodePtr restZ ∗
                          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                          ptsToU8 flagPtr .full flag0 ∗
                          deallocOps.pool b ∗
                          ptsToUninit sretPtr 32 ∗
                          ptsToUninit (ab 0) 8 ∗
                          ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                          ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
                          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
                          ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
                          ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
                          ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                          ptsToUninit (ab 0 + 56#64) 8 ∗
                          ptsToUninit (ab 0 + 64#64) 8 ∗
                          ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                          BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                          ptsToUninit (ab 0 + 104#64) 56 ∗
                          ptsToUninit (ab 0 + 216#64) 8
                        refine wpProgOps_call_ext (A := arm64V4Arch) (F := F37) (by rfl) hSRCall ?_ ?_
                        · change _ ⊢ (remStealRightPre deallocOps.block srArg
                            [ab 0 + 160#64, BitVec.ofNat 64 count] ∗ F37)
                          dsimp only [remStealRightPre, RustBTreeBalancingCtxAt, srArg, F37]
                          rw [← hF24]; dsimp only [F24]
                          refine Entails.trans (Q :=
                            (ptsToU64 rightPtr .full pf.nodePtr ∗ remOptParentIdxAt rightPtr (some 1) ∗
                             ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rightSib.entries.length) ∗ rightRest) ∗
                            (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                             ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (curH + 1)))) ∗
                             ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                             ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 curPtr)) ∗
                             ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH))) ∗
                             ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 rightPtr)) ∗
                             ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH)))) ∗
                            (ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               curPtr pf.nodePtr (some 0) cur ∗
                             ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                             ptsToU64 (pf.nodePtr + 104#64) .full curPtr ∗
                             ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                             parFrame ∗
                             RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               rootPtr 0#64 none pf.nodePtr restZ ∗
                             RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                             ptsToU8 flagPtr .full flag0 ∗
                             deallocOps.pool b ∗
                             ptsToUninit sretPtr 32 ∗
                             ptsToUninit (ab 0) 8 ∗
                             ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                             ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
                             ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
                             ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
                             ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
                             ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                             ptsToUninit (ab 0 + 56#64) 8 ∗
                             ptsToUninit (ab 0 + 64#64) 8 ∗
                             ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                             BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                             ptsToUninit (ab 0 + 104#64) 56 ∗
                             ptsToUninit (ab 0 + 216#64) 8))
                            (by ipm enter; ipm frame!) ?_
                          refine Entails.trans (sepConj_mono_left _ hCloseRight) ?_
                          rw [hCtx2Join, sepConj_assoc]
                          refine pure_sepConj_intro_left
                            ⟨rfl, rfl, hCntPos, Or.inr hCntLe5, hCntLeR, hCurCap⟩ ?_
                          refine Entails.trans (Q :=
                            (BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH ∗
                             ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               curPtr pf.nodePtr (some 0) cur ∗
                             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               rightPtr pf.nodePtr (some 1) rightSib) ∗ F37)
                            (by dsimp only [F37]; ipm enter; ipm frame!) ?_
                          refine sepConj_mono_left _ ?_
                          exact pure_sepConj_intro_left
                            ⟨hPfNe0, hParMod, hPar200, by simp [BTREE_CAPACITY, BTREE_B],
                             by omega, fun h0 => by omega, fun _ => ⟨hCurIsInt, hRightIsInt⟩,
                             hCurHt, hRightHt⟩ Entails.rfl
                        intro retsSR
                        cases retsSR with
                        | cons _ _ =>
                            dsimp only [mkV4GprSpec, matchGprList]
                            exact pure_sepConj_elim_left False.elim
                        | nil => ?_
                        change (remStealRightPost deallocOps.block srArg
                          [ab 0 + 160#64, BitVec.ofNat 64 count] [] ∗ F37) ⊢ _
                        dsimp only [remStealRightPost, srArg, List.reverse_nil, List.nil_append]
                        rw [hSR]
                        dsimp only [RustBTreeBalancingCtxAt]
                        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
                        -- Jump to Block 14!
                        change _ ⊢ (remCtx onExit deallocOps.pool deallocOps.block deallocOps.deallocStep
                          entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab
                          postFn).wpBlk 14 []
                        -- Plug updated parent into `restZ` and close via `rem_blk14_ok`.
                        let parNode' : BTreeNode (BitVec 64) Unit :=
                          .internal (sep' :: pRks) (cur' :: right' :: pRcs)
                        let t' : BTreeNode (BitVec 64) Unit :=
                          BTreeZipper.plug (restZ.map BTreeZipPtrFrame.toPure) parNode'
                        have hT'ToList : t'.toList =
                            (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure)
                              (.leaf (leafEntries.eraseIdx idx))).toList := by
                          rw [← hToList]
                          refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                            hRestLenEach ?_
                          have hPlugPf : pf.toPure.plug cur =
                              .internal ((sep, ()) :: pRks) (cur :: rightSib :: pRcs) := by
                            rw [hPfPureEq]; rfl
                          rw [hPlugPf]; exact hParToList
                        have hT'Size : t'.size + 1 =
                            (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size := by
                          rw [btreeZipper_plug_size_eq_toList_length t', hT'ToList,
                            ← btreeZipper_plug_size_eq_toList_length]
                          exact hOrigSize
                        have hT'Wf : BTreeRemovePostWf z0.length false t' := by
                          unfold BTreeRemovePostWf; simp only [Bool.false_eq_true, ↓reduceIte]
                          refine ⟨?_, ?_⟩
                          · exact BTreeZipper.lenWf_plug (restZ.map BTreeZipPtrFrame.toPure) parNode'
                              hRestLen (by rw [hRestEmpty]; cases hRE : restZ.isEmpty <;> simp [hRE] at hParWf' ⊢ <;> exact hParWf')
                          · have hht := BTreeZipper.heightWf_plug (restZ.map BTreeZipPtrFrame.toPure)
                              (curH + 1) parNode' hRestHt hParHt'
                            have heq : curH + 1 + (restZ.map BTreeZipPtrFrame.toPure).length = z0.length := by
                              simp; omega
                            rwa [heq] at hht
                        have hReclaimAll :
                            (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                             ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                             ptsToUninit (ab 0 + 48#64) 8 ∗
                             (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                              ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
                              ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                              BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                              ptsToUninit (ab 0 + 104#64) 56 ∗
                              BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH ∗
                              ptsToUninit (ab 0 + 216#64) 8)) ⊢ |==> ptsToUninit (ab 0) 224 := by
                          refine Entails.trans (Q :=
                            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                            BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH ∗
                            (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                             ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                             ptsToUninit (ab 0 + 48#64) 8 ∗
                             ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                             ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
                             BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                             ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8))
                            (by ipm enter; ipm frame!) ?_
                          refine Entails.trans
                            (bupd_pair (ptsToU64_to_uninit _ _)
                              (bupd_pair (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _) (bupd_intro _)))
                            (bupd_bind ?_)
                          refine Entails.trans ?_ (rem_alloca224_reclaim_clean (ab 0) flagPtr newLeafPtr newEdgeIdx)
                          ipm enter; ipm frame!
                        have h14 := rem_blk14_ok (onExit := onExit) deallocOps.pool deallocOps.block
                          deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
                          deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
                          newLeafPtr newEdgeIdx _ _ hReclaimAll
                          (rem_post_intro deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr
                            leafEntries z0 idx newEdgeIdx flag0 b0 b false t' hT'ToList hT'Size hT'Wf
                            hNewNe hEdgeLe hReach)
                        refine Entails.trans ?_ h14
                        dsimp only [F37]
                        refine Entails.trans (Q :=
                          (ptsToU64 (pf.nodePtr + 8#64) .full sep'.1 ∗
                           ptsToU64 (pf.nodePtr + 104#64) .full curPtr ∗
                           ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                           ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                           RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             curPtr pf.nodePtr (some 0) cur' ∗
                           RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             rightPtr pf.nodePtr (some 1) right' ∗
                           parFrame) ∗
                          RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            rootPtr 0#64 none pf.nodePtr restZ ∗
                          (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
                           ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
                           ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
                           ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
                           ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                           ptsToUninit sretPtr 32 ∗
                           (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                            ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
                            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                            BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                            ptsToUninit (ab 0 + 104#64) 56 ∗
                            BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH ∗
                            ptsToUninit (ab 0 + 216#64) 8) ∗
                           RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                           ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
                           deallocOps.pool b))
                          (by ipm enter; ipm frame!) ?_
                        have hClose' := hClosePair sep'.1 cur' right'
                        simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_cons] at hClose'
                        refine Entails.trans (sepConj_mono_left _ hClose') ?_
                        have hWrap :
                            RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                              ((sep'.1, ()) :: pRks) (curPtr :: rightPtr :: pRps) (cur' :: right' :: pRcs) ⊢
                            RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) parNode' := by
                          have hsp : (sep'.1, ()) = sep' := by cases sep'; rfl
                          rw [hsp, rustBTreeNodeAt_internal_eq]
                          exact sepExists_intro (fun childPtrs =>
                            RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                              (sep' :: pRks) childPtrs (cur' :: right' :: pRcs))
                            (curPtr :: rightPtr :: pRps)
                        refine Entails.trans (sepConj_mono_left _ hWrap) ?_
                        refine Entails.trans (Q :=
                          (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             rootPtr 0#64 none pf.nodePtr restZ ∗
                           RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) parNode') ∗ _)
                          (by sep_perm) ?_
                        refine Entails.trans (sepConj_mono_left _
                          (rustBTreeZipperAt_plug deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            rootPtr 0#64 none restZ pf.nodePtr parNode')) ?_
                        ipm enter; ipm frame!
                      · -- Right sibling cannot spare keys: inlined internal merge (`Block 26 → 27`).
                        have hMergeFit : cur.entries.length + 1 + rightSib.entries.length ≤ BTREE_CAPACITY := by
                          simp [BTREE_CAPACITY, BTREE_B]; omega
                        have hUleFalse : BitVec.ule 12#64 (BitVec.ofNat 64 (cur.entries.length + 1 + rightSib.entries.length)) = false := by
                          rw [BitVec.ule_eq_decide]
                          simp only [decide_eq_false_iff_not,
                            bv64_toNat_ofNat_small 12 (by decide),
                            bv64_toNat_ofNat_small _ (by omega : cur.entries.length + 1 + rightSib.entries.length < 2 ^ 64)]
                          omega
                        rw [hUleFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
                        -- Refold `rightSib` and `parent` before stepping Block 26 → 27.
                        let FM26 : SepProp :=
                          RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            rootPtr 0#64 none pf.nodePtr restZ ∗
                          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                          ptsToU8 flagPtr .full flag0 ∗
                          ptsToUninit sretPtr 32 ∗
                          ptsToUninit (ab 0) 8 ∗
                          ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                          ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
                          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
                          ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
                          ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
                          ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                          BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                          ptsToUninit (ab 0 + 104#64) 56 ∗
                          ptsToUninit (ab 0 + 216#64) 8
                        refine Entails.trans (Q :=
                            ptsToUninit (ab 0 + 64#64) 8 ∗
                            RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                              ([] ++ (sep, ()) :: pRks) ([] ++ curPtr :: rightPtr :: pRps)
                              ([] ++ cur :: rightSib :: pRcs) ∗
                            deallocOps.pool b ∗
                            ptsToUninit (ab 0 + 56#64) 8 ∗
                            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                            BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH ∗
                            FM26) ?_ ?_
                        · rw [← hF24]; dsimp only [F24, FM26]
                          refine Entails.trans (Q :=
                            (ptsToU64 rightPtr .full pf.nodePtr ∗ remOptParentIdxAt rightPtr (some 1) ∗
                             ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rightSib.entries.length) ∗ rightRest) ∗
                            (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                             ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (curH + 1)))) ∗
                             ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                             ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 curPtr)) ∗
                             ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH))) ∗
                             ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 rightPtr)) ∗
                             ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH)))) ∗
                            (ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                             ptsToU64 (pf.nodePtr + 104#64) .full curPtr ∗
                             ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                             ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               curPtr pf.nodePtr (some 0) cur ∗
                             parFrame ∗
                             ptsToUninit (ab 0 + 64#64) 8 ∗
                             deallocOps.pool b ∗
                             ptsToUninit (ab 0 + 56#64) 8 ∗
                             ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                             FM26))
                            (by dsimp only [FM26]; ipm enter; ipm frame!) ?_
                          refine Entails.trans (sepConj_mono_left _ hCloseRight) ?_
                          rw [hCtx2Join]
                          refine Entails.trans (Q :=
                            (ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                             ptsToU64 (pf.nodePtr + 104#64) .full curPtr ∗
                             ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                             ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               curPtr pf.nodePtr (some 0) cur ∗
                             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               rightPtr pf.nodePtr (some 1) rightSib ∗
                             parFrame) ∗
                            (ptsToUninit (ab 0 + 64#64) 8 ∗
                             deallocOps.pool b ∗
                             ptsToUninit (ab 0 + 56#64) 8 ∗
                             ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                             BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH ∗
                             FM26))
                            (by ipm enter; ipm frame!) ?_
                          have hCl := hClosePair sep cur rightSib
                          simp only [List.length_nil, Nat.zero_add, List.nil_append, List.length_cons] at hCl
                          refine Entails.trans (sepConj_mono_left _ hCl) ?_
                          simp only [List.nil_append]
                          ipm enter; ipm frame!
                        -- Step Block 26 (`store w64 [ab 0 + 64] curLen` → Block 27).
                        generalize hRest26 : (RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                               ([] ++ (sep, ()) :: pRks) ([] ++ curPtr :: rightPtr :: pRps)
                               ([] ++ cur :: rightSib :: pRcs) ∗
                             deallocOps.pool b ∗
                             ptsToUninit (ab 0 + 56#64) 8 ∗
                             ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                             BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH ∗
                             FM26) = F26Rest
                        prog_steps_block
                        have hSlot64 :
                            ptsTo (ab 0 + 64#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 cur.entries.length))) =
                            ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 cur.entries.length) := rfl
                        rw [hSlot64, ← hRest26]
                        cases cur with
                        | leaf _ => simp [BTreeNode.isLeaf] at hCurIsInt
                        | internal lEs lCs =>
                            cases rightSib with
                            | leaf _ => simp [BTreeNode.isLeaf] at hRightIsInt
                            | internal rEs rCs =>
                                simp only [BTreeNode.entries] at hMergeFit hCurLe4 ⊢
                                have hRightLenWf : BTreeLenWf false (.internal rEs rCs) := by
                                  rw [hPfPureEq] at hPfLen
                                  exact hPfLen.2.2.2.2.2 (.internal rEs rCs) (by simp)
                                have hRightMin : BTREE_MIN_LEN ≤ rEs.length := by
                                  rw [btreeLenWf_internal_iff] at hRightLenWf; exact hRightLenWf.1
                                have hM := btree_merge_parent_ok [] pRks (sep, ()) [] pRcs
                                  (.internal lEs lCs) (.internal rEs rCs)
                                  (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs))
                                  rfl hPRcsLen (fun _ hc => by cases hc)
                                  (by rw [hPfPureEq] at hPfLen; intro c hc; exact hPfLen.2.2.2.2.2 c (by simp [hc]))
                                  (fun _ hc => by cases hc)
                                  (by rw [hPfPureEq] at hPfHt; intro c hc; exact hPfHt.2 c (by simp [hc]))
                                  hCurCh (btreeChildrenLenWf_of_lenWf hRightLenWf) hCurHt hRightHt
                                  (by simp [BTREE_MIN_LEN, BTREE_B, BTreeNode.entries] at hRightMin ⊢; omega)
                                  hMergeFit (by simp [mergeNodes])
                                rcases hM with ⟨_, _, hParCh', hParHt', hParToList⟩
                                simp only [List.nil_append] at hParCh' hParHt' hParToList
                                refine Entails.trans (by sep_perm)
                                  (rem_inline_merge_ok (onExit := onExit) deallocOps.pool deallocOps.block
                                    deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr
                                    stealRAddr deallocAddr memcpyAddr ab postFn
                                    pf.nodePtr (zipHoleParent 0#64 restZ)
                                    curPtr rightPtr (zipHoleParentIdx none restZ)
                                    [] pRks [] pRps [] pRcs lEs rEs lCs rCs sep curH b
                                    (BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr (curH + 1) 0 curPtr curH rightPtr curH ∗ FM26)
                                    (ptsToUninit (ab 0 + 160#64) 56 ∗ FM26)
                                    (bupd_pair (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _) (bupd_intro _))
                                    hCurH (by omega) rfl rfl hPRpsLen hPRcsLen hMergeFit ?_ ?_)
                                · -- `pRks.length > 4` → Block 14!
                                  intro b' hStep hGt4
                                  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hGt4 ⊢
                                  let parNode' : BTreeNode (BitVec 64) Unit :=
                                    .internal pRks (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pRcs)
                                  let t' : BTreeNode (BitVec 64) Unit :=
                                    BTreeZipper.plug (restZ.map BTreeZipPtrFrame.toPure) parNode'
                                  have hParWf' : BTreeLenWf restZ.isEmpty parNode' := by
                                    rw [btreeLenWf_internal_iff]
                                    rw [btreeChildrenLenWf_internal] at hParCh'
                                    refine ⟨?_, ?_, by simpa using hParCh'.1, by simpa using hParCh'.2⟩
                                    · cases restZ <;> simp [BTREE_MIN_LEN, BTREE_B] <;> omega
                                    · simp [hPfLeft, hPfRight] at hPfTotMax; omega
                                  have hT'ToList : t'.toList =
                                      (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure)
                                        (.leaf (leafEntries.eraseIdx idx))).toList := by
                                    rw [← hToList]
                                    refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                                      hRestLenEach ?_
                                    have hPlugPf : pf.toPure.plug (.internal lEs lCs) =
                                        .internal ((sep, ()) :: pRks) (.internal lEs lCs :: .internal rEs rCs :: pRcs) := by
                                      rw [hPfPureEq]; rfl
                                    rw [hPlugPf]; exact hParToList
                                  have hT'Size : t'.size + 1 =
                                      (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size := by
                                    rw [btreeZipper_plug_size_eq_toList_length t', hT'ToList,
                                      ← btreeZipper_plug_size_eq_toList_length]
                                    exact hOrigSize
                                  have hT'Wf : BTreeRemovePostWf z0.length false t' := by
                                    unfold BTreeRemovePostWf; simp only [Bool.false_eq_true, ↓reduceIte]
                                    refine ⟨BTreeZipper.lenWf_plug (restZ.map BTreeZipPtrFrame.toPure) parNode'
                                      hRestLen (by rw [hRestEmpty]; cases hRE : restZ.isEmpty <;> simp [hRE] at hParWf' ⊢ <;> exact hParWf'), ?_⟩
                                    have hht := BTreeZipper.heightWf_plug (restZ.map BTreeZipPtrFrame.toPure)
                                      (curH + 1) parNode' hRestHt (by simpa using hParHt')
                                    have heq : curH + 1 + (restZ.map BTreeZipPtrFrame.toPure).length = z0.length := by
                                      simp; omega
                                    rwa [heq] at hht
                                  have h14 := rem_blk14_ok (onExit := onExit) deallocOps.pool deallocOps.block
                                    deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
                                    deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
                                    newLeafPtr newEdgeIdx _ _
                                    (rem_alloca224_reclaim_clean (ab 0) flagPtr newLeafPtr newEdgeIdx)
                                    (rem_post_intro deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr
                                      leafEntries z0 idx newEdgeIdx flag0 b0 b' false t' hT'ToList hT'Size hT'Wf
                                      hNewNe hEdgeLe (BTreeFreeReach.trans hReach (BTreeFreeReach.single hStep)))
                                  refine Entails.trans ?_ h14
                                  dsimp only [FM26]
                                  refine Entails.trans (Q :=
                                    (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                       rootPtr 0#64 none pf.nodePtr restZ ∗
                                     RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                       pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                                       pRks (curPtr :: pRps)
                                       (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pRcs)) ∗
                                    (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
                                     ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
                                     ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
                                     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
                                     ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                                     ptsToUninit sretPtr 32 ∗
                                     (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                                      ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
                                      ptsToUninit (ab 0 + 72#64) 8 ∗
                                      BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                                      ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
                                      ptsToUninit (ab 0 + 216#64) 8) ∗
                                     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                                     ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
                                     deallocOps.pool b'))
                                    (by ipm enter; ipm frame!) ?_
                                  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
                                    (rem_internal_to_node deallocOps.block pf.nodePtr
                                      (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                                      pRks (curPtr :: pRps)
                                      (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pRcs)))) ?_
                                  refine Entails.trans (sepConj_mono_left _
                                    (rustBTreeZipperAt_plug deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                      rootPtr 0#64 none restZ pf.nodePtr parNode')) ?_
                                  ipm enter; ipm frame!
                                · -- `pRks.length ≤ 4` → continue upward via `ih` on `restZ`!
                                  intro b' hStep hLe4
                                  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hLe4 ⊢
                                  let parNode' : BTreeNode (BitVec 64) Unit :=
                                    .internal pRks (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pRcs)
                                  have hIH := ih pf.nodePtr parNode' (curH + 1) b'
                                    (by omega) (by omega) (by simpa [parNode', BTreeNode.entries] using hLe4)
                                    hParCh' hParHt'
                                    hRestLen hRestHt (BTreeFreeReach.trans hReach (BTreeFreeReach.single hStep))
                                    (by
                                      rw [← hToList]
                                      refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                                        hRestLenEach ?_
                                      have hPlugPf : pf.toPure.plug (.internal lEs lCs) =
                                          .internal ((sep, ()) :: pRks) (.internal lEs lCs :: .internal rEs rCs :: pRcs) := by
                                        rw [hPfPureEq]; rfl
                                      rw [hPlugPf]; exact hParToList)
                                  refine Entails.trans ?_ hIH
                                  dsimp only [FM26]
                                  refine Entails.trans (sepConj_mono_left _
                                    (rem_internal_to_node deallocOps.block pf.nodePtr
                                      (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                                      pRks (curPtr :: pRps)
                                      (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pRcs))) ?_
                                  ipm enter; ipm frame!
      | cons _ _ =>
          -- `pf.holeIdx = pf.leftEntries.length > 0`: left sibling (`Block 21 → {36→14, 22→23→27}`).
          have hHolePos : 0 < pf.leftEntries.length := by rw [hPfLeft]; simp
          have hHoleNe0 : (BitVec.ofNat 32 pf.holeIdx == 0#32) = false := by
            refine beq_false_of_ne fun heq => ?_
            have hn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at hn
            rw [Nat.mod_eq_of_lt (by omega : pf.holeIdx < 2 ^ 32)] at hn
            omega
          rw [hHoleNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨pLks, sepPair, hSplitLE⟩ := list_split_last_of_pos hHolePos
          rcases sepPair with ⟨sep, ⟨⟩⟩
          obtain ⟨pLps, leftPtr, hSplitLP⟩ := list_split_last_of_pos (xs := pf.leftChildPtrs) (by omega)
          obtain ⟨pLcs, leftSib, hSplitLC⟩ := list_split_last_of_pos (xs := pf.leftChildren) (by omega)
          have hPLpsLen : pLps.length = pLks.length := by
            have h1 := congrArg List.length hSplitLP
            have h2 := congrArg List.length hSplitLE
            simp at h1 h2; omega
          have hPLcsLen : pLcs.length = pLks.length := by
            have h1 := congrArg List.length hSplitLC
            have h2 := congrArg List.length hSplitLE
            simp at h1 h2; omega
          have hHoleEqSucc : pf.holeIdx = pLks.length + 1 := by
            have h2 := congrArg List.length hSplitLE
            simp at h2; omega
          rw [← hPfLeft, hSplitLE, hSplitLP, hSplitLC, List.append_assoc, List.append_assoc, List.append_assoc]
          simp only [List.singleton_append]
          -- Focus `(leftSib, sep, cur)` inside `pf.nodePtr`.
          refine Entails.trans (sepConj_mono_left _
            (rustBTreeInternalAt_focus_pair deallocOps.block pf.nodePtr
              (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
              pLks pf.rightEntries pLps pf.rightChildPtrs pLcs pf.rightChildren
              leftPtr curPtr sep leftSib cur hPLpsLen hPLcsLen)) ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun parFrame => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨_, hParMod, hPar200, hParIdxLt, hClosePair⟩ => ?_
          -- Focus `leftSib` header to expose `leftSib.entries.length`.
          refine Entails.trans (by sep_perm : _ ⊢
            RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              leftPtr pf.nodePtr (some pLks.length) leftSib ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (rustBTreeNodeAt_usize_hdr_focus deallocOps.block leftPtr pf.nodePtr (some pLks.length) leftSib)) ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun leftRest => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, hLeftCap, hCloseLeft⟩ => ?_
          -- Bundle untouched resources into `F21` before stepping Block 21.
          rw [ptsToUninit_split_ctx1 (ab 0)]
          let F21 : SepProp :=
            ptsToU64 leftPtr .full pf.nodePtr ∗
            remOptParentIdxAt leftPtr (some pLks.length) ∗
            leftRest ∗
            ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
            ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full curPtr ∗
            ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
            RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              curPtr pf.nodePtr (some (pLks.length + 1)) cur ∗
            parFrame ∗
            RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              rootPtr 0#64 none pf.nodePtr restZ ∗
            RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
            ptsToU8 flagPtr .full flag0 ∗
            deallocOps.pool b ∗
            ptsToUninit sretPtr 32 ∗
            ptsToUninit (ab 0) 8 ∗
            ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
            ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
            ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
            ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
            ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
            ptsToUninit (ab 0 + 56#64) 8 ∗
            ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
            BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
            ptsToUninit (ab 0 + 160#64) 56 ∗
            ptsToUninit (ab 0 + 216#64) 8
          refine Entails.trans (Q :=
            ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
            ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 leftSib.entries.length) ∗
            ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 8 ∗
            ptsToUninit (ab 0 + 120#64) 8 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
            ptsToUninit (ab 0 + 136#64) 8 ∗ ptsToUninit (ab 0 + 144#64) 8 ∗
            ptsToUninit (ab 0 + 152#64) 8 ∗ F21)
            (by dsimp only [F21]; ipm enter; ipm frame!) ?_
          generalize hF21 : F21 = F21'
          -- Block 21: write `ctx1` at `ab 0 + 104..+160`, test `curLen + leftLen + 1 ≥ 12`.
          have hLeftIdxSub : BitVec.ofNat 64 pf.holeIdx - 1#64 = BitVec.ofNat 64 pLks.length := by
            rw [hHoleEqSucc]
            exact bv64_sub_ofNat_eq (pLks.length + 1) 1 (by omega) (by omega)
          have ha_112 : ab 0 + 104#64 + 8#64 = ab 0 + 112#64 := bv64_add_const_eq (ab 0) 104 8
          have ha_128 : ab 0 + 120#64 + 8#64 = ab 0 + 128#64 := bv64_add_const_eq (ab 0) 120 8
          have ha_144 : ab 0 + 136#64 + 8#64 = ab 0 + 144#64 := bv64_add_const_eq (ab 0) 136 8
          have ha_edge : pf.nodePtr + ((BitVec.ofNat 64 pf.holeIdx - 1#64) <<< 3) + 104#64 =
              pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length) := by
            rw [hLeftIdxSub]; exact bv64_add_shl3_add pf.nodePtr pLks.length 104
          rw [← ha_112, ← ha_128, ← ha_144, ← ha_edge]
          prog_steps_block
          rw [ha_112, ha_128, ha_144, ha_edge, hLeftIdxSub]
          have hLeftLt16 : leftSib.entries.length < 2 ^ 16 := by
            simp [BTREE_CAPACITY, BTREE_B] at hLeftCap; omega
          rw [bv64_zext16_ofNat leftSib.entries.length hLeftLt16]
          have hSumBV : BitVec.ofNat 64 cur.entries.length + BitVec.ofNat 64 leftSib.entries.length + 1#64 =
              BitVec.ofNat 64 (cur.entries.length + leftSib.entries.length + 1) := by
            rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
          rw [hSumBV]
          have hCtx1Join :
              (ptsTo (ab 0 + 104#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
               ptsTo (ab 0 + 112#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (curH + 1)))) ∗
               ptsTo (ab 0 + 120#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 pLks.length))) ∗
               ptsTo (ab 0 + 128#64) .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗
               ptsTo (ab 0 + 136#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH))) ∗
               ptsTo (ab 0 + 144#64) .full (Val.encodeLE MemW.w64 (.int .w64 curPtr)) ∗
               ptsTo (ab 0 + 152#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH)))) =
              BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH :=
            bv64_ctx1_repack (ab 0) pf.nodePtr leftPtr curPtr (curH + 1) pLks.length curH curH
          have hPfPureEq : pf.toPure =
              { leftEntries := pLks ++ [(sep, ())], rightEntries := pf.rightEntries,
                leftChildren := pLcs ++ [leftSib], rightChildren := pf.rightChildren } := by
            unfold BTreeZipPtrFrame.toPure
            rw [hSplitLE, hSplitLC]
          have hLeftHt : BTreeHeightWf curH leftSib := by
            rw [hPfPureEq] at hPfHt
            exact hPfHt.1 leftSib (by simp)
          have hCurIsInt : cur.isLeaf = false := by
            cases hCH : curH with | zero => omega | succ h' => exact btreeHeightWf_succ_isInternal (hCH ▸ hCurHt)
          have hLeftIsInt : leftSib.isLeaf = false := by
            cases hCH : curH with | zero => omega | succ h' => exact btreeHeightWf_succ_isInternal (hCH ▸ hLeftHt)
          by_cases hSteal : 12 ≤ cur.entries.length + leftSib.entries.length + 1
          · -- Left sibling has enough keys to steal (`Block 36 → bulk_steal_left → Block 14`).
            have hUleTrue : BitVec.ule 12#64 (BitVec.ofNat 64 (cur.entries.length + leftSib.entries.length + 1)) = true := by
              rw [BitVec.ule_eq_decide]
              simp only [decide_eq_true_eq,
                bv64_toNat_ofNat_small 12 (by decide),
                bv64_toNat_ofNat_small _ (by omega : cur.entries.length + leftSib.entries.length + 1 < 2 ^ 64)]
              omega
            rw [hUleTrue]; simp only [↓reduceIte]
            have hStep := btree_stealLeft_step_ok pLks pf.rightEntries (sep, ()) pLcs pf.rightChildren
              leftSib cur (hPfPureEq ▸ hPfLen) (hPfPureEq ▸ hPfHt) hCurCh hCurHt
              (by simp [BTREE_MIN_LEN, BTREE_B]; omega)
              (by simp [BTREE_CAPACITY, BTREE_B]; omega)
            rcases hStep with ⟨hCntPos, _, hCntLeL, hCurCap, left', sep', cur', hSL, hParWf', hParHt', hParToList⟩
            let count := BTREE_MIN_LEN - cur.entries.length
            have hCountEq : 5 - cur.entries.length = count := rfl
            -- Step Block 36 up to `call 2 3` (`bulk_steal_left`).
            prog_steps_block
            rw [bv64_sub_ofNat_eq 5 cur.entries.length (by omega) (by decide), hCountEq]
            let slArg : RemBulkStealArg :=
              { ctxPtr := ab 0 + 104#64, parentPtr := pf.nodePtr, leftEdgeIdx := pLks.length,
                childH := curH, leftPtr := leftPtr, rightPtr := curPtr,
                sep := sep, left := leftSib, right := cur, count := count }
            have hSLCall := remExt_call_stealLeft deallocOps.pool deallocOps.block
              deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
              deallocAddr memcpyAddr slArg
            let F36 : SepProp :=
              ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
              ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
              ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full curPtr ∗
              parFrame ∗
              RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rootPtr 0#64 none pf.nodePtr restZ ∗
              RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
              ptsToU8 flagPtr .full flag0 ∗
              deallocOps.pool b ∗
              ptsToUninit sretPtr 32 ∗
              ptsToUninit (ab 0) 8 ∗
              ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
              ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
              ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
              ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
              ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
              ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
              ptsToUninit (ab 0 + 56#64) 8 ∗
              ptsToUninit (ab 0 + 64#64) 8 ∗
              ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
              BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
              ptsToUninit (ab 0 + 160#64) 56 ∗
              ptsToUninit (ab 0 + 216#64) 8
            refine wpProgOps_call_ext (A := arm64V4Arch) (F := F36) (by rfl) hSLCall ?_ ?_
            · change _ ⊢ (remStealLeftPre deallocOps.block slArg
                [ab 0 + 104#64, BitVec.ofNat 64 count] ∗ F36)
              dsimp only [remStealLeftPre, RustBTreeBalancingCtxAt, slArg, F36]
              rw [← hF21]; dsimp only [F21]
              refine Entails.trans (Q :=
                (ptsToU64 leftPtr .full pf.nodePtr ∗ remOptParentIdxAt leftPtr (some pLks.length) ∗
                 ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 leftSib.entries.length) ∗ leftRest) ∗
                (ptsTo (ab 0 + 104#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                 ptsTo (ab 0 + 112#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (curH + 1)))) ∗
                 ptsTo (ab 0 + 120#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 pLks.length))) ∗
                 ptsTo (ab 0 + 128#64) .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗
                 ptsTo (ab 0 + 136#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH))) ∗
                 ptsTo (ab 0 + 144#64) .full (Val.encodeLE MemW.w64 (.int .w64 curPtr)) ∗
                 ptsTo (ab 0 + 152#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH)))) ∗
                (ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
                 RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   curPtr pf.nodePtr (some (pLks.length + 1)) cur ∗
                 ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full curPtr ∗
                 parFrame ∗
                 RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   rootPtr 0#64 none pf.nodePtr restZ ∗
                 RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                 ptsToU8 flagPtr .full flag0 ∗
                 deallocOps.pool b ∗
                 ptsToUninit sretPtr 32 ∗
                 ptsToUninit (ab 0) 8 ∗
                 ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                 ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
                 ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
                 ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
                 ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
                 ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                 ptsToUninit (ab 0 + 56#64) 8 ∗
                 ptsToUninit (ab 0 + 64#64) 8 ∗
                 ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                 BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                 ptsToUninit (ab 0 + 160#64) 56 ∗
                 ptsToUninit (ab 0 + 216#64) 8))
                (by ipm enter; ipm frame!) ?_
              refine Entails.trans (sepConj_mono_left _ hCloseLeft) ?_
              rw [hCtx1Join, sepConj_assoc]
              refine pure_sepConj_intro_left ⟨rfl, rfl, hCntPos, hCntLeL, hCurCap⟩ ?_
              refine Entails.trans (Q :=
                (BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
                 RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr pf.nodePtr (some pLks.length) leftSib ∗
                 RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   curPtr pf.nodePtr (some (pLks.length + 1)) cur) ∗ F36)
                (by dsimp only [F36]; ipm enter; ipm frame!) ?_
              refine sepConj_mono_left _ ?_
              exact pure_sepConj_intro_left
                ⟨hPfNe0, hParMod, hPar200, hParIdxLt, by omega,
                 fun h0 => by omega, fun _ => ⟨hLeftIsInt, hCurIsInt⟩,
                 hLeftHt, hCurHt⟩ Entails.rfl
            intro retsSL
            cases retsSL with
            | cons _ _ =>
                dsimp only [mkV4GprSpec, matchGprList]
                exact pure_sepConj_elim_left False.elim
            | nil => ?_
            change (remStealLeftPost deallocOps.block slArg
              [ab 0 + 104#64, BitVec.ofNat 64 count] [] ∗ F36) ⊢ _
            dsimp only [remStealLeftPost, slArg, List.reverse_nil, List.nil_append]
            rw [hSL]
            dsimp only [RustBTreeBalancingCtxAt]
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
            -- Jump to Block 14!
            change _ ⊢ (remCtx onExit deallocOps.pool deallocOps.block deallocOps.deallocStep
              entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab
              postFn).wpBlk 14 []
            let parNode' : BTreeNode (BitVec 64) Unit :=
              .internal (pLks ++ sep' :: pf.rightEntries) (pLcs ++ left' :: cur' :: pf.rightChildren)
            let t' : BTreeNode (BitVec 64) Unit :=
              BTreeZipper.plug (restZ.map BTreeZipPtrFrame.toPure) parNode'
            have hT'ToList : t'.toList =
                (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure)
                  (.leaf (leafEntries.eraseIdx idx))).toList := by
              rw [← hToList]
              refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                hRestLenEach ?_
              have hPlugPf : pf.toPure.plug cur =
                  .internal (pLks ++ (sep, ()) :: pf.rightEntries)
                    (pLcs ++ leftSib :: cur :: pf.rightChildren) := by
                rw [hPfPureEq]; simp [BTreeZipFrame.plug, List.append_assoc]
              rw [hPlugPf]; exact hParToList
            have hT'Size : t'.size + 1 =
                (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size := by
              rw [btreeZipper_plug_size_eq_toList_length t', hT'ToList,
                ← btreeZipper_plug_size_eq_toList_length]
              exact hOrigSize
            have hT'Wf : BTreeRemovePostWf z0.length false t' := by
              unfold BTreeRemovePostWf; simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨BTreeZipper.lenWf_plug (restZ.map BTreeZipPtrFrame.toPure) parNode'
                hRestLen (by rw [hRestEmpty]; cases hRE : restZ.isEmpty <;> simp [hRE] at hParWf' ⊢ <;> exact hParWf'), ?_⟩
              have hht := BTreeZipper.heightWf_plug (restZ.map BTreeZipPtrFrame.toPure)
                (curH + 1) parNode' hRestHt hParHt'
              have heq : curH + 1 + (restZ.map BTreeZipPtrFrame.toPure).length = z0.length := by
                simp; omega
              rwa [heq] at hht
            have hReclaimAll :
                (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                 ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                 ptsToUninit (ab 0 + 48#64) 8 ∗
                 (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                  ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
                  ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                  BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                  BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH ∗
                  ptsToUninit (ab 0 + 160#64) 56 ∗
                  ptsToUninit (ab 0 + 216#64) 8)) ⊢ |==> ptsToUninit (ab 0) 224 := by
              refine Entails.trans (Q :=
                ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH ∗
                (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                 ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                 ptsToUninit (ab 0 + 48#64) 8 ∗
                 ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                 ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
                 BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                 ptsToUninit (ab 0 + 160#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8))
                (by ipm enter; ipm frame!) ?_
              refine Entails.trans
                (bupd_pair (ptsToU64_to_uninit _ _)
                  (bupd_pair (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _) (bupd_intro _)))
                (bupd_bind ?_)
              refine Entails.trans ?_ (rem_alloca224_reclaim_clean (ab 0) flagPtr newLeafPtr newEdgeIdx)
              ipm enter; ipm frame!
            have h14 := rem_blk14_ok (onExit := onExit) deallocOps.pool deallocOps.block
              deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
              deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
              newLeafPtr newEdgeIdx _ _ hReclaimAll
              (rem_post_intro deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr
                leafEntries z0 idx newEdgeIdx flag0 b0 b false t' hT'ToList hT'Size hT'Wf
                hNewNe hEdgeLe hReach)
            refine Entails.trans ?_ h14
            dsimp only [F36]
            refine Entails.trans (Q :=
              (ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep'.1 ∗
               ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
               ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full curPtr ∗
               ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 leftPtr pf.nodePtr (some pLks.length) left' ∗
               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 curPtr pf.nodePtr (some (pLks.length + 1)) cur' ∗
               parFrame) ∗
              RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rootPtr 0#64 none pf.nodePtr restZ ∗
              (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
               ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
               ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
               ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
               ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
               ptsToUninit sretPtr 32 ∗
               (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
                ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH ∗
                ptsToUninit (ab 0 + 160#64) 56 ∗
                ptsToUninit (ab 0 + 216#64) 8) ∗
               RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
               ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
               deallocOps.pool b))
              (by ipm enter; ipm frame!) ?_
            refine Entails.trans (sepConj_mono_left _ (hClosePair sep'.1 left' cur')) ?_
            have hWrap :
                RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                  (pLks ++ (sep'.1, ()) :: pf.rightEntries)
                  (pLps ++ leftPtr :: curPtr :: pf.rightChildPtrs)
                  (pLcs ++ left' :: cur' :: pf.rightChildren) ⊢
                RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) parNode' := by
              have hsp : (sep'.1, ()) = sep' := by cases sep'; rfl
              rw [hsp, rustBTreeNodeAt_internal_eq]
              exact sepExists_intro (fun childPtrs =>
                RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                  (pLks ++ sep' :: pf.rightEntries) childPtrs (pLcs ++ left' :: cur' :: pf.rightChildren))
                (pLps ++ leftPtr :: curPtr :: pf.rightChildPtrs)
            refine Entails.trans (sepConj_mono_left _ hWrap) ?_
            refine Entails.trans (Q :=
              (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rootPtr 0#64 none pf.nodePtr restZ ∗
               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) parNode') ∗ _)
              (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _
              (rustBTreeZipperAt_plug deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rootPtr 0#64 none restZ pf.nodePtr parNode')) ?_
            ipm enter; ipm frame!
          · -- Left sibling cannot spare keys: inlined internal merge (`Block 22 → 23 → 27`).
            have hMergeFit : leftSib.entries.length + 1 + cur.entries.length ≤ BTREE_CAPACITY := by
              simp [BTREE_CAPACITY, BTREE_B]; omega
            have hUleFalse : BitVec.ule 12#64 (BitVec.ofNat 64 (cur.entries.length + leftSib.entries.length + 1)) = false := by
              rw [BitVec.ule_eq_decide]
              simp only [decide_eq_false_iff_not,
                bv64_toNat_ofNat_small 12 (by decide),
                bv64_toNat_ofNat_small _ (by omega : cur.entries.length + leftSib.entries.length + 1 < 2 ^ 64)]
              omega
            rw [hUleFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
            -- Refold `leftSib` and `parent` before stepping Block 22 → 23 → 27.
            let FM22 : SepProp :=
              RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rootPtr 0#64 none pf.nodePtr restZ ∗
              RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
              ptsToU8 flagPtr .full flag0 ∗
              ptsToUninit sretPtr 32 ∗
              ptsToUninit (ab 0) 8 ∗
              ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
              ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
              ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
              ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
              ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
              ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
              BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
              ptsToUninit (ab 0 + 160#64) 56 ∗
              ptsToUninit (ab 0 + 216#64) 8
            refine Entails.trans (Q :=
                ptsToUninit (ab 0 + 64#64) 8 ∗
                RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                  (pLks ++ (sep, ()) :: pf.rightEntries)
                  (pLps ++ leftPtr :: curPtr :: pf.rightChildPtrs)
                  (pLcs ++ leftSib :: cur :: pf.rightChildren) ∗
                deallocOps.pool b ∗
                ptsToUninit (ab 0 + 56#64) 8 ∗
                ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH ∗
                FM22) ?_ ?_
            · rw [← hF21]; dsimp only [F21, FM22]
              refine Entails.trans (Q :=
                (ptsToU64 leftPtr .full pf.nodePtr ∗ remOptParentIdxAt leftPtr (some pLks.length) ∗
                 ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 leftSib.entries.length) ∗ leftRest) ∗
                (ptsTo (ab 0 + 104#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                 ptsTo (ab 0 + 112#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (curH + 1)))) ∗
                 ptsTo (ab 0 + 120#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 pLks.length))) ∗
                 ptsTo (ab 0 + 128#64) .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗
                 ptsTo (ab 0 + 136#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH))) ∗
                 ptsTo (ab 0 + 144#64) .full (Val.encodeLE MemW.w64 (.int .w64 curPtr)) ∗
                 ptsTo (ab 0 + 152#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 curH)))) ∗
                (ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full curPtr ∗
                 ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
                 RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   curPtr pf.nodePtr (some (pLks.length + 1)) cur ∗
                 parFrame ∗
                 ptsToUninit (ab 0 + 64#64) 8 ∗
                 deallocOps.pool b ∗
                 ptsToUninit (ab 0 + 56#64) 8 ∗
                 ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                 FM22))
                (by dsimp only [FM22]; ipm enter; ipm frame!) ?_
              refine Entails.trans (sepConj_mono_left _ hCloseLeft) ?_
              rw [hCtx1Join]
              refine Entails.trans (Q :=
                (ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full curPtr ∗
                 ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
                 RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr pf.nodePtr (some pLks.length) leftSib ∗
                 RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   curPtr pf.nodePtr (some (pLks.length + 1)) cur ∗
                 parFrame) ∗
                (ptsToUninit (ab 0 + 64#64) 8 ∗
                 deallocOps.pool b ∗
                 ptsToUninit (ab 0 + 56#64) 8 ∗
                 ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                 BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH ∗
                 FM22))
                (by ipm enter; ipm frame!) ?_
              refine Entails.trans (sepConj_mono_left _ (hClosePair sep leftSib cur)) ?_
              ipm enter; ipm frame!
            generalize hRest22 : (RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                   (pLks ++ (sep, ()) :: pf.rightEntries)
                   (pLps ++ leftPtr :: curPtr :: pf.rightChildPtrs)
                   (pLcs ++ leftSib :: cur :: pf.rightChildren) ∗
                 deallocOps.pool b ∗
                 ptsToUninit (ab 0 + 56#64) 8 ∗
                 ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
                 BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH ∗
                 FM22) = F22Rest
            -- Block 22: redundant `leftLen + 1 + curLen ≥ 12` check (false) → Block 23.
            prog_steps_block
            have hLPlus1 : BitVec.ofNat 64 leftSib.entries.length + 1#64 =
                BitVec.ofNat 64 (leftSib.entries.length + 1) := by rw [← BitVec.ofNat_add]
            have hLPlusSum : BitVec.ofNat 64 (leftSib.entries.length + 1) + BitVec.ofNat 64 cur.entries.length =
                BitVec.ofNat 64 (leftSib.entries.length + 1 + cur.entries.length) := by rw [← BitVec.ofNat_add]
            rw [hLPlus1, hLPlusSum]
            have hUle22 : BitVec.ule 12#64 (BitVec.ofNat 64 (leftSib.entries.length + 1 + cur.entries.length)) = false := by
              rw [BitVec.ule_eq_decide]
              simp only [decide_eq_false_iff_not,
                bv64_toNat_ofNat_small 12 (by decide),
                bv64_toNat_ofNat_small _ (by omega : leftSib.entries.length + 1 + cur.entries.length < 2 ^ 64)]
              omega
            rw [hUle22]; simp only [Bool.false_eq_true, ↓reduceIte]
            -- Block 23: store `leftLen` at `[ab 0 + 64]` → Block 27.
            prog_steps_block
            have hSlot64 :
                ptsTo (ab 0 + 64#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 leftSib.entries.length))) =
                ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 leftSib.entries.length) := rfl
            rw [hSlot64, ← hRest22]
            cases leftSib with
            | leaf _ => simp [BTreeNode.isLeaf] at hLeftIsInt
            | internal lEs lCs =>
                cases cur with
                | leaf _ => simp [BTreeNode.isLeaf] at hCurIsInt
                | internal rEs rCs =>
                    simp only [BTreeNode.entries] at hMergeFit hCurLe4 ⊢
                    have hLeftLenWf : BTreeLenWf false (.internal lEs lCs) := by
                      rw [hPfPureEq] at hPfLen
                      exact hPfLen.2.2.2.2.1 (.internal lEs lCs) (by simp)
                    have hLeftMin : BTREE_MIN_LEN ≤ lEs.length := by
                      rw [btreeLenWf_internal_iff] at hLeftLenWf; exact hLeftLenWf.1
                    have hM := btree_merge_parent_ok pLks pf.rightEntries (sep, ()) pLcs pf.rightChildren
                      (.internal lEs lCs) (.internal rEs rCs)
                      (.internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs))
                      hPLcsLen hPfRcsE
                      (by rw [hPfPureEq] at hPfLen; intro c hc; exact hPfLen.2.2.2.2.1 c (List.mem_append_left _ hc))
                      (by rw [hPfPureEq] at hPfLen; exact hPfLen.2.2.2.2.2)
                      (by rw [hPfPureEq] at hPfHt; intro c hc; exact hPfHt.1 c (List.mem_append_left _ hc))
                      (by rw [hPfPureEq] at hPfHt; exact hPfHt.2)
                      (btreeChildrenLenWf_of_lenWf hLeftLenWf) hCurCh hLeftHt hCurHt
                      (by simp [BTREE_MIN_LEN, BTREE_B, BTreeNode.entries] at hLeftMin ⊢; omega)
                      hMergeFit (by simp [mergeNodes])
                    rcases hM with ⟨_, _, hParCh', hParHt', hParToList⟩
                    refine Entails.trans (by sep_perm)
                      (rem_inline_merge_ok (onExit := onExit) deallocOps.pool deallocOps.block
                        deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr
                        stealRAddr deallocAddr memcpyAddr ab postFn
                        pf.nodePtr (zipHoleParent 0#64 restZ)
                        leftPtr curPtr (zipHoleParentIdx none restZ)
                        pLks pf.rightEntries pLps pf.rightChildPtrs pLcs pf.rightChildren
                        lEs rEs lCs rCs sep curH b
                        (BTreeBalancingCtxHdrAt (ab 0 + 104#64) pf.nodePtr (curH + 1) pLks.length leftPtr curH curPtr curH ∗ FM22)
                        (ptsToUninit (ab 0 + 104#64) 56 ∗ FM22)
                        (bupd_pair (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _) (bupd_intro _))
                        hCurH (by omega) hPLpsLen hPLcsLen (by omega) hPfRcsE hMergeFit ?_ ?_)
                    · -- `pLks.length + pf.rightEntries.length > 4` → Block 14!
                      intro b' hStep hGt4
                      let parNode' : BTreeNode (BitVec 64) Unit :=
                        .internal (pLks ++ pf.rightEntries)
                          (pLcs ++ .internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pf.rightChildren)
                      let t' : BTreeNode (BitVec 64) Unit :=
                        BTreeZipper.plug (restZ.map BTreeZipPtrFrame.toPure) parNode'
                      have hParWf' : BTreeLenWf restZ.isEmpty parNode' := by
                        rw [btreeLenWf_internal_iff]
                        rw [btreeChildrenLenWf_internal] at hParCh'
                        refine ⟨?_, ?_, hParCh'.1, hParCh'.2⟩
                        · cases restZ <;> simp [BTREE_MIN_LEN, BTREE_B] <;> omega
                        · have h2 := congrArg List.length hSplitLE
                          simp at h2; simp; omega
                      have hT'ToList : t'.toList =
                          (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure)
                            (.leaf (leafEntries.eraseIdx idx))).toList := by
                        rw [← hToList]
                        refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                          hRestLenEach ?_
                        have hPlugPf : pf.toPure.plug (.internal rEs rCs) =
                            .internal (pLks ++ (sep, ()) :: pf.rightEntries)
                              (pLcs ++ .internal lEs lCs :: .internal rEs rCs :: pf.rightChildren) := by
                          rw [hPfPureEq]; simp [BTreeZipFrame.plug, List.append_assoc]
                        rw [hPlugPf]; exact hParToList
                      have hT'Size : t'.size + 1 =
                          (BTreeZipper.plug (z0.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size := by
                        rw [btreeZipper_plug_size_eq_toList_length t', hT'ToList,
                          ← btreeZipper_plug_size_eq_toList_length]
                        exact hOrigSize
                      have hT'Wf : BTreeRemovePostWf z0.length false t' := by
                        unfold BTreeRemovePostWf; simp only [Bool.false_eq_true, ↓reduceIte]
                        refine ⟨BTreeZipper.lenWf_plug (restZ.map BTreeZipPtrFrame.toPure) parNode'
                          hRestLen (by rw [hRestEmpty]; cases hRE : restZ.isEmpty <;> simp [hRE] at hParWf' ⊢ <;> exact hParWf'), ?_⟩
                        have hht := BTreeZipper.heightWf_plug (restZ.map BTreeZipPtrFrame.toPure)
                          (curH + 1) parNode' hRestHt hParHt'
                        have heq : curH + 1 + (restZ.map BTreeZipPtrFrame.toPure).length = z0.length := by
                          simp; omega
                        rwa [heq] at hht
                      have h14 := rem_blk14_ok (onExit := onExit) deallocOps.pool deallocOps.block
                        deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
                        deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
                        newLeafPtr newEdgeIdx _ _
                        (rem_alloca224_reclaim_clean (ab 0) flagPtr newLeafPtr newEdgeIdx)
                        (rem_post_intro deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr
                          leafEntries z0 idx newEdgeIdx flag0 b0 b' false t' hT'ToList hT'Size hT'Wf
                          hNewNe hEdgeLe (BTreeFreeReach.trans hReach (BTreeFreeReach.single hStep)))
                      refine Entails.trans ?_ h14
                      dsimp only [FM22]
                      refine Entails.trans (Q :=
                        (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           rootPtr 0#64 none pf.nodePtr restZ ∗
                         RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                           (pLks ++ pf.rightEntries) (pLps ++ leftPtr :: pf.rightChildPtrs)
                           (pLcs ++ .internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pf.rightChildren)) ∗
                        (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
                         ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
                         ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
                         ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
                         ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                         ptsToUninit sretPtr 32 ∗
                         (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                          ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
                          ptsToUninit (ab 0 + 72#64) 8 ∗
                          BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
                          ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
                          ptsToUninit (ab 0 + 216#64) 8) ∗
                         RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                         ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
                         deallocOps.pool b'))
                        (by ipm enter; ipm frame!) ?_
                      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _
                        (rem_internal_to_node deallocOps.block pf.nodePtr
                          (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                          (pLks ++ pf.rightEntries) (pLps ++ leftPtr :: pf.rightChildPtrs)
                          (pLcs ++ .internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pf.rightChildren)))) ?_
                      refine Entails.trans (sepConj_mono_left _
                        (rustBTreeZipperAt_plug deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          rootPtr 0#64 none restZ pf.nodePtr parNode')) ?_
                      ipm enter; ipm frame!
                    · -- `pLks.length + pf.rightEntries.length ≤ 4` → continue upward via `ih` on `restZ`!
                      intro b' hStep hLe4
                      let parNode' : BTreeNode (BitVec 64) Unit :=
                        .internal (pLks ++ pf.rightEntries)
                          (pLcs ++ .internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pf.rightChildren)
                      have hIH := ih pf.nodePtr parNode' (curH + 1) b'
                        (by omega) (by omega)
                        (by dsimp only [parNode', BTreeNode.entries]; rw [List.length_append]; exact hLe4)
                        hParCh' hParHt' hRestLen hRestHt (BTreeFreeReach.trans hReach (BTreeFreeReach.single hStep))
                        (by
                          rw [← hToList]
                          refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                            hRestLenEach ?_
                          have hPlugPf : pf.toPure.plug (.internal rEs rCs) =
                              .internal (pLks ++ (sep, ()) :: pf.rightEntries)
                                (pLcs ++ .internal lEs lCs :: .internal rEs rCs :: pf.rightChildren) := by
                            rw [hPfPureEq]; simp [BTreeZipFrame.plug, List.append_assoc]
                          rw [hPlugPf]; exact hParToList)
                      have hLenApp : (pLks ++ pf.rightEntries).length = pLks.length + pf.rightEntries.length :=
                        List.length_append
                      simp only [parNode', BTreeNode.entries, hLenApp] at hIH
                      refine Entails.trans ?_ hIH
                      dsimp only [FM22]
                      refine Entails.trans (sepConj_mono_left _
                        (rem_internal_to_node deallocOps.block pf.nodePtr
                          (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                          (pLks ++ pf.rightEntries) (pLps ++ leftPtr :: pf.rightChildPtrs)
                          (pLcs ++ .internal (lEs ++ (sep, ()) :: rEs) (lCs ++ rCs) :: pf.rightChildren))) ?_
                      ipm enter; ipm frame!

/-! ## 6. Post-Leaf Dispatch (Blocks `12`, `13`, `16`), Entry (`Block 0 .. 11`), & Public Exports -/

private theorem rem_wpBlk1_bupd {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp) (args : List Val) :
    (|==> (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr ab postFn).wpBlk 1 args) ⊢
    (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr ab postFn).wpBlk 1 args := by
  dsimp only [MidBlockCtx.wpBlk, remCtx]
  let A' := progArch arm64V4Arch .erased remProg
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr) {} fun o _ => onExit o
  have hEq := wpBlockTerm_eq_step A' .erased
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr) {} btreeRemoveLeafKvUsize_l2 ab
    (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeRemoveLeafKvUsize_l2.allocas ab ∗ postFn rets))
    (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeRemoveLeafKvUsize_l2.allocas ab ∗ postFn rets))
    (fun o _ => onExit o) 1 args
  have hLt : 1 < btreeRemoveLeafKvUsize_l2.blocks.length := by decide
  have hAux : ∀ {p q : SepProp}, p = q → ((|==> q) ⊢ q) → ((|==> p) ⊢ p) := by
    intro _ _ heq h; subst heq; exact h
  refine hAux hEq ?_
  unfold wpBlockStep
  rw [List.getElem?_eq_getElem hLt]; dsimp only
  rw [A'.emitLeak_erased, A'.logic.emp_sepConj]
  exact (@instElimBupdWpOpsLoad SepProp A' _ _ _ _ _ _ _ _ _).elim_bupd

private theorem rem_wpBlk12_bupd {B : Type} {onExit : ProcessOutcome → Prop}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (postFn : List Val → SepProp) (args : List Val) :
    (|==> (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr ab postFn).wpBlk 12 args) ⊢
    (remCtx onExit pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr ab postFn).wpBlk 12 args := by
  dsimp only [MidBlockCtx.wpBlk, remCtx]
  let A' := progArch arm64V4Arch .erased remProg
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr) {} fun o _ => onExit o
  have hEq := wpBlockTerm_eq_step A' .erased
    (remExt pool block deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr) {} btreeRemoveLeafKvUsize_l2 ab
    (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeRemoveLeafKvUsize_l2.allocas ab ∗ postFn rets))
    (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep btreeRemoveLeafKvUsize_l2.allocas ab ∗ postFn rets))
    (fun o _ => onExit o) 12 args
  have hLt : 12 < btreeRemoveLeafKvUsize_l2.blocks.length := by decide
  have hAux : ∀ {p q : SepProp}, p = q → ((|==> q) ⊢ q) → ((|==> p) ⊢ p) := by
    intro _ _ heq h; subst heq; exact h
  refine hAux hEq ?_
  unfold wpBlockStep
  rw [List.getElem?_eq_getElem hLt]; dsimp only
  rw [A'.emitLeak_erased, A'.logic.emp_sepConj]
  exact (@instElimBupdWpOpsPure SepProp A' _ _ _ _ _ _ _ _ _
    (@instElimBupdWpOpsLoad SepProp A' _ _ _ _ _ _ _ _ _)).elim_bupd

/-- Focus the parent pointer stored in child `childPtr` (at `cLps.length` inside `parentPtr`) and
    `parentPtr`'s key count (`+98`), with a closing entailment back to `RustBTreeInternalAt`. -/
private theorem rem_internal_focus_child_parent (block : BitVec 64 → Nat → SepProp)
    (parentPtr gp childPtr : BitVec 64) (gpi : Option Nat)
    (pEs : List (BitVec 64 × Unit))
    (cLps cRps : List (BitVec 64))
    (cLcs cRcs : List (BTreeNode (BitVec 64) Unit))
    (child : BTreeNode (BitVec 64) Unit)
    (hCL : cLps.length = cLcs.length) :
    RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr gp gpi pEs (cLps ++ childPtr :: cRps) (cLcs ++ child :: cRcs) ⊢
      ∃ₛ rest : SepProp,
        ⌜parentPtr ≠ 0#64 ∧ pEs.length ≤ BTREE_CAPACITY ∧
          ((ptsToU64 childPtr .full parentPtr ∗
            ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pEs.length) ∗ rest) ⊢
            RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              parentPtr gp gpi pEs (cLps ++ childPtr :: cRps) (cLcs ++ child :: cRcs))⌝ ∗
        ptsToU64 childPtr .full parentPtr ∗
        ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pEs.length) ∗
        rest := by
  rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(cLps ++ childPtr :: cRps).length = (cLcs ++ child :: cRcs).length ∧
      (cLcs ++ child :: cRcs).length = pEs.length + 1 ∧ parentPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
    ⌜parentPtr ≠ 0#64 ∧ parentPtr.toNat % 8 = 0 ∧
      parentPtr.toNat + 104 ≤ 2 ^ 64 ∧ pEs.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hIntPure =>
    pure_sepConj_elim_left fun hDataPure => ?_
  rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    parentPtr 0 cLps (childPtr :: cRps) cLcs (child :: cRcs) hCL,
    Nat.zero_add, rustBTreeChildrenAt_cons]
  refine Entails.trans (by sep_perm : _ ⊢
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      childPtr parentPtr (some cLps.length) child ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (rustBTreeNodeAt_usize_hdr_focus block childPtr parentPtr (some cLps.length) child)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun chRest => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, _, hCloseCh⟩ => ?_
  let rest : SepProp :=
    remOptParentIdxAt childPtr (some cLps.length) ∗
    ptsToU16 (childPtr + 98#64) .full (BitVec.ofNat 16 child.entries.length) ∗
    chRest ∗
    block parentPtr 200 ∗
    ptsToU64 parentPtr .full gp ∗
    remOptParentIdxAt parentPtr gpi ∗
    ptsToUninit (parentPtr + 100#64) 4 ∗
    ptsTo (parentPtr + 8#64) .full (usizeListBytes (pEs.map Prod.fst)) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * pEs.length)) (8 * (BTREE_CAPACITY - pEs.length)) ∗
    ptsTo (parentPtr + 104#64) .full (usizeListBytes (cLps ++ childPtr :: cRps)) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (cLps ++ childPtr :: cRps).length))
      (8 * (BTREE_MAX_EDGES - (cLps ++ childPtr :: cRps).length)) ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 cLps cLcs ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr (cLps.length + 1) cRps cRcs
  refine Entails.trans ?_ (sepExists_intro _ rest)
  refine pure_sepConj_intro_left ⟨hDataPure.1, hDataPure.2.2.2, ?_⟩ ?_
  · refine pure_sepConj_intro_left hIntPure ?_
    dsimp only [rest]
    refine Entails.trans (Q :=
      (ptsToU64 childPtr .full parentPtr ∗ remOptParentIdxAt childPtr (some cLps.length) ∗
       ptsToU16 (childPtr + 98#64) .full (BitVec.ofNat 16 child.entries.length) ∗ chRest) ∗
      (block parentPtr 200 ∗
       ptsToU64 parentPtr .full gp ∗ remOptParentIdxAt parentPtr gpi ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pEs.length) ∗
       ptsToUninit (parentPtr + 100#64) 4 ∗
       ptsTo (parentPtr + 8#64) .full (usizeListBytes (pEs.map Prod.fst)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * pEs.length)) (8 * (BTREE_CAPACITY - pEs.length)) ∗
       ptsTo (parentPtr + 104#64) .full (usizeListBytes (cLps ++ childPtr :: cRps)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (cLps ++ childPtr :: cRps).length))
         (8 * (BTREE_MAX_EDGES - (cLps ++ childPtr :: cRps).length)) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 cLps cLcs ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr (cLps.length + 1) cRps cRcs))
      (by ipm enter; ipm frame!) ?_
    refine Entails.trans (sepConj_mono_left _ hCloseCh) ?_
    refine Entails.trans (Q :=
      block parentPtr 200 ∗
      (ptsToU64 parentPtr .full gp ∗
       (match gpi with | none => ptsToUninit (parentPtr + 96#64) 2 | some i => ptsToU16 (parentPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pEs.length) ∗
       ptsToUninit (parentPtr + 100#64) 4 ∗
       ptsTo (parentPtr + 8#64) .full (usizeListBytes (pEs.map Prod.fst)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * pEs.length)) (8 * (BTREE_CAPACITY - pEs.length))) ∗
      ptsTo (parentPtr + 104#64) .full (usizeListBytes (cLps ++ childPtr :: cRps)) ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (cLps ++ childPtr :: cRps).length))
        (8 * (BTREE_MAX_EDGES - (cLps ++ childPtr :: cRps).length)) ∗
      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 cLps cLcs ∗
       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         childPtr parentPtr (some cLps.length) child ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr (cLps.length + 1) cRps cRcs))
      (by dsimp only [remOptParentIdxAt]; cases gpi <;> (ipm enter; ipm frame!)) ?_
    exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hDataPure (by cases gpi <;> dsimp only <;> sep_perm)))
  · dsimp only [rest, remOptParentIdxAt]
    cases gpi <;> (ipm enter; ipm frame!)

/-- Block `12` (`z0 = []`, root leaf case): reloads `(leafPtr, 0, idx)` from `[ab 0 + 80..+104)`,
    sees `parentPtr = 0#64`, and exits immediately via Block `15`. -/
private theorem rem_blk12_root_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (idx : Nat) (flag0 : BitVec 8) (b0 : B)
    (hAb224 : (ab 0).toNat + 224 ≤ 2 ^ 64)
    (hIdx : idx < leafEntries.length)
    (hLeafCap : leafEntries.length ≤ BTREE_CAPACITY) :
    (RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none (leafEntries.eraseIdx idx) ∗
     RustBTreeLeafHandleAt handlePtr rootPtr 0 idx ∗
     ptsToU8 flagPtr .full flag0 ∗
     deallocOps.pool b0 ∗
     ptsToUninit sretPtr 32 ∗
     ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit (ab 0 + 32#64) 8 ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToUninit (ab 0 + 48#64) 8 ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     ptsToUninit (ab 0 + 72#64) 8 ∗
     BTreeMergeTrackingSretAt (ab 0 + 80#64) rootPtr 0 idx ∗
     ptsToUninit (ab 0 + 104#64) 56 ∗
     ptsToUninit (ab 0 + 160#64) 56 ∗
     ptsToUninit (ab 0 + 216#64) 8) ⊢
      (remCtx onExit deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab
        (fun rets => matchGprList 0 rets fun _ =>
          btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr rootPtr
            leafEntries [] idx flag0 b0)).wpBlk 12
        [.int .w64 sretPtr, .int .w64 (leafEntries.getD idx (0#64, ())).1,
         .int .w64 (ab 0 + 224#64)] := by
  let postFn : List Val → SepProp := fun rets => matchGprList 0 rets fun _ =>
    btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr rootPtr
      leafEntries [] idx flag0 b0
  rw [← rustBTreeNodeAt_leaf_eq]
  refine Entails.trans (sepConj_mono_left _
    (rustBTreeNodeAt_usize_hdr_focus deallocOps.block rootPtr 0#64 none (.leaf (leafEntries.eraseIdx idx)))) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun leafRest => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRootNe, _, _, _, hCloseLeaf⟩ => ?_
  unfold BTreeMergeTrackingSretAt
  have ha88 : ab 0 + 80#64 + 8#64 = ab 0 + 88#64 := bv64_add_const_eq (ab 0) 80 8
  have ha96 : ab 0 + 80#64 + 16#64 = ab 0 + 96#64 := bv64_add_const_eq (ab 0) 80 16
  rw [ha96]
  let F12R : SepProp :=
    remOptParentIdxAt rootPtr none ∗
    ptsToU16 (rootPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.eraseIdx idx).length) ∗
    leafRest ∗
    RustBTreeLeafHandleAt handlePtr rootPtr 0 idx ∗
    ptsToU8 flagPtr .full flag0 ∗
    deallocOps.pool b0 ∗
    ptsToUninit sretPtr 32 ∗
    ptsToUninit (ab 0) 8 ∗
    ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
    ptsToUninit (ab 0 + 16#64) 8 ∗
    ptsToUninit (ab 0 + 24#64) 8 ∗
    ptsToUninit (ab 0 + 32#64) 8 ∗
    ptsToUninit (ab 0 + 40#64) 8 ∗
    ptsToUninit (ab 0 + 48#64) 8 ∗
    ptsToUninit (ab 0 + 56#64) 8 ∗
    ptsToUninit (ab 0 + 64#64) 8 ∗
    ptsToUninit (ab 0 + 72#64) 8 ∗
    ptsToUninit (ab 0 + 104#64) 56 ∗
    ptsToUninit (ab 0 + 160#64) 56 ∗
    ptsToUninit (ab 0 + 216#64) 8
  refine Entails.trans (Q :=
    ptsToU64 rootPtr .full 0#64 ∗
    ptsToU64 (ab 0 + 80#64) .full rootPtr ∗
    ptsToU64 (ab 0 + 80#64 + 8#64) .full 0#64 ∗
    ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 idx) ∗ F12R)
    (by dsimp only [F12R]; ipm enter; ipm frame!) ?_
  generalize hF12R : F12R = F12R'
  prog_steps_block
  -- Jump to Block 15!
  have hPostWf : BTreeRemovePostWf ([] : List (BTreeZipPtrFrame (BitVec 64) Unit)).length false
      (.leaf (leafEntries.eraseIdx idx)) := by
    unfold BTreeRemovePostWf; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
    refine ⟨?_, btreeHeightWf_leaf _⟩
    rw [btreeLenWf_leaf_iff]
    exact ⟨by simp, by simp [List.length_eraseIdx, hIdx]; omega⟩
  have hSize : (BTreeNode.leaf (leafEntries.eraseIdx idx)).size + 1 =
      (BTreeZipper.plug (([] : List (BTreeZipPtrFrame (BitVec 64) Unit)).map BTreeZipPtrFrame.toPure)
        (.leaf leafEntries)).size := by
    simpa [BTreeZipper.plug] using btreeLeaf_eraseIdx_size [] leafEntries idx hIdx (fun _ h => by cases h)
  have h15 := rem_blk15_ok (onExit := onExit) deallocOps.pool deallocOps.block
    deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
    deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
    rootPtr idx _ _
    (rem_alloca224_reclaim_clean (ab 0) flagPtr rootPtr idx)
    (rem_post_intro deallocOps handlePtr flagPtr sretPtr rootPtr rootPtr rootPtr
      leafEntries [] idx idx flag0 b0 b0 false (.leaf (leafEntries.eraseIdx idx))
      rfl hSize hPostWf hRootNe (by omega) (BTreeFreeReach.refl b0))
  refine Entails.trans ?_ h15
  rw [← hF12R]; dsimp only [F12R]
  have hSretJoin :
      (ptsToU64 (ab 0 + 80#64) .full rootPtr ∗
       ptsToU64 (ab 0 + 80#64 + 8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 idx)) =
      BTreeMergeTrackingSretAt (ab 0 + 80#64) rootPtr 0 idx := by
    unfold BTreeMergeTrackingSretAt; rw [ha96]
  refine Entails.trans (Q :=
    (ptsToU64 rootPtr .full 0#64 ∗ remOptParentIdxAt rootPtr none ∗
     ptsToU16 (rootPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.eraseIdx idx).length) ∗ leafRest) ∗
    (ptsToU64 (ab 0 + 80#64) .full rootPtr ∗
     ptsToU64 (ab 0 + 80#64 + 8#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 idx)) ∗
    (ptsToUninit sretPtr 32 ∗
     ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
     ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
     ptsToUninit (ab 0 + 216#64) 8 ∗
     RustBTreeLeafHandleAt handlePtr rootPtr 0 idx ∗
     ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
     deallocOps.pool b0))
    (by ipm enter; ipm frame!) ?_
  refine Entails.trans (sepConj_mono_left _ hCloseLeaf) ?_
  rw [hSretJoin]
  ipm enter; ipm frame!

/-- Block `12 → 13 → {14, 16 → 19}` (non-root case `z0 = pf :: restZ`): reloads `(newLeafPtr, 0,
    newEdgeIdx)` from `[ab 0 + 80..+104)`, reads `parentPtr = [newLeafPtr] ≠ 0#64`, saves output
    fields to `[ab 0 + 16..+56)`, and either exits via Block `14` (`pEs.length > 4`) or enters the
    upward rebalance loop at Block `19` (`pEs.length ≤ 4`, `curH = 1`). -/
private theorem rem_blk12_parent_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr parentPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (pf : BTreeZipPtrFrame (BitVec 64) Unit)
    (restZ : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (pEs : List (BitVec 64 × Unit))
    (cLps cRps : List (BitVec 64))
    (cLcs cRcs : List (BTreeNode (BitVec 64) Unit))
    (newLeaf : BTreeNode (BitVec 64) Unit)
    (idx newEdgeIdx : Nat) (flag0 : BitVec 8) (b0 b : B)
    (hAb224 : (ab 0).toNat + 224 ≤ 2 ^ 64)
    (hNewNe : newLeafPtr ≠ 0#64) (hEdgeLe : newEdgeIdx ≤ BTREE_CAPACITY)
    (hZ0H : (pf :: restZ).length + 1 < 2 ^ 64)
    (hCL : cLps.length = cLcs.length)
    (hParCh : BTreeChildrenLenWf (.internal pEs (cLcs ++ newLeaf :: cRcs)))
    (hParHt : BTreeHeightWf 1 (.internal pEs (cLcs ++ newLeaf :: cRcs)))
    (hRestLen : BTreeZipper.LenWf (restZ.map BTreeZipPtrFrame.toPure))
    (hRestHt : BTreeZipper.HeightWf 1 (restZ.map BTreeZipPtrFrame.toPure))
    (hReach : BTreeFreeReach deallocOps.deallocStep b0 b)
    (hToList :
      (BTreeZipper.plug (restZ.map BTreeZipPtrFrame.toPure)
        (.internal pEs (cLcs ++ newLeaf :: cRcs))).toList =
      (BTreeZipper.plug ((pf :: restZ).map BTreeZipPtrFrame.toPure)
        (.leaf (leafEntries.eraseIdx idx))).toList)
    (hOrigSize :
      (BTreeZipper.plug ((pf :: restZ).map BTreeZipPtrFrame.toPure)
        (.leaf (leafEntries.eraseIdx idx))).size + 1 =
      (BTreeZipper.plug ((pf :: restZ).map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size) :
    (RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
       pEs (cLps ++ newLeafPtr :: cRps) (cLcs ++ newLeaf :: cRcs) ∗
     RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none parentPtr restZ ∗
     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     ptsToU8 flagPtr .full flag0 ∗
     deallocOps.pool b ∗
     ptsToUninit sretPtr 32 ∗
     ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit (ab 0 + 32#64) 8 ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToUninit (ab 0 + 48#64) 8 ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     ptsToUninit (ab 0 + 72#64) 8 ∗
     BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
     ptsToUninit (ab 0 + 104#64) 56 ∗
     ptsToUninit (ab 0 + 160#64) 56 ∗
     ptsToUninit (ab 0 + 216#64) 8) ⊢
      (remCtx onExit deallocOps.pool deallocOps.block deallocOps.deallocStep
        entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab
        (fun rets => matchGprList 0 rets fun _ =>
          btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
            leafEntries (pf :: restZ) idx flag0 b0)).wpBlk 12
        [.int .w64 sretPtr, .int .w64 (leafEntries.getD idx (0#64, ())).1,
         .int .w64 (ab 0 + 224#64)] := by
  let postFn : List Val → SepProp := fun rets => matchGprList 0 rets fun _ =>
    btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
      leafEntries (pf :: restZ) idx flag0 b0
  refine Entails.trans (sepConj_mono_left _
    (rem_internal_focus_child_parent deallocOps.block parentPtr (zipHoleParent 0#64 restZ)
      newLeafPtr (zipHoleParentIdx none restZ) pEs cLps cRps cLcs cRcs newLeaf hCL)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun parRest => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hParNe0, hParCap, hClosePar⟩ => ?_
  unfold BTreeMergeTrackingSretAt
  have ha24 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := bv64_add_const_eq (ab 0) 16 8
  have ha48 : ab 0 + 40#64 + 8#64 = ab 0 + 48#64 := bv64_add_const_eq (ab 0) 40 8
  have ha96 : ab 0 + 80#64 + 16#64 = ab 0 + 96#64 := bv64_add_const_eq (ab 0) 80 16
  rw [ha96]
  let F12P : SepProp :=
    parRest ∗
    RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rootPtr 0#64 none parentPtr restZ ∗
    RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
    ptsToU8 flagPtr .full flag0 ∗
    deallocOps.pool b ∗
    ptsToUninit sretPtr 32 ∗
    ptsToUninit (ab 0) 8 ∗
    ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
    ptsToUninit (ab 0 + 56#64) 8 ∗
    ptsToUninit (ab 0 + 64#64) 8 ∗
    ptsToUninit (ab 0 + 72#64) 8 ∗
    ptsToUninit (ab 0 + 104#64) 56 ∗
    ptsToUninit (ab 0 + 160#64) 56 ∗
    ptsToUninit (ab 0 + 216#64) 8
  refine Entails.trans (Q :=
    ptsToU64 newLeafPtr .full parentPtr ∗
    ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pEs.length) ∗
    ptsToU64 (ab 0 + 80#64) .full newLeafPtr ∗
    ptsToU64 (ab 0 + 80#64 + 8#64) .full 0#64 ∗
    ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
    ptsToUninit (ab 0 + 16#64) 8 ∗
    ptsToUninit (ab 0 + 24#64) 8 ∗
    ptsToUninit (ab 0 + 32#64) 8 ∗
    ptsToUninit (ab 0 + 40#64) 8 ∗
    ptsToUninit (ab 0 + 48#64) 8 ∗ F12P)
    (by dsimp only [F12P]; ipm enter; ipm frame!) ?_
  generalize hF12P : F12P = F12P'
  -- Block 12: `parentPtr ≠ 0#64` → Block 13!
  prog_steps_block
  have hParEq0 : (parentPtr == 0#64) = false := beq_false_of_ne hParNe0
  rw [hParEq0]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 13: load `parentLen`, save `[ab 0 + 16..+56)`, test `parentLen ≤ 4`.
  rw [← ha24, ← ha48]
  prog_steps_block
  rw [ha24, ha48]
  have hParLt16 : pEs.length < 2 ^ 16 := by simp [BTREE_CAPACITY, BTREE_B] at hParCap; omega
  rw [bv64_zext16_ofNat pEs.length hParLt16, bv32_zext16_ofNat pEs.length hParLt16]
  have hSretJoin :
      (ptsToU64 (ab 0 + 80#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 80#64 + 8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 newEdgeIdx)) =
      BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx := by
    unfold BTreeMergeTrackingSretAt; rw [ha96]
  have hS16 : ptsTo (ab 0 + 16#64) .full (leBytes64 newLeafPtr) =
      ptsToU64 (ab 0 + 16#64) .full newLeafPtr := rfl
  have hS24 : ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 newEdgeIdx)) =
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) := rfl
  have hS32 : ptsTo (ab 0 + 32#64) .full (Val.encodeLE MemW.w64 (.int .w64 (leafEntries.getD idx (0#64, ())).1)) =
      ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 := rfl
  have hS40 : ptsTo (ab 0 + 40#64) .full (leBytes64 sretPtr) =
      ptsToU64 (ab 0 + 40#64) .full sretPtr := rfl
  have hS48 : ptsTo (ab 0 + 48#64) .full (leBytes64 0#64) =
      ptsToU64 (ab 0 + 48#64) .full 0#64 := rfl
  rw [hS16, hS24, hS32, hS40, hS48]
  by_cases hLe4 : pEs.length ≤ 4
  · -- `pEs.length ≤ 4` → Block 16 (`curH = 0 + 1 = 1`) → Block 19 (`rem_upward_loop_ok`)!
    have hUleTrue : BitVec.ule (BitVec.ofNat 32 pEs.length) 4#32 = true := by
      rw [BitVec.ule_eq_decide]
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : pEs.length < 2 ^ 32)]
      omega
    rw [hUleTrue]; simp only [↓reduceIte]
    -- Block 16: load `0#64` from `[ab 0 + 48]`, compute `0 + 1 = 1`, branch to Block 19.
    prog_steps_block
    have hLoop := rem_upward_loop_ok deallocOps entryAddr memmoveAddr mergeAddr stealLAddr
      stealRAddr deallocAddr memcpyAddr ab handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr
      leafEntries (pf :: restZ) idx newEdgeIdx flag0 b0 hAb224 hNewNe hEdgeLe hZ0H hOrigSize
      restZ parentPtr (.internal pEs (cLcs ++ newLeaf :: cRcs)) 1 b
      (Nat.le_refl 1) (by simp; omega) hLe4 hParCh hParHt hRestLen hRestHt hReach hToList
    refine Entails.trans ?_ hLoop
    rw [← hF12P]; dsimp only [F12P]
    refine Entails.trans (Q :=
      (ptsToU64 newLeafPtr .full parentPtr ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pEs.length) ∗ parRest) ∗
      (ptsToU64 (ab 0 + 80#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 80#64 + 8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 newEdgeIdx)) ∗
      (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none parentPtr restZ ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
       ptsToU8 flagPtr .full flag0 ∗
       deallocOps.pool b ∗
       ptsToUninit sretPtr 32 ∗
       ptsToUninit (ab 0) 8 ∗
       ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
       ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗
       ptsToUninit (ab 0 + 64#64) 8 ∗
       ptsToUninit (ab 0 + 72#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 56 ∗
       ptsToUninit (ab 0 + 160#64) 56 ∗
       ptsToUninit (ab 0 + 216#64) 8))
      (by ipm enter; ipm frame!) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hClosePar
      (rem_internal_to_node deallocOps.block parentPtr (zipHoleParent 0#64 restZ)
        (zipHoleParentIdx none restZ) pEs (cLps ++ newLeafPtr :: cRps) (cLcs ++ newLeaf :: cRcs)))) ?_
    rw [hSretJoin]
    ipm enter; ipm frame!
  · -- `pEs.length > 4` → Block 14!
    have hGt4 : pEs.length > 4 := by omega
    have hUleFalse : BitVec.ule (BitVec.ofNat 32 pEs.length) 4#32 = false := by
      rw [BitVec.ule_eq_decide]
      simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : pEs.length < 2 ^ 32)]
      omega
    rw [hUleFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    let parNode : BTreeNode (BitVec 64) Unit := .internal pEs (cLcs ++ newLeaf :: cRcs)
    let t' : BTreeNode (BitVec 64) Unit := BTreeZipper.plug (restZ.map BTreeZipPtrFrame.toPure) parNode
    have hParWf : BTreeLenWf restZ.isEmpty parNode := by
      rw [btreeLenWf_internal_iff]
      rw [btreeChildrenLenWf_internal] at hParCh
      refine ⟨by cases restZ <;> simp [BTREE_MIN_LEN, BTREE_B] <;> omega, hParCap, hParCh.1, hParCh.2⟩
    have hT'Size : t'.size + 1 =
        (BTreeZipper.plug ((pf :: restZ).map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size := by
      rw [btreeZipper_plug_size_eq_toList_length t', hToList,
        ← btreeZipper_plug_size_eq_toList_length]
      exact hOrigSize
    have hT'Wf : BTreeRemovePostWf (pf :: restZ).length false t' := by
      unfold BTreeRemovePostWf; simp only [Bool.false_eq_true, ↓reduceIte]
      have hRE : (restZ.map BTreeZipPtrFrame.toPure).isEmpty = restZ.isEmpty := by cases restZ <;> rfl
      refine ⟨BTreeZipper.lenWf_plug (restZ.map BTreeZipPtrFrame.toPure) parNode hRestLen
        (by rw [hRE]; cases hE : restZ.isEmpty <;> simp [hE] at hParWf ⊢ <;> exact hParWf), ?_⟩
      have hht := BTreeZipper.heightWf_plug (restZ.map BTreeZipPtrFrame.toPure) 1 parNode hRestHt hParHt
      have heq : 1 + (restZ.map BTreeZipPtrFrame.toPure).length = (pf :: restZ).length := by simp; omega
      rwa [heq] at hht
    have h14 := rem_blk14_ok (onExit := onExit) deallocOps.pool deallocOps.block
      deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
      newLeafPtr newEdgeIdx _ _
      (rem_alloca224_reclaim_clean (ab 0) flagPtr newLeafPtr newEdgeIdx)
      (rem_post_intro deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr
        leafEntries (pf :: restZ) idx newEdgeIdx flag0 b0 b false t' hToList hT'Size hT'Wf
        hNewNe hEdgeLe hReach)
    refine Entails.trans ?_ h14
    rw [← hF12P]; dsimp only [F12P]
    refine Entails.trans (Q :=
      (ptsToU64 newLeafPtr .full parentPtr ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pEs.length) ∗ parRest) ∗
      (ptsToU64 (ab 0 + 80#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 80#64 + 8#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 newEdgeIdx)) ∗
      RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rootPtr 0#64 none parentPtr restZ ∗
      (ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
       ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
       ptsToUninit sretPtr 32 ∗
       ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
       ptsToUninit (ab 0 + 72#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
       ptsToUninit (ab 0 + 216#64) 8 ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
       ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
       deallocOps.pool b))
      (by ipm enter; ipm frame!) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hClosePar
      (rem_internal_to_node deallocOps.block parentPtr (zipHoleParent 0#64 restZ)
        (zipHoleParentIdx none restZ) pEs (cLps ++ newLeafPtr :: cRps) (cLcs ++ newLeaf :: cRcs)))) ?_
    rw [hSretJoin]
    refine Entails.trans (Q :=
      (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none parentPtr restZ ∗
       RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) parNode) ∗
      (BTreeMergeTrackingSretAt (ab 0 + 80#64) newLeafPtr 0 newEdgeIdx ∗
       ptsToU64 (ab 0 + 16#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
       ptsToU64 (ab 0 + 32#64) .full (leafEntries.getD idx (0#64, ())).1 ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
       ptsToUninit sretPtr 32 ∗
       ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
       ptsToUninit (ab 0 + 72#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
       ptsToUninit (ab 0 + 216#64) 8 ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
       ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
       deallocOps.pool b))
      (by ipm enter; ipm frame!) ?_
    refine Entails.trans (sepConj_mono_left _
      (rustBTreeZipperAt_plug deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rootPtr 0#64 none restZ parentPtr parNode)) ?_
    ipm enter; ipm frame!

private theorem bv64_add_no_wrap_104 (p : BitVec 64) (a b : Nat)
    (h104 : p.toNat + 104 ≤ 2 ^ 64) (hab : a + b ≤ 104) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by bv_omega

private theorem bv64_zext32_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by bv_omega

private theorem bv64_add_80_valid (ab0 : BitVec 64) (h224 : ab0.toNat + 224 ≤ 2 ^ 64)
    (hal : ab0.toNat % 16 = 0) :
    ab0 + 80#64 ≠ 0#64 ∧ (ab0 + 80#64).toNat % 8 = 0 ∧ (ab0 + 80#64).toNat + 24 ≤ 2 ^ 64 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hn := congrArg BitVec.toNat h
    bv_omega
  · bv_omega
  · bv_omega

set_option maxHeartbeats 800000 in
/-- Main `MidProg` verification of `remove_leaf_kv<usize, SetValZST>` (`Block 0 .. 11`), composing
    leaf key removal (`memmove` shift-left + `len` decrement), fast path (`new_len > 4 → Block 15`),
    root-leaf underflow (`z = [] → Block 11 → 12`), and non-root leaf underflow
    (`bulk_steal_{left,right}` or `merge_tracking_child_edge` → `rem_blk12_parent_ok`). -/
private theorem rem_wp_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr : BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flag0 : BitVec 8) (b0 : B)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHtZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
             else BTreeLenWf false (.leaf leafEntries)) :
    (RustBTreeRemoveCtxAt deallocOps.block handlePtr flagPtr sretPtr rootPtr leafPtr
       leafEntries z idx flag0 ∗
     deallocOps.pool b0) ⊢
      wpProgCall arm64V4Arch .erased remProg
        (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
          entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr)
        {} (fun o _ => onExit o) 6 0
        [.int .w64 handlePtr, .int .w64 flagPtr, .int .w64 sretPtr]
        (fun rets => matchGprList 0 rets fun _ =>
          btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
            leafEntries z idx flag0 b0) := by
  let postFn : List Val → SepProp := fun rets => matchGprList 0 rets fun _ =>
    btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
      leafEntries z idx flag0 b0
  prog_inline
  intro ab hLay
  have hAbAlign : (ab 0).toNat % 16 = 0 := rem_ab0_align hLay
  have hallocEq : midAllocaRes «IPM».instIpmLogicAtomSep btreeRemoveLeafKvUsize_l2.allocas ab =
      (⌜(ab 0).toNat + 224 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 224 ∗ emp) := rfl
  refine Entails.trans (Q :=
    ⌜(ab 0).toNat + 224 ≤ 2 ^ 64⌝ ∗
    RustBTreeRemoveCtxAt deallocOps.block handlePtr flagPtr sretPtr rootPtr leafPtr
      leafEntries z idx flag0 ∗
    deallocOps.pool b0 ∗
    ptsToUninit (ab 0) 224)
    (by rw [hallocEq, sepConj_emp]; sep_perm) ?_
  refine pure_sepConj_elim_left fun hAb224 => ?_
  unfold RustBTreeRemoveCtxAt
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hIdx, hZ0H, _, _, _⟩ => ?_
  have hZLenEach : ∀ f ∈ z.map BTreeZipPtrFrame.toPure,
      f.leftChildren.length = f.leftEntries.length := fun f hf =>
    (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have hOrigSize :
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))).size + 1 =
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size :=
    btreeLeaf_eraseIdx_size (z.map BTreeZipPtrFrame.toPure) leafEntries idx hIdx hZLenEach
  -- Focus leaf key slice `[idx .. len)` and length field via `rustBTreeLeafAt_usize_remove_focus`.
  refine Entails.trans (Q :=
    RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) leafEntries ∗
    RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
    ptsToU8 flagPtr .full flag0 ∗
    ptsToUninit sretPtr 32 ∗
    RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rootPtr 0#64 none leafPtr z ∗
    deallocOps.pool b0 ∗
    ptsToUninit (ab 0) 224)
    (by ipm enter; ipm frame!) ?_
  refine Entails.trans (sepConj_mono_left _
    (rustBTreeLeafAt_usize_remove_focus deallocOps.block leafPtr
      (zipHoleParent 0#64 z) (zipHoleParentIdx none z) leafEntries idx hIdx)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun leafRest => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hLeafNe, hLeafMod, hLeaf104, hLeafCap, hCloseLeaf⟩ => ?_
  -- Expose `handlePtr`'s three `u64` fields (`leafPtr`, `0`, `idx`) for Block 0.
  unfold RustBTreeLeafHandleAt
  let F0 : SepProp :=
    ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * (idx + 1))) .full
      (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)) ∗
    leafRest ∗
    ptsToU8 flagPtr .full flag0 ∗
    ptsToUninit sretPtr 32 ∗
    RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rootPtr 0#64 none leafPtr z ∗
    deallocOps.pool b0 ∗
    ptsToUninit (ab 0) 224
  refine Entails.trans (Q :=
    ptsToU64 handlePtr .full leafPtr ∗
    ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
    ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx) ∗
    ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
    ptsToU64 (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full (leafEntries.getD idx (0#64, ())).1 ∗
    F0)
    (by dsimp only [F0]; ipm enter; ipm frame!) ?_
  generalize hF0 : F0 = F0'
  -- Step Block 0 up to `call 0 1` (`memmove`).
  have hKeyAddr : leafPtr + (BitVec.ofNat 64 idx <<< 3) + 8#64 =
      leafPtr + BitVec.ofNat 64 (8 + 8 * idx) :=
    bv64_add_shl3_add leafPtr idx 8
  rw [← hKeyAddr]
  prog_steps_block
  rw [hKeyAddr]
  -- Normalize `memmove` arguments: dst = `leafPtr + 8 + 8*idx`, src = `+8`, len = `8 * (len - 1 - idx)`.
  have hLeafLt16 : leafEntries.length < 2 ^ 16 := by simp [BTREE_CAPACITY, BTREE_B] at hLeafCap; omega
  have hLeafZ64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length) =
      BitVec.ofNat 64 leafEntries.length := bv64_zext16_ofNat _ hLeafLt16
  rw [hLeafZ64]
  have hNotAdd : BitVec.ofNat 64 leafEntries.length + ~~~BitVec.ofNat 64 idx =
      BitVec.ofNat 64 (leafEntries.length - 1 - idx) :=
    bv64_add_not_eq_sub_sub1 leafEntries.length idx hIdx (by omega)
  have hSrc16 : leafPtr + BitVec.ofNat 64 (8 * idx) + 16#64 =
      leafPtr + BitVec.ofNat 64 (8 + 8 * idx) + 8#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (leafPtr + BitVec.ofNat 64 ·) (by omega)
  rw [hNotAdd, bv64_shl3_ofNat, bv64_shl3_ofNat, hSrc16]
  -- Combine `removedKey` and `drop (idx + 1)` into one contiguous slice for `memmove`.
  have hDropLen : ((leafEntries.drop (idx + 1)).map Prod.fst).length = leafEntries.length - 1 - idx := by
    simp; omega
  have hSliceJoin :
      (ptsToU64 (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full (leafEntries.getD idx (0#64, ())).1 ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * (idx + 1))) .full
         (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst))) =
      ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
        (Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1 ++
         usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)) := by
    symm
    rw [← usizeListBytes_cons, ptsTo_usizeListBytes_cons _ _ _ (by
      rw [hDropLen]
      exact bv64_add_no_wrap_104 leafPtr (8 + 8 * idx) (8 * (leafEntries.length - 1 - idx + 1)) hLeaf104
        (by simp [BTREE_CAPACITY, BTREE_B] at hLeafCap; omega))]
    have ha : leafPtr + BitVec.ofNat 64 (8 + 8 * idx) + 8#64 =
        leafPtr + BitVec.ofNat 64 (8 + 8 * (idx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (leafPtr + BitVec.ofNat 64 ·) (by omega)
    rw [ha]
  have hMmCall := remExt_call_memmove deallocOps.pool deallocOps.block deallocOps.deallocStep
    entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr
    (leafPtr + BitVec.ofNat 64 (8 + 8 * idx),
     Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1 ++
       usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst), 0, 8)
  have hMmToNat : (BitVec.ofNat 64 (8 * (leafEntries.length - 1 - idx))).toNat =
      8 * (leafEntries.length - 1 - idx) :=
    bv64_toNat_ofNat_small _ (by simp [BTREE_CAPACITY, BTREE_B] at hLeafCap; omega)
  have hMmPure :
      leafPtr + BitVec.ofNat 64 (8 + 8 * idx) =
        leafPtr + BitVec.ofNat 64 (8 + 8 * idx) + BitVec.ofNat 64 0 ∧
      leafPtr + BitVec.ofNat 64 (8 + 8 * idx) + 8#64 =
        leafPtr + BitVec.ofNat 64 (8 + 8 * idx) + BitVec.ofNat 64 8 ∧
      0 + (BitVec.ofNat 64 (8 * (leafEntries.length - 1 - idx))).toNat ≤
        (Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1 ++
          usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)).length ∧
      8 + (BitVec.ofNat 64 (8 * (leafEntries.length - 1 - idx))).toNat ≤
        (Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1 ++
          usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)).length ∧
      (BitVec.ofNat 64 (8 * (leafEntries.length - 1 - idx))).toNat < 2 ^ 63 ∧
      (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)).toNat +
        (Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1 ++
          usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)).length ≤ 2 ^ 64 :=
    ⟨by simp, rfl,
     by simp [hMmToNat, Arm64.leBytes64]; omega,
     by simp [hMmToNat, Arm64.leBytes64]; omega,
     by simp [BTREE_CAPACITY, BTREE_B] at hLeafCap; omega,
     by
       have hlen : (Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1 ++
           usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)).length =
           8 + 8 * (leafEntries.length - 1 - idx) := by
         simp [Arm64.leBytes64]; omega
       rw [hlen]
       exact bv64_add_no_wrap_104 leafPtr (8 + 8 * idx) (8 + 8 * (leafEntries.length - 1 - idx)) hLeaf104
         (by simp [BTREE_CAPACITY, BTREE_B] at hLeafCap; omega)⟩
  let F0Post : SepProp :=
    ptsToU64 handlePtr .full leafPtr ∗
    ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
    ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx) ∗
    ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
    leafRest ∗
    ptsToU8 flagPtr .full flag0 ∗
    ptsToUninit sretPtr 32 ∗
    RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rootPtr 0#64 none leafPtr z ∗
    deallocOps.pool b0 ∗
    ptsToUninit (ab 0) 224
  refine wpProgOps_call_ext (A := arm64V4Arch) (F := F0Post) (by rfl) hMmCall ?_ ?_
  · change _ ⊢ (remMemmovePre
      (leafPtr + BitVec.ofNat 64 (8 + 8 * idx),
       Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1 ++
         usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst), 0, 8)
      [leafPtr + BitVec.ofNat 64 (8 + 8 * idx),
       leafPtr + BitVec.ofNat 64 (8 + 8 * idx) + 8#64,
       BitVec.ofNat 64 (8 * (leafEntries.length - 1 - idx))] ∗ F0Post)
    dsimp only [remMemmovePre, F0Post]
    rw [← hF0]; dsimp only [F0]
    refine Entails.trans (Q :=
      (ptsToU64 (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full (leafEntries.getD idx (0#64, ())).1 ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * (idx + 1))) .full
         (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst))) ∗
      (ptsToU64 handlePtr .full leafPtr ∗
       ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
       ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx) ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
       leafRest ∗
       ptsToU8 flagPtr .full flag0 ∗
       ptsToUninit sretPtr 32 ∗
       RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none leafPtr z ∗
       deallocOps.pool b0 ∗
       ptsToUninit (ab 0) 224))
      (by ipm enter; ipm frame!) ?_
    rw [hSliceJoin]
    exact sepConj_mono_left _ (pure_sepConj_intro_left hMmPure Entails.rfl)
  intro retsMm
  cases retsMm with
  | cons _ _ =>
      dsimp only [mkV4GprSpec, matchGprList]
      exact pure_sepConj_elim_left False.elim
  | nil => ?_
  change (remMemmovePost
    (leafPtr + BitVec.ofNat 64 (8 + 8 * idx),
     Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1 ++
       usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst), 0, 8)
    [leafPtr + BitVec.ofNat 64 (8 + 8 * idx),
     leafPtr + BitVec.ofNat 64 (8 + 8 * idx) + 8#64,
     BitVec.ofNat 64 (8 * (leafEntries.length - 1 - idx))] [] ∗ F0Post) ⊢ _
  dsimp only [remMemmovePost, F0Post, List.reverse_nil, List.nil_append]
  obtain ⟨stale, hStale, hShiftEq⟩ := writeSlice_readSlice_shiftLeft8
    (Arm64.leBytes64 (leafEntries.getD idx (0#64, ())).1)
    (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst))
    (by simp [Arm64.leBytes64])
  have hMmLenEq : (BitVec.ofNat 64 (8 * (leafEntries.length - 1 - idx))).toNat =
      (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)).length := by
    rw [hMmToNat]; simp; omega
  rw [hMmLenEq, hShiftEq]
  -- Finish Block 0 (decrement `leaf.len`, read `leafHeight = 0`, branch on `newLen > 4`).
  let F0Tail : SepProp :=
    ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
      (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst) ++ stale) ∗
    ptsToU64 handlePtr .full leafPtr ∗
    ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx) ∗
    leafRest ∗
    ptsToU8 flagPtr .full flag0 ∗
    ptsToUninit sretPtr 32 ∗
    RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rootPtr 0#64 none leafPtr z ∗
    deallocOps.pool b0 ∗
    ptsToUninit (ab 0) 224
  refine Entails.trans (Q :=
    ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
    ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 leafEntries.length) ∗ F0Tail)
    (by dsimp only [F0Tail]; ipm enter; ipm frame!) ?_
  generalize hF0T : F0Tail = F0Tail'
  prog_steps_block
  rw [bv32_trunc64_ofNat leafEntries.length,
      bv32_sub1_ofNat leafEntries.length (by omega) (by omega),
      bv32_and_ffff_ofNat (leafEntries.length - 1) (by omega),
      bv16_trunc32_ofNat (leafEntries.length - 1),
      bv64_zext32_ofNat (leafEntries.length - 1) (by omega)]
  have hNewLenStore :
      ptsTo (leafPtr + 98#64) .full (Val.encodeLE MemW.w16 (.int .w16 (BitVec.ofNat 16 (leafEntries.length - 1)))) =
      ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) := rfl
  rw [hNewLenStore]
  have hHandleJoin :
      (ptsToU64 handlePtr .full leafPtr ∗
       ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
       ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx)) =
      RustBTreeLeafHandleAt handlePtr leafPtr 0 idx := rfl
  by_cases hGt4 : leafEntries.length - 1 > 4
  · -- Fast path (`new_len ≥ 5`): no underflow! Return immediately via Block 15 (`rem_blk15_ok`).
    have hCmp : BitVec.ult 4#32 (BitVec.ofNat 32 (leafEntries.length - 1)) = true := by
      rw [BitVec.ult_eq_decide]
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : leafEntries.length - 1 < 2 ^ 32)]
      omega
    rw [hCmp]; simp only [↓reduceIte]
    let t' : BTreeNode (BitVec 64) Unit :=
      BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))
    have hLeafEraseLen : (leafEntries.eraseIdx idx).length = leafEntries.length - 1 := by
      simp [List.length_eraseIdx, hIdx]
    have hT'Wf : BTreeRemovePostWf z.length false t' := by
      unfold BTreeRemovePostWf; simp only [Bool.false_eq_true, ↓reduceIte]
      have hZE : (z.map BTreeZipPtrFrame.toPure).isEmpty = z.isEmpty := by cases z <;> rfl
      refine ⟨BTreeZipper.lenWf_plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))
        hLenZ (by
          rw [hZE]; cases z.isEmpty <;> simp [btreeLenWf_leaf_iff, hLeafEraseLen, BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hLeafCap ⊢ <;> omega),
        ?_⟩
      have hht := BTreeZipper.heightWf_plug (z.map BTreeZipPtrFrame.toPure) 0
        (.leaf (leafEntries.eraseIdx idx)) hHtZ (btreeHeightWf_leaf _)
      simpa using hht
    have hCloseTree :
        (RustBTreeRemoveOutAt sretPtr (leafEntries.getD idx (0#64, ())).1 leafPtr 0 idx ∗
         (ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
          ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
            (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst) ++ stale) ∗
          leafRest ∗
          RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rootPtr 0#64 none leafPtr z ∗
          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
          ptsToU8 flagPtr .full flag0 ∗
          deallocOps.pool b0)) ⊢ |==> postFn [] := by
      refine Entails.trans (Q :=
        (ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
           (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst) ++ stale) ∗
         leafRest) ∗
        (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rootPtr 0#64 none leafPtr z ∗
         RustBTreeRemoveOutAt sretPtr (leafEntries.getD idx (0#64, ())).1 leafPtr 0 idx ∗
         RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
         ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
         deallocOps.pool b0))
        (by ipm enter; ipm frame!) ?_
      refine Entails.trans (bupd_pair (hCloseLeaf stale hStale) (bupd_intro _)) (bupd_bind ?_)
      rw [← rustBTreeNodeAt_leaf_eq]
      refine Entails.trans (Q :=
        (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rootPtr 0#64 none leafPtr z ∗
         RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf (leafEntries.eraseIdx idx))) ∗
        (RustBTreeRemoveOutAt sretPtr (leafEntries.getD idx (0#64, ())).1 leafPtr 0 idx ∗
         RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
         ptsToU8 flagPtr .full (if false then 1#8 else flag0) ∗
         deallocOps.pool b0))
        (by ipm enter; ipm frame!) ?_
      refine Entails.trans (sepConj_mono_left _
        (rustBTreeZipperAt_plug deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rootPtr 0#64 none z leafPtr (.leaf (leafEntries.eraseIdx idx)))) ?_
      refine Entails.trans ?_
        (rem_post_intro deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr leafPtr
          leafEntries z idx idx flag0 b0 b0 false t' rfl hOrigSize hT'Wf
          hLeafNe (by omega) (BTreeFreeReach.refl b0))
      ipm enter; ipm frame!
    have h15 := rem_blk15_ok (onExit := onExit) deallocOps.pool deallocOps.block
      deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
      deallocAddr memcpyAddr ab postFn hAb224 sretPtr (leafEntries.getD idx (0#64, ())).1
      leafPtr idx (ptsToUninit (ab 0) 224) _ (bupd_intro _) hCloseTree
    refine Entails.trans ?_ h15
    rw [← hF0T]; dsimp only [F0Tail]
    refine Entails.trans (Q :=
      (ptsToU64 handlePtr .full leafPtr ∗
       ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
       ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx)) ∗
      (ptsToUninit sretPtr 32 ∗
       ptsToUninit (ab 0) 224 ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
         (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst) ++ stale) ∗
       leafRest ∗
       RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none leafPtr z ∗
       ptsToU8 flagPtr .full flag0 ∗
       deallocOps.pool b0))
      (by ipm enter; ipm frame!) ?_
    rw [hHandleJoin]
    ipm enter; ipm frame!
  · -- Leaf underflow (`new_len ≤ 4`): jump to Block 1, immediately reclaiming leaf stale slot via `rem_wpBlk1_bupd`!
    have hLe4 : leafEntries.length - 1 ≤ 4 := by omega
    have hCmp : BitVec.ult 4#32 (BitVec.ofNat 32 (leafEntries.length - 1)) = false := by
      rw [BitVec.ult_eq_decide]
      simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : leafEntries.length - 1 < 2 ^ 32)]
      omega
    rw [hCmp]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Reclaim leaf stale slot into clean `RustBTreeLeafAt ... (leafEntries.eraseIdx idx)` right at Block 1!
    refine Entails.trans (Q :=
      |==> (RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (leafEntries.eraseIdx idx) ∗
            RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              rootPtr 0#64 none leafPtr z ∗
            RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
            ptsToU8 flagPtr .full flag0 ∗
            deallocOps.pool b0 ∗
            ptsToUninit sretPtr 32 ∗
            ptsToUninit (ab 0) 224)) ?_
      (Entails.trans (bupd_mono ?_)
        (rem_wpBlk1_bupd (onExit := onExit) deallocOps.pool deallocOps.block deallocOps.deallocStep
          entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab postFn _))
    · rw [← hF0T]; dsimp only [F0Tail]
      refine Entails.trans (Q :=
        (ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
           (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst) ++ stale) ∗
         leafRest) ∗
        ((ptsToU64 handlePtr .full leafPtr ∗
          ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
          ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx)) ∗
         RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rootPtr 0#64 none leafPtr z ∗
         ptsToU8 flagPtr .full flag0 ∗
         deallocOps.pool b0 ∗
         ptsToUninit sretPtr 32 ∗
         ptsToUninit (ab 0) 224))
        (by ipm enter; ipm frame!) ?_
      rw [hHandleJoin]
      refine Entails.trans (bupd_pair (hCloseLeaf stale hStale) (bupd_intro _)) (bupd_mono ?_)
      ipm enter; ipm frame!
    -- Now inside Block 1 with a completely clean `RustBTreeLeafAt ... (leafEntries.eraseIdx idx)`!
    rw [ptsToUninit_split_224 (ab 0)]
    have hLeafEraseLen : (leafEntries.eraseIdx idx).length = leafEntries.length - 1 := by
      simp [List.length_eraseIdx, hIdx]
    cases z with
    | nil =>
        -- Root leaf underflow (`z = []`): Block `1 → 11 → rem_blk12_root_ok`!
        simp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜leafPtr = rootPtr⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hEqRoot => ?_
        subst hEqRoot
        rw [← rustBTreeNodeAt_leaf_eq]
        refine Entails.trans (sepConj_mono_left _
          (rustBTreeNodeAt_usize_hdr_focus deallocOps.block leafPtr 0#64 none (.leaf (leafEntries.eraseIdx idx)))) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lr1 => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, _, hCloseL1⟩ => ?_
        rw [ptsToUninit_split3_u64 (ab 0 + 80#64)]
        have ha96 : ab 0 + 80#64 + 16#64 = ab 0 + 96#64 := bv64_add_const_eq (ab 0) 80 16
        rw [ha96]
        let F1R : SepProp :=
          remOptParentIdxAt leafPtr none ∗
          ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.eraseIdx idx).length) ∗
          lr1 ∗
          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
          ptsToU8 flagPtr .full flag0 ∗
          deallocOps.pool b0 ∗
          ptsToUninit sretPtr 32 ∗
          ptsToUninit (ab 0) 8 ∗
          ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗
          ptsToUninit (ab 0 + 40#64) 8 ∗
          ptsToUninit (ab 0 + 48#64) 8 ∗
          ptsToUninit (ab 0 + 56#64) 8 ∗
          ptsToUninit (ab 0 + 64#64) 8 ∗
          ptsToUninit (ab 0 + 72#64) 8 ∗
          ptsToUninit (ab 0 + 104#64) 56 ∗
          ptsToUninit (ab 0 + 160#64) 56 ∗
          ptsToUninit (ab 0 + 216#64) 8
        refine Entails.trans (Q :=
          ptsToU64 leafPtr .full 0#64 ∗
          ptsToUninit (ab 0 + 8#64) 8 ∗
          ptsToUninit (ab 0 + 80#64) 8 ∗
          ptsToUninit (ab 0 + 80#64 + 8#64) 8 ∗
          ptsToUninit (ab 0 + 96#64) 8 ∗ F1R)
          (by dsimp only [F1R]; ipm enter; ipm frame!) ?_
        generalize hF1R : F1R = F1R'
        -- Block 1 (`parent = 0#64` → Block 11) and Block 11 (store sret buf → Block 12)!
        prog_steps_block
        prog_steps_block
        have hSret80 :
            (ptsTo (ab 0 + 80#64) .full (leBytes64 leafPtr) ∗
             ptsTo (ab 0 + 80#64 + 8#64) .full (leBytes64 0#64) ∗
             ptsTo (ab 0 + 96#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 idx)))) =
            BTreeMergeTrackingSretAt (ab 0 + 80#64) leafPtr 0 idx := by
          unfold BTreeMergeTrackingSretAt; rw [ha96]; rfl
        have hSlot8 : ptsTo (ab 0 + 8#64) .full (leBytes64 flagPtr) =
            ptsToU64 (ab 0 + 8#64) .full flagPtr := rfl
        rw [hSlot8]
        have h12 := rem_blk12_root_ok deallocOps entryAddr memmoveAddr mergeAddr stealLAddr
          stealRAddr deallocAddr memcpyAddr ab handlePtr flagPtr sretPtr leafPtr leafEntries
          idx flag0 b0 hAb224 hIdx hLeafCap
        refine Entails.trans ?_ h12
        rw [← hF1R]; dsimp only [F1R]
        refine Entails.trans (Q :=
          (ptsToU64 leafPtr .full 0#64 ∗ remOptParentIdxAt leafPtr none ∗
           ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.eraseIdx idx).length) ∗ lr1) ∗
          (ptsTo (ab 0 + 80#64) .full (leBytes64 leafPtr) ∗
           ptsTo (ab 0 + 80#64 + 8#64) .full (leBytes64 0#64) ∗
           ptsTo (ab 0 + 96#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 idx)))) ∗
          (RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
           ptsToU8 flagPtr .full flag0 ∗
           deallocOps.pool b0 ∗
           ptsToUninit sretPtr 32 ∗
           ptsToUninit (ab 0) 8 ∗
           ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
           ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
           ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
           ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
           ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 160#64) 56 ∗
           ptsToUninit (ab 0 + 216#64) 8))
          (by ipm enter; ipm frame!) ?_
        refine Entails.trans (sepConj_mono_left _ hCloseL1) ?_
        rw [hSret80, rustBTreeNodeAt_leaf_eq]
        ipm enter; ipm frame!
    | cons pf restZ =>
        -- Non-root leaf underflow (`leafEntries.length = 5`, `new_len = 4`).
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, btreeLenWf_leaf_iff,
          BTREE_MIN_LEN, BTREE_B] at hLenL
        have hLeafLen5 : leafEntries.length = 5 := by omega
        simp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx, List.map_cons] at hLenZ hHtZ ⊢
        rw [btreeZipper_lenWf_cons_iff] at hLenZ
        rcases hLenZ with ⟨hPfLen, hRestLen⟩
        rcases hHtZ with ⟨hPfHt, hRestHt⟩
        have hRestEmpty : (restZ.map BTreeZipPtrFrame.toPure).isEmpty = restZ.isEmpty := by
          cases restZ <;> rfl
        rw [hRestEmpty] at hPfLen
        have hRestLenEach : ∀ f ∈ restZ.map BTreeZipPtrFrame.toPure,
            f.leftChildren.length = f.leftEntries.length := fun f hf =>
          (BTreeZipper.frame_lengths_of_lenWf hRestLen f hf).1
        -- Extract `pf.nodePtr ≠ 0#64` and `pf` length equalities from `RustBTreeZipFrameAt`.
        have hPfLensEnt :
            RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) leafPtr pf ⊢
            ⌜pf.nodePtr ≠ 0#64 ∧
              pf.leftChildPtrs.length = pf.leftChildren.length ∧
              pf.leftChildren.length = pf.leftEntries.length ∧
              pf.rightChildPtrs.length = pf.rightChildren.length ∧
              pf.rightChildren.length = pf.rightEntries.length ∧
              pf.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
            RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) leafPtr pf := by
          refine Entails.trans (rustBTreeZipFrameAt_nodePtr_ne_zero deallocOps.block
            (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) leafPtr pf) ?_
          refine pure_sepConj_elim_left fun hne => ?_
          rw [rustBTreeZipFrameAt_usize_eq]
          refine pure_sepConj_elim_left fun h => ?_
          exact pure_sepConj_intro_left ⟨hne, h⟩ (pure_sepConj_intro_left h Entails.rfl)
        refine Entails.trans (Q :=
          RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) leafPtr pf ∗
          RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            leafPtr pf.nodePtr (some pf.holeIdx) (.leaf (leafEntries.eraseIdx idx)) ∗
          RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rootPtr 0#64 none pf.nodePtr restZ ∗
          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
          ptsToU8 flagPtr .full flag0 ∗
          deallocOps.pool b0 ∗
          ptsToUninit sretPtr 32 ∗
          ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
          ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
          ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
          ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
          ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
          ptsToUninit (ab 0 + 160#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8)
          (by rw [rustBTreeNodeAt_leaf_eq]; ipm enter; ipm frame!) ?_
        refine Entails.trans (sepConj_mono_left _ hPfLensEnt) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hPfNe0, hPfLpsC, hPfLcsE, hPfRpsC, hPfRcsE, _⟩ => ?_
        -- Focus leaf header (`[leafPtr] = pf.nodePtr ≠ 0`, `[leafPtr + 96] = pf.holeIdx`) for Block 1 → 2.
        rw [sepConj_comm, sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _
          (rustBTreeNodeAt_usize_hdr_focus deallocOps.block leafPtr pf.nodePtr (some pf.holeIdx)
            (.leaf (leafEntries.eraseIdx idx)))) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lr1 => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, _, hCloseL1⟩ => ?_
        dsimp only [remOptParentIdxAt] at hCloseL1 ⊢
        let F1N : SepProp :=
          ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.eraseIdx idx).length) ∗
          lr1 ∗
          RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) leafPtr pf ∗
          RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rootPtr 0#64 none pf.nodePtr restZ ∗
          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
          ptsToU8 flagPtr .full flag0 ∗
          deallocOps.pool b0 ∗
          ptsToUninit sretPtr 32 ∗
          ptsToUninit (ab 0) 8 ∗
          ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
          ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
          ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
          ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
          ptsToUninit (ab 0 + 160#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8
        refine Entails.trans (Q :=
          ptsToU64 leafPtr .full pf.nodePtr ∗
          ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 pf.holeIdx) ∗
          ptsToUninit (ab 0 + 8#64) 8 ∗ F1N)
          (by dsimp only [F1N]; ipm enter; ipm frame!) ?_
        generalize hF1N : F1N = F1N'
        -- Step Block 1 (`parent = pf.nodePtr ≠ 0#64` → Block 2) and Block 2 (`load pIdx`, branch `pIdx == 0`).
        prog_steps_block
        have hPfEq0 : (pf.nodePtr == 0#64) = false := beq_false_of_ne hPfNe0
        rw [hPfEq0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hSlot8 : ptsTo (ab 0 + 8#64) .full (Val.encodeLE MemW.w64 (.int .w64 flagPtr)) =
            ptsToU64 (ab 0 + 8#64) .full flagPtr := rfl
        rw [hSlot8]
        have hPfTotMax : pf.leftEntries.length + pf.rightEntries.length ≤ BTREE_CAPACITY := hPfLen.2.1
        have hHoleIdxEq : pf.holeIdx = pf.leftEntries.length := rfl
        have hHoleLt16 : pf.holeIdx < 2 ^ 16 := by simp [BTREE_CAPACITY, BTREE_B] at hPfTotMax; omega
        rw [bv64_zext16_ofNat pf.holeIdx hHoleLt16, bv32_zext16_ofNat pf.holeIdx hHoleLt16]
        -- Refold leaf and plug `pf` + `.leaf (leafEntries.eraseIdx idx)` into `RustBTreeInternalAt`!
        let leafNode' : BTreeNode (BitVec 64) Unit := .leaf (leafEntries.eraseIdx idx)
        refine Entails.trans (Q :=
          RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
            (pf.leftEntries ++ pf.rightEntries)
            (pf.leftChildPtrs ++ leafPtr :: pf.rightChildPtrs)
            (pf.leftChildren ++ leafNode' :: pf.rightChildren) ∗
          RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rootPtr 0#64 none pf.nodePtr restZ ∗
          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
          ptsToU8 flagPtr .full flag0 ∗
          deallocOps.pool b0 ∗
          ptsToUninit sretPtr 32 ∗
          ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
          ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
          ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
          ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
          ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
          ptsToUninit (ab 0 + 160#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8) ?_ ?_
        · rw [← hF1N]; dsimp only [F1N]
          refine Entails.trans (Q :=
            (ptsToU64 leafPtr .full pf.nodePtr ∗
             ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 pf.holeIdx) ∗
             ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.eraseIdx idx).length) ∗ lr1) ∗
            RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) leafPtr pf ∗
            (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               rootPtr 0#64 none pf.nodePtr restZ ∗
             RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
             ptsToU8 flagPtr .full flag0 ∗
             deallocOps.pool b0 ∗
             ptsToUninit sretPtr 32 ∗
             ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
             ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
             ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
             ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
             ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
             ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
             ptsToUninit (ab 0 + 160#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8))
            (by ipm enter; ipm frame!) ?_
          refine Entails.trans (sepConj_mono_left _ hCloseL1) ?_
          refine Entails.trans (Q :=
            (RustBTreeZipFrameAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) leafPtr pf ∗
             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               leafPtr pf.nodePtr (some pf.holeIdx) leafNode') ∗
            (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               rootPtr 0#64 none pf.nodePtr restZ ∗
             RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
             ptsToU8 flagPtr .full flag0 ∗
             deallocOps.pool b0 ∗
             ptsToUninit sretPtr 32 ∗
             ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
             ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
             ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
             ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
             ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
             ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
             ptsToUninit (ab 0 + 160#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8))
            (by ipm enter; ipm frame!) ?_
          refine Entails.trans (sepConj_mono_left _
            (rustBTreeZipFrameAt_plug_internal deallocOps.block
              (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ) leafPtr pf leafNode')) ?_
          ipm enter; ipm frame!
        have hSret80Valid := bv64_add_80_valid (ab 0) hAb224 hAbAlign
        have ha_c0 := bv64_add_224_c0 (ab 0)
        have ha_d0 := bv64_add_224_d0 (ab 0)
        have ha_e0 := bv64_add_224_e0 (ab 0)
        have ha_f0 := bv64_add_224_f0 (ab 0)
        have ha_168 : ab 0 + 160#64 + 8#64 = ab 0 + 168#64 := bv64_add_const_eq (ab 0) 160 8
        have ha_184 : ab 0 + 176#64 + 8#64 = ab 0 + 184#64 := bv64_add_const_eq (ab 0) 176 8
        have ha_200 : ab 0 + 192#64 + 8#64 = ab 0 + 200#64 := bv64_add_const_eq (ab 0) 192 8
        have ha96 : ab 0 + 80#64 + 16#64 = ab 0 + 96#64 := bv64_add_const_eq (ab 0) 80 16
        have hLeafHt' : BTreeHeightWf 0 leafNode' := btreeHeightWf_leaf _
        have hLeafCh' : BTreeChildrenLenWf leafNode' := (btreeChildrenLenWf_leaf _).mpr trivial
        have hLeafEntriesLen' : leafNode'.entries.length = leafEntries.length - 1 := hLeafEraseLen
        -- Case split on `pf.leftEntries = []` (Block 5 → 6) vs non-empty (Block 3).
        cases hPfLeft : pf.leftEntries with
        | nil =>
            have hHole0 : pf.holeIdx = 0 := by rw [hHoleIdxEq, hPfLeft]; rfl
            rw [hHole0]; simp only [beq_self_eq_true, ↓reduceIte]
            have hPfLpsNil : pf.leftChildPtrs = [] := List.eq_nil_of_length_eq_zero (by rw [hPfLpsC, hPfLcsE, hPfLeft]; rfl)
            have hPfLcsNil : pf.leftChildren = [] := List.eq_nil_of_length_eq_zero (by rw [hPfLcsE, hPfLeft]; rfl)
            have hRightPos : 0 < pf.rightEntries.length := by
              have hmin := hPfLen.1
              simp only [BTreeZipFrame.totalEntries, BTreeZipPtrFrame.toPure, hPfLeft, List.length_nil,
                Nat.zero_add] at hmin
              cases restZ <;> simp [BTREE_MIN_LEN, BTREE_B] at hmin <;> omega
            cases hPfRight : pf.rightEntries with
            | nil => simp [hPfRight] at hRightPos
            | cons sepPair pRks =>
                rcases sepPair with ⟨sep, ⟨⟩⟩
                cases hPfRps : pf.rightChildPtrs with
                | nil => simp [hPfRps, hPfRight] at hPfRpsC hPfRcsE; omega
                | cons rightPtr pRps =>
                    cases hPfRcs : pf.rightChildren with
                    | nil => simp [hPfRcs, hPfRight] at hPfRcsE
                    | cons rightSib pRcs =>
                        have hPRpsLen : pRps.length = pRks.length := by
                          simp [hPfRps, hPfRcs, hPfRight] at hPfRpsC hPfRcsE; omega
                        have hPRcsLen : pRcs.length = pRks.length := by
                          simp [hPfRcs, hPfRight] at hPfRcsE; exact hPfRcsE
                        rw [hPfLpsNil, hPfLcsNil]
                        refine Entails.trans (sepConj_mono_left _
                          (rustBTreeInternalAt_focus_pair deallocOps.block pf.nodePtr
                            (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                            [] pRks [] pRps [] pRcs leafPtr rightPtr sep leafNode' rightSib rfl rfl)) ?_
                        rw [sepExists_sepConj_left]; refine sepExists_elim fun parFrame => ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun ⟨_, hParMod, hPar200, _, hClosePair⟩ => ?_
                        refine Entails.trans (by
                          simp only [List.length_nil, Nat.zero_add]; sep_perm : _ ⊢
                          RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            rightPtr pf.nodePtr (some 1) rightSib ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _
                          (rustBTreeNodeAt_usize_hdr_focus deallocOps.block rightPtr pf.nodePtr (some 1) rightSib)) ?_
                        rw [sepExists_sepConj_left]; refine sepExists_elim fun rightRest => ?_
                        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, hRightCap, hCloseRight⟩ => ?_
                        rw [ptsToUninit_split_ctx2 (ab 0)]
                        let F5 : SepProp :=
                          ptsToU64 rightPtr .full pf.nodePtr ∗
                          remOptParentIdxAt rightPtr (some 1) ∗
                          rightRest ∗
                          ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                          ptsToU64 (pf.nodePtr + 104#64) .full leafPtr ∗
                          RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            leafPtr pf.nodePtr (some 0) leafNode' ∗
                          parFrame ∗
                          RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            rootPtr 0#64 none pf.nodePtr restZ ∗
                          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                          ptsToU8 flagPtr .full flag0 ∗
                          deallocOps.pool b0 ∗
                          ptsToUninit sretPtr 32 ∗
                          ptsToUninit (ab 0) 8 ∗
                          ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                          ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                          ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                          ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                          ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
                          ptsToUninit (ab 0 + 216#64) 8
                        refine Entails.trans (Q :=
                          ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                          ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                          ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rightSib.entries.length) ∗
                          ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
                          ptsToUninit (ab 0 + 176#64) 8 ∗ ptsToUninit (ab 0 + 184#64) 8 ∗
                          ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 8 ∗
                          ptsToUninit (ab 0 + 208#64) 8 ∗ F5)
                          (by dsimp only [F5]; simp only [List.nil_append, List.length_cons]; ipm enter; ipm frame!) ?_
                        generalize hF5 : F5 = F5'
                        -- Block 5 (`parentLen = pRks.length + 1 ≠ 0` → Block 6).
                        prog_steps_block
                        have hParLenLt : pRks.length + 1 < 2 ^ 16 := by
                          simp [hPfLeft, hPfRight, BTREE_CAPACITY, BTREE_B] at hPfTotMax; omega
                        rw [bv32_zext16_ofNat _ hParLenLt]
                        have hParNe0 : (BitVec.ofNat 32 (pRks.length + 1) == 0#32) = false := by
                          refine beq_false_of_ne fun heq => ?_
                          have hn := congrArg BitVec.toNat heq
                          simp only [BitVec.toNat_ofNat] at hn
                          rw [Nat.mod_eq_of_lt (by omega : pRks.length + 1 < 2 ^ 32)] at hn
                          omega
                        rw [hParNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
                        -- Block 6: write `ctx2` at `ab 0 + 160..+216`, test `5 + rightLen ≥ 12`.
                        rw [← ha_c0, ← ha_d0, ← ha_e0, ← ha_f0, ← ha_168, ← ha_184, ← ha_200]
                        prog_steps_block
                        rw [ha_168, ha_184, ha_200, ha_c0, ha_d0, ha_e0, ha_f0]
                        have hRightLt16 : rightSib.entries.length < 2 ^ 16 := by
                          simp [BTREE_CAPACITY, BTREE_B] at hRightCap; omega
                        rw [bv64_zext16_ofNat rightSib.entries.length hRightLt16]
                        have hSumBV : BitVec.ofNat 64 leafEntries.length + BitVec.ofNat 64 rightSib.entries.length =
                            BitVec.ofNat 64 (leafEntries.length + rightSib.entries.length) := by
                          rw [← BitVec.ofNat_add]
                        rw [hSumBV]
                        have hCtx2Join :
                            (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                             ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 1#64)) ∗
                             ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                             ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 leafPtr)) ∗
                             ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                             ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 rightPtr)) ∗
                             ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64))) =
                            BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 0 leafPtr 0 rightPtr 0 :=
                          bv64_ctx2_repack (ab 0) pf.nodePtr leafPtr rightPtr 1 0 0 0
                        have hPfPureEq : pf.toPure =
                            { leftEntries := [], rightEntries := (sep, ()) :: pRks,
                              leftChildren := [], rightChildren := rightSib :: pRcs } := by
                          unfold BTreeZipPtrFrame.toPure
                          rw [hPfLeft, hPfRight, hPfLcsNil, hPfRcs]
                        have hRightHt : BTreeHeightWf 0 rightSib := by
                          rw [hPfPureEq] at hPfHt; exact hPfHt.2 rightSib (by simp)
                        have hRightIsLeaf : rightSib.isLeaf = true := btreeHeightWf_zero_isLeaf hRightHt
                        by_cases hSteal : 12 ≤ leafEntries.length + rightSib.entries.length
                        · -- Right leaf steal (`Block 10 → bulk_steal_right(1) → Block 11 → Block 12`).
                          have hUleTrue : BitVec.ule 12#64 (BitVec.ofNat 64 (leafEntries.length + rightSib.entries.length)) = true := by
                            rw [BitVec.ule_eq_decide]
                            simp only [decide_eq_true_eq,
                              bv64_toNat_ofNat_small 12 (by decide),
                              bv64_toNat_ofNat_small _ (by omega : leafEntries.length + rightSib.entries.length < 2 ^ 64)]
                            omega
                          rw [hUleTrue]; simp only [↓reduceIte]
                          have hStep := btree_stealRight_step_ok pRks (sep, ()) pRcs leafNode' rightSib
                            (hPfPureEq ▸ hPfLen) (hPfPureEq ▸ hPfHt) hLeafCh' hLeafHt'
                            (by simp only [hLeafEntriesLen', BTREE_MIN_LEN, BTREE_B]; omega)
                            (by simp only [hLeafEntriesLen', BTREE_CAPACITY, BTREE_B]; omega)
                          have hCnt1 : BTREE_MIN_LEN - leafNode'.entries.length = 1 := by
                            simp [leafNode', BTreeNode.entries, hLeafEraseLen, BTREE_MIN_LEN, BTREE_B]; omega
                          rw [hCnt1] at hStep
                          rcases hStep with ⟨hCntPos, _, hCntLeR, hCurCap, cur', sep', right', hSR, hParWf', hParHt', hParToList⟩
                          -- Step Block 10 up to `call 3 3` (`bulk_steal_right`).
                          prog_steps_block
                          let srArg : RemBulkStealArg :=
                            { ctxPtr := ab 0 + 160#64, parentPtr := pf.nodePtr, leftEdgeIdx := 0,
                              childH := 0, leftPtr := leafPtr, rightPtr := rightPtr,
                              sep := sep, left := leafNode', right := rightSib, count := 1 }
                          have hSRCall := remExt_call_stealRight deallocOps.pool deallocOps.block
                            deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
                            deallocAddr memcpyAddr srArg
                          let F10 : SepProp :=
                            ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                            ptsToU64 (pf.nodePtr + 104#64) .full leafPtr ∗
                            ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                            parFrame ∗
                            RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              rootPtr 0#64 none pf.nodePtr restZ ∗
                            RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                            ptsToU8 flagPtr .full flag0 ∗
                            deallocOps.pool b0 ∗
                            ptsToUninit sretPtr 32 ∗
                            ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                            ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                            ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                            ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                            ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                            ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
                            ptsToUninit (ab 0 + 216#64) 8
                          refine wpProgOps_call_ext (A := arm64V4Arch) (F := F10) (by rfl) hSRCall ?_ ?_
                          · change _ ⊢ (remStealRightPre deallocOps.block srArg
                              [ab 0 + 160#64, 1#64] ∗ F10)
                            dsimp only [remStealRightPre, RustBTreeBalancingCtxAt, srArg]
                            rw [← hF5]; dsimp only [F5]
                            refine Entails.trans (Q :=
                              (ptsToU64 rightPtr .full pf.nodePtr ∗ remOptParentIdxAt rightPtr (some 1) ∗
                               ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rightSib.entries.length) ∗ rightRest) ∗
                              (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                               ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 1#64)) ∗
                               ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                               ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 leafPtr)) ∗
                               ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                               ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 rightPtr)) ∗
                               ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64))) ∗
                              (ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                 leafPtr pf.nodePtr (some 0) leafNode' ∗ F10))
                              (by dsimp only [F10]; ipm enter; ipm frame!) ?_
                            refine Entails.trans (sepConj_mono_left _ hCloseRight) ?_
                            rw [hCtx2Join, sepConj_assoc]
                            refine pure_sepConj_intro_left ⟨rfl, rfl, hCntPos, Or.inl rfl, hCntLeR, hCurCap⟩ ?_
                            refine Entails.trans (Q :=
                              (BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 0 leafPtr 0 rightPtr 0 ∗
                               ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                 leafPtr pf.nodePtr (some 0) leafNode' ∗
                               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                 rightPtr pf.nodePtr (some 1) rightSib) ∗ F10)
                              (by ipm enter; ipm frame!) ?_
                            refine sepConj_mono_left _ ?_
                            exact pure_sepConj_intro_left
                              ⟨hPfNe0, hParMod, hPar200, by simp [BTREE_CAPACITY, BTREE_B],
                               by decide, fun _ => ⟨rfl, hRightIsLeaf⟩, fun h => by omega,
                               hLeafHt', hRightHt⟩ Entails.rfl
                          intro retsSR
                          cases retsSR with
                          | cons _ _ =>
                              dsimp only [mkV4GprSpec, matchGprList]
                              exact pure_sepConj_elim_left False.elim
                          | nil => ?_
                          change (remStealRightPost deallocOps.block srArg [ab 0 + 160#64, 1#64] [] ∗ F10) ⊢ _
                          dsimp only [remStealRightPost, srArg, List.reverse_nil, List.nil_append]
                          rw [hSR]; dsimp only [RustBTreeBalancingCtxAt]
                          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
                          -- Step Block 11 (`store [ab 0 + 80..+104] := (leafPtr, 0, idx)` → Block 12)!
                          let F10B11 : SepProp :=
                            BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 0 leafPtr 0 rightPtr 0 ∗
                            ptsToU64 (pf.nodePtr + 8#64) .full sep'.1 ∗
                            RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              leafPtr pf.nodePtr (some 0) cur' ∗
                            RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              rightPtr pf.nodePtr (some 1) right' ∗
                            ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                            ptsToU64 (pf.nodePtr + 104#64) .full leafPtr ∗
                            ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                            parFrame ∗
                            RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              rootPtr 0#64 none pf.nodePtr restZ ∗
                            RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                            ptsToU8 flagPtr .full flag0 ∗
                            deallocOps.pool b0 ∗
                            ptsToUninit sretPtr 32 ∗
                            ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                            ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                            ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                            ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                            ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                            ptsToUninit (ab 0 + 104#64) 56 ∗
                            ptsToUninit (ab 0 + 216#64) 8
                          refine Entails.trans (Q :=
                            ptsToUninit (ab 0 + 80#64) 8 ∗
                            ptsToUninit (ab 0 + 80#64 + 8#64) 8 ∗
                            ptsToUninit (ab 0 + 96#64) 8 ∗ F10B11)
                            (by
                              dsimp only [F10, F10B11]
                              rw [ptsToUninit_split3_u64 (ab 0 + 80#64), ha96]
                              ipm enter; ipm frame!) ?_
                          generalize hF10B11 : F10B11 = F10B11'
                          prog_steps_block
                          have hSret80 :
                              (ptsTo (ab 0 + 80#64) .full (leBytes64 leafPtr) ∗
                               ptsTo (ab 0 + 80#64 + 8#64) .full (leBytes64 0#64) ∗
                               ptsTo (ab 0 + 96#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 idx)))) =
                              BTreeMergeTrackingSretAt (ab 0 + 80#64) leafPtr 0 idx := by
                            unfold BTreeMergeTrackingSretAt; rw [ha96]; rfl
                          have hsp : (sep'.1, ()) = sep' := by cases sep'; rfl
                          have h12 := rem_blk12_parent_ok deallocOps entryAddr memmoveAddr mergeAddr
                            stealLAddr stealRAddr deallocAddr memcpyAddr ab handlePtr flagPtr sretPtr
                            rootPtr leafPtr leafPtr pf.nodePtr leafEntries pf restZ
                            (sep' :: pRks) [] (rightPtr :: pRps) [] (right' :: pRcs) cur'
                            idx idx flag0 b0 b0 hAb224 hLeafNe (by omega) hZ0H rfl
                            (btreeChildrenLenWf_of_lenWf hParWf') hParHt' hRestLen hRestHt
                            (BTreeFreeReach.refl b0)
                            (by
                              simp only [List.map_cons, BTreeZipper.plug]
                              refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                                hRestLenEach ?_
                              have hPlugPf : pf.toPure.plug leafNode' =
                                  .internal ((sep, ()) :: pRks) (leafNode' :: rightSib :: pRcs) := by
                                rw [hPfPureEq]; rfl
                              rw [hPlugPf]; exact hParToList)
                            hOrigSize
                          refine Entails.trans ?_
                            (rem_wpBlk12_bupd (onExit := onExit) deallocOps.pool deallocOps.block
                              deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr
                              stealRAddr deallocAddr memcpyAddr ab postFn _)
                          refine Entails.trans ?_ (bupd_mono h12)
                          rw [← hF10B11]; dsimp only [F10B11]
                          refine Entails.trans (Q :=
                            BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 0 leafPtr 0 rightPtr 0 ∗
                            (ptsToU64 (pf.nodePtr + 8#64) .full sep'.1 ∗
                             ptsToU64 (pf.nodePtr + 104#64) .full leafPtr ∗
                             ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                             ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               leafPtr pf.nodePtr (some 0) cur' ∗
                             RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               rightPtr pf.nodePtr (some 1) right' ∗
                             parFrame) ∗
                            (ptsTo (ab 0 + 80#64) .full (leBytes64 leafPtr) ∗
                             ptsTo (ab 0 + 80#64 + 8#64) .full (leBytes64 0#64) ∗
                             ptsTo (ab 0 + 96#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 idx)))) ∗
                            (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               rootPtr 0#64 none pf.nodePtr restZ ∗
                             RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                             ptsToU8 flagPtr .full flag0 ∗
                             deallocOps.pool b0 ∗
                             ptsToUninit sretPtr 32 ∗
                             ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                             ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                             ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                             ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                             ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                             ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8))
                            (by ipm enter; ipm frame!) ?_
                          have hCl := hClosePair sep'.1 cur' right'
                          simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_cons] at hCl
                          rw [hsp] at hCl
                          refine Entails.trans (bupd_pair (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
                            (bupd_intro _)) (bupd_mono ?_)
                          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hCl)) ?_
                          rw [hSret80]; simp only [List.nil_append]
                          ipm enter; ipm frame!
                        · -- Right leaf merge (`Block 7 → Block 8 → merge_tracking_child_edge(0, idx) → Block 12`).
                          have hMergeFit : leafNode'.entries.length + 1 + rightSib.entries.length ≤ BTREE_CAPACITY := by
                            simp only [hLeafEntriesLen', BTREE_CAPACITY, BTREE_B]; omega
                          have hUleFalse : BitVec.ule 12#64 (BitVec.ofNat 64 (leafEntries.length + rightSib.entries.length)) = false := by
                            rw [BitVec.ule_eq_decide]
                            simp only [decide_eq_false_iff_not,
                              bv64_toNat_ofNat_small 12 (by decide),
                              bv64_toNat_ofNat_small _ (by omega : leafEntries.length + rightSib.entries.length < 2 ^ 64)]
                            omega
                          rw [hUleFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
                          -- Step Block 7 → Block 8 up to `call 1 2` (`merge_tracking_child_edge`).
                          prog_steps_block
                          prog_steps_block
                          let mtArg : RemMergeTrackArg B :=
                            { ctxPtr := ab 0 + 160#64, parentPtr := pf.nodePtr,
                              gp := zipHoleParent 0#64 restZ, gpi := zipHoleParentIdx none restZ,
                              pLks := [], pRks := pRks, pLps := [], pRps := pRps,
                              pLcs := [], pRcs := pRcs, leftPtr := leafPtr, rightPtr := rightPtr,
                              left := leafNode', sep := sep, right := rightSib,
                              childH := 0, isRight := false, edgeIdx := idx,
                              sretPtr := ab 0 + 80#64, b := b0 }
                          have hMTCall := remExt_call_mergeTrack deallocOps.pool deallocOps.block
                            deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
                            deallocAddr memcpyAddr mtArg
                          let F7 : SepProp :=
                            RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              rootPtr 0#64 none pf.nodePtr restZ ∗
                            RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                            ptsToU8 flagPtr .full flag0 ∗
                            ptsToUninit sretPtr 32 ∗
                            ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                            ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                            ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                            ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                            ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                            ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8
                          refine wpProgOps_call_ext (A := arm64V4Arch) (F := F7) (by rfl) hMTCall ?_ ?_
                          · change _ ⊢ (remMergeTrackPre deallocOps.pool deallocOps.block mtArg
                              (ab 0 + 80#64) [ab 0 + 160#64, 0#64, BitVec.ofNat 64 idx] ∗ F7)
                            dsimp only [remMergeTrackPre, mtArg]
                            rw [← hF5]; dsimp only [F5]
                            refine Entails.trans (Q :=
                              (ptsToU64 rightPtr .full pf.nodePtr ∗ remOptParentIdxAt rightPtr (some 1) ∗
                               ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rightSib.entries.length) ∗ rightRest) ∗
                              (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                               ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 1#64)) ∗
                               ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                               ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 leafPtr)) ∗
                               ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                               ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 rightPtr)) ∗
                               ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64))) ∗
                              (ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                               ptsToU64 (pf.nodePtr + 104#64) .full leafPtr ∗
                               ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                               ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                 leafPtr pf.nodePtr (some 0) leafNode' ∗
                               parFrame ∗
                               ptsToUninit (ab 0 + 80#64) 24 ∗
                               deallocOps.pool b0 ∗ F7))
                              (by dsimp only [F7]; ipm enter; ipm frame!) ?_
                            refine Entails.trans (sepConj_mono_left _ hCloseRight) ?_
                            rw [hCtx2Join]
                            refine Entails.trans (Q :=
                              (ptsToU64 (pf.nodePtr + 8#64) .full sep ∗
                               ptsToU64 (pf.nodePtr + 104#64) .full leafPtr ∗
                               ptsToU64 (pf.nodePtr + 112#64) .full rightPtr ∗
                               ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pRks.length + 1)) ∗
                               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                 leafPtr pf.nodePtr (some 0) leafNode' ∗
                               RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                 rightPtr pf.nodePtr (some 1) rightSib ∗
                               parFrame) ∗
                              (BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 0 leafPtr 0 rightPtr 0 ∗
                               ptsToUninit (ab 0 + 80#64) 24 ∗ deallocOps.pool b0 ∗ F7))
                              (by ipm enter; ipm frame!) ?_
                            have hCl := hClosePair sep leafNode' rightSib
                            simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_cons] at hCl
                            refine Entails.trans (sepConj_mono_left _ hCl) ?_
                            rw [sepConj_assoc]
                            refine pure_sepConj_intro_left
                              ⟨rfl, rfl, rfl, rfl,
                               by simp [leafNode', BTreeNode.entries, hLeafEraseLen]; omega,
                               hMergeFit, rfl, rfl, hPRpsLen, hPRcsLen,
                               fun _ => ⟨rfl, hRightIsLeaf⟩, fun h => by omega, by decide,
                               hSret80Valid.1, hSret80Valid.2.1, hSret80Valid.2.2⟩ ?_
                            simp only [List.nil_append]
                            ipm enter; ipm frame!
                          intro retsMT
                          cases retsMT with
                          | cons _ _ =>
                              dsimp only [mkV4SretSpec, matchGprList]
                              exact pure_sepConj_elim_left False.elim
                          | nil => ?_
                          change (remMergeTrackPost deallocOps.pool deallocOps.block deallocOps.deallocStep
                            mtArg (ab 0 + 80#64) [ab 0 + 160#64, 0#64, BitVec.ofNat 64 idx] ∗ F7) ⊢ _
                          dsimp only [remMergeTrackPost, mtArg, List.reverse_nil, List.nil_append]
                          rw [sepExists_sepConj_left]; refine sepExists_elim fun merged => ?_
                          rw [sepExists_sepConj_left]; refine sepExists_elim fun newEdgeIdx => ?_
                          rw [sepExists_sepConj_left]; refine sepExists_elim fun b' => ?_
                          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hMT, hStep⟩ => ?_
                          change _ ⊢ (remCtx onExit deallocOps.pool deallocOps.block deallocOps.deallocStep
                            entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab
                            postFn).wpBlk 12
                            [.int .w64 sretPtr, .int .w64 (leafEntries.getD idx (0#64, ())).1,
                             .int .w64 (ab 0 + 224#64)]
                          have hMergeNodes : mergeNodes leafNode' (sep, ()) rightSib = some merged := by
                            unfold mergeTrackingChildEdge at hMT
                            cases hm : mergeNodes leafNode' (sep, ()) rightSib with
                            | none => rw [hm] at hMT; cases hMT
                            | some m => rw [hm] at hMT; simp at hMT; rw [hMT.1]
                          have hRightLenWf : BTreeLenWf false rightSib := by
                            rw [hPfPureEq] at hPfLen; exact hPfLen.2.2.2.2.2 rightSib (by simp)
                          have hRightMin : BTREE_MIN_LEN ≤ rightSib.entries.length := by
                            cases rightSib with
                            | internal _ _ => simp [BTreeNode.isLeaf] at hRightIsLeaf
                            | leaf _ => rw [btreeLenWf_leaf_iff] at hRightLenWf; exact hRightLenWf.1
                          have hM := btree_merge_parent_ok [] pRks (sep, ()) [] pRcs leafNode' rightSib merged
                            rfl hPRcsLen (fun _ hc => by cases hc)
                            (by rw [hPfPureEq] at hPfLen; intro c hc; exact hPfLen.2.2.2.2.2 c (by simp [hc]))
                            (fun _ hc => by cases hc)
                            (by rw [hPfPureEq] at hPfHt; intro c hc; exact hPfHt.2 c (by simp [hc]))
                            hLeafCh' (btreeChildrenLenWf_of_lenWf hRightLenWf) hLeafHt' hRightHt
                            (by simp [BTREE_MIN_LEN, BTREE_B] at hRightMin ⊢; omega)
                            hMergeFit hMergeNodes
                          rcases hM with ⟨hMWf, _, hParCh', hParHt', hParToList⟩
                          simp only [List.nil_append] at hParCh' hParHt' hParToList
                          have hNewEdgeLe : newEdgeIdx ≤ BTREE_CAPACITY := by
                            have h1 := mergeTrackingChildEdge_newChildIdx_le hMT
                              (by simp [leafNode', BTreeNode.keys, BTreeNode.entries, hLeafEraseLen]; omega)
                            have h2 : merged.keys.length ≤ BTREE_CAPACITY := by
                              simpa [BTreeNode.keys] using btreeLenWf_entries_le hMWf
                            omega
                          have h12 := rem_blk12_parent_ok deallocOps entryAddr memmoveAddr mergeAddr
                            stealLAddr stealRAddr deallocAddr memcpyAddr ab handlePtr flagPtr sretPtr
                            rootPtr leafPtr leafPtr pf.nodePtr leafEntries pf restZ
                            pRks [] pRps [] pRcs merged idx newEdgeIdx flag0 b0 b'
                            hAb224 hLeafNe hNewEdgeLe hZ0H rfl hParCh' hParHt' hRestLen hRestHt
                            (BTreeFreeReach.single hStep)
                            (by
                              simp only [List.map_cons, BTreeZipper.plug]
                              refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                                hRestLenEach ?_
                              have hPlugPf : pf.toPure.plug leafNode' =
                                  .internal ((sep, ()) :: pRks) (leafNode' :: rightSib :: pRcs) := by
                                rw [hPfPureEq]; rfl
                              rw [hPlugPf]; exact hParToList)
                            hOrigSize
                          refine Entails.trans ?_
                            (rem_wpBlk12_bupd (onExit := onExit) deallocOps.pool deallocOps.block
                              deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr
                              stealRAddr deallocAddr memcpyAddr ab postFn _)
                          refine Entails.trans ?_ (bupd_mono h12)
                          dsimp only [F7]
                          refine Entails.trans (Q :=
                            BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 0 leafPtr 0 rightPtr 0 ∗
                            (RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                               pRks (leafPtr :: pRps) (merged :: pRcs) ∗
                             RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               rootPtr 0#64 none pf.nodePtr restZ ∗
                             RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                             ptsToU8 flagPtr .full flag0 ∗
                             deallocOps.pool b' ∗
                             ptsToUninit sretPtr 32 ∗
                             ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                             ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                             ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                             ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                             ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                             BTreeMergeTrackingSretAt (ab 0 + 80#64) leafPtr 0 newEdgeIdx ∗
                             ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8))
                            (by ipm enter; ipm frame!) ?_
                          refine Entails.trans (bupd_pair (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
                            (bupd_intro _)) (bupd_mono ?_)
                          simp only [List.nil_append]
                          ipm enter; ipm frame!
        | cons _ _ =>
            -- `pf.holeIdx > 0`: left leaf sibling (`Block 3 → {9 → 12, 4 → 8 → 12}`).
            have hHolePos : 0 < pf.leftEntries.length := by rw [hPfLeft]; simp
            have hHoleNe0 : (BitVec.ofNat 32 pf.holeIdx == 0#32) = false := by
              refine beq_false_of_ne fun heq => ?_
              have hn := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at hn
              rw [Nat.mod_eq_of_lt (by omega : pf.holeIdx < 2 ^ 32)] at hn
              omega
            rw [hHoleNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨pLks, sepPair, hSplitLE⟩ := list_split_last_of_pos hHolePos
            rcases sepPair with ⟨sep, ⟨⟩⟩
            obtain ⟨pLps, leftPtr, hSplitLP⟩ := list_split_last_of_pos (xs := pf.leftChildPtrs) (by omega)
            obtain ⟨pLcs, leftSib, hSplitLC⟩ := list_split_last_of_pos (xs := pf.leftChildren) (by omega)
            have hPLpsLen : pLps.length = pLks.length := by
              have h1 := congrArg List.length hSplitLP
              have h2 := congrArg List.length hSplitLE
              simp at h1 h2; omega
            have hPLcsLen : pLcs.length = pLks.length := by
              have h1 := congrArg List.length hSplitLC
              have h2 := congrArg List.length hSplitLE
              simp at h1 h2; omega
            have hHoleEqSucc : pf.holeIdx = pLks.length + 1 := by
              have h2 := congrArg List.length hSplitLE
              simp at h2; omega
            rw [← hPfLeft, hSplitLE, hSplitLP, hSplitLC, List.append_assoc, List.append_assoc, List.append_assoc]
            simp only [List.singleton_append]
            refine Entails.trans (sepConj_mono_left _
              (rustBTreeInternalAt_focus_pair deallocOps.block pf.nodePtr
                (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                pLks pf.rightEntries pLps pf.rightChildPtrs pLcs pf.rightChildren
                leftPtr leafPtr sep leftSib leafNode' hPLpsLen hPLcsLen)) ?_
            rw [sepExists_sepConj_left]; refine sepExists_elim fun parFrame => ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun ⟨_, hParMod, hPar200, hParIdxLt, hClosePair⟩ => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr pf.nodePtr (some pLks.length) leftSib ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _
              (rustBTreeNodeAt_usize_hdr_focus deallocOps.block leftPtr pf.nodePtr (some pLks.length) leftSib)) ?_
            rw [sepExists_sepConj_left]; refine sepExists_elim fun leftRest => ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hLeftNe, _, _, hLeftCap, hCloseLeft⟩ => ?_
            rw [ptsToUninit_split_ctx2 (ab 0)]
            let F3 : SepProp :=
              ptsToU64 leftPtr .full pf.nodePtr ∗
              remOptParentIdxAt leftPtr (some pLks.length) ∗
              leftRest ∗
              ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
              ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full leafPtr ∗
              ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
              RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leafPtr pf.nodePtr (some (pLks.length + 1)) leafNode' ∗
              parFrame ∗
              RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rootPtr 0#64 none pf.nodePtr restZ ∗
              RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
              ptsToU8 flagPtr .full flag0 ∗
              deallocOps.pool b0 ∗
              ptsToUninit sretPtr 32 ∗
              ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
              ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
              ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
              ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
              ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
              ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
              ptsToUninit (ab 0 + 216#64) 8
            refine Entails.trans (Q :=
              ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
              ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 leftSib.entries.length) ∗
              ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
              ptsToUninit (ab 0 + 176#64) 8 ∗ ptsToUninit (ab 0 + 184#64) 8 ∗
              ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 8 ∗
              ptsToUninit (ab 0 + 208#64) 8 ∗ F3)
              (by dsimp only [F3]; ipm enter; ipm frame!) ?_
            generalize hF3 : F3 = F3'
            -- Block 3: write `ctx2` at `ab 0 + 160..+216`, test `leftLen + 4 + 1 ≥ 12`.
            have hLeftIdxSub : BitVec.ofNat 64 pf.holeIdx - 1#64 = BitVec.ofNat 64 pLks.length := by
              rw [hHoleEqSucc]
              exact bv64_sub_ofNat_eq (pLks.length + 1) 1 (by omega) (by omega)
            have ha_edge : pf.nodePtr + ((BitVec.ofNat 64 pf.holeIdx - 1#64) <<< 3) + 104#64 =
                pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length) := by
              rw [hLeftIdxSub]; exact bv64_add_shl3_add pf.nodePtr pLks.length 104
            rw [← ha_c0, ← ha_d0, ← ha_e0, ← ha_f0, ← ha_168, ← ha_184, ← ha_200, ← ha_edge]
            prog_steps_block
            rw [ha_168, ha_184, ha_200, ha_c0, ha_d0, ha_e0, ha_f0, ha_edge, hLeftIdxSub]
            have hLeftLt16 : leftSib.entries.length < 2 ^ 16 := by
              simp [BTREE_CAPACITY, BTREE_B] at hLeftCap; omega
            rw [bv64_zext16_ofNat leftSib.entries.length hLeftLt16,
                bv16_trunc64_ofNat (leafEntries.length - 1),
                bv64_zext16_ofNat (leafEntries.length - 1) (by omega)]
            have hSumBV : BitVec.ofNat 64 leftSib.entries.length +
                BitVec.ofNat 64 (leafEntries.length - 1) + 1#64 =
                BitVec.ofNat 64 (leftSib.entries.length + (leafEntries.length - 1) + 1) := by
              rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
            rw [hSumBV]
            have hCtx2Join :
                (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                 ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 1#64)) ∗
                 ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 pLks.length))) ∗
                 ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗
                 ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                 ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 leafPtr)) ∗
                 ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64))) =
                BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 pLks.length leftPtr 0 leafPtr 0 :=
              bv64_ctx2_repack (ab 0) pf.nodePtr leftPtr leafPtr 1 pLks.length 0 0
            have hPfPureEq : pf.toPure =
                { leftEntries := pLks ++ [(sep, ())], rightEntries := pf.rightEntries,
                  leftChildren := pLcs ++ [leftSib], rightChildren := pf.rightChildren } := by
              unfold BTreeZipPtrFrame.toPure; rw [hSplitLE, hSplitLC]
            have hLeftHt : BTreeHeightWf 0 leftSib := by
              rw [hPfPureEq] at hPfHt; exact hPfHt.1 leftSib (by simp)
            have hLeftIsLeaf : leftSib.isLeaf = true := btreeHeightWf_zero_isLeaf hLeftHt
            by_cases hSteal : 12 ≤ leftSib.entries.length + (leafEntries.length - 1) + 1
            · -- Left leaf steal (`Block 9 → bulk_steal_left(1) → store sret(leafPtr, 0, idx+1) → Block 12`).
              have hUleTrue : BitVec.ule 12#64 (BitVec.ofNat 64 (leftSib.entries.length + (leafEntries.length - 1) + 1)) = true := by
                rw [BitVec.ule_eq_decide]
                simp only [decide_eq_true_eq,
                  bv64_toNat_ofNat_small 12 (by decide),
                  bv64_toNat_ofNat_small _ (by omega : leftSib.entries.length + (leafEntries.length - 1) + 1 < 2 ^ 64)]
                omega
              rw [hUleTrue]; simp only [↓reduceIte]
              have hStep := btree_stealLeft_step_ok pLks pf.rightEntries (sep, ()) pLcs pf.rightChildren
                leftSib leafNode' (hPfPureEq ▸ hPfLen) (hPfPureEq ▸ hPfHt) hLeafCh' hLeafHt'
                (by simp only [hLeafEntriesLen', BTREE_MIN_LEN, BTREE_B]; omega)
                (by simp only [hLeafEntriesLen', BTREE_CAPACITY, BTREE_B]; omega)
              have hCnt1 : BTREE_MIN_LEN - leafNode'.entries.length = 1 := by
                simp [leafNode', BTreeNode.entries, hLeafEraseLen, BTREE_MIN_LEN, BTREE_B]; omega
              rw [hCnt1] at hStep
              rcases hStep with ⟨hCntPos, _, hCntLeL, hCurCap, left', sep', cur', hSL, hParWf', hParHt', hParToList⟩
              -- Step Block 9 up to `call 2 3` (`bulk_steal_left`).
              prog_steps_block
              let slArg : RemBulkStealArg :=
                { ctxPtr := ab 0 + 160#64, parentPtr := pf.nodePtr, leftEdgeIdx := pLks.length,
                  childH := 0, leftPtr := leftPtr, rightPtr := leafPtr,
                  sep := sep, left := leftSib, right := leafNode', count := 1 }
              have hSLCall := remExt_call_stealLeft deallocOps.pool deallocOps.block
                deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
                deallocAddr memcpyAddr slArg
              let F9 : SepProp :=
                ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
                ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
                ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full leafPtr ∗
                parFrame ∗
                RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rootPtr 0#64 none pf.nodePtr restZ ∗
                RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                ptsToU8 flagPtr .full flag0 ∗
                deallocOps.pool b0 ∗
                ptsToUninit sretPtr 32 ∗
                ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                ptsToUninit (ab 0 + 80#64) 24 ∗ ptsToUninit (ab 0 + 104#64) 56 ∗
                ptsToUninit (ab 0 + 216#64) 8
              refine wpProgOps_call_ext (A := arm64V4Arch) (F := F9) (by rfl) hSLCall ?_ ?_
              · change _ ⊢ (remStealLeftPre deallocOps.block slArg [ab 0 + 160#64, 1#64] ∗ F9)
                dsimp only [remStealLeftPre, RustBTreeBalancingCtxAt, slArg]
                rw [← hF3]; dsimp only [F3]
                refine Entails.trans (Q :=
                  (ptsToU64 leftPtr .full pf.nodePtr ∗ remOptParentIdxAt leftPtr (some pLks.length) ∗
                   ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 leftSib.entries.length) ∗ leftRest) ∗
                  (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                   ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 1#64)) ∗
                   ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 pLks.length))) ∗
                   ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗
                   ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                   ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 leafPtr)) ∗
                   ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64))) ∗
                  (ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
                   RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leafPtr pf.nodePtr (some (pLks.length + 1)) leafNode' ∗ F9))
                  (by dsimp only [F9]; ipm enter; ipm frame!) ?_
                refine Entails.trans (sepConj_mono_left _ hCloseLeft) ?_
                rw [hCtx2Join, sepConj_assoc]
                refine pure_sepConj_intro_left ⟨rfl, rfl, hCntPos, hCntLeL, hCurCap⟩ ?_
                refine Entails.trans (Q :=
                  (BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 pLks.length leftPtr 0 leafPtr 0 ∗
                   ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
                   RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leftPtr pf.nodePtr (some pLks.length) leftSib ∗
                   RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leafPtr pf.nodePtr (some (pLks.length + 1)) leafNode') ∗ F9)
                  (by ipm enter; ipm frame!) ?_
                refine sepConj_mono_left _ ?_
                exact pure_sepConj_intro_left
                  ⟨hPfNe0, hParMod, hPar200, hParIdxLt, by decide,
                   fun _ => ⟨hLeftIsLeaf, rfl⟩, fun h => by omega,
                   hLeftHt, hLeafHt'⟩ Entails.rfl
              intro retsSL
              cases retsSL with
              | cons _ _ =>
                  dsimp only [mkV4GprSpec, matchGprList]
                  exact pure_sepConj_elim_left False.elim
              | nil => ?_
              change (remStealLeftPost deallocOps.block slArg [ab 0 + 160#64, 1#64] [] ∗ F9) ⊢ _
              dsimp only [remStealLeftPost, slArg, List.reverse_nil, List.nil_append]
              rw [hSL]; dsimp only [RustBTreeBalancingCtxAt]
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
              -- Finish Block 9 (store `(leafPtr, 0, idx + 1)` to `[ab 0 + 80..+104)` → Block 12)!
              let F9Tail : SepProp :=
                BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 pLks.length leftPtr 0 leafPtr 0 ∗
                ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep'.1 ∗
                RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr pf.nodePtr (some pLks.length) left' ∗
                RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leafPtr pf.nodePtr (some (pLks.length + 1)) cur' ∗
                ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
                ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
                ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full leafPtr ∗
                parFrame ∗
                RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rootPtr 0#64 none pf.nodePtr restZ ∗
                RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                ptsToU8 flagPtr .full flag0 ∗
                deallocOps.pool b0 ∗
                ptsToUninit sretPtr 32 ∗
                ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                ptsToUninit (ab 0 + 104#64) 56 ∗
                ptsToUninit (ab 0 + 216#64) 8
              refine Entails.trans (Q :=
                ptsToUninit (ab 0 + 80#64) 8 ∗
                ptsToUninit (ab 0 + 80#64 + 8#64) 8 ∗
                ptsToUninit (ab 0 + 96#64) 8 ∗ F9Tail)
                (by
                  dsimp only [F9, F9Tail]
                  rw [ptsToUninit_split3_u64 (ab 0 + 80#64), ha96]
                  ipm enter; ipm frame!) ?_
              generalize hF9T : F9Tail = F9Tail'
              prog_steps_block
              have hIdxPlus1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
                rw [← BitVec.ofNat_add]
              rw [hIdxPlus1]
              have hSret80 :
                  (ptsTo (ab 0 + 80#64) .full (leBytes64 leafPtr) ∗
                   ptsTo (ab 0 + 80#64 + 8#64) .full (leBytes64 0#64) ∗
                   ptsTo (ab 0 + 96#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (idx + 1))))) =
                  BTreeMergeTrackingSretAt (ab 0 + 80#64) leafPtr 0 (idx + 1) := by
                unfold BTreeMergeTrackingSretAt; rw [ha96]; rfl
              have hsp : (sep'.1, ()) = sep' := by cases sep'; rfl
              have hAppendP : (pLps ++ [leftPtr]) ++ leafPtr :: pf.rightChildPtrs =
                  pLps ++ leftPtr :: leafPtr :: pf.rightChildPtrs := by simp [List.append_assoc]
              have hAppendC : (pLcs ++ [left']) ++ cur' :: pf.rightChildren =
                  pLcs ++ left' :: cur' :: pf.rightChildren := by simp [List.append_assoc]
              have h12 := rem_blk12_parent_ok deallocOps entryAddr memmoveAddr mergeAddr
                stealLAddr stealRAddr deallocAddr memcpyAddr ab handlePtr flagPtr sretPtr
                rootPtr leafPtr leafPtr pf.nodePtr leafEntries pf restZ
                (pLks ++ sep' :: pf.rightEntries) (pLps ++ [leftPtr]) pf.rightChildPtrs
                (pLcs ++ [left']) pf.rightChildren cur'
                idx (idx + 1) flag0 b0 b0 hAb224 hLeafNe
                (by simp [BTREE_CAPACITY, BTREE_B]; omega) hZ0H (by simp [hPLpsLen, hPLcsLen])
                (by rw [hAppendC]; exact btreeChildrenLenWf_of_lenWf hParWf')
                (by rw [hAppendC]; exact hParHt') hRestLen hRestHt
                (BTreeFreeReach.refl b0)
                (by
                  rw [hAppendC]; simp only [List.map_cons, BTreeZipper.plug]
                  refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                    hRestLenEach ?_
                  have hPlugPf : pf.toPure.plug leafNode' =
                      .internal (pLks ++ (sep, ()) :: pf.rightEntries)
                        (pLcs ++ leftSib :: leafNode' :: pf.rightChildren) := by
                    rw [hPfPureEq]; simp [BTreeZipFrame.plug, List.append_assoc]
                  rw [hPlugPf]; exact hParToList)
                hOrigSize
              rw [hAppendP, hAppendC] at h12
              refine Entails.trans ?_
                (rem_wpBlk12_bupd (onExit := onExit) deallocOps.pool deallocOps.block
                  deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr
                  stealRAddr deallocAddr memcpyAddr ab postFn _)
              refine Entails.trans ?_ (bupd_mono h12)
              rw [← hF9T]; dsimp only [F9Tail]
              refine Entails.trans (Q :=
                BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 pLks.length leftPtr 0 leafPtr 0 ∗
                (ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep'.1 ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
                 ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full leafPtr ∗
                 ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
                 RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr pf.nodePtr (some pLks.length) left' ∗
                 RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leafPtr pf.nodePtr (some (pLks.length + 1)) cur' ∗
                 parFrame) ∗
                (ptsTo (ab 0 + 80#64) .full (leBytes64 leafPtr) ∗
                 ptsTo (ab 0 + 80#64 + 8#64) .full (leBytes64 0#64) ∗
                 ptsTo (ab 0 + 96#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 (idx + 1))))) ∗
                (RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   rootPtr 0#64 none pf.nodePtr restZ ∗
                 RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                 ptsToU8 flagPtr .full flag0 ∗
                 deallocOps.pool b0 ∗
                 ptsToUninit sretPtr 32 ∗
                 ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                 ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                 ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                 ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                 ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                 ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8))
                (by ipm enter; ipm frame!) ?_
              have hCl := hClosePair sep'.1 left' cur'
              rw [hsp] at hCl
              refine Entails.trans (bupd_pair (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
                (bupd_intro _)) (bupd_mono ?_)
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hCl)) ?_
              rw [hSret80]
              ipm enter; ipm frame!
            · -- Left leaf merge (`Block 4 → Block 8 → merge_tracking_child_edge(1, idx) → Block 12`).
              have hMergeFit : leftSib.entries.length + 1 + leafNode'.entries.length ≤ BTREE_CAPACITY := by
                simp only [hLeafEntriesLen', BTREE_CAPACITY, BTREE_B]; omega
              have hUleFalse : BitVec.ule 12#64 (BitVec.ofNat 64 (leftSib.entries.length + (leafEntries.length - 1) + 1)) = false := by
                rw [BitVec.ule_eq_decide]
                simp only [decide_eq_false_iff_not,
                  bv64_toNat_ofNat_small 12 (by decide),
                  bv64_toNat_ofNat_small _ (by omega : leftSib.entries.length + (leafEntries.length - 1) + 1 < 2 ^ 64)]
                omega
              rw [hUleFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
              -- Step Block 4 → Block 8 up to `call 1 2` (`merge_tracking_child_edge`).
              prog_steps_block
              prog_steps_block
              let mtArg : RemMergeTrackArg B :=
                { ctxPtr := ab 0 + 160#64, parentPtr := pf.nodePtr,
                  gp := zipHoleParent 0#64 restZ, gpi := zipHoleParentIdx none restZ,
                  pLks := pLks, pRks := pf.rightEntries,
                  pLps := pLps, pRps := pf.rightChildPtrs,
                  pLcs := pLcs, pRcs := pf.rightChildren,
                  leftPtr := leftPtr, rightPtr := leafPtr,
                  left := leftSib, sep := sep, right := leafNode',
                  childH := 0, isRight := true, edgeIdx := idx,
                  sretPtr := ab 0 + 80#64, b := b0 }
              have hMTCall := remExt_call_mergeTrack deallocOps.pool deallocOps.block
                deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr
                deallocAddr memcpyAddr mtArg
              let F4 : SepProp :=
                RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rootPtr 0#64 none pf.nodePtr restZ ∗
                RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                ptsToU8 flagPtr .full flag0 ∗
                ptsToUninit sretPtr 32 ∗
                ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8
              refine wpProgOps_call_ext (A := arm64V4Arch) (F := F4) (by rfl) hMTCall ?_ ?_
              · change _ ⊢ (remMergeTrackPre deallocOps.pool deallocOps.block mtArg
                  (ab 0 + 80#64) [ab 0 + 160#64, 1#64, BitVec.ofNat 64 idx] ∗ F4)
                dsimp only [remMergeTrackPre, mtArg]
                rw [← hF3]; dsimp only [F3]
                refine Entails.trans (Q :=
                  (ptsToU64 leftPtr .full pf.nodePtr ∗ remOptParentIdxAt leftPtr (some pLks.length) ∗
                   ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 leftSib.entries.length) ∗ leftRest) ∗
                  (ptsTo (ab 0 + 160#64) .full (Val.encodeLE MemW.w64 (.int .w64 pf.nodePtr)) ∗
                   ptsTo (ab 0 + 168#64) .full (Val.encodeLE MemW.w64 (.int .w64 1#64)) ∗
                   ptsTo (ab 0 + 176#64) .full (Val.encodeLE MemW.w64 (.int .w64 (BitVec.ofNat 64 pLks.length))) ∗
                   ptsTo (ab 0 + 184#64) .full (Val.encodeLE MemW.w64 (.int .w64 leftPtr)) ∗
                   ptsTo (ab 0 + 192#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64)) ∗
                   ptsTo (ab 0 + 200#64) .full (Val.encodeLE MemW.w64 (.int .w64 leafPtr)) ∗
                   ptsTo (ab 0 + 208#64) .full (Val.encodeLE MemW.w64 (.int .w64 0#64))) ∗
                  (ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
                   ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
                   ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full leafPtr ∗
                   ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
                   RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leafPtr pf.nodePtr (some (pLks.length + 1)) leafNode' ∗
                   parFrame ∗
                   ptsToUninit (ab 0 + 80#64) 24 ∗
                   deallocOps.pool b0 ∗ F4))
                  (by dsimp only [F4]; ipm enter; ipm frame!) ?_
                refine Entails.trans (sepConj_mono_left _ hCloseLeft) ?_
                rw [hCtx2Join]
                refine Entails.trans (Q :=
                  (ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
                   ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
                   ptsToU64 (pf.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full leafPtr ∗
                   ptsToU16 (pf.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pf.rightEntries).length) ∗
                   RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leftPtr pf.nodePtr (some pLks.length) leftSib ∗
                   RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leafPtr pf.nodePtr (some (pLks.length + 1)) leafNode' ∗
                   parFrame) ∗
                  (BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 pLks.length leftPtr 0 leafPtr 0 ∗
                   ptsToUninit (ab 0 + 80#64) 24 ∗ deallocOps.pool b0 ∗ F4))
                  (by ipm enter; ipm frame!) ?_
                refine Entails.trans (sepConj_mono_left _ (hClosePair sep leftSib leafNode')) ?_
                rw [sepConj_assoc]
                refine pure_sepConj_intro_left
                  ⟨rfl, rfl, rfl, rfl,
                   by simp [leafNode', BTreeNode.entries, hLeafEraseLen]; omega,
                   hMergeFit, hPLpsLen, hPLcsLen, by omega, hPfRcsE,
                   fun _ => ⟨hLeftIsLeaf, rfl⟩, fun h => by omega, by decide,
                   hSret80Valid.1, hSret80Valid.2.1, hSret80Valid.2.2⟩ ?_
                ipm enter; ipm frame!
              intro retsMT
              cases retsMT with
              | cons _ _ =>
                  dsimp only [mkV4SretSpec, matchGprList]
                  exact pure_sepConj_elim_left False.elim
              | nil => ?_
              change (remMergeTrackPost deallocOps.pool deallocOps.block deallocOps.deallocStep
                mtArg (ab 0 + 80#64) [ab 0 + 160#64, 1#64, BitVec.ofNat 64 idx] ∗ F4) ⊢ _
              dsimp only [remMergeTrackPost, mtArg, List.reverse_nil, List.nil_append]
              rw [sepExists_sepConj_left]; refine sepExists_elim fun merged => ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun newEdgeIdx => ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun b' => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hMT, hStep⟩ => ?_
              change _ ⊢ (remCtx onExit deallocOps.pool deallocOps.block deallocOps.deallocStep
                entryAddr memmoveAddr mergeAddr stealLAddr stealRAddr deallocAddr memcpyAddr ab
                postFn).wpBlk 12
                [.int .w64 sretPtr, .int .w64 (leafEntries.getD idx (0#64, ())).1,
                 .int .w64 (ab 0 + 224#64)]
              have hMergeNodes : mergeNodes leftSib (sep, ()) leafNode' = some merged := by
                unfold mergeTrackingChildEdge at hMT
                cases hm : mergeNodes leftSib (sep, ()) leafNode' with
                | none => rw [hm] at hMT; cases hMT
                | some m => rw [hm] at hMT; simp at hMT; rw [hMT.1]
              have hLeftLenWf : BTreeLenWf false leftSib := by
                rw [hPfPureEq] at hPfLen; exact hPfLen.2.2.2.2.1 leftSib (by simp)
              have hLeftMin : BTREE_MIN_LEN ≤ leftSib.entries.length := by
                cases leftSib with
                | internal _ _ => simp [BTreeNode.isLeaf] at hLeftIsLeaf
                | leaf _ => rw [btreeLenWf_leaf_iff] at hLeftLenWf; exact hLeftLenWf.1
              have hM := btree_merge_parent_ok pLks pf.rightEntries (sep, ()) pLcs pf.rightChildren
                leftSib leafNode' merged hPLcsLen hPfRcsE
                (by rw [hPfPureEq] at hPfLen; intro c hc; exact hPfLen.2.2.2.2.1 c (List.mem_append_left _ hc))
                (by rw [hPfPureEq] at hPfLen; exact hPfLen.2.2.2.2.2)
                (by rw [hPfPureEq] at hPfHt; intro c hc; exact hPfHt.1 c (List.mem_append_left _ hc))
                (by rw [hPfPureEq] at hPfHt; exact hPfHt.2)
                (btreeChildrenLenWf_of_lenWf hLeftLenWf) hLeafCh' hLeftHt hLeafHt'
                (by simp [BTREE_MIN_LEN, BTREE_B] at hLeftMin ⊢; omega)
                hMergeFit hMergeNodes
              rcases hM with ⟨hMWf, _, hParCh', hParHt', hParToList⟩
              have hNewEdgeLe : newEdgeIdx ≤ BTREE_CAPACITY := by
                have h1 := mergeTrackingChildEdge_newChildIdx_le hMT
                  (by simp [leafNode', BTreeNode.keys, BTreeNode.entries, hLeafEraseLen]; omega)
                have h2 : merged.keys.length ≤ BTREE_CAPACITY := by
                  simpa [BTreeNode.keys] using btreeLenWf_entries_le hMWf
                omega
              have h12 := rem_blk12_parent_ok deallocOps entryAddr memmoveAddr mergeAddr
                stealLAddr stealRAddr deallocAddr memcpyAddr ab handlePtr flagPtr sretPtr
                rootPtr leafPtr leftPtr pf.nodePtr leafEntries pf restZ
                (pLks ++ pf.rightEntries) pLps pf.rightChildPtrs pLcs pf.rightChildren merged
                idx newEdgeIdx flag0 b0 b' hAb224 hLeftNe hNewEdgeLe hZ0H (by omega)
                hParCh' hParHt' hRestLen hRestHt (BTreeFreeReach.single hStep)
                (by
                  simp only [List.map_cons, BTreeZipper.plug]
                  refine btreeZipper_plug_toList_congr (restZ.map BTreeZipPtrFrame.toPure)
                    hRestLenEach ?_
                  have hPlugPf : pf.toPure.plug leafNode' =
                      .internal (pLks ++ (sep, ()) :: pf.rightEntries)
                        (pLcs ++ leftSib :: leafNode' :: pf.rightChildren) := by
                    rw [hPfPureEq]; simp [BTreeZipFrame.plug, List.append_assoc]
                  rw [hPlugPf]; exact hParToList)
                hOrigSize
              refine Entails.trans ?_
                (rem_wpBlk12_bupd (onExit := onExit) deallocOps.pool deallocOps.block
                  deallocOps.deallocStep entryAddr memmoveAddr mergeAddr stealLAddr
                  stealRAddr deallocAddr memcpyAddr ab postFn _)
              refine Entails.trans ?_ (bupd_mono h12)
              dsimp only [F4]
              refine Entails.trans (Q :=
                BTreeBalancingCtxHdrAt (ab 0 + 160#64) pf.nodePtr 1 pLks.length leftPtr 0 leafPtr 0 ∗
                (RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   pf.nodePtr (zipHoleParent 0#64 restZ) (zipHoleParentIdx none restZ)
                   (pLks ++ pf.rightEntries) (pLps ++ leftPtr :: pf.rightChildPtrs)
                   (pLcs ++ merged :: pf.rightChildren) ∗
                 RustBTreeZipperAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   rootPtr 0#64 none pf.nodePtr restZ ∗
                 RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
                 ptsToU8 flagPtr .full flag0 ∗
                 deallocOps.pool b' ∗
                 ptsToUninit sretPtr 32 ∗
                 ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
                 ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                 ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                 ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
                 ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
                 BTreeMergeTrackingSretAt (ab 0 + 80#64) leftPtr 0 newEdgeIdx ∗
                 ptsToUninit (ab 0 + 104#64) 56 ∗ ptsToUninit (ab 0 + 216#64) 8))
                (by ipm enter; ipm frame!) ?_
              refine Entails.trans (bupd_pair (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
                (bupd_intro _)) (bupd_mono ?_)
              ipm enter; ipm frame!

/-! ## 7. Core `AbiCallOk` Assembly & Public Exports -/

private theorem btree_remove_leaf_kv_usize_core_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeRemoveLeafKvUsizeCanonAtom
      (pullPlacementBTree pl btreeRemoveLeafKvUsizeCanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomLiveVeneersLoaded btreeRemoveLeafKvUsizeCanonAtom btreeRemoveLeafKvUsize_hints
      (pullPlacementBTree pl btreeRemoveLeafKvUsizeCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL_ok : ∀ (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
        (leftPtr rightPtr sep : BitVec 64) (left right : BTreeNode (BitVec 64) Unit) (count : Nat),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeBulkStealLeftUsizeSpec deallocOps.block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count))
    (hstealR_ok : ∀ (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
        (leftPtr rightPtr sep : BitVec 64) (left right : BTreeNode (BitVec 64) Unit) (count : Nat),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeBulkStealRightUsizeSpec deallocOps.block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count))
    (hmerge_ok : ∀ (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
        (pLks pRks : List (BitVec 64 × Unit)) (pLps pRps : List (BitVec 64))
        (pLcs pRcs : List (BTreeNode (BitVec 64) Unit)) (leftPtr rightPtr : BitVec 64)
        (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
        (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B),
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi
          pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b))
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeRemoveLeafKvUsizeSpec deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte b0) := by
  by_cases hvalid :
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
      BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
      (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
       else BTreeLenWf false (.leaf leafEntries))
  · rcases hvalid with ⟨hLenZ, hHtZ, hLenL⟩
    have hLinked := remLinked memOps deallocOps targets atom hcode hven
      hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
      (fun a => hstealL_ok a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
        a.leftPtr a.rightPtr a.sep a.left a.right a.count)
      (fun a => hstealR_ok a.ctxPtr a.parentPtr a.leftEdgeIdx a.childH
        a.leftPtr a.rightPtr a.sep a.left a.right a.count)
      (fun a => hmerge_ok a.ctxPtr a.parentPtr a.gp a.gpi
        a.pLks a.pRks a.pLps a.pRps a.pLcs a.pRcs a.leftPtr a.rightPtr
        a.left a.sep a.right a.childH a.isRight a.edgeIdx a.sretPtr a.b)
    have hRes := abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 6) (ccId := 0) (nArgs := 2)
      (abiSpec := btreeRemoveLeafKvUsizeSpec deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte b0)
      hLinked rem_cc0_eq
      (by simp [remStackOf, btreeRemoveLeafKvUsizeSpec])
      (fun x8 xs =>
        ⌜x8 = sretPtr ∧ xs = [handlePtr, flagPtr]⌝ ∗
        RustBTreeRemoveCtxAt deallocOps.block handlePtr flagPtr sretPtr rootPtr leafPtr
          leafEntries z idx flagByte ∗
        deallocOps.pool b0)
      (fun _ _ =>
        btreeRemoveLeafKvUsizePost deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
          leafEntries z idx flagByte b0)
      (fun rb => by
        dsimp only [btreeRemoveLeafKvUsizeSpec, aapcs64GprVals]
        refine pure_sepConj_elim_left fun h => ?_
        exact pure_sepConj_intro_left ⟨h.2.2.1, by simp [h.1, h.2.1]⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (fun x8 xs _ => by
        match xs with
        | [a0, a1] =>
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜x8 = sretPtr ∧ [a0, a1] = [handlePtr, flagPtr]⌝ ∗
            (ctx ∗
             RustBTreeRemoveCtxAt deallocOps.block handlePtr flagPtr sretPtr rootPtr leafPtr
               leafEntries z idx flagByte ∗
             deallocOps.pool b0)) ?_
          refine pure_sepConj_elim_left fun ⟨hx8, hxs⟩ => ?_
          injection hxs with ha0 hxs1
          injection hxs1 with ha1 _
          subst x8; subst a0; subst a1
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          exact rem_wp_ok deallocOps (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
            (pl.resolveTarget targets.mergeTracking 0)
            (pl.resolveTarget targets.bulkStealLeft 0)
            (pl.resolveTarget targets.bulkStealRight 0)
            (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym)
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0
            hLenZ hHtZ hLenL)
    have hSym6 :
        (remExt deallocOps.pool deallocOps.block deallocOps.deallocStep
          (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym)
          (pl.resolveTarget targets.mergeTracking 0)
          (pl.resolveTarget targets.bulkStealLeft 0)
          (pl.resolveTarget targets.bulkStealRight 0)
          (pl.symAddr deallocOps.deallocSym) (pl.symAddr memOps.memcpySym)).symAddr 6 =
        pl.atomAddr atom.id := by
      simp [remExt, remBaseEnv, remSymAddr, Arm64EnvCtx.withCallFam_symAddr]
    rw [hSym6] at hRes
    exact hRes
  · -- Precondition pure guard is false: vacuously true.
    refine AbiCallOk.def_iff.mpr fun rb spCap _ _ => ?_
    dsimp only [btreeRemoveLeafKvUsizeSpec]
    refine Reaches.mono_pre (by
      sep_perm : _ ⊢
        ⌜rb.x0 = handlePtr ∧ rb.x1 = flagPtr ∧ rb.x8 = sretPtr ∧
          BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
          BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
          (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
           else BTreeLenWf false (.leaf leafEntries))⌝ ∗ _) ?_
    refine Reaches.pure_left fun h => False.elim (hvalid h.2.2.2)

public section

/-- Modular `AbiCallOk` verification of any concrete `CodeAtom` matching
    `btreeRemoveLeafKvUsizeCanonAtom` (`remove_leaf_kv<usize, SetValZST>`, `250i`), parameterized
    by callee `AbiCallOk` contracts for `bulk_steal_left`, `bulk_steal_right`, and
    `merge_tracking_child_edge`. -/
theorem btree_remove_leaf_kv_usize_atom_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (hmatch : isBTreeRemoveLeafKvUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL_ok : ∀ (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
        (leftPtr rightPtr sep : BitVec 64) (left right : BTreeNode (BitVec 64) Unit) (count : Nat),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeBulkStealLeftUsizeSpec deallocOps.block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count))
    (hstealR_ok : ∀ (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
        (leftPtr rightPtr sep : BitVec 64) (left right : BTreeNode (BitVec 64) Unit) (count : Nat),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeBulkStealRightUsizeSpec deallocOps.block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count))
    (hmerge_ok : ∀ (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
        (pLks pRks : List (BitVec 64 × Unit)) (pLps pRps : List (BitVec 64))
        (pLcs pRcs : List (BTreeNode (BitVec 64) Unit)) (leftPtr rightPtr : BitVec 64)
        (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
        (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B),
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi
          pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b))
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeRemoveLeafKvUsizeSpec deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte b0) :=
  btree_remove_leaf_kv_usize_core_ok memOps deallocOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeRemoveLeafKvUsizeAtom hmatch))
    (Entails.trans hven
      (Entails.trans (atomVeneersLoaded_of_isBTreeRemoveLeafKvUsizeAtom hmatch)
        atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt hstealL_ok hstealR_ok hmerge_ok
    handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0

/-- Veneer-free convenience variant of `btree_remove_leaf_kv_usize_atom_ok`. -/
theorem btree_remove_leaf_kv_usize_atom_ok_no_veneers
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (hmatch : isBTreeRemoveLeafKvUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL_ok : ∀ (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
        (leftPtr rightPtr sep : BitVec 64) (left right : BTreeNode (BitVec 64) Unit) (count : Nat),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeBulkStealLeftUsizeSpec deallocOps.block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count))
    (hstealR_ok : ∀ (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
        (leftPtr rightPtr sep : BitVec 64) (left right : BTreeNode (BitVec 64) Unit) (count : Nat),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeBulkStealRightUsizeSpec deallocOps.block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count))
    (hmerge_ok : ∀ (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
        (pLks pRks : List (BitVec 64 × Unit)) (pLps pRps : List (BitVec 64))
        (pLcs pRcs : List (BTreeNode (BitVec 64) Unit)) (leftPtr rightPtr : BitVec 64)
        (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
        (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B),
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi
          pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b))
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeRemoveLeafKvUsizeSpec deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte b0) :=
  btree_remove_leaf_kv_usize_core_ok memOps deallocOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeRemoveLeafKvUsizeAtom hmatch))
    (atomLiveVeneersLoaded_of_isBTreeRemoveLeafKvUsize_no_veneers ctx hven)
    hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt hstealL_ok hstealR_ok hmerge_ok
    handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0

/-- V2 `FnSpecAt` counterpart of `btree_remove_leaf_kv_usize_atom_ok` against
    `btreeRemoveLeafKvUsizeCallSpec`. -/
theorem btree_remove_leaf_kv_usize_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (hmatch : isBTreeRemoveLeafKvUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL_ok : ∀ (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
        (leftPtr rightPtr sep : BitVec 64) (left right : BTreeNode (BitVec 64) Unit) (count : Nat),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeBulkStealLeftUsizeSpec deallocOps.block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count))
    (hstealR_ok : ∀ (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
        (leftPtr rightPtr sep : BitVec 64) (left right : BTreeNode (BitVec 64) Unit) (count : Nat),
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeBulkStealRightUsizeSpec deallocOps.block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count))
    (hmerge_ok : ∀ (ctxPtr parentPtr gp : BitVec 64) (gpi : Option Nat)
        (pLks pRks : List (BitVec 64 × Unit)) (pLps pRps : List (BitVec 64))
        (pLcs pRcs : List (BTreeNode (BitVec 64) Unit)) (leftPtr rightPtr : BitVec 64)
        (left : BTreeNode (BitVec 64) Unit) (sep : BitVec 64) (right : BTreeNode (BitVec 64) Unit)
        (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (sretPtr : BitVec 64) (b : B),
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMergeTrackingUsizeSpec deallocOps ctxPtr parentPtr gp gpi
          pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx sretPtr b))
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeRemoveLeafKvUsizeCallSpec deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte b0) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (btree_remove_leaf_kv_usize_atom_ok memOps deallocOps targets atom hmatch hcode hven
      hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt hstealL_ok hstealR_ok hmerge_ok
      handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0)

/-- Turnkey bundled `AbiCallOk` verification of `remove_leaf_kv<usize, SetValZST>`, automatically
    discharging its `bulk_steal_left`, `bulk_steal_right`, and `merge_tracking_child_edge`
    sub-calls via `btree_bulk_steal_left_usize_atom_ok`, `btree_bulk_steal_right_usize_atom_ok`,
    and `btree_merge_tracking_usize_atom_ok`. -/
theorem btree_remove_leaf_kv_usize_bundled_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (stealLTargets : BTreeMemTargets) (stealLAtom : CodeAtom)
    (stealRTargets : BTreeMemTargets) (stealRAtom : CodeAtom)
    (mergeTargets : BTreeMergeTargets) (mergeAtom : CodeAtom)
    (hmatch : isBTreeRemoveLeafKvUsizeAtom atom targets = true)
    (hmatchSL : isBTreeBulkStealLeftUsizeAtom stealLAtom stealLTargets = true)
    (hmatchSR : isBTreeBulkStealRightUsizeAtom stealRAtom stealRTargets = true)
    (hmatchMT : isBTreeMergeTrackingUsizeAtom mergeAtom mergeTargets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hcodeSL : ctx ⊢ CodeAtomLoaded stealLAtom pl)
    (hvenSL : ctx ⊢ AtomVeneersLoaded stealLAtom pl)
    (hcodeSR : ctx ⊢ CodeAtomLoaded stealRAtom pl)
    (hvenSR : ctx ⊢ AtomVeneersLoaded stealRAtom pl)
    (hcodeMT : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hvenMT : ctx ⊢ AtomVeneersLoaded mergeAtom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hsl_tgt : pl.resolveTarget targets.bulkStealLeft 0 = pl.atomAddr stealLAtom.id)
    (hsr_tgt : pl.resolveTarget targets.bulkStealRight 0 = pl.atomAddr stealRAtom.id)
    (hmt_tgt : pl.resolveTarget targets.mergeTracking 0 = pl.atomAddr mergeAtom.id)
    (hmm_sl : pl.resolveTarget stealLTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_sl : pl.resolveTarget stealLTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmm_sr : pl.resolveTarget stealRTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_sr : pl.resolveTarget stealRTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmm_mt : pl.resolveTarget mergeTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_mt : pl.resolveTarget mergeTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_mt : pl.resolveTarget mergeTargets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeRemoveLeafKvUsizeSpec deallocOps handlePtr flagPtr sretPtr rootPtr leafPtr
        leafEntries z idx flagByte b0) :=
  btree_remove_leaf_kv_usize_atom_ok memOps deallocOps targets atom hmatch hcode hven
    hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
    (fun ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count => by
      rw [hsl_tgt]
      exact btree_bulk_steal_left_usize_atom_ok memOps stealLTargets stealLAtom
        hmatchSL hcodeSL hvenSL hmem_ctx hmm_sl hmc_sl
        deallocOps.block ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count)
    (fun ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count => by
      rw [hsr_tgt]
      exact btree_bulk_steal_right_usize_atom_ok memOps stealRTargets stealRAtom
        hmatchSR hcodeSR hvenSR hmem_ctx hmm_sr hmc_sr
        deallocOps.block ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count)
    (fun ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
         left sep right childH isRight edgeIdx sretPtr b => by
      rw [hmt_tgt]
      exact btree_merge_tracking_usize_atom_ok memOps deallocOps mergeTargets mergeAtom
        hmatchMT hcodeMT hvenMT hmem_ctx hdealloc_ctx hmm_mt hmc_mt hde_mt
        ctxPtr parentPtr gp gpi pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr
        left sep right childH isRight edgeIdx sretPtr b)
    handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0

end

end VerifiedLibraries.RustStd.Collections
