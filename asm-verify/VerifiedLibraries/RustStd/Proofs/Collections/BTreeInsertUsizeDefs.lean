/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeLeaf

/-!
# Public Specifications for `BTreeMap<usize, SetValZST>::insert`

Pure/separation-logic postcondition, AAPCS64 `AbiSpec`, and V2 `CallSpec` for
`BTreeMap<usize, SetValZST>::insert`, decoupled from the `MidProg` implementation proof.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux

/-- Postcondition for `BTreeMap<usize, SetValZST>::insert`:
    - Returns `1#64` (`Some(())`) if `key` was already present, leaving `root` and pool `b0`
      unchanged;
    - Returns `0#64` (`None`) if `key` was absent, producing a valid `root'` with
      `root'.toList = insertListSorted StrictOrder.bv64 root.toList key ()`,
      `root'.size = root.size + 1`, and pool state `b'` reachable via
      `BTreeAllocReachUsize allocOps.allocStep b0 b'`. -/
@[expose] def btreeInsertUsizePost {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (mapPtr : BitVec 64)
    (root : BTreeRoot (BitVec 64) Unit) (key : BitVec 64) (b0 : B) (retVal : BitVec 64) :
    SepProp :=
  ∃ₛ (root' : BTreeRoot (BitVec 64) Unit) (b' : B),
    ⌜retVal = (if (lookupList StrictOrder.bv64 root.toList key).isSome then 1#64 else 0#64) ∧
      BTreeRootInv StrictOrder.bv64 root' ∧
      root'.toList = insertListSorted StrictOrder.bv64 root.toList key () ∧
      root'.size = (if (lookupList StrictOrder.bv64 root.toList key).isSome
                    then root.size else root.size + 1) ∧
      BTreeAllocReachUsize allocOps.allocStep b0 b'⌝ ∗
    RustBTreeSetUsizeAt allocOps.block mapPtr root' ∗
    allocOps.pool b'

/-- AAPCS64 `AbiSpec` for `BTreeMap<usize, SetValZST>::insert(&mut self, key: usize,
    val: SetValZST) -> Option<SetValZST>` (`x0 = mapPtr`, `x1 = key`, returns `x0 = 1` if present,
    `0` if new). -/
@[expose] def btreeInsertUsizeSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (mapPtr : BitVec 64)
    (root : BTreeRoot (BitVec 64) Unit) (key : BitVec 64) (b0 : B) : AbiSpec where
  stackNeed := 144 + allocOps.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧ rb.x1 = key ∧
      root.size < 2 ^ 64 - 1 ∧
      BTreeInsertUsizeBudget allocOps.canAlloc allocOps.allocStep b0 root⌝ ∗
    RustBTreeSetUsizeAt allocOps.block mapPtr root ∗
    allocOps.pool b0
  post := fun _ rb' => btreeInsertUsizePost allocOps mapPtr root key b0 rb'.x0

/-- V2 `CallSpec` counterpart of `btreeInsertUsizeSpec`. -/
@[expose] def btreeInsertUsizeCallSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (mapPtr : BitVec 64)
    (root : BTreeRoot (BitVec 64) Unit) (key : BitVec 64) (b0 : B) : CallSpec :=
  CallSpec.fn2 (144 + allocOps.allocStackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = mapPtr ∧ x1 = key ∧
        root.size < 2 ^ 64 - 1 ∧
        BTreeInsertUsizeBudget allocOps.canAlloc allocOps.allocStep b0 root⌝ ∗
      RustBTreeSetUsizeAt allocOps.block mapPtr root ∗
      allocOps.pool b0)
    (post := fun _ _ r0 => btreeInsertUsizePost allocOps mapPtr root key b0 r0)


end VerifiedLibraries.RustStd.Collections
