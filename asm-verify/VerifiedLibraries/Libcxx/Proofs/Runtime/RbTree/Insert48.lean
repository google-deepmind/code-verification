/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTreeSlice
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeSliceAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTreeOps
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Atoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Object.PlacementTransport
import VerifiedLibraries.Libcxx.Generated.RbTryKeyExtract48Decomp

/-!
# LLVM 22 `libc++` 48-Byte `std::set<ByteSlice>` Insertion (`__try_key_extraction_impl`) Proof

Placement-generic, allocator-parametric **ProofLib V5 Tier 0 (`MidProg`)** machine-code
verification (`FnSpecAt` / `AbiCallOk`) of LLVM 22 `libc++` 48-byte `std::set<ByteSlice>`
`std::__1::__try_key_extraction_impl` (`rbTryKeyExtract48CanonAtom`, `380` B, `95` insns,
`2` `.call26` relocs: `+0x11c` `_Znwm`, `+0x150` `__tree_balance_after_insert`,
`stackNeed = 64 + newStack`):
- Covers both outcomes over `CxxRbPtrTreeAt (rbNodePay48 nodeBlock dqBuf) treePtr t`:
  - **Existing key** (`rbLookupKey k t.toEntries = some (existingPtr, ())`): returns
    `(existingPtr, 0#64)` and preserves `CxxRbPtrTreeAt`, the key slice, and `allocPre` untouched
    (without invoking `_Znwm` or `__tree_balance_after_insert`).
  - **Absent key** (`rbLookupKey k t.toEntries = none`): allocates a 48-byte node via `_Znwm(48)`,
    copies the 16-byte `{dataPtr, len}` slice header to `[newNode + 32]`, links `newNode` into
    the tree, updates `__begin_node_` when inserting as the new leftmost node, calls
    `__tree_balance_after_insert`, increments `__size_`, and returns `(newNode, 1#64)` with
    rebalanced, strictly sorted post-tree `t'`.
- Supports both direct `bl` calls and linker range-extension veneers via
  `RbTryKeyExtract48LiveVeneersLoaded` and `AtomVeneersLoaded`, plus convenience specializations
  wiring `libcxx_tree_balance_after_insert_fnSpecAt`, `.discarded` `CxxByteSliceRefAt` keys,
  and `CxxAbiIface`.
-/

set_option autoImplicit false
set_option maxRecDepth 400000

namespace VerifiedLibraries.Libcxx.RbTree

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.RbTryKeyExtract48Decomp

public section

/-! ## 1. Live-Veneer Bundle & Parametric Specifications -/

/-- Persistent bundle asserting that any linker range-extension veneers at the two call sites
    (`0x11c` `_Znwm`, `0x150` `__tree_balance_after_insert`) of a `rbTryKeyExtract48` atom
    `real` are 4-byte aligned and loaded in executable memory. -/
@[expose] def RbTryKeyExtract48LiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x11c ∨ r.offset = 0x150) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentRbTryKeyExtract48LiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (RbTryKeyExtract48LiveVeneersLoaded real pl) := by
  unfold RbTryKeyExtract48LiveVeneersLoaded
  infer_instance

theorem RbTryKeyExtract48LiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x11c ∨ r.offset = 0x150) (hven : pl.veneerAt real.id r.offset = some v) :
    RbTryKeyExtract48LiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold RbTryKeyExtract48LiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem, hkind, hoff, hven⟩ Entails.rfl)
    (AtomSep.IPM.IpmLogic.sepImp_mp_symm _ _)

/-- Discharge `RbTryKeyExtract48LiveVeneersLoaded` from `veneerAt = none` at `0x11c` and `0x150`. -/
theorem rbTryKeyExtract48LiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h11c : pl.veneerAt real.id 0x11c = none)
    (h150 : pl.veneerAt real.id 0x150 = none) :
    emp ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl := by
  unfold RbTryKeyExtract48LiveVeneersLoaded
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨_, _, hOff, hVen⟩
  rcases hOff with hOff | hOff <;> rw [hOff] at hVen
  · rw [h11c] at hVen; cases hVen
  · rw [h150] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `RbTryKeyExtract48LiveVeneersLoaded real pl`. -/
theorem rbTryKeyExtract48LiveVeneersLoaded_of_atomVeneersLoaded {real : CodeAtom}
    {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl := by
  have hget := @AtomVeneersLoaded.get real pl
  unfold RbTryKeyExtract48LiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, _, hven⟩
  ipm goal apply by (hget hmem hkind hven)
  ipm goal exact hV

/-- Allocator-parametric `CallSpec` for `operator new(size_t)` (`_Znwm`) allocating a single
    `nodeSize`-byte red-black tree node, returning a non-null 8-byte-aligned pointer with
    uninitialized storage and per-node allocator block token `nodeBlock p nodeSize`. -/
@[expose] def rbTreeNewNodeCallSpec (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) (nodeSize newStack : Nat) : CallSpec :=
  .fn1 (stackNeed := newStack)
    (pre := fun szArg =>
      ⌜szArg = BitVec.ofNat 64 nodeSize⌝ ∗ allocPre)
    (post := fun _ p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
      ptsToUninit p nodeSize ∗
      nodeBlock p nodeSize ∗
      allocPost)

/-- Pure functional postcondition of 48-byte `std::set<ByteSlice>` insertion
    (`rbTryKeyExtract48CanonAtom`) on tree `t` and key `k`, returning `(r0, r1)`. -/
@[expose] def RbTryKeyExtract48Post (t t' : RbPtrTree (List (BitVec 8) × Unit))
    (k : List (BitVec 8)) (r0 r1 : BitVec 64) : Prop :=
  match rbLookupKey k t.toEntries with
  | some (existingPtr, ()) =>
      t' = t ∧ r0 = existingPtr ∧ r1 = 0#64
  | none =>
      t'.RbInv ∧
      RbPtrTreeSorted t' ∧
      t'.size = t.size + 1 ∧
      r1 = 1#64 ∧
      rbLookupKey k t'.toEntries = some (r0, ()) ∧
      ∀ k' : List (BitVec 8), k' ≠ k →
        rbLookupKey k' t'.toEntries = rbLookupKey k' t.toEntries

/-- Calling-convention-abstract `CallSpec` for LLVM 22 `libc++` 48-byte `std::set<ByteSlice>`
    `std::__1::__try_key_extraction_impl` (`stackNeed = 64 + newStack`).
    In the existing-key case, `ptsTo keyData dqBuf k` and `allocPre` are preserved untouched;
    in the absent-key case, `ptsTo keyData dqBuf k` moves into the newly allocated node inside
    `CxxRbPtrTreeAt` and `allocPre` advances to `allocPost`. -/
@[expose] def rbTryKeyExtract48CallSpec (nodeBlock : BitVec 64 → Nat → SepProp)
    (dqBuf dqKey : Dfrac) (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat) : CallSpec :=
  .fn4_pair (stackNeed := 64 + newStack)
    (pre := fun _ a1 _ a3 =>
      ⌜a1 = treePtr ∧ a3 = keyPtr ∧
        RbPtrTreeSorted t ∧
        (rbLookupKey k t.toEntries = none → t.size + 1 < 2 ^ 64) ∧
        keyData.toNat + k.length ≤ 2 ^ 64⌝ ∗
      CxxRbPtrTreeAt (rbNodePay48 nodeBlock dqBuf) treePtr t ∗
      CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
      ptsTo keyData dqBuf k ∗
      allocPre)
    (post := fun _ _ _ _ r0 r1 =>
      ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
        ⌜RbTryKeyExtract48Post t t' k r0 r1⌝ ∗
        CxxRbPtrTreeAt (rbNodePay48 nodeBlock dqBuf) treePtr t' ∗
        CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
        (if (rbLookupKey k t.toEntries).isNone then allocPost
         else ptsTo keyData dqBuf k ∗ allocPre))

/-- `AbiSpec` form of `rbTryKeyExtract48CallSpec`. -/
@[expose] def rbTryKeyExtract48Spec (nodeBlock : BitVec 64 → Nat → SepProp)
    (dqBuf dqKey : Dfrac) (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat) : AbiSpec :=
  (rbTryKeyExtract48CallSpec nodeBlock dqBuf dqKey allocPre allocPost
    treePtr keyPtr keyData t k newStack).toAbiSpec

/-- Convenience `CallSpec` for read-only (`.discarded`) byte-slice keys using `CxxByteSliceRefAt`:
    preserves `CxxByteSliceRefAt keyPtr dqKey .discarded k` intact in both outcomes. -/
@[expose] def rbTryKeyExtract48RefCallSpec (nodeBlock : BitVec 64 → Nat → SepProp)
    (dqKey : Dfrac) (allocPre allocPost : SepProp)
    (treePtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat) : CallSpec :=
  .fn4_pair (stackNeed := 64 + newStack)
    (pre := fun _ a1 _ a3 =>
      ⌜a1 = treePtr ∧ a3 = keyPtr ∧
        RbPtrTreeSorted t ∧
        (rbLookupKey k t.toEntries = none → t.size + 1 < 2 ^ 64)⌝ ∗
      CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t ∗
      CxxByteSliceRefAt keyPtr dqKey .discarded k ∗
      allocPre)
    (post := fun _ _ _ _ r0 r1 =>
      ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
        ⌜RbTryKeyExtract48Post t t' k r0 r1⌝ ∗
        CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t' ∗
        CxxByteSliceRefAt keyPtr dqKey .discarded k ∗
        (if (rbLookupKey k t.toEntries).isNone then allocPost else allocPre))

/-- `CxxAbiIface` specialization of `rbTryKeyExtract48CallSpec` tracking `cxx.Heap` budget
    consumption (`mallocPhysCost 48`, `mallocSlotsCost 48`) when inserting an absent key. -/
@[expose] def rbTryKeyExtract48CxxAbiCallSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) (dqBuf dqKey : Dfrac)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (physAvail slotsAvail : Nat) : CallSpec :=
  rbTryKeyExtract48CallSpec cxx.Block dqBuf dqKey
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))
    treePtr keyPtr keyData t k cxx.newStackNeed

/-- `AbiSpec` form of `rbTryKeyExtract48CxxAbiCallSpec`. -/
@[expose] def rbTryKeyExtract48CxxAbiSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (cxx : CxxAbiIface onExit pl) (dqBuf dqKey : Dfrac)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec :=
  (rbTryKeyExtract48CxxAbiCallSpec cxx dqBuf dqKey treePtr keyPtr keyData t k
    physAvail slotsAvail).toAbiSpec

end -- public section

/-! ## 2. Pure & Spatial Zipper / Byte-Comparison Helpers -/

private theorem rbZipper_descend_left {α : Type}
    {zctx : List (RbPtrStep α)} {n : BitVec 64} {isB : Bool} {a : α}
    {l r : RbPtrTree α} {bh : Nat}
    (hcwf : (RbPtrTree.node n isB a l r).ColorWf)
    (hbh : (RbPtrTree.node n isB a l r).blackHeight? = some bh)
    (hz_cwf : RbZipperColorWf zctx)
    (hz_bh : RbZipperBh zctx bh)
    (hcompat : RbZipperCompat zctx isB) :
    ∃ bc, l.ColorWf ∧ l.blackHeight? = some bc ∧
      RbZipperColorWf (.left n isB a r :: zctx) ∧
      RbZipperBh (.left n isB a r :: zctx) bc ∧
      RbZipperCompat (.left n isB a r :: zctx) l.isBlackRoot := by
  obtain ⟨bc, hlBh, hrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hbh
  rcases hcwf with ⟨hred, hlCwf, hrCwf⟩
  refine ⟨bc, hlCwf, hlBh, ?_, ⟨hrBh, hbhEq ▸ hz_bh⟩, fun h => (hred h).1⟩
  cases zctx with
  | nil => exact ⟨hcompat, hrCwf⟩
  | cons s2 rest =>
    refine ⟨hrCwf, fun h => ⟨(hred h).2, ?_⟩, hz_cwf⟩
    cases hs2 : s2.isBlack with
    | true => rfl
    | false =>
      have hcontra := hcompat hs2
      dsimp only [RbPtrStep.isBlack] at h
      rw [h] at hcontra; exact absurd hcontra (by decide)

private theorem rbZipper_descend_right {α : Type}
    {zctx : List (RbPtrStep α)} {n : BitVec 64} {isB : Bool} {a : α}
    {l r : RbPtrTree α} {bh : Nat}
    (hcwf : (RbPtrTree.node n isB a l r).ColorWf)
    (hbh : (RbPtrTree.node n isB a l r).blackHeight? = some bh)
    (hz_cwf : RbZipperColorWf zctx)
    (hz_bh : RbZipperBh zctx bh)
    (hcompat : RbZipperCompat zctx isB) :
    ∃ bc, r.ColorWf ∧ r.blackHeight? = some bc ∧
      RbZipperColorWf (.right n isB a l :: zctx) ∧
      RbZipperBh (.right n isB a l :: zctx) bc ∧
      RbZipperCompat (.right n isB a l :: zctx) r.isBlackRoot := by
  obtain ⟨bc, hlBh, hrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hbh
  rcases hcwf with ⟨hred, hlCwf, hrCwf⟩
  refine ⟨bc, hrCwf, hrBh, ?_, ⟨hlBh, hbhEq ▸ hz_bh⟩, fun h => (hred h).2⟩
  cases zctx with
  | nil => exact ⟨hcompat, hlCwf⟩
  | cons s2 rest =>
    refine ⟨hlCwf, fun h => ⟨(hred h).1, ?_⟩, hz_cwf⟩
    cases hs2 : s2.isBlack with
    | true => rfl
    | false =>
      have hcontra := hcompat hs2
      dsimp only [RbPtrStep.isBlack] at h
      rw [h] at hcontra; exact absurd hcontra (by decide)

private theorem rbPlugZipper_empty_leftmostPtr_allLeft_cons {α : Type}
    (endNode p : BitVec 64) (b : Bool) (a : α) (r : RbPtrTree α)
    (rest : List (RbPtrStep α)) (hall : RbZipperAllLeft rest) :
    (rbPlugZipper (.left p b a r :: rest) .empty).leftmostPtr endNode = p := by
  rw [RbPtrTree.leftmostPtr_eq_head?, rbPlugZipper_toEntries_eq]
  change ((rbPlugEntries rest ([] ++ [(p, a)] ++ r.toEntries)).head?.map Prod.fst).getD endNode = p
  have h1 : [] ++ [(p, a)] ++ r.toEntries = (p, a) :: r.toEntries := rfl
  rw [h1, rbPlugEntries_allLeft_cons rest hall (p, a) r.toEntries]
  rfl

private theorem rbPlugZipper_right_allLeft_leftmostPtr {α : Type}
    (endNode p : BitVec 64) (b : Bool) (a : α) (l : RbPtrTree α)
    (rest : List (RbPtrStep α)) (hall : RbZipperAllLeft rest) :
    (rbPlugZipper (.right p b a l :: rest) .empty).leftmostPtr endNode =
      match l with
      | .empty => p
      | .node _ _ _ _ _ => l.leftmostPtr endNode := by
  rw [RbPtrTree.leftmostPtr_eq_head?, rbPlugZipper_toEntries_eq]
  change ((rbPlugEntries rest (l.toEntries ++ [(p, a)] ++ [])).head?.map Prod.fst).getD endNode = _
  cases l with
  | empty =>
    have h1 : ([] : List (BitVec 64 × α)) ++ [(p, a)] ++ [] = [(p, a)] := rfl
    rw [RbPtrTree.toEntries_empty, h1, rbPlugEntries_allLeft_cons rest hall (p, a) []]
    rfl
  | node ln lb la ll lr =>
    rw [RbPtrTree.leftmostPtr_eq_head?]
    cases hle : (RbPtrTree.node ln lb la ll lr).toEntries with
    | nil =>
      simp [RbPtrTree.toEntries_node] at hle
    | cons hd tl =>
      have h1 : (hd :: tl) ++ [(p, a)] ++ [] = hd :: (tl ++ [(p, a)] ++ []) := rfl
      rw [h1, rbPlugEntries_allLeft_cons rest hall hd _]
      rfl

private theorem rbPtrTreeOwn_leftmost_leftZero {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (par : BitVec 64) (t : RbPtrTree α), t ≠ .empty →
      RbPtrTreeOwn pay par t ⊢
        ptsTo (t.leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (ptsTo (t.leftmostPtr endNode) .full (leBytes64 0#64) -∗ RbPtrTreeOwn pay par t)
  | _, .empty, hne => absurd rfl hne
  | par, .node n b a .empty r, _ => by
    dsimp only [RbPtrTree.leftmostPtr, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    ipm enter as [[hL, hRest], hTR]
    ipm goal split left [hL]
    · ipm goal exact hL
    · ipm intro hL'
      ipm frame!
  | par, .node n b a (.node ln lb la ll lr) r, _ => by
    have ih := rbPtrTreeOwn_leftmost_leftZero pay endNode n (.node ln lb la ll lr)
      (by intro h; cases h)
    dsimp only [RbPtrTree.leftmostPtr]
    rw [rbPtrTreeOwn_node_eq]
    ipm enter as [hF, hTL, hTR]
    ipm have [hZero, hWand] consuming hTL by ih
    ipm goal split left [hZero]
    · ipm goal exact hZero
    · ipm intro hZero'
      ipm have hTL' consuming [hWand, hZero'] by (AtomSep.sepImp_mp _ _)
      ipm frame!

private theorem rbPtrZipperOwn_notAllLeft_leftZero {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)) (holePtr : BitVec 64),
      ¬ RbZipperAllLeft zctx →
      RbPtrZipperOwn pay endNode holePtr zctx ⊢
        ptsTo ((rbPlugZipper zctx .empty).leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (ptsTo ((rbPlugZipper zctx .empty).leftmostPtr endNode) .full (leBytes64 0#64) -∗
          RbPtrZipperOwn pay endNode holePtr zctx)
  | [], _, hnot => absurd trivial hnot
  | .left p b a r :: rest, holePtr, hnot => by
    have hnot' : ¬ RbZipperAllLeft rest := fun h => hnot h
    have hlm : (rbPlugZipper (.left p b a r :: rest) .empty).leftmostPtr endNode =
        (rbPlugZipper rest .empty).leftmostPtr endNode :=
      rbPlugZipper_leftmostPtr_not_allLeft rest endNode (.node p b a .empty r) .empty hnot'
    rw [hlm]
    dsimp only [RbPtrZipperOwn, RbPtrStep.nodePtr]
    have ih := rbPtrZipperOwn_notAllLeft_leftZero pay endNode rest p hnot'
    ipm enter as [hStep, hRest]
    ipm have [hZero, hWand] consuming hRest by ih
    ipm goal split left [hZero]
    · ipm goal exact hZero
    · ipm intro hZero'
      ipm have hRest' consuming [hWand, hZero'] by (AtomSep.sepImp_mp _ _)
      ipm frame!
  | .right p b a l :: rest, holePtr, _ => by
    by_cases hall : RbZipperAllLeft rest
    · rw [rbPlugZipper_right_allLeft_leftmostPtr endNode p b a l rest hall]
      cases l with
      | empty =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        ipm enter as [[[hL, hF], hTE], hRest]
        ipm goal split left [hL]
        · ipm goal exact hL
        · ipm intro hL'
          ipm frame!
      | node ln lb la ll lr =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn]
        have htl := rbPtrTreeOwn_leftmost_leftZero pay endNode p (.node ln lb la ll lr)
          (by intro h; cases h)
        ipm enter as [[hF, hTL], hRest]
        ipm have [hZero, hWand] consuming hTL by htl
        ipm goal split left [hZero]
        · ipm goal exact hZero
        · ipm intro hZero'
          ipm have hTL' consuming [hWand, hZero'] by (AtomSep.sepImp_mp _ _)
          ipm frame!
    · have hlm : (rbPlugZipper (.right p b a l :: rest) .empty).leftmostPtr endNode =
          (rbPlugZipper rest .empty).leftmostPtr endNode :=
        rbPlugZipper_leftmostPtr_not_allLeft rest endNode (.node p b a l .empty) .empty hall
      rw [hlm]
      dsimp only [RbPtrZipperOwn, RbPtrStep.nodePtr]
      have ih := rbPtrZipperOwn_notAllLeft_leftZero pay endNode rest p hall
      ipm enter as [hStep, hRest]
      ipm have [hZero, hWand] consuming hRest by ih
      ipm goal split left [hZero]
      · ipm goal exact hZero
      · ipm intro hZero'
        ipm have hRest' consuming [hWand, hZero'] by (AtomSep.sepImp_mp _ _)
        ipm frame!

private theorem rbInsertAtZipper_allPtrsNe {α : Type}
    {zctx : List (RbPtrStep α)} {endNode newNode : BitVec 64} {b : Bool} {a : α}
    (hOld : (rbPlugZipper zctx .empty).AllPtrsNe endNode)
    (hne : newNode ≠ endNode) :
    (rbInsertAtZipper zctx newNode b a).AllPtrsNe endNode := by
  have hmonoSub : ∀ (z' : List (RbPtrStep α)) (xs ys : List (BitVec 64 × α)),
      (∀ y, y ∈ xs → y ∈ ys) → ∀ y, y ∈ rbPlugEntries z' xs → y ∈ rbPlugEntries z' ys := by
    intro z'
    induction z' with
    | nil => intro _ _ hsub y hy; exact hsub y hy
    | cons s' rs' ih' =>
      intro xs ys hsub y hy
      cases s' with
      | left p pb pd r =>
        refine ih' _ _ (fun w hw => ?_) y hy
        simp only [List.mem_append, List.mem_singleton] at hw ⊢
        rcases hw with (h1 | rfl) | h2
        · exact Or.inl (Or.inl (hsub w h1))
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h2
      | right p pb pd l =>
        refine ih' _ _ (fun w hw => ?_) y hy
        simp only [List.mem_append, List.mem_singleton] at hw ⊢
        rcases hw with (h1 | rfl) | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (hsub w h2)
  have hmono : ∀ (x : BitVec 64 × α) (z' : List (RbPtrStep α)) (xs : List (BitVec 64 × α)),
      x ∈ xs → x ∈ rbPlugEntries z' xs := by
    intro x z'
    induction z' with
    | nil => intro _ hx; exact hx
    | cons s' rs' ih' =>
      intro xs hx
      cases s' <;> apply ih' <;> simp [hx]
  have hgen : ∀ (x : BitVec 64 × α) (z : List (RbPtrStep α)) (m : List (BitVec 64 × α)),
      x ∈ rbPlugEntries z m → x ∈ m ∨ x ∈ rbPlugEntries z [] := by
    intro x z
    induction z with
    | nil => intro m hm; exact Or.inl hm
    | cons s rs ih =>
      intro m hm
      cases s with
      | left p pb pd r =>
        rcases ih _ hm with hm' | hr
        · simp only [List.mem_append, List.mem_singleton] at hm'
          rcases hm' with (hm1 | rfl) | hr1
          · exact Or.inl hm1
          · exact Or.inr (hmono _ rs _ (by simp))
          · exact Or.inr (hmono _ rs _ (by simp [hr1]))
        · exact Or.inr (hmonoSub rs [] ([] ++ [(p, pd)] ++ r.toEntries) (fun _ h => by simp at h) x hr)
      | right p pb pd l =>
        rcases ih _ hm with hm' | hr
        · simp only [List.mem_append, List.mem_singleton] at hm'
          rcases hm' with (hl1 | rfl) | hm1
          · exact Or.inr (hmono _ rs _ (by simp [hl1]))
          · exact Or.inr (hmono _ rs _ (by simp))
          · exact Or.inl hm1
        · exact Or.inr (hmonoSub rs [] (l.toEntries ++ [(p, pd)] ++ []) (fun _ h => by simp at h) x hr)
  rw [RbPtrTree.allPtrsNe_iff_toEntries] at hOld ⊢
  intro e he
  unfold rbInsertAtZipper at he
  rw [rbPlugZipper_toEntries_eq] at he
  have hsub : (RbPtrTree.node newNode b a .empty .empty).toEntries = [(newNode, a)] := by
    simp [RbPtrTree.toEntries]
  rw [hsub] at he
  rcases hgen e zctx [(newNode, a)] he with hm | ho
  · simp only [List.mem_singleton] at hm
    rw [hm]; exact hne
  · rw [← RbPtrTree.toEntries_empty, ← rbPlugZipper_toEntries_eq] at ho
    exact hOld e ho

private theorem bv64_add_ofNat_add1 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
  bv_omega

private theorem bv64_sub1_ofNat {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
  omega

private theorem bv64_ofNat_eq_zero_iff {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · simp only [h, decide_false]
    refine beq_false_of_ne fun heq => h ?_
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact this

private theorem bv64_ofNat_ne_zero_iff {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n != 0#64) = decide (n ≠ 0) := by
  simp only [bne, bv64_ofNat_eq_zero_iff hlt]
  by_cases h : n = 0 <;> simp [h]

private theorem bv32_zext8_ult_iff (a b : BitVec 8) :
    ((a.zeroExtend 32).ult (b.zeroExtend 32)) = decide (a < b) := by
  change decide ((a.setWidth 32).toNat < (b.setWidth 32).toNat) = decide (a.toNat < b.toNat)
  have ha : a.toNat < 2 ^ 32 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv32_trunc64_zext8_ult_iff (a b : BitVec 8) :
    (((a.zeroExtend 64).truncate 32).ult ((b.zeroExtend 64).truncate 32)) = decide (a < b) := by
  change decide (((a.setWidth 64).setWidth 32).toNat < ((b.setWidth 64).setWidth 32).toNat) =
    decide (a.toNat < b.toNat)
  have ha32 : a.toNat < 2 ^ 32 := Nat.lt_trans a.isLt (by decide)
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha32, Nat.mod_eq_of_lt hb32]

private theorem bv64_ult_one_iff {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).ult 1#64 = decide (n = 0) := by
  change decide ((BitVec.ofNat 64 n).toNat < (1#64).toNat) = decide (n = 0)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  by_cases h : n = 0 <;> simp [h] <;> omega

private theorem bv64_ofNat_add1 {n : Nat} (hlt : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]

/-! ## 3. ProofLib V5 (`MidProg`) Program Setup, Veneer Transport, & External Callees -/

private def ins48Prog : MidProg :=
  MidProg.add MidProg.empty 2 { fn := rbTryKeyExtract48_l2, cc := 0 }

private def ins48SymAddr (pl : LinkPlacement) (entry : BitVec 64) (balSym : String) :
    SymId → BitVec 64
  | 0 => pl.symAddr "_Znwm"
  | 1 => pl.symAddr balSym
  | _ => entry

private def ins48StackOf (newStack : Nat) : SymId → Nat
  | 0 => newStack
  | 1 => 0
  | _ => 64 + newStack

private def ins48NewV4Spec (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun xs =>
      match xs with
      | [sz] => ⌜sz = 48#64⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ ys =>
      match ys with
      | [p] =>
          ⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 48 ≤ 2 ^ 64⌝ ∗
          ptsToUninit p 48 ∗
          nodeBlock p 48 ∗
          allocPost
      | _ => ⌜False⌝)

private def ins48BalV4Spec (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (endNode : BitVec 64) (k : List (BitVec 8))
    (xz : BitVec 64 × List (RbPtrStep (List (BitVec 8) × Unit))) : V4CallSpec SepProp :=
  let xPtr := xz.1
  let zctx := xz.2
  let pay := rbNodePay48 nodeBlock dqBuf
  let refTree := rbInsertAtZipper zctx xPtr false (k, ())
  mkV4GprSpec 2 2 0
    (fun xs =>
      match xs with
      | [rootArg, xArg] =>
          ⌜rootArg = refTree.rootPtr ∧
            xArg = xPtr ∧
            RbEndNodeWf endNode ∧
            RbZipperColorWf zctx ∧
            RbZipperBh zctx 0 ∧
            refTree.AllPtrsNe endNode⌝ ∗
          ptsTo endNode .full (leBytes64 refTree.rootPtr) ∗
          RbPtrZipperOwn pay endNode xPtr zctx ∗
          ptsTo xPtr .full (leBytes64 0#64) ∗
          ptsTo (xPtr + 8#64) .full (leBytes64 0#64) ∗
          ptsTo (xPtr + 16#64) .full (leBytes64 (rbZipperPar endNode zctx)) ∗
          ptsToUninit (xPtr + 24#64) 1 ∗
          RbNodePay pay xPtr (k, ())
      | _ => ⌜False⌝)
    (fun _ _ => RbBalPost pay endNode refTree)

private def ins48Ext (pl : LinkPlacement) (entry : BitVec 64) (balSym : String)
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (allocPre allocPost : SepProp) (endNode : BitVec 64) (k : List (BitVec 8))
    (isAbsent : Bool) : Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (ins48SymAddr pl entry balSym) rbTryKeyExtract48_ccTable
  if isAbsent then
    let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1
      (ins48NewV4Spec nodeBlock allocPre allocPost)
    e1.withCallFam 1 2 (ins48BalV4Spec nodeBlock dqBuf endNode k)
  else
    e0

private theorem ins48Ext_symAddr (pl : LinkPlacement) (entry : BitVec 64) (balSym : String)
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (allocPre allocPost : SepProp) (endNode : BitVec 64) (k : List (BitVec 8))
    (isAbsent : Bool) :
    (ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost endNode k isAbsent).symAddr =
      ins48SymAddr pl entry balSym := by
  cases isAbsent <;> rfl

private theorem ins48Ext_callConvs (pl : LinkPlacement) (entry : BitVec 64) (balSym : String)
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (allocPre allocPost : SepProp) (endNode : BitVec 64) (k : List (BitVec 8))
    (isAbsent : Bool) :
    (ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost endNode k isAbsent).callConvs =
      rbTryKeyExtract48_ccTable := by
  cases isAbsent <;> rfl

private theorem ins48_cc0 :
    rbTryKeyExtract48_ccTable.lookup 0 = some (aapcs64CallConv 4 2 0 0 false) := by
  decide

private theorem ins48_cc1 :
    rbTryKeyExtract48_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by
  decide

private theorem ins48_cc2 :
    rbTryKeyExtract48_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by
  decide

private theorem ins48_cc_eq :
    rbTryKeyExtract48_cc = aapcs64CallConv 4 2 0 0 false := by
  decide

private theorem ins48_frame_eq :
    rbTryKeyExtract48_hints.frameSize = 64 := rfl

private theorem ins48Ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (allocPre allocPost : SepProp) (endNode : BitVec 64) (k : List (BitVec 8))
    (newStack : Nat) (isAbsent : Bool)
    (hNew : isAbsent = true → ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack))
    (hBal : isAbsent = true → ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock dqBuf)
          endNode xPtr (k, ()) .empty .empty zctx 0)) :
    Arm64ExtSound onExit ctx
      (ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost endNode k isAbsent)
      (ins48StackOf newStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (ins48SymAddr pl entry balSym) rbTryKeyExtract48_ccTable)
      (ins48StackOf newStack) .sysv :=
    arm64ExtSound_empty (ins48SymAddr pl entry balSym) rbTryKeyExtract48_ccTable
      (ins48StackOf newStack)
  cases isAbsent with
  | false =>
    simpa [ins48Ext] using h0
  | true =>
    dsimp only [ins48Ext, ↓reduceIte]
    have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
          (ins48NewV4Spec nodeBlock allocPre allocPost)) := by
      refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ (abiCallOk_of_fnSpecAt (hNew rfl))
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, ins48NewV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, RegLoc.read, List.map, matchGprList, rbTreeNewNodeCallSpec,
          CallSpec.toAbiSpec, CallSpec.fn1, CallSpec.a64, abiValToValExact]
        exact Entails.rfl
      · intro _ rb' _
        dsimp only [V4CallSpec.toCallSpec, ins48NewV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, CallSig.readRets, RegLoc.read, List.map, matchGprList,
          rbTreeNewNodeCallSpec, CallSpec.toAbiSpec, CallSpec.fn1, CallSpec.a64, abiValToValExact]
        exact Entails.rfl
    have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
      (spec := ins48NewV4Spec nodeBlock allocPre allocPost)
      ins48_cc1
      (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
      hNewFn
    have hBalFn : ∀ xz : BitVec 64 × List (RbPtrStep (List (BitVec 8) × Unit)),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (V4CallSpec.toCallSpec (CallSig.c 2 0 0 .sysv)
            (ins48BalV4Spec nodeBlock dqBuf endNode k xz)) := by
      intro ⟨xPtr, zctx⟩
      have hBalAbi := abiCallOk_of_fnSpecAt (hBal rfl xPtr zctx)
      refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hBalAbi
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, ins48BalV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, RegLoc.read, List.map, matchGprList, rbTreeBalanceCallSpec,
          CallSpec.toAbiSpec, CallSpec.fn2_void, CallSpec.a64, abiValToValExact,
          rbInsertAtZipper, RbPtrTree.rootPtr, RbPtrTree.isBlackRoot, RbPtrTree.ColorWf,
          RbPtrTree.blackHeight?, RbPtrTreeOwn]
        refine pure_sepConj_elim_left fun ⟨hroot, hx, hend, hzc, hzb, hall⟩ => ?_
        refine Entails.trans ?_
          (pure_sepConj_intro_left ⟨hroot, hx, hend, rfl, rfl, trivial, trivial, rfl, rfl,
            hzc, hzb, hall⟩ Entails.rfl)
        sep_perm
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, ins48BalV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, CallSig.readRets, RegLoc.read, List.map, matchGprList,
          rbTreeBalanceCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, CallSpec.a64,
          abiValToValExact, rbInsertAtZipper]
        exact Entails.rfl
    exact arm64ExtSound_withCallFam h1 (sym := 1) (ccId := 2)
      (specFam := ins48BalV4Spec nodeBlock dqBuf endNode k)
      ins48_cc2
      (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 0 .sysv (by omega) (by omega))
      hBalFn

private theorem rbTryKeyExtract48LiveVeneers_transport {real : CodeAtom}
    {pl : LinkPlacement} {balSym : String}
    (hMatch : isRbTryKeyExtract48Atom real balSym = true) :
    RbTryKeyExtract48LiveVeneersLoaded real pl ⊢
      AtomVeneersLoaded rbTryKeyExtract48CanonAtom
        (pullPlacement0 pl (rbTreeIdMap1 canonRbTryKeyExtract48Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract48Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  have hid : real.id = rbTreeIdMap1 canonRbTryKeyExtract48Id real.id
      rbTryKeyExtract48CanonAtom.id := by
    simp [rbTreeIdMap1, rbTryKeyExtract48CanonAtom, canonRbTryKeyExtract48Id]
  have hget := @RbTryKeyExtract48LiveVeneersLoaded.get real pl
  unfold AtomVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, hven⟩
  have hOff : r.offset = 0x11c ∨ r.offset = 0x150 := by
    dsimp only [rbTryKeyExtract48CanonAtom] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract48Id real.id
  let symMap := rbTreeBalanceSymMap balSym
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hmem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hkind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x11c ∨
      (remapReloc0 idMap symMap r).offset = 0x150 := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    have h0 : (remapReloc0 idMap symMap r).offset = r.offset := by
      simp [remapReloc0, remapReloc0For]
    rw [h0]
    dsimp only [pullPlacement0] at hven
    rwa [hid]
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hres]
  ipm goal apply by (hget hmem' hkind' hOff' hven')
  ipm goal exact hV

private theorem ins48_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (envCtx : Arm64EnvCtx) (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      rbTryKeyExtract48_ccTable.lookup cId = some c →
      callConvToCallSig? c (ins48StackOf newStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (ins48SymAddr pl (pl.atomAddr real.id) balSym s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 4 2 0 0 false) (64 + newStack) .sysv rbTryKeyExtract48_l2 := by
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract48Id real.id
  let symMap := rbTreeBalanceSymMap balSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded rbTryKeyExtract48CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_rbTryKeyExtract48_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded rbTryKeyExtract48CanonAtom pl' :=
    Entails.trans hVen (rbTryKeyExtract48LiveVeneers_transport hMatch)
  have hEntry : pl'.atomAddr rbTryKeyExtract48CanonAtom.id = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, idMap, rbTreeIdMap1, rbTryKeyExtract48CanonAtom, canonRbTryKeyExtract48Id]
  have hNewSym : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap, rbTreeBalanceAfterInsertSym]
  have hBalSym : pl'.symAddr rbTreeBalanceAfterInsertSym = pl.symAddr balSym := by
    simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap]
  have hBalWeak : pl'.undefWeak rbTreeBalanceAfterInsertSym = pl.undefWeak balSym := by
    simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap]
  have hLowerWith := rbTryKeyExtract48_lowerSoundWith onExit pl' ctx envCtx
    newStack (fun d => ins48StackOf newStack d.sym) hCode' hVen'
    (by
      intro d hd
      dsimp only [rbTryKeyExtract48_hints] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [ins48StackOf])
    (by
      intro desc calleeCc sig spec hd hLookup hSig hCall
      dsimp only [rbTryKeyExtract48_hints] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hFn := hEnvCalls 0 1 calleeCc sig spec hLookup hSig hCall
        simpa [ins48SymAddr, LinkPlacement.resolveTarget, hNewSym] using hFn
      · refine ⟨?_, ?_⟩
        · change pl'.undefWeak rbTreeBalanceAfterInsertSym = false
          rw [hBalWeak, hBalDef]
        · have hFn := hEnvCalls 1 2 calleeCc sig spec hLookup hSig hCall
          change ctx ⊢ FnSpecAt onExit (pl'.symAddr rbTreeBalanceAfterInsertSym + 0#64) _
          rw [BitVec.add_zero, hBalSym]
          exact hFn)
  have hLo := hLowerWith.forget
  simpa only [hEntry, ins48_cc_eq, ins48_frame_eq] using hLo

/-! ## 4. Core `MidProg` Proofs: Byte-Comparison Loops, Insertion, & BST Descent -/

/-- Inner byte-comparison loop 1 (Blocks 6–10): evaluates `lexLtBytes (k.drop i) (curKey.drop i)`
    and branches to Block 2 (go left) if `true`, or Block 11 (compare `curKey < k`) if `false`. -/
private theorem blk6_loop_wp (mc : MidBlockCtx arm64V4Arch .erased)
    (hfn : mc.fn = rbTryKeyExtract48_l2)
    (treePtr keyPtr nodeData cur keyData keyLenM1 keyNonEmpty : BitVec 64)
    (dqBuf : Dfrac) (k curKey : List (BitVec 8)) (b : Bool) (R : SepProp)
    (hkLen : k.length < 2 ^ 64) (hnLen : curKey.length < 2 ^ 64)
    (hTrue : b = true →
      (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R) ⊢
      mc.wpBlk 2 [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 cur,
                  .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                  .int .w64 keyLenM1, .int .w64 keyNonEmpty])
    (hFalse : b = false →
      (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R) ⊢
      mc.wpBlk 11 [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 nodeData, .int .w64 cur,
                   .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                   .int .w64 keyLenM1, .int .w64 keyNonEmpty,
                   .int .w64 (BitVec.ofNat 64 curKey.length)]) :
    ∀ (rem i : Nat),
      i < k.length → i < curKey.length → k.length - i ≤ rem →
      lexLtBytes (k.drop i) (curKey.drop i) = b →
      (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R) ⊢
      mc.wpBlk 6 [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 nodeData, .int .w64 cur,
                  .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                  .int .w64 keyLenM1, .int .w64 keyNonEmpty,
                  .int .w64 (BitVec.ofNat 64 curKey.length),
                  .int .w64 (keyData + BitVec.ofNat 64 i),
                  .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
                  .int .w64 (BitVec.ofNat 64 (k.length - 1 - i)),
                  .int .w64 (nodeData + BitVec.ofNat 64 i)] := by
  intro rem
  induction rem with
  | zero => intro i hik _ hle _; omega
  | succ rem ih =>
    intro i hik hin hle hb
    rcases mc with ⟨prog, ext, cfg, onExit, fn, ab, post, tailPost⟩
    dsimp only at hfn; subst hfn
    dsimp only [MidBlockCtx.wpBlk] at hTrue hFalse ih ⊢
    prog_steps_block
    rw [bv32_zext8_ult_iff]
    by_cases hlt1 : k[i] < curKey[i]
    · simp only [hlt1, decide_true, ↓reduceIte]
      exact hTrue (hb.symm.trans (lexLtBytes_drop_lt hik hin hlt1))
    · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [bv32_trunc64_zext8_ult_iff]
      by_cases hlt2 : curKey[i] < k[i]
      · simp only [hlt2, decide_true, ↓reduceIte]
        exact hFalse (hb.symm.trans (lexLtBytes_drop_gt hik hin hlt2))
      · simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hEqByte : k[i] = curKey[i] := BitVec.eq_of_toNat_eq (by
          have h1 : ¬ k[i].toNat < curKey[i].toNat := hlt1
          have h2 : ¬ curKey[i].toNat < k[i].toNat := hlt2
          omega)
        have hbNext : lexLtBytes (k.drop (i + 1)) (curKey.drop (i + 1)) = b := by
          rw [← lexLtBytes_drop_eq hik hin hEqByte, hb]
        prog_steps_block
        rw [bv64_ofNat_eq_zero_iff (by omega : k.length - 1 - i < 2 ^ 64),
            bv64_ofNat_eq_zero_iff (by omega : curKey.length - 1 - i < 2 ^ 64)]
        by_cases hkDone : k.length - 1 - i = 0
        · simp only [hkDone, decide_true, ↓reduceIte]
          have hbDone : b = decide (i + 1 < curKey.length) := by
            rw [← hbNext, lexLtBytes_drop_left_done (by omega)]
          prog_steps_block
          by_cases hnDone : curKey.length - 1 - i = 0
          · simp only [hnDone, decide_true, ↓reduceIte]
            have hbf : b = false := by rw [hbDone]; exact decide_eq_false (by omega)
            exact hFalse hbf
          · simp only [hnDone, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hbt : b = true := by rw [hbDone]; exact decide_eq_true (by omega)
            exact hTrue hbt
        · simp only [hkDone, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          rw [bv64_ofNat_ne_zero_iff (by omega : curKey.length - 1 - i < 2 ^ 64)]
          by_cases hnDone : curKey.length - 1 - i = 0
          · simp only [hnDone, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
              decide_true]
            prog_steps_block
            have hbf : b = false := by
              rw [← hbNext, lexLtBytes_drop_right_done (by omega)]
            exact hFalse hbf
          · simp only [hnDone, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            rw [bv64_sub1_ofNat (by omega) (by omega : curKey.length - 1 - i < 2 ^ 64),
                bv64_sub1_ofNat (by omega) (by omega : k.length - 1 - i < 2 ^ 64),
                bv64_add_ofNat_add1 keyData i, bv64_add_ofNat_add1 nodeData i]
            have hnSub : curKey.length - 1 - i - 1 = curKey.length - 1 - (i + 1) := by omega
            have hkSub : k.length - 1 - i - 1 = k.length - 1 - (i + 1) := by omega
            rw [hnSub, hkSub]
            exact ih (i + 1) (by omega) (by omega) (by omega) hbNext

/-- Inner byte-comparison loop 2 (Blocks 14–18): evaluates `lexLtBytes (curKey.drop i) (k.drop i)`
    and branches to Block 19 (go right) if `true`, or Block 21 (found existing) if `false`. -/
private theorem blk14_loop_wp (mc : MidBlockCtx arm64V4Arch .erased)
    (hfn : mc.fn = rbTryKeyExtract48_l2)
    (treePtr keyPtr nodeData cur keyData keyLenM1 keyNonEmpty : BitVec 64)
    (dqBuf : Dfrac) (k curKey : List (BitVec 8)) (b : Bool) (R : SepProp)
    (hkLen : k.length < 2 ^ 64) (hnLen : curKey.length < 2 ^ 64)
    (hTrue : b = true →
      (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R) ⊢
      mc.wpBlk 19 [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 cur,
                   .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                   .int .w64 keyLenM1, .int .w64 keyNonEmpty])
    (hFalse : b = false →
      (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R) ⊢
      mc.wpBlk 21 [.int .w64 cur]) :
    ∀ (rem i : Nat),
      i < k.length → i < curKey.length → curKey.length - i ≤ rem →
      lexLtBytes (curKey.drop i) (k.drop i) = b →
      (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R) ⊢
      mc.wpBlk 14 [.int .w64 treePtr, .int .w64 keyPtr,
                   .int .w64 (nodeData + BitVec.ofNat 64 i), .int .w64 cur,
                   .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                   .int .w64 keyLenM1, .int .w64 keyNonEmpty,
                   .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
                   .int .w64 (BitVec.ofNat 64 (k.length - 1 - i)),
                   .int .w64 (keyData + BitVec.ofNat 64 i)] := by
  intro rem
  induction rem with
  | zero => intro i _ hin hle _; omega
  | succ rem ih =>
    intro i hik hin hle hb
    rcases mc with ⟨prog, ext, cfg, onExit, fn, ab, post, tailPost⟩
    dsimp only at hfn; subst hfn
    dsimp only [MidBlockCtx.wpBlk] at hTrue hFalse ih ⊢
    prog_steps_block
    rw [bv32_zext8_ult_iff]
    by_cases hlt1 : curKey[i] < k[i]
    · simp only [hlt1, decide_true, ↓reduceIte]
      exact hTrue (hb.symm.trans (lexLtBytes_drop_lt hin hik hlt1))
    · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [bv32_trunc64_zext8_ult_iff]
      by_cases hlt2 : k[i] < curKey[i]
      · simp only [hlt2, decide_true, ↓reduceIte]
        exact hFalse (hb.symm.trans (lexLtBytes_drop_gt hin hik hlt2))
      · simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hEqByte : curKey[i] = k[i] := BitVec.eq_of_toNat_eq (by
          have h1 : ¬ curKey[i].toNat < k[i].toNat := hlt1
          have h2 : ¬ k[i].toNat < curKey[i].toNat := hlt2
          omega)
        have hbNext : lexLtBytes (curKey.drop (i + 1)) (k.drop (i + 1)) = b := by
          rw [← lexLtBytes_drop_eq hin hik hEqByte, hb]
        prog_steps_block
        rw [bv64_ofNat_eq_zero_iff (by omega : curKey.length - 1 - i < 2 ^ 64),
            bv64_ofNat_eq_zero_iff (by omega : k.length - 1 - i < 2 ^ 64)]
        by_cases hnDone : curKey.length - 1 - i = 0
        · simp only [hnDone, decide_true, ↓reduceIte]
          have hbDone : b = decide (i + 1 < k.length) := by
            rw [← hbNext, lexLtBytes_drop_left_done (by omega)]
          prog_steps_block
          by_cases hkDone : k.length - 1 - i = 0
          · simp only [hkDone, decide_true, ↓reduceIte]
            have hbf : b = false := by rw [hbDone]; exact decide_eq_false (by omega)
            exact hFalse hbf
          · simp only [hkDone, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hbt : b = true := by rw [hbDone]; exact decide_eq_true (by omega)
            exact hTrue hbt
        · simp only [hnDone, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          rw [bv64_ofNat_ne_zero_iff (by omega : k.length - 1 - i < 2 ^ 64)]
          by_cases hkDone : k.length - 1 - i = 0
          · simp only [hkDone, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
              decide_true]
            prog_steps_block
            have hbf : b = false := by
              rw [← hbNext, lexLtBytes_drop_right_done (by omega)]
            exact hFalse hbf
          · simp only [hkDone, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            rw [bv64_sub1_ofNat (by omega) (by omega : curKey.length - 1 - i < 2 ^ 64),
                bv64_sub1_ofNat (by omega) (by omega : k.length - 1 - i < 2 ^ 64),
                bv64_add_ofNat_add1 nodeData i, bv64_add_ofNat_add1 keyData i]
            have hnSub : curKey.length - 1 - i - 1 = curKey.length - 1 - (i + 1) := by omega
            have hkSub : k.length - 1 - i - 1 = k.length - 1 - (i + 1) := by omega
            rw [hnSub, hkSub]
            exact ih (i + 1) (by omega) (by omega) (by omega) hbNext

/-- Address of the 8-byte child pointer slot (either `endNode` for an empty tree, `p + 0` for a
    `.left` step, or `p + 8` for a `.right` step) where a newly allocated leaf is linked. -/
private def rbZipperSlotPtr {α : Type} (endNode : BitVec 64) : List (RbPtrStep α) → BitVec 64
  | [] => endNode
  | .left p _ _ _ :: _ => p
  | .right p _ _ _ :: _ => p + 8#64

private theorem rbZipper_allLeft_slot_eq_leftmost {α : Type} (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)), RbZipperAllLeft zctx →
      (rbPlugZipper zctx .empty).leftmostPtr endNode = rbZipperSlotPtr endNode zctx
  | [], _ => rfl
  | .left p b a r :: rest, hall =>
    rbPlugZipper_empty_leftmostPtr_allLeft_cons endNode p b a r rest hall
  | .right _ _ _ _ :: _, hall => False.elim hall

private theorem rbZipper_focus_slot {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)),
      (ptsTo endNode .full (leBytes64 (rbPlugZipper zctx .empty).rootPtr) ∗
       RbPtrZipperOwn pay endNode 0#64 zctx) ⊢
        ptsTo (rbZipperSlotPtr endNode zctx) .full (leBytes64 0#64) ∗
        (∀ₛ newNode : BitVec 64,
          ptsTo (rbZipperSlotPtr endNode zctx) .full (leBytes64 newNode) -∗
          (ptsTo endNode .full (leBytes64 (rbZipperRootPtr newNode zctx)) ∗
           RbPtrZipperOwn pay endNode newNode zctx))
  | [] => by
    dsimp only [rbZipperSlotPtr, rbPlugZipper, RbPtrTree.rootPtr, RbPtrZipperOwn, rbZipperRootPtr]
    ipm enter as [hEnd, _]
    ipm goal split left [hEnd]
    · ipm goal exact hEnd
    · ipm intro pure newNode, hEnd'
      ipm frame!
  | .left p b a r :: rest => by
    rw [rbPlugZipper_rootPtr, RbPtrTree.rootPtr_empty]
    dsimp only [rbZipperSlotPtr, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
    ipm enter as [hEnd, [[[hL, hRestF], hR], hRestZ]]
    ipm goal split left [hL]
    · ipm goal exact hL
    · ipm intro pure newNode, hL'
      dsimp only [rbZipperRootPtr, RbPtrStep.nodePtr]
      ipm frame!
  | .right p b a l :: rest => by
    rw [rbPlugZipper_rootPtr, RbPtrTree.rootPtr_empty]
    dsimp only [rbZipperSlotPtr, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
    ipm enter as [hEnd, [[[hL, [hR, hRestF]], hTL], hRestZ]]
    ipm goal split left [hR]
    · ipm goal exact hR
    · ipm intro pure newNode, hR'
      dsimp only [rbZipperRootPtr, RbPtrStep.nodePtr]
      ipm frame!

private theorem ptsToUninit_split_node48 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 16 ∗
       ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 1 ∗
       ptsToUninit (p + 25#64) 7 ∗
       ptsToUninit (p + 32#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 32) (by omega)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by omega)
  have h3 := ptsToUninit_add (addr := p + 24#64) (m := 1) (n := 23) (by omega)
  have h4 := ptsToUninit_add (addr := p + 25#64) (m := 7) (n := 16) (by omega)
  have ha1 : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
  have ha2 : p + 24#64 + 1#64 = p + 25#64 := by bv_omega
  have ha3 : p + 25#64 + 7#64 = p + 32#64 := by bv_omega
  rw [ha1] at h2
  rw [ha2] at h3
  rw [ha3] at h4
  change ptsToUninit p (16 + 32) = _
  rw [h1]
  change (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) (8 + 24)) = _
  rw [h2]
  change (ptsToUninit p 16 ∗ (ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) (1 + 23))) = _
  rw [h3]
  change (ptsToUninit p 16 ∗ (ptsToUninit (p + 16#64) 8 ∗
    (ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) (7 + 16)))) = _
  rw [h4]

private theorem ptsTo_zero128_split64 (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128) =
      (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 0#64)) := by
  have hbytes : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  rw [hbytes]
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by show 8 + 8 ≤ 2 ^ 64; omega)
  simpa using h

private theorem cxxRbPtrTreeAt_rbInv {α : Type} (pay : BitVec 64 → α → SepProp)
    (treePtr : BitVec 64) (t : RbPtrTree α) :
    CxxRbPtrTreeAt pay treePtr t ⊢ CxxRbPtrTreeAt pay treePtr t ∗ ⌜t.RbInv⌝ := by
  unfold CxxRbPtrTreeAt
  ipm enter as [hHdr, hOwn, pure hP]
  rcases hP with ⟨hInv, hEnd⟩
  ipm goal split right []
  · ipm frame!
  · ipm goal pure; exact hInv

/-- Shared Block 25–26 suffix after linking `newNode` and updating `__begin_node_`:
    calls `__tree_balance_after_insert`, increments `__size_`, and returns `(newNode, 1#64)`. -/
private theorem blk25_balance_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp) (treePtr keyPtr keyData newNode : BitVec 64)
    (zctx : List (RbPtrStep (List (BitVec 8) × Unit))) (k : List (BitVec 8))
    (ab : AllocaId → BitVec 64)
    (htreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hendWf : RbEndNodeWf (treePtr + 8#64))
    (hsort : RbPtrTreeSorted (rbPlugZipper zctx .empty))
    (hbnd : RbZipperBounds zctx k)
    (hszLt : (rbPlugZipper zctx .empty).size + 1 < 2 ^ 64)
    (hzc : RbZipperColorWf zctx)
    (hzb : RbZipperBh zctx 0)
    (hAllNeOld : (rbPlugZipper zctx .empty).AllPtrsNe (treePtr + 8#64))
    (hLookupNone : rbLookupKey k (rbPlugZipper zctx .empty).toEntries = none) :
    let t := rbPlugZipper zctx .empty
    let pay := rbNodePay48 nodeBlock dqBuf
    let refTree := rbInsertAtZipper zctx newNode false (k, ())
    let ext := ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost (treePtr + 8#64) k true
    let post : List Val → SepProp := fun rets =>
      match rets with
      | [.int .w64 r0, .int .w64 r1] =>
          ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
            ⌜RbTryKeyExtract48Post t t' k r0 r1⌝ ∗
            CxxRbPtrTreeAt pay treePtr t' ∗
            CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
            (if (rbLookupKey k t.toEntries).isNone then allocPost
             else ptsTo keyData dqBuf k ∗ allocPre)
      | _ => ⌜False⌝
    let mc : MidBlockCtx arm64V4Arch .erased := {
      prog := ins48Prog, ext := ext, cfg := { tlsBase := 0#64 },
      onExit := fun o _ => onExit o, fn := rbTryKeyExtract48_l2, ab := ab, post := post
    }
    (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
     RbPtrZipperOwn pay (treePtr + 8#64) newNode zctx ∗
     ptsTo newNode .full (leBytes64 0#64) ∗
     ptsTo (newNode + 8#64) .full (leBytes64 0#64) ∗
     ptsTo (newNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
     ptsToUninit (newNode + 24#64) 1 ∗
     RbNodePay pay newNode (k, ()) ∗
     CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
     allocPost) ⊢
    mc.wpBlk 25 [.int .w64 treePtr, .int .w64 newNode] := by
  intro t pay refTree ext post mc
  refine entails_ptsTo_full_ne (p1 := newNode) (p2 := treePtr + 8#64)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 refTree.rootPtr) (by simp) (by simp)
    (by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo newNode .full (leBytes64 0#64) ∗
             ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr)) ∗ _)
        (sepConj_elim_left _ _))
    fun hNewNeEnd => ?_
  have hAllNeRef : refTree.AllPtrsNe (treePtr + 8#64) :=
    rbInsertAtZipper_allPtrsNe hAllNeOld hNewNeEnd
  have hRefSz : refTree.size = t.size + 1 := rbInsertAtZipper_size zctx newNode false (k, ())
  dsimp only [mc, MidBlockCtx.wpBlk]
  prog_steps_block
  have hBalCall : ext.calls 1 2 (ins48BalV4Spec nodeBlock dqBuf (treePtr + 8#64) k (newNode, zctx)) := by
    dsimp only [ext, ins48Ext, ↓reduceIte]
    exact Arm64EnvCtx.withCallFam_self _ 1 2 _ (newNode, zctx)
  prog_ext_call! hBalCall => _
  prog_steps_block
  prog_steps_block
  rw [bv64_ofNat_add1 hszLt, ← hRefSz]
  dsimp only [Val.encodeLE, Val.as64, post]
  have hRefSzLt : refTree.size < 2 ^ 64 := hRefSz ▸ hszLt
  have hJoin := cxxRbPtrTreeAt_of_rbBalPost pay treePtr refTree htreePtr hRefSzLt
  have hSortRef : RbPtrTreeSorted refTree :=
    rbInsertAtZipper_sorted hsort hbnd
  have hLookupSelf : rbLookupKey k refTree.toEntries = some (newNode, ()) :=
    rbInsertAtZipper_lookup_self hsort hbnd
  change _ ⊢ _
  refine Entails.trans (by
    change (ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 refTree.size)) ∗
            RbBalPost pay (treePtr + 8#64) refTree ∗
            ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
            CxxSliceHdrAt keyPtr dqKey keyData k.length ∗ allocPost) ⊢ _
    sep_perm :
    _ ⊢ (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 refTree.size)) ∗
         RbBalPost pay (treePtr + 8#64) refTree) ∗
        (CxxSliceHdrAt keyPtr dqKey keyData k.length ∗ allocPost)) ?_
  refine Entails.trans (sepConj_mono_left _ hJoin) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun t' => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜t'.toEntries = refTree.toEntries⌝ ∗
        (CxxRbPtrTreeAt pay treePtr t' ∗ CxxSliceHdrAt keyPtr dqKey keyData k.length ∗ allocPost)) ?_
  refine pure_sepConj_elim_left fun hEntEq => ?_
  refine Entails.trans (sepConj_mono_left _ (cxxRbPtrTreeAt_rbInv pay treePtr t')) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜t'.RbInv⌝ ∗
        (CxxRbPtrTreeAt pay treePtr t' ∗ CxxSliceHdrAt keyPtr dqKey keyData k.length ∗ allocPost)) ?_
  refine pure_sepConj_elim_left fun hInv' => ?_
  refine Entails.trans ?_ (sepExists_intro _ t')
  refine pure_sepConj_intro_left ?_ ?_
  · dsimp only [RbTryKeyExtract48Post]
    rw [hLookupNone]
    exact ⟨hInv', rbPtrTreeSorted_of_toEntries_eq hEntEq hSortRef,
      (size_of_toEntries_eq hEntEq).trans hRefSz, rfl,
      (rbLookupKey_of_toEntries_eq k hEntEq).trans hLookupSelf,
      fun k' hne => (rbLookupKey_of_toEntries_eq k' hEntEq).trans
        (rbInsertAtZipper_lookup_ne zctx newNode false k k' () (Ne.symm hne))⟩
  · have hNone : (rbLookupKey k t.toEntries).isNone = true := by
      dsimp only [t]; rw [hLookupNone]; rfl
    simp only [hNone, ↓reduceIte]
    exact Entails.rfl

/-- Block 23–26 insertion helper: allocates a 48-byte node via `_Znwm(48)`, copies the 16-byte key
    slice header, links the node into `rbZipperSlotPtr`, updates `__begin_node_` when inserting
    as the leftmost node, rebalances via `__tree_balance_after_insert`, increments `__size_`, and
    returns `(newNode, 1#64)`. -/
private theorem blk23_insert_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp) (treePtr keyPtr keyData : BitVec 64)
    (zctx : List (RbPtrStep (List (BitVec 8) × Unit))) (k : List (BitVec 8))
    (ab : AllocaId → BitVec 64)
    (htreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hendWf : RbEndNodeWf (treePtr + 8#64))
    (hsort : RbPtrTreeSorted (rbPlugZipper zctx .empty))
    (hbnd : RbZipperBounds zctx k)
    (hszLt : (rbPlugZipper zctx .empty).size + 1 < 2 ^ 64)
    (hzc : RbZipperColorWf zctx)
    (hzb : RbZipperBh zctx 0)
    (hAllNeOld : (rbPlugZipper zctx .empty).AllPtrsNe (treePtr + 8#64))
    (hKeyDataWrap : keyData.toNat + k.length ≤ 2 ^ 64) :
    let t := rbPlugZipper zctx .empty
    let pay := rbNodePay48 nodeBlock dqBuf
    let ext := ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost (treePtr + 8#64) k true
    let post : List Val → SepProp := fun rets =>
      match rets with
      | [.int .w64 r0, .int .w64 r1] =>
          ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
            ⌜RbTryKeyExtract48Post t t' k r0 r1⌝ ∗
            CxxRbPtrTreeAt pay treePtr t' ∗
            CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
            (if (rbLookupKey k t.toEntries).isNone then allocPost
             else ptsTo keyData dqBuf k ∗ allocPre)
      | _ => ⌜False⌝
    let mc : MidBlockCtx arm64V4Arch .erased := {
      prog := ins48Prog, ext := ext, cfg := { tlsBase := 0#64 },
      onExit := fun o _ => onExit o, fn := rbTryKeyExtract48_l2, ab := ab, post := post
    }
    (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
     RbPtrZipperOwn pay (treePtr + 8#64) 0#64 zctx ∗
     CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
     ptsTo keyData dqBuf k ∗
     allocPre) ⊢
    mc.wpBlk 23 [.int .w64 treePtr, .int .w64 keyPtr,
                 .int .w64 (rbZipperSlotPtr (treePtr + 8#64) zctx),
                 .int .w64 (rbZipperPar (treePtr + 8#64) zctx)] := by
  intro t pay ext post mc
  have hLookupNone : rbLookupKey k t.toEntries = none :=
    rbPlugZipper_empty_lookup hsort hbnd
  dsimp only [mc, MidBlockCtx.wpBlk]
  prog_steps_block
  have hNewCall : ext.calls 0 1 (ins48NewV4Spec nodeBlock allocPre allocPost) := by
    dsimp only [ext, ins48Ext, ↓reduceIte]
    exact Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 0 1 _)
  prog_ext_call! hNewCall => newNode
  ipm enter as [[pure hNewPure, hUninit, hBlk, hAllocPost],
    [hBeg, hEnd, hSz, hZip, hKeyHdr, hKeyBuf]]
  rcases hNewPure with ⟨hNewNe, hNewAlign, hNewWrap⟩
  ipm have [pure hKeyPure, hKeyD, hKeyL] consuming hKeyHdr by (Entails.rfl : CxxSliceHdrAt .. ⊢ _)
  rcases hKeyPure with ⟨hKeyPtrWrap, hKeyLenLt⟩
  have hKeyHdr16 : (ptsTo keyPtr dqKey (leBytes64 keyData) ∗
      ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 k.length))) ⊢
      ptsTo keyPtr dqKey (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length)) := by
    have h0 := ptsTo_append (addr := keyPtr) (dq := dqKey)
      (bs1 := leBytes64 keyData) (bs2 := leBytes64 (BitVec.ofNat 64 k.length))
      (by show 8 + 8 ≤ 2 ^ 64; omega)
    simpa using Entails.of_eq h0.symm
  ipm have hKey16 consuming [hKeyD, hKeyL] by hKeyHdr16
  ipm have [hU0, hU16, hU24, hU25, hU32] consuming hUninit by
    (Entails.of_eq (ptsToUninit_split_node48 newNode))
  ipm have [hSlot, hSlotWand] consuming [hEnd, hZip] by
    (rbZipper_focus_slot pay (treePtr + 8#64) zctx)
  ipm exit
  prog_steps_block
  have h16Len : (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length)).length = 16 := rfl
  have hEncKey16 : Val.encodeLE .w128
      (Val.decodeLE .w128 (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length))) =
      leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length) :=
    Val.encodeLE_decodeLE .w128 h16Len
  have hNodePayIntro :
      (ptsToUninit (newNode + 25#64) 7 ∗
       ptsTo (newNode + 32#64) .full (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length)) ∗
       ptsTo keyData dqBuf k ∗
       nodeBlock newNode 48) ⊢
      RbNodePay pay newNode (k, ()) := by
    have hNodeWf : RbNodeAddrWf newNode := ⟨hNewNe, hNewAlign, by dsimp only [NODE_HEADER_SIZE]; omega⟩
    have hSlice32Wrap : (newNode + 32#64).toNat + 16 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newNode.toNat + 32 < 2 ^ 64)]
      omega
    unfold RbNodePay pay rbNodePay48 rbNodePayWithPad rbSlice48ValPay CxxByteSliceRefAt
    refine pure_sepConj_intro_left hNodeWf (pure_sepConj_intro_left hNewWrap ?_)
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ keyData)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (sepConj_mono (ptsTo16_to_cxxSliceHdrAt (newNode + 32#64) .full keyData k.length
        hSlice32Wrap hKeyLenLt)
        (pure_sepConj_intro_right hKeyDataWrap Entails.rfl))))
    sep_perm
  have hKeyHdrIntro :
      ptsTo keyPtr dqKey (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length)) ⊢
      CxxSliceHdrAt keyPtr dqKey keyData k.length :=
    ptsTo16_to_cxxSliceHdrAt keyPtr dqKey keyData k.length hKeyPtrWrap hKeyLenLt
  have hSlotClose :
      ((∀ₛ n : BitVec 64,
          ptsTo (rbZipperSlotPtr (treePtr + 8#64) zctx) .full (leBytes64 n) -∗
          (ptsTo (treePtr + 8#64) .full (leBytes64 (rbZipperRootPtr n zctx)) ∗
           RbPtrZipperOwn pay (treePtr + 8#64) n zctx)) ∗
       ptsTo (rbZipperSlotPtr (treePtr + 8#64) zctx) .full (leBytes64 newNode)) ⊢
      (ptsTo (treePtr + 8#64) .full (leBytes64 (rbZipperRootPtr newNode zctx)) ∗
       RbPtrZipperOwn pay (treePtr + 8#64) newNode zctx) :=
    Entails.trans (sepConj_mono_left _ (sepForall_elim _ newNode)) (AtomSep.sepImp_mp _ _)
  have hRootNew : (rbInsertAtZipper zctx newNode false (k, ())).rootPtr =
      rbZipperRootPtr newNode zctx := by
    unfold rbInsertAtZipper
    rw [rbPlugZipper_rootPtr, RbPtrTree.rootPtr_node]
  -- Now at `Op.load .w64` of `*(beginPtr)`!
  by_cases hall : RbZipperAllLeft zctx
  · have hBegEq : t.leftmostPtr (treePtr + 8#64) = rbZipperSlotPtr (treePtr + 8#64) zctx :=
      rbZipper_allLeft_slot_eq_leftmost (treePtr + 8#64) zctx hall
    rw [hBegEq]
    prog_steps_block
    have hNewBeqFalse : (newNode == 0#64) = false := beq_false_of_ne hNewNe
    rw [hNewBeqFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    -- Now at Block 25!
    have hLmNew : (rbInsertAtZipper zctx newNode false (k, ())).leftmostPtr (treePtr + 8#64) =
        newNode :=
      rbInsertAtZipper_leftmostPtr_allLeft (treePtr + 8#64) newNode false (k, ()) hall
    refine Entails.trans ?_
      (blk25_balance_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
        nodeBlock dqBuf dqKey allocPre allocPost treePtr keyPtr keyData newNode zctx k ab
        htreePtr hendWf hsort hbnd hszLt hzc hzb hAllNeOld hLookupNone)
    rw [hLmNew, hRootNew, hEncKey16, ptsTo_zero128_split64 newNode]
    dsimp only [Val.encodeLE]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((∀ₛ n : BitVec 64,
              ptsTo (rbZipperSlotPtr (treePtr + 8#64) zctx) .full (leBytes64 n) -∗
              (ptsTo (treePtr + 8#64) .full (leBytes64 (rbZipperRootPtr n zctx)) ∗
               RbPtrZipperOwn pay (treePtr + 8#64) n zctx)) ∗
            ptsTo (rbZipperSlotPtr (treePtr + 8#64) zctx) .full (leBytes64 newNode)) ∗
          (ptsToUninit (newNode + 25#64) 7 ∗
           ptsTo (newNode + 32#64) .full (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length)) ∗
           ptsTo keyData dqBuf k ∗ nodeBlock newNode 48) ∗
          ptsTo keyPtr dqKey (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length)) ∗
          (ptsTo treePtr .full (leBytes64 newNode) ∗
           ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
           ptsTo newNode .full (leBytes64 0#64) ∗
           ptsTo (newNode + 8#64) .full (leBytes64 0#64) ∗
           ptsTo (newNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsToUninit (newNode + 24#64) 1 ∗
           allocPost ∗ □ emp)) ?_
    refine Entails.trans (sepConj_mono hSlotClose
      (sepConj_mono hNodePayIntro (sepConj_mono hKeyHdrIntro (Entails.refl _)))) ?_
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗ □ emp) (sepConj_elim_left _ _)
  · -- `¬ RbZipperAllLeft zctx`: restore zipper, focus `beginPtr` with left = 0, read 0, jump to Block 25!
    have hOpenBeg :
        ((∀ₛ n : BitVec 64,
            ptsTo (rbZipperSlotPtr (treePtr + 8#64) zctx) .full (leBytes64 n) -∗
            (ptsTo (treePtr + 8#64) .full (leBytes64 (rbZipperRootPtr n zctx)) ∗
             RbPtrZipperOwn pay (treePtr + 8#64) n zctx)) ∗
         ptsTo (rbZipperSlotPtr (treePtr + 8#64) zctx) .full (leBytes64 newNode)) ⊢
        (ptsTo (treePtr + 8#64) .full (leBytes64 (rbZipperRootPtr newNode zctx)) ∗
         ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) ∗
         (ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) -∗
           RbPtrZipperOwn pay (treePtr + 8#64) newNode zctx)) :=
      Entails.trans hSlotClose
        (sepConj_mono_right _ (rbPtrZipperOwn_notAllLeft_leftZero pay (treePtr + 8#64) zctx newNode hall))
    refine Entails.trans (by sep_perm :
      _ ⊢ ((∀ₛ n : BitVec 64,
              ptsTo (rbZipperSlotPtr (treePtr + 8#64) zctx) .full (leBytes64 n) -∗
              (ptsTo (treePtr + 8#64) .full (leBytes64 (rbZipperRootPtr n zctx)) ∗
               RbPtrZipperOwn pay (treePtr + 8#64) n zctx)) ∗
            ptsTo (rbZipperSlotPtr (treePtr + 8#64) zctx) .full (leBytes64 newNode)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hOpenBeg) ?_
    prog_steps_block
    -- Now at Block 25!
    have hLmNew : (rbInsertAtZipper zctx newNode false (k, ())).leftmostPtr (treePtr + 8#64) =
        t.leftmostPtr (treePtr + 8#64) :=
      rbInsertAtZipper_leftmostPtr_not_allLeft (treePtr + 8#64) newNode false (k, ()) hall
    refine Entails.trans ?_
      (blk25_balance_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
        nodeBlock dqBuf dqKey allocPre allocPost treePtr keyPtr keyData newNode zctx k ab
        htreePtr hendWf hsort hbnd hszLt hzc hzb hAllNeOld hLookupNone)
    rw [hLmNew, hRootNew, hEncKey16, ptsTo_zero128_split64 newNode]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) -∗
              RbPtrZipperOwn pay (treePtr + 8#64) newNode zctx) ∗
            ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64)) ∗
          (ptsToUninit (newNode + 25#64) 7 ∗
           ptsTo (newNode + 32#64) .full (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length)) ∗
           ptsTo keyData dqBuf k ∗ nodeBlock newNode 48) ∗
          ptsTo keyPtr dqKey (leBytes64 keyData ++ leBytes64 (BitVec.ofNat 64 k.length)) ∗
          (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
           ptsTo (treePtr + 8#64) .full (leBytes64 (rbZipperRootPtr newNode zctx)) ∗
           ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
           ptsTo newNode .full (leBytes64 0#64) ∗
           ptsTo (newNode + 8#64) .full (leBytes64 0#64) ∗
           ptsTo (newNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsToUninit (newNode + 24#64) 1 ∗
           allocPost ∗ □ emp)) ?_
    refine Entails.trans (sepConj_mono (AtomSep.sepImp_mp _ _)
      (sepConj_mono hNodePayIntro (sepConj_mono hKeyHdrIntro (Entails.refl _)))) ?_
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗ □ emp) (sepConj_elim_left _ _)

private theorem bv64_add32_add8 (p : BitVec 64) : p + 32#64 + 8#64 = p + 40#64 := by bv_omega

private theorem rbNodePay48_unpack_slice (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (n : BitVec 64) (curKey : List (BitVec 8)) :
    RbNodePay (rbNodePay48 nodeBlock dqBuf) n (curKey, ()) ⊢
      ∃ₛ nodeData : BitVec 64,
        ⌜RbNodeAddrWf n ∧ curKey.length < 2 ^ 64 ∧ nodeData.toNat + curKey.length ≤ 2 ^ 64⌝ ∗
        ptsTo (n + 32#64) .full (leBytes64 nodeData) ∗
        ptsTo (n + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
        ptsTo nodeData dqBuf curKey ∗
        ((ptsTo (n + 32#64) .full (leBytes64 nodeData) ∗
          ptsTo (n + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
          ptsTo nodeData dqBuf curKey) -∗
          RbNodePay (rbNodePay48 nodeBlock dqBuf) n (curKey, ())) := by
  unfold RbNodePay rbNodePay48 rbNodePayWithPad rbSlice48ValPay CxxByteSliceRefAt CxxSliceHdrAt
  rw [bv64_add32_add8]
  refine pure_sepConj_elim_left fun hWf => pure_sepConj_elim_left fun hWrap48 => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ dataPtr : BitVec 64,
          (⌜(n + 32#64).toNat + 16 ≤ 2 ^ 64 ∧ curKey.length < 2 ^ 64⌝ ∗
            ptsTo (n + 32#64) .full (leBytes64 dataPtr) ∗
            ptsTo (n + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length))) ∗
          ptsTo dataPtr dqBuf curKey ∗
          ⌜dataPtr.toNat + curKey.length ≤ 2 ^ 64⌝) ∗
        (ptsToUninit (n + 25#64) 7 ∗ nodeBlock n 48)) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun nodeData => ?_
  ipm enter as [[[pure hHdr, hD, hL], hBuf, pure hBufWrap], [hPad, hBlk]]
  ipm goal exists nodeData
  ipm goal split
  · ipm goal pure; exact ⟨hWf, hHdr.2, hBufWrap⟩
  · ipm goal split left [hD]
    · ipm goal exact hD
    · ipm goal split left [hL]
      · ipm goal exact hL
      · ipm goal split left [hBuf]
        · ipm goal exact hBuf
        · ipm intro [hD', hL', hBuf']
          ipm goal split
          · ipm goal pure; exact hWf
          · ipm goal split
            · ipm goal pure; exact hWrap48
            · ipm goal split left [hPad]
              · ipm goal exact hPad
              · ipm goal split right [hBlk]
                · ipm goal exists nodeData
                  ipm frame!
                · ipm goal exact hBlk

/-- Structural-recursion BST descent (Blocks 2–21) over a non-empty subtree `sub` focused inside
    `t0 = rbPlugZipper zctx sub`. -/
private theorem blk3_search_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp) (treePtr keyPtr keyData : BitVec 64)
    (t0 : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (ab : AllocaId → BitVec 64)
    (htreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hendWf : RbEndNodeWf (treePtr + 8#64))
    (hsort0 : RbPtrTreeSorted t0)
    (hSz0Cur : t0.size < 2 ^ 64)
    (hszLt0 : rbLookupKey k t0.toEntries = none → t0.size + 1 < 2 ^ 64)
    (hAllNe0 : t0.AllPtrsNe (treePtr + 8#64))
    (hInv0 : t0.RbInv)
    (hKeyLenLt : k.length < 2 ^ 64)
    (hKeyDataWrap : keyData.toNat + k.length ≤ 2 ^ 64)
    (sub : RbPtrTree (List (BitVec 8) × Unit))
    (zctx : List (RbPtrStep (List (BitVec 8) × Unit))) (bh : Nat)
    (hne : sub ≠ .empty)
    (htEq : rbPlugZipper zctx sub = t0)
    (hbnd : RbZipperBounds zctx k)
    (hcwf : sub.ColorWf)
    (hbh : sub.blackHeight? = some bh)
    (hzc : RbZipperColorWf zctx)
    (hzb : RbZipperBh zctx bh)
    (hcompat : RbZipperCompat zctx sub.isBlackRoot) :
    let pay := rbNodePay48 nodeBlock dqBuf
    let ext := ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost (treePtr + 8#64) k
      (rbLookupKey k t0.toEntries).isNone
    let post : List Val → SepProp := fun rets =>
      match rets with
      | [.int .w64 r0, .int .w64 r1] =>
          ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
            ⌜RbTryKeyExtract48Post t0 t' k r0 r1⌝ ∗
            CxxRbPtrTreeAt pay treePtr t' ∗
            CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
            (if (rbLookupKey k t0.toEntries).isNone then allocPost
             else ptsTo keyData dqBuf k ∗ allocPre)
      | _ => ⌜False⌝
    let mc : MidBlockCtx arm64V4Arch .erased := {
      prog := ins48Prog, ext := ext, cfg := { tlsBase := 0#64 },
      onExit := fun o _ => onExit o, fn := rbTryKeyExtract48_l2, ab := ab, post := post
    }
    (ptsTo treePtr .full (leBytes64 (t0.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 8#64) .full (leBytes64 t0.rootPtr) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t0.size)) ∗
     RbPtrZipperOwn pay (treePtr + 8#64) sub.rootPtr zctx ∗
     RbPtrTreeOwn pay (rbZipperPar (treePtr + 8#64) zctx) sub ∗
     CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
     ptsTo keyData dqBuf k ∗
     allocPre) ⊢
    mc.wpBlk 3 [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 sub.rootPtr,
                .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                .int .w64 (BitVec.ofNat 64 k.length - 1#64),
                .int .w64 (if k.length = 0 then 0#64 else 1#64)] := by
  cases sub with
  | empty => exact absurd rfl hne
  | node cur isB kv l r =>
    rcases kv with ⟨curKey, ⟨⟩⟩
    intro pay ext post mc
    dsimp only [RbPtrTree.rootPtr, RbPtrTree.isBlackRoot] at hcompat ⊢
    rw [rbPtrTreeOwn_node_eq]
    dsimp only [RbNodeFieldsOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ RbNodePay pay cur (curKey, ()) ∗
          (ptsTo treePtr .full (leBytes64 (t0.leftmostPtr (treePtr + 8#64))) ∗
           ptsTo (treePtr + 8#64) .full (leBytes64 t0.rootPtr) ∗
           ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t0.size)) ∗
           RbPtrZipperOwn pay (treePtr + 8#64) cur zctx ∗
           ptsTo cur .full (leBytes64 l.rootPtr) ∗
           ptsTo (cur + 8#64) .full (leBytes64 r.rootPtr) ∗
           ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsTo (cur + 24#64) .full [if isB then 1#8 else 0#8] ∗
           RbPtrTreeOwn pay cur l ∗
           RbPtrTreeOwn pay cur r ∗
           CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
           ptsTo keyData dqBuf k ∗
           allocPre)) ?_
    refine Entails.trans (sepConj_mono_left _ (rbNodePay48_unpack_slice nodeBlock dqBuf cur curKey)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun nodeData => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜RbNodeAddrWf cur ∧ curKey.length < 2 ^ 64 ∧ nodeData.toNat + curKey.length ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hCurWf, hCurLenLt, hNodeDataWrap⟩ => ?_
    let R0 : SepProp :=
      ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
      ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
      ((ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
        ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
        ptsTo nodeData dqBuf curKey) -∗ RbNodePay pay cur (curKey, ())) ∗
      ptsTo treePtr .full (leBytes64 (t0.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t0.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t0.size)) ∗
      RbPtrZipperOwn pay (treePtr + 8#64) cur zctx ∗
      ptsTo cur .full (leBytes64 l.rootPtr) ∗
      ptsTo (cur + 8#64) .full (leBytes64 r.rootPtr) ∗
      ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
      ptsTo (cur + 24#64) .full [if isB then 1#8 else 0#8] ∗
      RbPtrTreeOwn pay cur l ∗
      RbPtrTreeOwn pay cur r ∗
      CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
      allocPre
    -- Continuation for Block 2 (`lexLtBytes k curKey = true`, descend left):
    have hBlk2 : lexLtBytes k curKey = true →
        (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R0) ⊢
        mc.wpBlk 2 [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 cur,
                    .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                    .int .w64 (BitVec.ofNat 64 k.length - 1#64),
                    .int .w64 (if k.length = 0 then 0#64 else 1#64)] := by
      intro hltL
      obtain ⟨bc, hlCwf, hlBh, hzCwfL, hzBhL, hCompatL⟩ :=
        rbZipper_descend_left hcwf hbh hzc hzb hcompat
      let zctxL := RbPtrStep.left cur isB (curKey, ()) r :: zctx
      have htEqL : rbPlugZipper zctxL l = t0 := htEq
      have hbndL : RbZipperBounds zctxL k := ⟨hltL, hbnd⟩
      dsimp only [mc, MidBlockCtx.wpBlk]
      cases l with
      | empty =>
        refine Entails.trans (by dsimp only [R0, RbPtrTree.rootPtr]; sep_perm :
          _ ⊢ ptsTo cur .full (leBytes64 0#64) ∗ _) ?_
        prog_steps_block
        have hDec0 : (Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64)))).as64 = 0#64 := by
          decide
        change _ ⊢ if ((Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64)))).as64 == 0#64) = true
          then _ else _
        simp only [hDec0, beq_self_eq_true, ↓reduceIte]
        have hLookupNone : rbLookupKey k t0.toEntries = none := by
          rw [← htEqL]
          exact rbPlugZipper_empty_lookup (htEqL.symm ▸ hsort0) hbndL
        have hIsNone : (rbLookupKey k t0.toEntries).isNone = true := by
          rw [hLookupNone]; rfl
        have hbc0 : bc = 0 := (Option.some.inj hlBh).symm
        subst hbc0
        have hIns := blk23_insert_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
          nodeBlock dqBuf dqKey allocPre allocPost treePtr keyPtr keyData zctxL k ab
          htreePtr hendWf (htEqL.symm ▸ hsort0) hbndL (htEqL.symm ▸ hszLt0 hLookupNone)
          hzCwfL hzBhL (htEqL.symm ▸ hAllNe0) hKeyDataWrap
        dsimp only [ext]
        rw [hIsNone]
        refine Entails.trans ?_ (by
          simpa only [htEqL, zctxL, rbZipperSlotPtr, rbZipperPar, RbPtrStep.nodePtr,
            MidBlockCtx.wpBlk] using hIns)
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr, RbPtrTreeOwn]
        refine Entails.trans (by sep_perm :
          _ ⊢ (((ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                 ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                 ptsTo nodeData dqBuf curKey) -∗ RbNodePay pay cur (curKey, ())) ∗
               (ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                ptsTo nodeData dqBuf curKey)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (AtomSep.sepImp_mp _ _)) ?_
        sep_perm
      | node ln lb ld ll lr =>
        refine Entails.trans (by
          dsimp only [R0, RbPtrTree.rootPtr]; rw [rbPtrTreeOwn_node_eq]
          sep_perm :
          _ ⊢ RbNodeFieldsOwn pay ln ll.rootPtr lr.rootPtr cur lb ld ∗
              ptsTo cur .full (leBytes64 ln) ∗ _) ?_
        refine rbNodeFieldsOwn_addrWf fun hLnWf => ?_
        prog_steps_block
        have hLnNe : (ln == 0#64) = false := beq_false_of_ne hLnWf.1
        rw [hLnNe]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hRec := blk3_search_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
          nodeBlock dqBuf dqKey allocPre allocPost treePtr keyPtr keyData t0 k ab
          htreePtr hendWf hsort0 hSz0Cur hszLt0 hAllNe0 hInv0 hKeyLenLt hKeyDataWrap
          (.node ln lb ld ll lr) zctxL bc (by intro h; cases h) htEqL hbndL hlCwf hlBh
          hzCwfL hzBhL hCompatL
        refine Entails.trans ?_ hRec
        dsimp only [RbPtrTree.rootPtr, zctxL, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn,
          RbPtrStep.nodePtr, rbZipperPar]
        rw [rbPtrTreeOwn_node_eq]
        dsimp only [RbNodeFieldsOwn]
        refine Entails.trans (by sep_perm :
          _ ⊢ (((ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                 ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                 ptsTo nodeData dqBuf curKey) -∗ RbNodePay pay cur (curKey, ())) ∗
               (ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                ptsTo nodeData dqBuf curKey)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (AtomSep.sepImp_mp _ _)) ?_
        sep_perm
    -- Continuation for Block 19 (`lexLtBytes curKey k = true`, descend right):
    have hBlk19 : lexLtBytes curKey k = true →
        (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R0) ⊢
        mc.wpBlk 19 [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 cur,
                     .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                     .int .w64 (BitVec.ofNat 64 k.length - 1#64),
                     .int .w64 (if k.length = 0 then 0#64 else 1#64)] := by
      intro hgtR
      obtain ⟨bc, hrCwf, hrBh, hzCwfR, hzBhR, hCompatR⟩ :=
        rbZipper_descend_right hcwf hbh hzc hzb hcompat
      let zctxR := RbPtrStep.right cur isB (curKey, ()) l :: zctx
      have htEqR : rbPlugZipper zctxR r = t0 := htEq
      have hbndR : RbZipperBounds zctxR k := ⟨hgtR, hbnd⟩
      dsimp only [mc, MidBlockCtx.wpBlk]
      cases r with
      | empty =>
        refine Entails.trans (by dsimp only [R0, RbPtrTree.rootPtr]; sep_perm :
          _ ⊢ ptsTo (cur + 8#64) .full (leBytes64 0#64) ∗ _) ?_
        prog_steps_block
        have hDec0 : (Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64)))).as64 = 0#64 := by
          decide
        change _ ⊢ if ((Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64)))).as64 != 0#64) = true
          then _ else _
        simp only [hDec0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hLookupNone : rbLookupKey k t0.toEntries = none := by
          rw [← htEqR]
          exact rbPlugZipper_empty_lookup (htEqR.symm ▸ hsort0) hbndR
        have hIsNone : (rbLookupKey k t0.toEntries).isNone = true := by
          rw [hLookupNone]; rfl
        have hbc0 : bc = 0 := (Option.some.inj hrBh).symm
        subst hbc0
        have hIns := blk23_insert_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
          nodeBlock dqBuf dqKey allocPre allocPost treePtr keyPtr keyData zctxR k ab
          htreePtr hendWf (htEqR.symm ▸ hsort0) hbndR (htEqR.symm ▸ hszLt0 hLookupNone)
          hzCwfR hzBhR (htEqR.symm ▸ hAllNe0) hKeyDataWrap
        dsimp only [ext]
        rw [hIsNone]
        refine Entails.trans ?_ (by
          simpa only [htEqR, zctxR, rbZipperSlotPtr, rbZipperPar, RbPtrStep.nodePtr,
            MidBlockCtx.wpBlk] using hIns)
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr, RbPtrTreeOwn]
        refine Entails.trans (by sep_perm :
          _ ⊢ (((ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                 ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                 ptsTo nodeData dqBuf curKey) -∗ RbNodePay pay cur (curKey, ())) ∗
               (ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                ptsTo nodeData dqBuf curKey)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (AtomSep.sepImp_mp _ _)) ?_
        sep_perm
      | node rn rb rd rl rr =>
        refine Entails.trans (by
          dsimp only [R0, RbPtrTree.rootPtr]; rw [rbPtrTreeOwn_node_eq]
          sep_perm :
          _ ⊢ RbNodeFieldsOwn pay rn rl.rootPtr rr.rootPtr cur rb rd ∗
              ptsTo (cur + 8#64) .full (leBytes64 rn) ∗ _) ?_
        refine rbNodeFieldsOwn_addrWf fun hRnWf => ?_
        prog_steps_block
        have hRnNe : (rn != 0#64) = true := by
          simp [bne, beq_false_of_ne hRnWf.1]
        rw [hRnNe]
        simp only [↓reduceIte]
        have hRec := blk3_search_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
          nodeBlock dqBuf dqKey allocPre allocPost treePtr keyPtr keyData t0 k ab
          htreePtr hendWf hsort0 hSz0Cur hszLt0 hAllNe0 hInv0 hKeyLenLt hKeyDataWrap
          (.node rn rb rd rl rr) zctxR bc (by intro h; cases h) htEqR hbndR hrCwf hrBh
          hzCwfR hzBhR hCompatR
        refine Entails.trans ?_ hRec
        dsimp only [RbPtrTree.rootPtr, zctxR, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn,
          RbPtrStep.nodePtr, rbZipperPar]
        rw [rbPtrTreeOwn_node_eq]
        dsimp only [RbNodeFieldsOwn]
        refine Entails.trans (by sep_perm :
          _ ⊢ (((ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                 ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                 ptsTo nodeData dqBuf curKey) -∗ RbNodePay pay cur (curKey, ())) ∗
               (ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                ptsTo nodeData dqBuf curKey)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (AtomSep.sepImp_mp _ _)) ?_
        sep_perm
    -- Continuation for Block 21 (`lexLtBytes k curKey = false ∧ lexLtBytes curKey k = false`, HIT!):
    have hBlk21 : lexLtBytes k curKey = false → lexLtBytes curKey k = false →
        (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R0) ⊢
        mc.wpBlk 21 [.int .w64 cur] := by
      intro hltF hgtF
      have hKeyEq : k = curKey := lexLtBytes_trichotomy hltF hgtF
      have hSubSort : RbEntriesSorted (RbPtrTree.node cur isB (curKey, ()) l r).toEntries :=
        (rbPlugZipper_sorted_split zctx (.node cur isB (curKey, ()) l r) (htEq.symm ▸ hsort0)).1
      have hLookupHit : rbLookupKey k t0.toEntries = some (cur, ()) := by
        rw [← htEq, rbPlugZipper_lookup_focus zctx (.node cur isB (curKey, ()) l r) k
          (htEq.symm ▸ hsort0) hbnd, hKeyEq]
        exact rbLookupKey_node_eq hSubSort
      dsimp only [mc, MidBlockCtx.wpBlk]
      prog_steps_block
      prog_steps_block
      dsimp only [post]
      refine Entails.trans ?_ (sepExists_intro _ t0)
      refine pure_sepConj_intro_left ?_ ?_
      · dsimp only [RbTryKeyExtract48Post]
        rw [hLookupHit]
        exact ⟨rfl, rfl, rfl⟩
      · have hNotNone : (rbLookupKey k t0.toEntries).isNone = false := by
          rw [hLookupHit]; rfl
        simp only [hNotNone, Bool.false_eq_true, ↓reduceIte]
        have hTreeRe :
            (ptsTo treePtr .full (leBytes64 (t0.leftmostPtr (treePtr + 8#64))) ∗
             ptsTo (treePtr + 8#64) .full (leBytes64 t0.rootPtr) ∗
             ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t0.size)) ∗
             RbPtrZipperOwn pay (treePtr + 8#64) cur zctx ∗
             ptsTo cur .full (leBytes64 l.rootPtr) ∗
             ptsTo (cur + 8#64) .full (leBytes64 r.rootPtr) ∗
             ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
             ptsTo (cur + 24#64) .full [if isB then 1#8 else 0#8] ∗
             RbNodePay pay cur (curKey, ()) ∗
             RbPtrTreeOwn pay cur l ∗
             RbPtrTreeOwn pay cur r) ⊢
            CxxRbPtrTreeAt pay treePtr t0 := by
          unfold CxxRbPtrTreeAt CxxRbHeaderAt
          have hOwnEq : RbPtrTreeOwn pay (treePtr + 8#64) t0 =
              (RbPtrZipperOwn pay (treePtr + 8#64) cur zctx ∗
               RbPtrTreeOwn pay (rbZipperPar (treePtr + 8#64) zctx) (.node cur isB (curKey, ()) l r)) := by
            rw [← htEq]
            exact rbPtrZipperOwn_plug_eq pay (treePtr + 8#64) zctx (.node cur isB (curKey, ()) l r)
          rw [hOwnEq, rbPtrTreeOwn_node_eq]
          dsimp only [RbNodeFieldsOwn]
          refine Entails.trans ?_
            (sepConj_mono
              (pure_sepConj_intro_left ⟨htreePtr.1, htreePtr.2.1, htreePtr.2.2, hSz0Cur⟩ Entails.rfl)
              (pure_sepConj_intro_right ⟨hInv0, hendWf⟩ Entails.rfl))
          sep_perm
        dsimp only [R0]
        refine Entails.trans (by sep_perm :
          _ ⊢ (((ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                 ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                 ptsTo nodeData dqBuf curKey) -∗ RbNodePay pay cur (curKey, ())) ∗
               (ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
                ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
                ptsTo nodeData dqBuf curKey)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (AtomSep.sepImp_mp _ _)) ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo treePtr .full (leBytes64 (t0.leftmostPtr (treePtr + 8#64))) ∗
               ptsTo (treePtr + 8#64) .full (leBytes64 t0.rootPtr) ∗
               ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t0.size)) ∗
               RbPtrZipperOwn pay (treePtr + 8#64) cur zctx ∗
               ptsTo cur .full (leBytes64 l.rootPtr) ∗
               ptsTo (cur + 8#64) .full (leBytes64 r.rootPtr) ∗
               ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
               ptsTo (cur + 24#64) .full [if isB then 1#8 else 0#8] ∗
               RbNodePay pay cur (curKey, ()) ∗
               RbPtrTreeOwn pay cur l ∗
               RbPtrTreeOwn pay cur r) ∗
              (CxxSliceHdrAt keyPtr dqKey keyData k.length ∗ ptsTo keyData dqBuf k ∗ allocPre)) ?_
        exact sepConj_mono_left _ hTreeRe
    -- Continuation for Block 11 (`lexLtBytes k curKey = false`, check `lexLtBytes curKey k`):
    have hBlk11 : lexLtBytes k curKey = false →
        (ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R0) ⊢
        mc.wpBlk 11 [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 nodeData, .int .w64 cur,
                     .int .w64 (BitVec.ofNat 64 k.length), .int .w64 keyData,
                     .int .w64 (BitVec.ofNat 64 k.length - 1#64),
                     .int .w64 (if k.length = 0 then 0#64 else 1#64),
                     .int .w64 (BitVec.ofNat 64 curKey.length)] := by
      intro hltF
      dsimp only [mc, MidBlockCtx.wpBlk]
      prog_steps_block
      rw [bv64_ofNat_eq_zero_iff hKeyLenLt]
      by_cases hk0 : k.length = 0
      · simp only [hk0, decide_true, ↓reduceIte]
        prog_steps_block
        have hknil : k = [] := List.eq_nil_of_length_eq_zero hk0
        exact hBlk21 hltF (by rw [hknil]; exact lexLtBytes_nil_right curKey)
      · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [bv64_ofNat_eq_zero_iff hCurLenLt]
        by_cases hn0 : curKey.length = 0
        · simp only [hn0, decide_true, ↓reduceIte]
          prog_steps_block
          have hnnil : curKey = [] := List.eq_nil_of_length_eq_zero hn0
          simpa [hk0, MidBlockCtx.wpBlk] using
            hBlk19 (by rw [hnnil, lexLtBytes_nil_left]; exact decide_eq_true (by omega))
        · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          rw [bv64_sub1_ofNat (by omega) hCurLenLt, bv64_sub1_ofNat (by omega) hKeyLenLt]
          have hLoop2 := blk14_loop_wp mc rfl treePtr keyPtr nodeData cur keyData
            (BitVec.ofNat 64 k.length - 1#64) (if k.length = 0 then 0#64 else 1#64)
            dqBuf k curKey (lexLtBytes curKey k) R0 hKeyLenLt hCurLenLt
            hBlk19 (hBlk21 hltF) curKey.length 0 (by omega) (by omega) (by omega) (by simp)
          simpa [hk0, BitVec.add_zero, bv64_sub1_ofNat (by omega) hKeyLenLt,
            MidBlockCtx.wpBlk] using hLoop2
    -- Main Block 3 entry (`lexLtBytes k curKey`):
    dsimp only [mc, MidBlockCtx.wpBlk]
    refine Entails.trans (by
      sep_perm :
      _ ⊢ ptsTo (cur + 32#64) .full (leBytes64 nodeData) ∗
          ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗ _) ?_
    prog_steps_block
    refine Entails.trans (by dsimp only [R0]; sep_perm :
      _ ⊢ ptsTo keyData dqBuf k ∗ ptsTo nodeData dqBuf curKey ∗ R0) ?_
    rw [bv64_ofNat_eq_zero_iff hKeyLenLt, bv64_ofNat_eq_zero_iff hCurLenLt]
    by_cases hk0 : k.length = 0
    · simp only [hk0, decide_true, ↓reduceIte]
      prog_steps_block
      have hknil : k = [] := List.eq_nil_of_length_eq_zero hk0
      by_cases hn0 : curKey.length = 0
      · simp only [hn0, decide_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
        have hnnil : curKey = [] := List.eq_nil_of_length_eq_zero hn0
        simpa [hk0, hn0, MidBlockCtx.wpBlk] using hBlk11 (by rw [hknil, hnnil]; rfl)
      · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1ne0 : (1#32 != 0#32) = true := by decide
        simp only [h1ne0, ↓reduceIte]
        simpa [hk0, MidBlockCtx.wpBlk] using
          hBlk2 (by rw [hknil, lexLtBytes_nil_left]; exact decide_eq_true (by omega))
    · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [bv64_ofNat_eq_zero_iff hCurLenLt]
      by_cases hn0 : curKey.length = 0
      · simp only [hn0, decide_true, ↓reduceIte]
        prog_steps_block
        have hnnil : curKey = [] := List.eq_nil_of_length_eq_zero hn0
        simpa [hk0, hn0, MidBlockCtx.wpBlk] using hBlk11 (by rw [hnnil]; exact lexLtBytes_nil_right k)
      · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [bv64_sub1_ofNat (by omega) hCurLenLt, bv64_sub1_ofNat (by omega) hKeyLenLt]
        have hLoop1 := blk6_loop_wp mc rfl treePtr keyPtr nodeData cur keyData
          (BitVec.ofNat 64 k.length - 1#64) (if k.length = 0 then 0#64 else 1#64)
          dqBuf k curKey (lexLtBytes k curKey) R0 hKeyLenLt hCurLenLt
          hBlk2 hBlk11 k.length 0 (by omega) (by omega) (by omega) (by simp)
        simpa [hk0, BitVec.add_zero, bv64_sub1_ofNat (by omega) hKeyLenLt,
          MidBlockCtx.wpBlk] using hLoop1

/-- Top-level `wpProgCall` proof for `rbTryKeyExtract48_l2` (Block 0 dispatch to Block 22 on an
    empty tree, or Block 1 + `blk3_search_wp` on a non-empty tree). -/
private theorem ins48_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entry : BitVec 64} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp) (a0 a2 treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (hsort : RbPtrTreeSorted t)
    (hszLt : rbLookupKey k t.toEntries = none → t.size + 1 < 2 ^ 64)
    (hKeyDataWrap : keyData.toNat + k.length ≤ 2 ^ 64) :
    let pay := rbNodePay48 nodeBlock dqBuf
    let ext := ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost (treePtr + 8#64) k
      (rbLookupKey k t.toEntries).isNone
    (CxxRbPtrTreeAt pay treePtr t ∗
     CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
     ptsTo keyData dqBuf k ∗
     allocPre) ⊢
    wpProgCall arm64V4Arch .erased ins48Prog ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 2 0
      [.int .w64 a0, .int .w64 treePtr, .int .w64 a2, .int .w64 keyPtr]
      (fun rets =>
        match rets with
        | [.int .w64 r0, .int .w64 r1] =>
            ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
              ⌜RbTryKeyExtract48Post t t' k r0 r1⌝ ∗
              CxxRbPtrTreeAt pay treePtr t' ∗
              CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
              (if (rbLookupKey k t.toEntries).isNone then allocPost
               else ptsTo keyData dqBuf k ∗ allocPre)
        | _ => ⌜False⌝) := by
  intro pay ext
  prog_inline
  intro ab _
  refine Entails.trans (sepConj_mono_left _ (cxxRbPtrTreeAt_split pay treePtr t)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
          t.size < 2 ^ 64 ∧ t.RbInv ∧ RbEndNodeWf (treePtr + 8#64) ∧
          t.AllPtrsNe (treePtr + 8#64)⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨htNe, htAlign, htWrap, hSzCur, hInv, hEndWf, hAllNe⟩ => ?_
  have htreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 :=
    ⟨htNe, htAlign, htWrap⟩
  cases t with
  | empty =>
    dsimp only [RbPtrTree.rootPtr, RbPtrTree.size, RbPtrTree.leftmostPtr, RbPtrTreeOwn] at *
    prog_steps_block
    have hDec0 : (Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64)))).as64 = 0#64 := by
      decide
    change _ ⊢ if ((Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64)))).as64 == 0#64) = true
      then _ else _
    simp only [hDec0, beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    have hIns := blk23_insert_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
      nodeBlock dqBuf dqKey allocPre allocPost treePtr keyPtr keyData [] k ab
      htreePtr hEndWf hsort trivial (hszLt rfl) trivial trivial hAllNe hKeyDataWrap
    have hExtEmpty : ext = ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost
        (treePtr + 8#64) k true := rfl
    rw [hExtEmpty]
    dsimp only [rbPlugZipper, rbZipperSlotPtr, rbZipperPar, RbPtrZipperOwn,
      RbPtrTree.leftmostPtr, RbPtrTree.rootPtr, RbPtrTree.size, MidBlockCtx.wpBlk] at hIns
    refine Entails.trans ?_ hIns
    sep_perm
  | node rootPtr isB kv l r =>
    dsimp only [RbPtrTree.rootPtr]
    rw [rbPtrTreeOwn_node_eq]
    refine Entails.trans (by sep_perm :
      _ ⊢ RbNodeFieldsOwn pay rootPtr l.rootPtr r.rootPtr (treePtr + 8#64) isB kv ∗ _) ?_
    refine rbNodeFieldsOwn_addrWf fun hRootWf => ?_
    refine Entails.trans (by
      unfold CxxSliceHdrAt
      sep_perm :
      _ ⊢ ⌜keyPtr.toNat + 16 ≤ 2 ^ 64 ∧ k.length < 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hKeyPtrWrap, hKeyLenLt⟩ => ?_
    prog_steps_block
    have hRootNe : (rootPtr == 0#64) = false := beq_false_of_ne hRootWf.1
    rw [hRootNe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_ult_one_iff hKeyLenLt]
    have hZextNonEmpty :
        BitVec.zeroExtend 64 (if decide (k.length = 0) = true then 0#32 else 1#32) =
        if k.length = 0 then 0#64 else 1#64 := by
      by_cases h0 : k.length = 0 <;> simp [h0]
    rw [hZextNonEmpty]
    obtain ⟨hRootB, hCwf, hBhSome⟩ := hInv
    obtain ⟨bh, hBh⟩ := Option.isSome_iff_exists.mp hBhSome
    have hSearch := blk3_search_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
      nodeBlock dqBuf dqKey allocPre allocPost treePtr keyPtr keyData
      (.node rootPtr isB kv l r) k ab htreePtr hEndWf hsort hSzCur hszLt hAllNe
      ⟨hRootB, hCwf, hBhSome⟩ hKeyLenLt hKeyDataWrap
      (.node rootPtr isB kv l r) [] bh (by intro h; cases h) rfl trivial hCwf hBh
      trivial trivial hRootB
    refine Entails.trans ?_ (by
      simpa only [MidBlockCtx.wpBlk, RbPtrTree.rootPtr, RbPtrZipperOwn, rbZipperPar] using hSearch)
    rw [rbPtrTreeOwn_node_eq]
    have hHdrRe : (ptsTo keyPtr dqKey (leBytes64 keyData) ∗
        ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 k.length))) ⊢
        CxxSliceHdrAt keyPtr dqKey keyData k.length := by
      unfold CxxSliceHdrAt
      exact pure_sepConj_intro_left ⟨hKeyPtrWrap, hKeyLenLt⟩ Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo keyPtr dqKey (leBytes64 keyData) ∗
           ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 k.length))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hHdrRe) ?_
    sep_perm

private theorem cxxAbi_rbTreeNew48_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (physAvail slotsAvail : Nat)
    (hPhys : Mallocng.Pure.mallocPhysCost 48 ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (rbTreeNewNodeCallSpec cxx.Block
        (cxx.Heap physAvail slotsAvail)
        (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
                  (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))
        48 cxx.newStackNeed) := by
  have hMax48 : 48 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by decide
  have hNew := cxx.new_ok_in_ctx hCxx physAvail slotsAvail
  refine fnSpecAt_of_abiCallOk ?_
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [rbTreeNewNodeCallSpec, CallSpec.toAbiSpec, CallSpec.fn1, CallSpec.a64, CallSig.c,
    CallSig.readArgs]
  rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
  dsimp only [List.map, RegLoc.read, readGpr8, CallSpec.listGetD, AbiVal.as64]
  refine Reaches.conseq (by sep_perm : _ ⊢ ⌜rb0.x0 = 48#64⌝ ∗ _) (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun hx0 => ?_
  have hreq : max rb0.x0.toNat 1 = 48 := by rw [hx0]; decide
  have hCall := hNew rb0 cxx.newStackNeed hsp (Nat.le_refl _)
  dsimp only [cxxNewNonOomSpec] at hCall
  rw [hreq] at hCall
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · refine Entails.trans (pure_sepConj_intro_left
      (φ := 48 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ Mallocng.Pure.mallocPhysCost 48 ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail)
      ⟨hMax48, hPhys, hSlots⟩ Entails.rfl) ?_
    sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [CallSig.readRets, List.map, RegLoc.read, readGpr8, CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hne, halign16, _, hwrap⟩ => ?_
    exact pure_sepConj_intro_left ⟨hne, by omega, hwrap⟩ Entails.rfl

public section

/-! ## 5. Public Exported Theorems (`FnSpecAt`, `AbiCallOk`, Balance-Wired, `.discarded`, & `CxxAbiIface`) -/

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for LLVM 22 `libc++` 48-byte
    `std::set<ByteSlice>` `std::__1::__try_key_extraction_impl` matching
    `rbTryKeyExtract48CanonAtom`, requiring only live-site veneers (`0x11c`, `0x150`).
    Callee hypotheses (`hBalDef`, `hNew`, `hBal`) are guarded by `rbLookupKey k t.toEntries = none`
    so existing-key lookups require zero allocator or rebalance assumptions. -/
theorem libcxx_rbTree_tryKeyExtract48_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack))
    (hBal : rbLookupKey k t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock dqBuf)
            (treePtr + 8#64) xPtr (k, ()) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract48CallSpec nodeBlock dqBuf dqKey allocPre allocPost
        treePtr keyPtr keyData t k newStack) := by
  let entry := pl.atomAddr real.id
  let isAbsent := (rbLookupKey k t.toEntries).isNone
  let ext := ins48Ext pl entry balSym nodeBlock dqBuf allocPre allocPost (treePtr + 8#64) k isAbsent
  let stackOf := ins48StackOf newStack
  have hAbsentIff : isAbsent = true → rbLookupKey k t.toEntries = none := by
    intro h
    dsimp only [isAbsent] at h
    exact Option.isNone_iff_eq_none.mp h
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    ins48Ext_sound (entry := entry) (balSym := balSym)
      nodeBlock dqBuf allocPre allocPost (treePtr + 8#64) k newStack isAbsent
      (fun h => hNew (hAbsentIff h))
      (fun h => hBal (hAbsentIff h))
  have hExtSym : ext.symAddr = ins48SymAddr pl entry balSym :=
    ins48Ext_symAddr pl entry balSym nodeBlock dqBuf allocPre allocPost (treePtr + 8#64) k isAbsent
  have hExtCc : ext.callConvs = rbTryKeyExtract48_ccTable :=
    ins48Ext_callConvs pl entry balSym nodeBlock dqBuf allocPre allocPost (treePtr + 8#64) k isAbsent
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 2) ctx envCtx
        (aapcs64CallConv 4 2 0 0 false) (stackOf 2) .sysv rbTryKeyExtract48_l2 := by
    intro envCtx _ _ _ hEnvCalls
    rw [hExtSym]
    dsimp only [ins48SymAddr, stackOf, ins48StackOf]
    exact ins48_lower_liveVeneers envCtx newStack hMatch hCode hVen hBalDef
      (fun s cId c sig' sp hLk hSig hCall => by
        rw [← hExtCc] at hLk
        have hFn := hEnvCalls s cId c sig' sp hLk hSig hCall
        rw [hExtSym] at hFn
        exact hFn)
  rw [show pl.atomAddr real.id = ext.symAddr 2 by rw [hExtSym]; rfl]
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 2) (ccId := 0) (nArgs := 4) (nRets := 2)
    (sn := 64 + newStack)
    (fn := rbTryKeyExtract48_l2)
    (spec := rbTryKeyExtract48CallSpec nodeBlock dqBuf dqKey allocPre allocPost
      treePtr keyPtr keyData t k newStack)
    hExt (by rw [hExtCc]; exact ins48_cc0) rfl
    (by simp [stackOf, ins48StackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, rbTryKeyExtract48CallSpec,
    CallSpec.fn4_pair, CallSpec.a64]
  refine matchGprList_elim 4 args _
    (fun a => wpProgCall arm64V4Arch .erased ins48Prog ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 2 0 a
      (fun rets => matchGprList 4 a fun _ => matchGprList 2 rets fun rs =>
        ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
          ⌜RbTryKeyExtract48Post t t' k
            (CallSpec.listGetD (List.map AbiVal.gpr rs) 0 (AbiVal.gpr 0#64)).as64
            (CallSpec.listGetD (List.map AbiVal.gpr rs) 1 (AbiVal.gpr 0#64)).as64⌝ ∗
          CxxRbPtrTreeAt (rbNodePay48 nodeBlock dqBuf) treePtr t' ∗
          CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
          (if (rbLookupKey k t.toEntries).isNone then allocPost
           else ptsTo keyData dqBuf k ∗ allocPre)))
    fun vals hVals => ?_
  rcases vals with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try simp at hVals
  dsimp only [matchGprList, List.map, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨ha1, ha3, hsort, hszLt, hKeyDataWrap⟩ => ?_
  subst a1; subst a3
  have hPostEq :
      (fun rets => matchGprList 2 rets fun rs =>
        ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
          ⌜RbTryKeyExtract48Post t t' k
            (match CallSpec.listGetD (List.map AbiVal.gpr rs) 0 (AbiVal.gpr 0#64) with
             | AbiVal.gpr v => v
             | AbiVal.simd v => BitVec.truncate 64 v)
            (match CallSpec.listGetD (List.map AbiVal.gpr rs) 1 (AbiVal.gpr 0#64) with
             | AbiVal.gpr v => v
             | AbiVal.simd v => BitVec.truncate 64 v)⌝ ∗
          CxxRbPtrTreeAt (rbNodePay48 nodeBlock dqBuf) treePtr t' ∗
          CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
          (if (rbLookupKey k t.toEntries).isNone then allocPost
           else ptsTo keyData dqBuf k ∗ allocPre)) =
      (fun rets =>
        match rets with
        | [.int .w64 r0, .int .w64 r1] =>
            ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
              ⌜RbTryKeyExtract48Post t t' k r0 r1⌝ ∗
              CxxRbPtrTreeAt (rbNodePay48 nodeBlock dqBuf) treePtr t' ∗
              CxxSliceHdrAt keyPtr dqKey keyData k.length ∗
              (if (rbLookupKey k t.toEntries).isNone then allocPost
               else ptsTo keyData dqBuf k ∗ allocPre)
        | _ => ⌜False⌝) := by
    funext rets
    rcases rets with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rfl
    · cases v0 with
      | int w0 _ => cases w0 <;> rfl
      | _ => rfl
    · cases v0 with
      | int w0 _ =>
        cases w0 <;> (try rfl)
        cases v1 with
        | int w1 _ => cases w1 <;> rfl
        | _ => rfl
      | _ => rfl
    · cases v0 with
      | int w0 _ =>
        cases w0 <;> (try rfl)
        cases v1 with
        | int w1 _ => cases w1 <;> rfl
        | _ => rfl
      | _ => rfl
  have hWp := ins48_wp (onExit := onExit) (pl := pl) (entry := entry) (balSym := balSym)
    nodeBlock dqBuf dqKey allocPre allocPost a0 a2 treePtr keyPtr keyData t k
    hsort hszLt hKeyDataWrap
  exact hPostEq ▸ hWp

/-- Placement-generic `AbiCallOk` for LLVM 22 `libc++` 48-byte `std::set<ByteSlice>`
    `std::__1::__try_key_extraction_impl` (live-only veneers). -/
theorem libcxx_rbTree_tryKeyExtract48_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack))
    (hBal : rbLookupKey k t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock dqBuf)
            (treePtr + 8#64) xPtr (k, ()) .empty .empty zctx 0)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract48Spec nodeBlock dqBuf dqKey allocPre allocPost
        treePtr keyPtr keyData t k newStack) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_tryKeyExtract48_liveVeneers_fnSpecAt nodeBlock dqBuf dqKey allocPre allocPost
      treePtr keyPtr keyData t k newStack hMatch hCode hVen hBalDef hNew hBal)

/-- Placement-generic `FnSpecAt` for LLVM 22 `libc++` 48-byte `std::set<ByteSlice>`
    `std::__1::__try_key_extraction_impl` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_tryKeyExtract48_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack))
    (hBal : rbLookupKey k t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock dqBuf)
            (treePtr + 8#64) xPtr (k, ()) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract48CallSpec nodeBlock dqBuf dqKey allocPre allocPost
        treePtr keyPtr keyData t k newStack) :=
  libcxx_rbTree_tryKeyExtract48_liveVeneers_fnSpecAt nodeBlock dqBuf dqKey allocPre allocPost
    treePtr keyPtr keyData t k newStack hMatch hCode
    (Entails.trans hVen rbTryKeyExtract48LiveVeneersLoaded_of_atomVeneersLoaded)
    hBalDef hNew hBal

/-- Placement-generic `AbiCallOk` for LLVM 22 `libc++` 48-byte `std::set<ByteSlice>`
    `std::__1::__try_key_extraction_impl` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_tryKeyExtract48_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack))
    (hBal : rbLookupKey k t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock dqBuf)
            (treePtr + 8#64) xPtr (k, ()) .empty .empty zctx 0)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract48Spec nodeBlock dqBuf dqKey allocPre allocPost
        treePtr keyPtr keyData t k newStack) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_tryKeyExtract48_fnSpecAt nodeBlock dqBuf dqKey allocPre allocPost
      treePtr keyPtr keyData t k newStack hMatch hCode hVen hBalDef hNew hBal)

/-- Convenience `FnSpecAt` wiring `libcxx_tree_balance_after_insert_fnSpecAt` directly from a
    byte-matched `__tree_balance_after_insert` `CodeAtom` (live-only veneers). -/
theorem libcxx_rbTree_tryKeyExtract48_withBalance_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real balAtom : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl)
    (hBalMatch : isTreeBalanceAfterInsertAtom balAtom = true)
    (hBalCode : ctx ⊢ CodeAtomLoaded balAtom pl)
    (hBalAddr : pl.symAddr balSym = pl.atomAddr balAtom.id)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract48CallSpec nodeBlock dqBuf dqKey allocPre allocPost
        treePtr keyPtr keyData t k newStack) :=
  libcxx_rbTree_tryKeyExtract48_liveVeneers_fnSpecAt nodeBlock dqBuf dqKey allocPre allocPost
    treePtr keyPtr keyData t k newStack hMatch hCode hVen hBalDef hNew
    (fun _ xPtr zctx => by
      rw [hBalAddr]
      exact libcxx_tree_balance_after_insert_fnSpecAt (rbNodePay48 nodeBlock dqBuf)
        (treePtr + 8#64) xPtr (k, ()) .empty .empty zctx 0 hBalMatch hBalCode)

/-- Convenience `AbiCallOk` wiring `libcxx_tree_balance_after_insert_fnSpecAt` directly
    (live-only veneers). -/
theorem libcxx_rbTree_tryKeyExtract48_withBalance_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real balAtom : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl)
    (hBalMatch : isTreeBalanceAfterInsertAtom balAtom = true)
    (hBalCode : ctx ⊢ CodeAtomLoaded balAtom pl)
    (hBalAddr : pl.symAddr balSym = pl.atomAddr balAtom.id)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract48Spec nodeBlock dqBuf dqKey allocPre allocPost
        treePtr keyPtr keyData t k newStack) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_tryKeyExtract48_withBalance_liveVeneers_fnSpecAt nodeBlock dqBuf dqKey
      allocPre allocPost treePtr keyPtr keyData t k newStack
      hMatch hCode hVen hBalMatch hBalCode hBalAddr hBalDef hNew)

/-- Convenience `FnSpecAt` wiring `libcxx_tree_balance_after_insert_fnSpecAt` directly
    (`AtomVeneersLoaded`). -/
theorem libcxx_rbTree_tryKeyExtract48_withBalance_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real balAtom : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalMatch : isTreeBalanceAfterInsertAtom balAtom = true)
    (hBalCode : ctx ⊢ CodeAtomLoaded balAtom pl)
    (hBalAddr : pl.symAddr balSym = pl.atomAddr balAtom.id)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract48CallSpec nodeBlock dqBuf dqKey allocPre allocPost
        treePtr keyPtr keyData t k newStack) :=
  libcxx_rbTree_tryKeyExtract48_withBalance_liveVeneers_fnSpecAt nodeBlock dqBuf dqKey
    allocPre allocPost treePtr keyPtr keyData t k newStack hMatch hCode
    (Entails.trans hVen rbTryKeyExtract48LiveVeneersLoaded_of_atomVeneersLoaded)
    hBalMatch hBalCode hBalAddr hBalDef hNew

/-- Convenience `AbiCallOk` wiring `libcxx_tree_balance_after_insert_fnSpecAt` directly
    (`AtomVeneersLoaded`). -/
theorem libcxx_rbTree_tryKeyExtract48_withBalance_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real balAtom : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalMatch : isTreeBalanceAfterInsertAtom balAtom = true)
    (hBalCode : ctx ⊢ CodeAtomLoaded balAtom pl)
    (hBalAddr : pl.symAddr balSym = pl.atomAddr balAtom.id)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract48Spec nodeBlock dqBuf dqKey allocPre allocPost
        treePtr keyPtr keyData t k newStack) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_tryKeyExtract48_withBalance_fnSpecAt nodeBlock dqBuf dqKey
      allocPre allocPost treePtr keyPtr keyData t k newStack
      hMatch hCode hVen hBalMatch hBalCode hBalAddr hBalDef hNew)

/-- Convenience `FnSpecAt` for read-only (`.discarded`) `CxxByteSliceRefAt` keys:
    preserves `CxxByteSliceRefAt keyPtr dqKey .discarded k` in both existing and absent cases. -/
theorem libcxx_rbTree_tryKeyExtract48_ref_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack))
    (hBal : rbLookupKey k t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded)
            (treePtr + 8#64) xPtr (k, ()) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract48RefCallSpec nodeBlock dqKey allocPre allocPost
        treePtr keyPtr t k newStack) := by
  refine fnSpecAt_of_abiCallOk ?_
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [rbTryKeyExtract48RefCallSpec, CallSpec.toAbiSpec, CallSpec.fn4_pair,
    CallSpec.a64, CallSig.c, CallSig.readArgs, CxxByteSliceRefAt]
  rw [show RegLoc.gprs 4 = [RegLoc.x 0, RegLoc.x 1, RegLoc.x 2, RegLoc.x 3] from rfl]
  dsimp only [List.map, RegLoc.read, readGpr8, CallSpec.listGetD, AbiVal.as64]
  refine Reaches.conseq (by sep_perm :
    _ ⊢ (∃ₛ dataPtr : BitVec 64,
          CxxSliceHdrAt keyPtr dqKey dataPtr k.length ∗
          ptsTo dataPtr .discarded k ∗
          ⌜dataPtr.toNat + k.length ≤ 2 ^ 64⌝) ∗ _) (fun _ => Entails.rfl) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun keyData => ?_
  have hBase := libcxx_rbTree_tryKeyExtract48_liveVeneers_abi_ok nodeBlock .discarded dqKey
    allocPre allocPost treePtr keyPtr keyData t k newStack
    hMatch hCode hVen hBalDef hNew hBal
  have hFr := AbiCallOk.frame (ptsTo keyData .discarded k ∗ ⌜keyData.toNat + k.length ≤ 2 ^ 64⌝) hBase
  have hCall := hFr rb0 (64 + newStack) hsp (Nat.le_refl _)
  refine Reaches.conseq ?_ (fun pc' => ?_) hCall
  · dsimp only [AbiSpec.frame, rbTryKeyExtract48Spec, rbTryKeyExtract48CallSpec,
      CallSpec.toAbiSpec, CallSpec.fn4_pair, CallSpec.a64, CallSig.c, CallSig.readArgs]
    rw [show RegLoc.gprs 4 = [RegLoc.x 0, RegLoc.x 1, RegLoc.x 2, RegLoc.x 3] from rfl]
    dsimp only [List.map, RegLoc.read, readGpr8, CallSpec.listGetD, AbiVal.as64]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜keyData.toNat + k.length ≤ 2 ^ 64⌝ ∗
          ⌜rb0.x1 = treePtr ∧
           rb0.x3 = keyPtr ∧
           RbPtrTreeSorted t ∧
           (rbLookupKey k t.toEntries = none → t.size + 1 < 2 ^ 64)⌝ ∗
          ptsTo keyData .discarded k ∗ _) ?_
    refine pure_sepConj_elim_left fun hWrap => pure_sepConj_elim_left fun ⟨h1, h3, hs, hsz⟩ => ?_
    refine Entails.trans (pure_sepConj_intro_left
      (φ := rb0.x1 = treePtr ∧ rb0.x3 = keyPtr ∧ RbPtrTreeSorted t ∧
            (rbLookupKey k t.toEntries = none → t.size + 1 < 2 ^ 64) ∧
            keyData.toNat + k.length ≤ 2 ^ 64)
      ⟨h1, h3, hs, hsz, hWrap⟩ Entails.rfl) ?_
    refine Entails.trans (pure_sepConj_intro_left (φ := keyData.toNat + k.length ≤ 2 ^ 64)
      hWrap Entails.rfl) ?_
    sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [AbiSpec.frame, rbTryKeyExtract48Spec, rbTryKeyExtract48CallSpec,
      CallSpec.toAbiSpec, CallSpec.fn4_pair, CallSpec.a64, CallSig.c, CallSig.readArgs,
      CallSig.readRets]
    rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
    dsimp only [List.map, RegLoc.read, readGpr8, CallSpec.listGetD, AbiVal.as64]
    rw [sepExists_sepConj_left]
    refine sepExists_mono fun t' => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (⌜RbTryKeyExtract48Post t t' k rb'.x0 rb'.x1⌝ ∗
           CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t') ∗
          (CxxSliceHdrAt keyPtr dqKey keyData k.length ∗ ptsTo keyData .discarded k ∗
           ⌜keyData.toNat + k.length ≤ 2 ^ 64⌝) ∗
          (if (rbLookupKey k t.toEntries).isNone then allocPost
           else ptsTo keyData .discarded k ∗ allocPre)) ?_
    have hSliceRe :
        (CxxSliceHdrAt keyPtr dqKey keyData k.length ∗ ptsTo keyData .discarded k ∗
         ⌜keyData.toNat + k.length ≤ 2 ^ 64⌝) ⊢
        (∃ₛ dataPtr : BitVec 64,
          CxxSliceHdrAt keyPtr dqKey dataPtr k.length ∗ ptsTo dataPtr .discarded k ∗
          ⌜dataPtr.toNat + k.length ≤ 2 ^ 64⌝) :=
      sepExists_intro
        (fun dataPtr : BitVec 64 =>
          CxxSliceHdrAt keyPtr dqKey dataPtr k.length ∗ ptsTo dataPtr .discarded k ∗
          ⌜dataPtr.toNat + k.length ≤ 2 ^ 64⌝)
        keyData
    have hTail :
        (if (rbLookupKey k t.toEntries).isNone then allocPost
         else ptsTo keyData .discarded k ∗ allocPre) ⊢
        (if (rbLookupKey k t.toEntries).isNone then allocPost else allocPre) := by
      cases (rbLookupKey k t.toEntries).isNone
      · exact sepConj_elim_right _ _
      · exact Entails.rfl
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hSliceRe hTail)) ?_
    sep_perm

/-- Convenience `FnSpecAt` for read-only (`.discarded`) `CxxByteSliceRefAt` keys
    (`AtomVeneersLoaded`). -/
theorem libcxx_rbTree_tryKeyExtract48_ref_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqKey : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey k t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNodeCallSpec nodeBlock allocPre allocPost 48 newStack))
    (hBal : rbLookupKey k t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded)
            (treePtr + 8#64) xPtr (k, ()) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract48RefCallSpec nodeBlock dqKey allocPre allocPost
        treePtr keyPtr t k newStack) :=
  libcxx_rbTree_tryKeyExtract48_ref_liveVeneers_fnSpecAt nodeBlock dqKey allocPre allocPost
    treePtr keyPtr t k newStack hMatch hCode
    (Entails.trans hVen rbTryKeyExtract48LiveVeneersLoaded_of_atomVeneersLoaded)
    hBalDef hNew hBal

/-- `CxxAbiIface` specialization of `libcxx_rbTree_tryKeyExtract48_withBalance_liveVeneers_fnSpecAt`,
    wiring `cxx.new_ok_in_ctx` for `_Znwm(48)` and `libcxx_tree_balance_after_insert_fnSpecAt`
    for `__tree_balance_after_insert`. -/
theorem libcxx_rbTree_tryKeyExtract48_cxxAbi_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real balAtom : CodeAtom} {balSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqBuf dqKey : Dfrac)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hPhys : rbLookupKey k t.toEntries = none → Mallocng.Pure.mallocPhysCost 48 ≤ physAvail)
    (hSlots : rbLookupKey k t.toEntries = none → Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl)
    (hBalMatch : isTreeBalanceAfterInsertAtom balAtom = true)
    (hBalCode : ctx ⊢ CodeAtomLoaded balAtom pl)
    (hBalAddr : pl.symAddr balSym = pl.atomAddr balAtom.id)
    (hBalDef : pl.undefWeak balSym = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract48CxxAbiCallSpec cxx dqBuf dqKey treePtr keyPtr keyData t k
        physAvail slotsAvail) :=
  libcxx_rbTree_tryKeyExtract48_withBalance_liveVeneers_fnSpecAt cxx.Block dqBuf dqKey
    (cxx.Heap physAvail slotsAvail)
    (cxx.Heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))
    treePtr keyPtr keyData t k cxx.newStackNeed
    hMatch hCode hVen hBalMatch hBalCode hBalAddr hBalDef
    (fun hNone => cxxAbi_rbTreeNew48_fnSpecAt cxx hCxx physAvail slotsAvail
      (hPhys hNone) (hSlots hNone))

/-- `CxxAbiIface` `AbiCallOk` specialization (live-only veneers). -/
theorem libcxx_rbTree_tryKeyExtract48_cxxAbi_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real balAtom : CodeAtom} {balSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqBuf dqKey : Dfrac)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hPhys : rbLookupKey k t.toEntries = none → Mallocng.Pure.mallocPhysCost 48 ≤ physAvail)
    (hSlots : rbLookupKey k t.toEntries = none → Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract48LiveVeneersLoaded real pl)
    (hBalMatch : isTreeBalanceAfterInsertAtom balAtom = true)
    (hBalCode : ctx ⊢ CodeAtomLoaded balAtom pl)
    (hBalAddr : pl.symAddr balSym = pl.atomAddr balAtom.id)
    (hBalDef : pl.undefWeak balSym = false) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract48CxxAbiSpec cxx dqBuf dqKey treePtr keyPtr keyData t k
        physAvail slotsAvail) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_tryKeyExtract48_cxxAbi_liveVeneers_fnSpecAt cxx hCxx dqBuf dqKey
      treePtr keyPtr keyData t k physAvail slotsAvail hPhys hSlots
      hMatch hCode hVen hBalMatch hBalCode hBalAddr hBalDef)

/-- `CxxAbiIface` `FnSpecAt` specialization (`AtomVeneersLoaded`). -/
theorem libcxx_rbTree_tryKeyExtract48_cxxAbi_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real balAtom : CodeAtom} {balSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqBuf dqKey : Dfrac)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hPhys : rbLookupKey k t.toEntries = none → Mallocng.Pure.mallocPhysCost 48 ≤ physAvail)
    (hSlots : rbLookupKey k t.toEntries = none → Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalMatch : isTreeBalanceAfterInsertAtom balAtom = true)
    (hBalCode : ctx ⊢ CodeAtomLoaded balAtom pl)
    (hBalAddr : pl.symAddr balSym = pl.atomAddr balAtom.id)
    (hBalDef : pl.undefWeak balSym = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract48CxxAbiCallSpec cxx dqBuf dqKey treePtr keyPtr keyData t k
        physAvail slotsAvail) :=
  libcxx_rbTree_tryKeyExtract48_cxxAbi_liveVeneers_fnSpecAt cxx hCxx dqBuf dqKey
    treePtr keyPtr keyData t k physAvail slotsAvail hPhys hSlots
    hMatch hCode (Entails.trans hVen rbTryKeyExtract48LiveVeneersLoaded_of_atomVeneersLoaded)
    hBalMatch hBalCode hBalAddr hBalDef

/-- `CxxAbiIface` `AbiCallOk` specialization (`AtomVeneersLoaded`). -/
theorem libcxx_rbTree_tryKeyExtract48_cxxAbi_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real balAtom : CodeAtom} {balSym : String}
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dqBuf dqKey : Dfrac)
    (treePtr keyPtr keyData : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (k : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hPhys : rbLookupKey k t.toEntries = none → Mallocng.Pure.mallocPhysCost 48 ≤ physAvail)
    (hSlots : rbLookupKey k t.toEntries = none → Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail)
    (hMatch : isRbTryKeyExtract48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalMatch : isTreeBalanceAfterInsertAtom balAtom = true)
    (hBalCode : ctx ⊢ CodeAtomLoaded balAtom pl)
    (hBalAddr : pl.symAddr balSym = pl.atomAddr balAtom.id)
    (hBalDef : pl.undefWeak balSym = false) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract48CxxAbiSpec cxx dqBuf dqKey treePtr keyPtr keyData t k
        physAvail slotsAvail) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_tryKeyExtract48_cxxAbi_fnSpecAt cxx hCxx dqBuf dqKey
      treePtr keyPtr keyData t k physAvail slotsAvail hPhys hSlots
      hMatch hCode hVen hBalMatch hBalCode hBalAddr hBalDef)

end -- public section

end VerifiedLibraries.Libcxx.RbTree
