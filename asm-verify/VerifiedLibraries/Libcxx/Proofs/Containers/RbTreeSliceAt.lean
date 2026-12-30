/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTreeSlice
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbPtrTreeAt
import ProofLib.Arm64.Sep.Tactics

/-!
# Byte-Slice Keyed `std::__tree` Spatial Predicates (`VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeSliceAt`)

Separation-logic ownership predicates for LLVM `libc++` `std::__tree` instances over
`RbPtrTree` (`VerifiedLibraries.Libcxx.Proofs.Containers.RbPtrTreeAt`) and byte-slice keys
(`VerifiedLibraries.Libcxx.Proofs.Pure.RbTreeSlice`):
- `CxxRbHeaderAt`: 24-byte `std::__tree` header (`+0: __begin_node_`, `+8: __end_node_.__left_`,
  `+16: __size_`).
- `CxxRbPtrTreeAt`: full red-black tree ownership combining `CxxRbHeaderAt` and `RbPtrTreeOwn`,
  with split/join helpers for `RbTreeOps` (`__tree_balance_after_insert` and `__tree_remove`),
  plus automatic `AllPtrsNe (treePtr + 8#64)` derivation from exclusive `.full` separation.
- `CxxSliceHdrAt`, `CxxByteSliceRefAt`, `CxxByteSliceAt`: 16-byte `{ptr, len}` byte slices
  (`std::string_view` / raw `(ptr, len)` pairs) with single- and split-`Dfrac` ownership.
- Generic node-payload builders (`rbNodePayWithPad`, `rbNodePay48`, `rbNodePay72`, `rbNodePay88`)
  and concrete byte-slice node payloads for 48-byte set nodes (`+32..+47: Slice16`), 72-byte
  map nodes (`+32..+47: Slice16`, `+48..+71: 24B value`), and 88-byte map nodes (`+32..+47: Slice16`,
  `+48..+87: 40B POD value`), together with `*_to_uninit` reclamation lemmas for `__tree_deleter`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 AtomSep
open VerifiedLibraries.Libcxx.Pure

/-! ## 1. 24-Byte `std::__tree` Header & Full `CxxRbPtrTreeAt` Ownership -/

/-- Exclusive ownership of the 24-byte LLVM `libc++` `std::__tree` header:
    `+0`: `__begin_node_` (`beginPtr`),
    `+8`: `__pair1_.__value_.__left_` (`rootPtr`, the end-node slot),
    `+16`: `__pair3_.__value_` (`sz`). -/
@[expose] def CxxRbHeaderAt (treePtr beginPtr rootPtr : BitVec 64) (sz : Nat) : SepProp :=
  ⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
    sz < 2 ^ 64⌝ ∗
  ptsTo treePtr .full (leBytes64 beginPtr) ∗
  ptsTo (treePtr + 8#64) .full (leBytes64 rootPtr) ∗
  ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 sz))

/-- Full pointer-labeled `std::__tree` ownership combining the 24-byte header at `treePtr` with
    `RbPtrTreeOwn pay (treePtr + 8#64) t`, `t.RbInv`, and `RbEndNodeWf (treePtr + 8#64)`. -/
@[expose] def CxxRbPtrTreeAt {α : Type} (pay : BitVec 64 → α → SepProp)
    (treePtr : BitVec 64) (t : RbPtrTree α) : SepProp :=
  CxxRbHeaderAt treePtr (t.leftmostPtr (treePtr + 8#64)) t.rootPtr t.size ∗
  RbPtrTreeOwn pay (treePtr + 8#64) t ∗
  ⌜t.RbInv ∧ RbEndNodeWf (treePtr + 8#64)⌝

/-- A valid 24-byte `std::__tree` header address implies `RbEndNodeWf (treePtr + 8#64)`. -/
theorem rbEndNodeWf_of_treeHeader {treePtr : BitVec 64}
    (halign : treePtr.toNat % 8 = 0)
    (hwrap : treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64) :
    RbEndNodeWf (treePtr + 8#64) := by
  have h8 : (treePtr + 8#64).toNat = treePtr.toNat + 8 := by
    have htree : treePtr.toNat + 24 ≤ 2 ^ 64 := hwrap
    bv_omega
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have := congrArg BitVec.toNat heq
    simp only [h8, BitVec.toNat_ofNat] at this
    omega
  · rw [h8]; omega
  · have htree : treePtr.toNat + 24 ≤ 2 ^ 64 := hwrap
    rw [h8]; omega

/-- Any `RbPtrTreeOwn` disjoint from a `.full` 8-byte `ptsTo addr` satisfies `t.AllPtrsNe addr`. -/
theorem rbPtrTreeOwn_allPtrsNe_of_ptsTo {α : Type} (pay : BitVec 64 → α → SepProp)
    (addr w : BitVec 64) :
    ∀ (par : BitVec 64) (t : RbPtrTree α),
      (ptsTo addr .full (leBytes64 w) ∗ RbPtrTreeOwn pay par t) ⊢
        (ptsTo addr .full (leBytes64 w) ∗ RbPtrTreeOwn pay par t) ∗ ⌜t.AllPtrsNe addr⌝
  | _, .empty => by
    exact pure_sepConj_intro_right trivial Entails.rfl
  | par, .node n b a l r => by
    rw [rbPtrTreeOwn_node_eq]
    refine entails_ne_node_root (pay := pay) (p := addr) (par := par) (w := w)
      (n := n) (b := b) (a := a) (l := l) (r := r)
      (by rw [rbPtrTreeOwn_node_eq]; exact Entails.rfl) fun hne => ?_
    have ihl := rbPtrTreeOwn_allPtrsNe_of_ptsTo pay addr w n l
    have ihr := rbPtrTreeOwn_allPtrsNe_of_ptsTo pay addr w n r
    have h1 :
        (ptsTo addr .full (leBytes64 w) ∗
          (RbNodeFieldsOwn pay n l.rootPtr r.rootPtr par b a ∗
           RbPtrTreeOwn pay n l ∗ RbPtrTreeOwn pay n r)) ⊢
        ((ptsTo addr .full (leBytes64 w) ∗ RbPtrTreeOwn pay n l) ∗
          RbNodeFieldsOwn pay n l.rootPtr r.rootPtr par b a ∗ RbPtrTreeOwn pay n r) := by
      sep_perm
    refine Entails.trans h1 ?_
    refine Entails.trans (sepConj_mono_left _ ihl) ?_
    have h2 :
        (((ptsTo addr .full (leBytes64 w) ∗ RbPtrTreeOwn pay n l) ∗ ⌜l.AllPtrsNe addr⌝) ∗
          RbNodeFieldsOwn pay n l.rootPtr r.rootPtr par b a ∗ RbPtrTreeOwn pay n r) ⊢
        (⌜l.AllPtrsNe addr⌝ ∗
          ((ptsTo addr .full (leBytes64 w) ∗ RbPtrTreeOwn pay n r) ∗
            RbNodeFieldsOwn pay n l.rootPtr r.rootPtr par b a ∗ RbPtrTreeOwn pay n l)) := by
      sep_perm
    refine Entails.trans h2 (pure_sepConj_elim_left fun hl => ?_)
    refine Entails.trans (sepConj_mono_left _ ihr) ?_
    have h3 :
        (((ptsTo addr .full (leBytes64 w) ∗ RbPtrTreeOwn pay n r) ∗ ⌜r.AllPtrsNe addr⌝) ∗
          RbNodeFieldsOwn pay n l.rootPtr r.rootPtr par b a ∗ RbPtrTreeOwn pay n l) ⊢
        (⌜r.AllPtrsNe addr⌝ ∗
          (ptsTo addr .full (leBytes64 w) ∗
            (RbNodeFieldsOwn pay n l.rootPtr r.rootPtr par b a ∗
             RbPtrTreeOwn pay n l ∗ RbPtrTreeOwn pay n r))) := by
      sep_perm
    refine Entails.trans h3 (pure_sepConj_elim_left fun hr => ?_)
    exact pure_sepConj_intro_right ⟨Ne.symm hne, hl, hr⟩ Entails.rfl

/-- Derive `t.AllPtrsNe (treePtr + 8#64)` directly from `CxxRbPtrTreeAt pay treePtr t`. -/
theorem cxxRbPtrTreeAt_allPtrsNe {α : Type} (pay : BitVec 64 → α → SepProp)
    (treePtr : BitVec 64) (t : RbPtrTree α) :
    CxxRbPtrTreeAt pay treePtr t ⊢
      CxxRbPtrTreeAt pay treePtr t ∗ ⌜t.AllPtrsNe (treePtr + 8#64)⌝ := by
  unfold CxxRbPtrTreeAt CxxRbHeaderAt
  have h1 :
      ((⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
          t.size < 2 ^ 64⌝ ∗
        ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size))) ∗
        RbPtrTreeOwn pay (treePtr + 8#64) t ∗
        ⌜t.RbInv ∧ RbEndNodeWf (treePtr + 8#64)⌝) ⊢
      ((ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗ RbPtrTreeOwn pay (treePtr + 8#64) t) ∗
        (⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
          t.size < 2 ^ 64⌝ ∗
        ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
        ⌜t.RbInv ∧ RbEndNodeWf (treePtr + 8#64)⌝)) := by
    sep_perm
  refine Entails.trans h1 ?_
  refine Entails.trans
    (sepConj_mono_left _ (rbPtrTreeOwn_allPtrsNe_of_ptsTo pay (treePtr + 8#64) t.rootPtr
      (treePtr + 8#64) t)) ?_
  sep_perm

/-- Construct an empty `CxxRbPtrTreeAt` from an initialized 24-byte header
    `{begin := treePtr + 8#64, root := 0#64, size := 0}`. -/
theorem cxxRbPtrTreeAt_empty_intro {α : Type} (pay : BitVec 64 → α → SepProp)
    (treePtr : BitVec 64) :
    CxxRbHeaderAt treePtr (treePtr + 8#64) 0#64 0 ⊢
      CxxRbPtrTreeAt pay treePtr (.empty : RbPtrTree α) := by
  unfold CxxRbPtrTreeAt CxxRbHeaderAt
  refine pure_sepConj_elim_left fun h => ?_
  have hend : RbEndNodeWf (treePtr + 8#64) := rbEndNodeWf_of_treeHeader h.2.1 h.2.2.1
  have h1 :
      (ptsTo treePtr .full (leBytes64 (treePtr + 8#64)) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 0#64) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 0))) ⊢
      ((⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
          (RbPtrTree.empty : RbPtrTree α).size < 2 ^ 64⌝ ∗
        ptsTo treePtr .full (leBytes64 ((RbPtrTree.empty : RbPtrTree α).leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 (RbPtrTree.empty : RbPtrTree α).rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (RbPtrTree.empty : RbPtrTree α).size))) ∗
        RbPtrTreeOwn pay (treePtr + 8#64) (.empty : RbPtrTree α) ∗
        ⌜(RbPtrTree.empty : RbPtrTree α).RbInv ∧ RbEndNodeWf (treePtr + 8#64)⌝) := by
    simp only [RbPtrTree.leftmostPtr, RbPtrTree.rootPtr, RbPtrTree.size, RbPtrTreeOwn]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left h Entails.rfl))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_right ⟨RbPtrTree.rbInv_init, hend⟩ Entails.rfl))
    sep_perm
  exact h1

/-- Split `CxxRbPtrTreeAt` into its individual header slots, subtree ownership, and pure
    invariants (including `t.AllPtrsNe (treePtr + 8#64)` for `RbTreeOps`). -/
theorem cxxRbPtrTreeAt_split {α : Type} (pay : BitVec 64 → α → SepProp)
    (treePtr : BitVec 64) (t : RbPtrTree α) :
    CxxRbPtrTreeAt pay treePtr t ⊢
      ⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
        t.size < 2 ^ 64 ∧ t.RbInv ∧ RbEndNodeWf (treePtr + 8#64) ∧
        t.AllPtrsNe (treePtr + 8#64)⌝ ∗
      ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrTreeOwn pay (treePtr + 8#64) t := by
  refine Entails.trans (cxxRbPtrTreeAt_allPtrsNe pay treePtr t) ?_
  unfold CxxRbPtrTreeAt CxxRbHeaderAt
  have h1 :
      (((⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
            t.size < 2 ^ 64⌝ ∗
          ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
          ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
          ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size))) ∗
          RbPtrTreeOwn pay (treePtr + 8#64) t ∗
          ⌜t.RbInv ∧ RbEndNodeWf (treePtr + 8#64)⌝) ∗
        ⌜t.AllPtrsNe (treePtr + 8#64)⌝) ⊢
      (⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
          t.size < 2 ^ 64⌝ ∗
        ⌜t.RbInv ∧ RbEndNodeWf (treePtr + 8#64)⌝ ∗
        ⌜t.AllPtrsNe (treePtr + 8#64)⌝ ∗
        ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
        RbPtrTreeOwn pay (treePtr + 8#64) t) := by
    sep_perm
  refine Entails.trans h1 (pure_sepConj_elim_left fun h1p =>
    pure_sepConj_elim_left fun h2p => pure_sepConj_elim_left fun h3p => ?_)
  exact pure_sepConj_intro_left ⟨h1p.1, h1p.2.1, h1p.2.2.1, h1p.2.2.2, h2p.1, h2p.2, h3p⟩ Entails.rfl

/-- Join the postcondition `RbBalPost` of `__tree_balance_after_insert` with the updated
    `__begin_node_` and `__size_` header slots back into `CxxRbPtrTreeAt`. -/
theorem cxxRbPtrTreeAt_of_rbBalPost {α : Type} (pay : BitVec 64 → α → SepProp)
    (treePtr : BitVec 64) (refTree : RbPtrTree α)
    (hptr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hsz : refTree.size < 2 ^ 64) :
    (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 refTree.size)) ∗
     RbBalPost pay (treePtr + 8#64) refTree) ⊢
      ∃ₛ newTree : RbPtrTree α,
        ⌜newTree.toEntries = refTree.toEntries⌝ ∗
        CxxRbPtrTreeAt pay treePtr newTree := by
  unfold RbBalPost
  rw [sepExists_sepConj_right, sepExists_sepConj_right]
  refine sepExists_elim fun newTree => ?_
  have h1 :
      (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 refTree.size)) ∗
       (⌜newTree.toEntries = refTree.toEntries ∧ newTree.RbInv ∧
          newTree.AllPtrsNe (treePtr + 8#64)⌝ ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 newTree.rootPtr) ∗
        RbPtrTreeOwn pay (treePtr + 8#64) newTree)) ⊢
      (⌜newTree.toEntries = refTree.toEntries ∧ newTree.RbInv ∧
          newTree.AllPtrsNe (treePtr + 8#64)⌝ ∗
        ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 newTree.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 refTree.size)) ∗
        RbPtrTreeOwn pay (treePtr + 8#64) newTree) := by
    sep_perm
  refine Entails.trans h1 (pure_sepConj_elim_left fun ⟨heq, hinv, _⟩ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ newTree)
  have hlm : refTree.leftmostPtr (treePtr + 8#64) = newTree.leftmostPtr (treePtr + 8#64) :=
    (leftmostPtr_of_toEntries_eq (treePtr + 8#64) heq).symm
  have hszEq : refTree.size = newTree.size := (size_of_toEntries_eq heq).symm
  rw [hlm, hszEq]
  have hsz' : newTree.size < 2 ^ 64 := hszEq ▸ hsz
  have hend : RbEndNodeWf (treePtr + 8#64) := rbEndNodeWf_of_treeHeader hptr.2.1 hptr.2.2
  unfold CxxRbPtrTreeAt CxxRbHeaderAt
  refine pure_sepConj_intro_left heq ?_
  have h2 :
      (ptsTo treePtr .full (leBytes64 (newTree.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 newTree.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 newTree.size)) ∗
       RbPtrTreeOwn pay (treePtr + 8#64) newTree) ⊢
      ((ptsTo treePtr .full (leBytes64 (newTree.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 newTree.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 newTree.size))) ∗
       RbPtrTreeOwn pay (treePtr + 8#64) newTree) := by
    sep_perm
  refine Entails.trans h2 ?_
  exact sepConj_mono (pure_sepConj_intro_left ⟨hptr.1, hptr.2.1, hptr.2.2, hsz'⟩ Entails.rfl)
    (pure_sepConj_intro_right ⟨hinv, hend⟩ Entails.rfl)

/-- Join the postcondition `RbRemTreePost` of `__tree_remove` with the updated `__begin_node_`
    and `__size_` header slots back into `CxxRbPtrTreeAt`. -/
theorem cxxRbPtrTreeAt_of_rbRemTreePost {α : Type} (pay : BitVec 64 → α → SepProp)
    (treePtr : BitVec 64) (remEntries : List (BitVec 64 × α))
    (hptr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hsz : remEntries.length < 2 ^ 64) :
    (ptsTo treePtr .full (leBytes64 ((remEntries.head?.map Prod.fst).getD (treePtr + 8#64))) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 remEntries.length)) ∗
     RbRemTreePost pay (treePtr + 8#64) remEntries) ⊢
      ∃ₛ newTree : RbPtrTree α,
        ⌜newTree.toEntries = remEntries⌝ ∗
        CxxRbPtrTreeAt pay treePtr newTree := by
  unfold RbRemTreePost
  rw [sepExists_sepConj_right, sepExists_sepConj_right]
  refine sepExists_elim fun newTree => ?_
  have h1 :
      (ptsTo treePtr .full (leBytes64 ((remEntries.head?.map Prod.fst).getD (treePtr + 8#64))) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 remEntries.length)) ∗
       (⌜newTree.toEntries = remEntries ∧ newTree.RbInv ∧
          newTree.AllPtrsNe (treePtr + 8#64)⌝ ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 newTree.rootPtr) ∗
        RbPtrTreeOwn pay (treePtr + 8#64) newTree)) ⊢
      (⌜newTree.toEntries = remEntries ∧ newTree.RbInv ∧
          newTree.AllPtrsNe (treePtr + 8#64)⌝ ∗
        ptsTo treePtr .full (leBytes64 ((remEntries.head?.map Prod.fst).getD (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 newTree.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 remEntries.length)) ∗
        RbPtrTreeOwn pay (treePtr + 8#64) newTree) := by
    sep_perm
  refine Entails.trans h1 (pure_sepConj_elim_left fun ⟨heq, hinv, _⟩ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ newTree)
  have hlm : (remEntries.head?.map Prod.fst).getD (treePtr + 8#64) =
      newTree.leftmostPtr (treePtr + 8#64) := by
    rw [RbPtrTree.leftmostPtr_eq_head?, heq]
  have hszEq : remEntries.length = newTree.size := by
    rw [RbPtrTree.size_eq_toEntries_length, heq]
  rw [hlm, hszEq]
  have hsz' : newTree.size < 2 ^ 64 := hszEq ▸ hsz
  have hend : RbEndNodeWf (treePtr + 8#64) := rbEndNodeWf_of_treeHeader hptr.2.1 hptr.2.2
  unfold CxxRbPtrTreeAt CxxRbHeaderAt
  refine pure_sepConj_intro_left heq ?_
  have h2 :
      (ptsTo treePtr .full (leBytes64 (newTree.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 newTree.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 newTree.size)) ∗
       RbPtrTreeOwn pay (treePtr + 8#64) newTree) ⊢
      ((ptsTo treePtr .full (leBytes64 (newTree.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 newTree.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 newTree.size))) ∗
       RbPtrTreeOwn pay (treePtr + 8#64) newTree) := by
    sep_perm
  refine Entails.trans h2 ?_
  exact sepConj_mono (pure_sepConj_intro_left ⟨hptr.1, hptr.2.1, hptr.2.2, hsz'⟩ Entails.rfl)
    (pure_sepConj_intro_right ⟨hinv, hend⟩ Entails.rfl)

/-- Split `CxxRbPtrTreeAt` focused at a zipper `zctx` and subtree `sub` into the header slots,
    `RbPtrZipperOwn`, and `RbPtrTreeOwn` (ready for `RbTreeOps` insertion or removal). -/
theorem cxxRbPtrTreeAt_split_zipper {α : Type} (pay : BitVec 64 → α → SepProp)
    (treePtr : BitVec 64) (zctx : List (RbPtrStep α)) (sub : RbPtrTree α) :
    CxxRbPtrTreeAt pay treePtr (rbPlugZipper zctx sub) ⊢
      ⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
        (rbPlugZipper zctx sub).size < 2 ^ 64 ∧ (rbPlugZipper zctx sub).RbInv ∧
        RbEndNodeWf (treePtr + 8#64) ∧ (rbPlugZipper zctx sub).AllPtrsNe (treePtr + 8#64)⌝ ∗
      ptsTo treePtr .full (leBytes64 ((rbPlugZipper zctx sub).leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 (rbPlugZipper zctx sub).rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (rbPlugZipper zctx sub).size)) ∗
      RbPtrZipperOwn pay (treePtr + 8#64) sub.rootPtr zctx ∗
      RbPtrTreeOwn pay (rbZipperPar (treePtr + 8#64) zctx) sub := by
  refine Entails.trans (cxxRbPtrTreeAt_split pay treePtr (rbPlugZipper zctx sub)) ?_
  rw [rbPtrZipperOwn_plug_eq pay (treePtr + 8#64) zctx sub]
  sep_perm

/-! ## 2. 16-Byte `{ptr, len}` Byte-Slice Predicates (`CxxSliceHdrAt`, `CxxByteSliceAt`) -/

/-- Ownership of a 16-byte `{+0: dataPtr, +8: len}` slice header (`std::string_view` / byte span). -/
@[expose] def CxxSliceHdrAt (p : BitVec 64) (dq : Dfrac) (dataPtr : BitVec 64) (len : Nat) :
    SepProp :=
  ⌜p.toNat + 16 ≤ 2 ^ 64 ∧ len < 2 ^ 64⌝ ∗
  ptsTo p dq (leBytes64 dataPtr) ∗
  ptsTo (p + 8#64) dq (leBytes64 (BitVec.ofNat 64 len))

/-- Ownership of a 16-byte byte slice at `p` whose header has fraction `dqHdr` and whose backing
    byte buffer `bs` has fraction `dqBuf`. -/
@[expose] def CxxByteSliceRefAt (p : BitVec 64) (dqHdr dqBuf : Dfrac)
    (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ dataPtr : BitVec 64,
    CxxSliceHdrAt p dqHdr dataPtr bs.length ∗
    ptsTo dataPtr dqBuf bs ∗
    ⌜dataPtr.toNat + bs.length ≤ 2 ^ 64⌝

/-- Ownership of a 16-byte byte slice at `p` (`{+0: ptr, +8: len}` + `ptsTo ptr dq bs`). -/
@[expose] def CxxByteSliceAt (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  CxxByteSliceRefAt p dq dq bs

theorem cxxSliceHdrAt_to_ptsTo16 (p : BitVec 64) (dq : Dfrac) (dataPtr : BitVec 64) (len : Nat) :
    CxxSliceHdrAt p dq dataPtr len ⊢
      ptsTo p dq (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 len)) := by
  unfold CxxSliceHdrAt
  refine pure_sepConj_elim_left fun _ => ?_
  have h : ptsTo p dq (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 len)) =
      (ptsTo p dq (leBytes64 dataPtr) ∗ ptsTo (p + 8#64) dq (leBytes64 (BitVec.ofNat 64 len))) := by
    have h0 := ptsTo_append (addr := p) (dq := dq)
      (bs1 := leBytes64 dataPtr) (bs2 := leBytes64 (BitVec.ofNat 64 len))
      (by show 8 + 8 ≤ 2 ^ 64; omega)
    have hlen : (leBytes64 dataPtr).length = 8 := rfl
    simpa [hlen] using h0
  rw [h]
  exact Entails.rfl

theorem ptsTo16_to_cxxSliceHdrAt (p : BitVec 64) (dq : Dfrac) (dataPtr : BitVec 64) (len : Nat)
    (hp : p.toNat + 16 ≤ 2 ^ 64) (hlen : len < 2 ^ 64) :
    ptsTo p dq (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 len)) ⊢
      CxxSliceHdrAt p dq dataPtr len := by
  unfold CxxSliceHdrAt
  refine pure_sepConj_intro_left ⟨hp, hlen⟩ ?_
  have h : ptsTo p dq (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 len)) =
      (ptsTo p dq (leBytes64 dataPtr) ∗ ptsTo (p + 8#64) dq (leBytes64 (BitVec.ofNat 64 len))) := by
    have h0 := ptsTo_append (addr := p) (dq := dq)
      (bs1 := leBytes64 dataPtr) (bs2 := leBytes64 (BitVec.ofNat 64 len))
      (by show 8 + 8 ≤ 2 ^ 64; omega)
    have hl : (leBytes64 dataPtr).length = 8 := rfl
    simpa [hl] using h0
  rw [h]
  exact Entails.rfl

/-- Reclaim a `.full` 16-byte slice header into `ptsToUninit p 16`. -/
theorem cxxSliceHdrAt_to_uninit (p : BitVec 64) (dataPtr : BitVec 64) (len : Nat) :
    CxxSliceHdrAt p .full dataPtr len ⊢ |==> ptsToUninit p 16 := by
  refine Entails.trans (cxxSliceHdrAt_to_ptsTo16 p .full dataPtr len) ?_
  have hlen : (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 len)).length = 16 := rfl
  simpa [hlen] using ptsTo_uninit_of_full p (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 len))

/-- Reclaim a `.full` 16-byte slice header inside `CxxByteSliceRefAt` while preserving the
    borrowed backing buffer `ptsTo dataPtr dqBuf bs` (or dropping it via affine logic). -/
theorem cxxByteSliceRefAt_hdr_to_uninit (p : BitVec 64) (dqBuf : Dfrac) (bs : List (BitVec 8)) :
    CxxByteSliceRefAt p .full dqBuf bs ⊢ |==> ptsToUninit p 16 := by
  unfold CxxByteSliceRefAt
  refine sepExists_elim fun dataPtr => ?_
  refine Entails.trans (sepConj_elim_left _ _) (cxxSliceHdrAt_to_uninit p dataPtr bs.length)

theorem cxxByteSliceAt_hdr_to_uninit (p : BitVec 64) (bs : List (BitVec 8)) :
    CxxByteSliceAt p .full bs ⊢ |==> ptsToUninit p 16 :=
  cxxByteSliceRefAt_hdr_to_uninit p .full bs

/-! ## 3. Generic Node-Payload Helpers (48B Set, 72B Map, 88B Map) & `*_to_uninit` -/

/-- Standard LLVM `libc++` node payload wrapper bundling the 7-byte header tail padding
    (`+25..+31`), user value payload `valPay (n + 32#64) a`, and per-node allocator block
    token `nodeBlock n nodeSize`. -/
@[expose] def rbNodePayWithPad {α : Type} (nodeSize : Nat)
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valPay : BitVec 64 → α → SepProp)
    (n : BitVec 64) (a : α) : SepProp :=
  ⌜n.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
  ptsToUninit (n + 25#64) 7 ∗
  valPay (n + 32#64) a ∗
  nodeBlock n nodeSize

/-- Reclaim `rbNodePayWithPad` into `ptsToUninit (n + 25#64) (nodeSize - 25) ∗ nodeBlock n nodeSize`
    whenever `valPay` reclaims to `ptsToUninit (n + 32#64) (nodeSize - 32)`. -/
theorem rbNodePayWithPad_to_uninit {α : Type} {nodeSize : Nat}
    {nodeBlock : BitVec 64 → Nat → SepProp} {valPay : BitVec 64 → α → SepProp}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize ≤ 2 ^ 64)
    (hval : ∀ p a, valPay p a ⊢ |==> ptsToUninit p (nodeSize - 32))
    (n : BitVec 64) (a : α) :
    rbNodePayWithPad nodeSize nodeBlock valPay n a ⊢
      |==> (⌜n.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
            ptsToUninit (n + 25#64) (nodeSize - 25) ∗
            nodeBlock n nodeSize) := by
  unfold rbNodePayWithPad
  refine pure_sepConj_elim_left fun hwrap => ?_
  have haddr : (n + 25#64) + BitVec.ofNat 64 7 = n + 32#64 := by bv_omega
  have hmerge : (ptsToUninit (n + 25#64) 7 ∗ ptsToUninit (n + 32#64) (nodeSize - 32)) =
      ptsToUninit (n + 25#64) (nodeSize - 25) :=
    ptsToUninit_remerge_eq (by omega) haddr (by omega)
  refine Entails.trans
    (sepConj_mono (bupd_intro _)
      (sepConj_mono (hval (n + 32#64) a) (bupd_intro _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  refine pure_sepConj_intro_left hwrap ?_
  rw [← hmerge]
  sep_perm

/-- 48-byte `std::set<ByteSlice>` node value payload at `p = node + 32`:
    16-byte `{ptr, len}` slice header (`.full`) referencing bytes `k` (fraction `dqBuf`). -/
@[expose] def rbSlice48ValPay (dqBuf : Dfrac) (p : BitVec 64) (k : List (BitVec 8) × Unit) :
    SepProp :=
  CxxByteSliceRefAt p .full dqBuf k.1

/-- 48-byte `std::set<ByteSlice>` node payload with raw `(dataPtr, len)` stored at `node + 32`,
    without owning the backing byte buffer inside each node (for callers keeping a shared
    immutable buffer arena). -/
@[expose] def rbRawSlice48ValPay (p : BitVec 64) (kv : (BitVec 64 × Nat) × Unit) : SepProp :=
  CxxSliceHdrAt p .full kv.1.1 kv.1.2

/-- 72-byte `std::map<ByteSlice, V24>` node value payload at `p = node + 32`:
    `+0..+15`: 16-byte slice key, `+16..+39`: 24-byte value `valRep24 (p + 16#64) v`. -/
@[expose] def rbSlice72ValPay {V : Type} (dqBuf : Dfrac)
    (valRep24 : BitVec 64 → V → SepProp) (p : BitVec 64) (kv : List (BitVec 8) × V) : SepProp :=
  CxxByteSliceRefAt p .full dqBuf kv.1 ∗
  valRep24 (p + 16#64) kv.2

/-- 72-byte `std::map<ByteSlice, Bytes24>` node value payload storing 24 raw bytes at `node + 48`
    (for example a zero-initialized 24-byte `std::vector` header). -/
@[expose] def rbSlice72BytesValPay (dqBuf : Dfrac) (p : BitVec 64)
    (kv : List (BitVec 8) × List (BitVec 8)) : SepProp :=
  rbSlice72ValPay dqBuf (fun vp bs => ⌜bs.length = 24⌝ ∗ ptsTo vp .full bs) p kv

/-- 88-byte `std::map<ByteSlice, Pod40>` node value payload at `p = node + 32`:
    `+0..+15`: 16-byte slice key, `+16..+55`: 40-byte POD value `valRep40 (p + 16#64) v`. -/
@[expose] def rbSlice88ValPay {V : Type} (dqBuf : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp) (p : BitVec 64) (kv : List (BitVec 8) × V) : SepProp :=
  CxxByteSliceRefAt p .full dqBuf kv.1 ∗
  valRep40 (p + 16#64) kv.2

/-- 88-byte `std::map<ByteSlice, Bytes40>` node value payload storing 40 raw POD bytes at
    `node + 48`. -/
@[expose] def rbSlice88Pod40ValPay (dqBuf : Dfrac) (p : BitVec 64)
    (kv : List (BitVec 8) × List (BitVec 8)) : SepProp :=
  rbSlice88ValPay dqBuf (fun vp bs => ⌜bs.length = 40⌝ ∗ ptsTo vp .full bs) p kv

/-- Full 48-byte `std::set<ByteSlice>` node payload (`+25..+31` pad, `+32..+47` slice, `nodeBlock`). -/
@[expose] def rbNodePay48 (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (n : BitVec 64) (kv : List (BitVec 8) × Unit) : SepProp :=
  rbNodePayWithPad 48 nodeBlock (rbSlice48ValPay dqBuf) n kv

/-- Full 72-byte `std::map<ByteSlice, V24>` node payload (`+25..+31` pad, `+32..+47` slice,
    `+48..+71` 24-byte value, `nodeBlock`). -/
@[expose] def rbNodePay72 {V : Type} (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (valRep24 : BitVec 64 → V → SepProp) (n : BitVec 64) (kv : List (BitVec 8) × V) : SepProp :=
  rbNodePayWithPad 72 nodeBlock (rbSlice72ValPay dqBuf valRep24) n kv

/-- Full 88-byte `std::map<ByteSlice, Pod40>` node payload (`+25..+31` pad, `+32..+47` slice,
    `+48..+87` 40-byte POD value, `nodeBlock`). -/
@[expose] def rbNodePay88 {V : Type} (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp) (n : BitVec 64) (kv : List (BitVec 8) × V) : SepProp :=
  rbNodePayWithPad 88 nodeBlock (rbSlice88ValPay dqBuf valRep40) n kv

theorem rbSlice48ValPay_to_uninit (dqBuf : Dfrac) (p : BitVec 64) (kv : List (BitVec 8) × Unit) :
    rbSlice48ValPay dqBuf p kv ⊢ |==> ptsToUninit p 16 :=
  cxxByteSliceRefAt_hdr_to_uninit p dqBuf kv.1

theorem rbRawSlice48ValPay_to_uninit (p : BitVec 64) (kv : (BitVec 64 × Nat) × Unit) :
    rbRawSlice48ValPay p kv ⊢ |==> ptsToUninit p 16 :=
  cxxSliceHdrAt_to_uninit p kv.1.1 kv.1.2

theorem rbSlice72ValPay_to_uninit {V : Type} (dqBuf : Dfrac)
    {valRep24 : BitVec 64 → V → SepProp}
    (hval : ∀ vp v, valRep24 vp v ⊢ |==> ptsToUninit vp 24)
    (p : BitVec 64) (kv : List (BitVec 8) × V) :
    rbSlice72ValPay dqBuf valRep24 p kv ⊢ |==> ptsToUninit p 40 := by
  unfold rbSlice72ValPay
  have hmerge : (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 24) = ptsToUninit p 40 :=
    ptsToUninit_remerge_eq (by omega) rfl (by omega)
  refine Entails.trans
    (sepConj_mono (cxxByteSliceRefAt_hdr_to_uninit p dqBuf kv.1) (hval (p + 16#64) kv.2)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [hmerge]
  exact Entails.rfl

theorem rbSlice72BytesValPay_to_uninit (dqBuf : Dfrac) (p : BitVec 64)
    (kv : List (BitVec 8) × List (BitVec 8)) :
    rbSlice72BytesValPay dqBuf p kv ⊢ |==> ptsToUninit p 40 := by
  refine rbSlice72ValPay_to_uninit dqBuf (fun vp bs => ?_) p kv
  refine pure_sepConj_elim_left fun hlen => ?_
  simpa [hlen] using ptsTo_uninit_of_full vp bs

theorem rbSlice88ValPay_to_uninit {V : Type} (dqBuf : Dfrac)
    {valRep40 : BitVec 64 → V → SepProp}
    (hval : ∀ vp v, valRep40 vp v ⊢ |==> ptsToUninit vp 40)
    (p : BitVec 64) (kv : List (BitVec 8) × V) :
    rbSlice88ValPay dqBuf valRep40 p kv ⊢ |==> ptsToUninit p 56 := by
  unfold rbSlice88ValPay
  have hmerge : (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 40) = ptsToUninit p 56 :=
    ptsToUninit_remerge_eq (by omega) rfl (by omega)
  refine Entails.trans
    (sepConj_mono (cxxByteSliceRefAt_hdr_to_uninit p dqBuf kv.1) (hval (p + 16#64) kv.2)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [hmerge]
  exact Entails.rfl

theorem rbSlice88Pod40ValPay_to_uninit (dqBuf : Dfrac) (p : BitVec 64)
    (kv : List (BitVec 8) × List (BitVec 8)) :
    rbSlice88Pod40ValPay dqBuf p kv ⊢ |==> ptsToUninit p 56 := by
  refine rbSlice88ValPay_to_uninit dqBuf (fun vp bs => ?_) p kv
  refine pure_sepConj_elim_left fun hlen => ?_
  simpa [hlen] using ptsTo_uninit_of_full vp bs

theorem rbNodePay48_to_uninit (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (n : BitVec 64) (kv : List (BitVec 8) × Unit) :
    rbNodePay48 nodeBlock dqBuf n kv ⊢
      |==> (⌜n.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (n + 25#64) 23 ∗ nodeBlock n 48) :=
  rbNodePayWithPad_to_uninit (nodeSize := 48) (by omega) (by omega)
    (rbSlice48ValPay_to_uninit dqBuf) n kv

theorem rbNodePay72_to_uninit {V : Type} (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    {valRep24 : BitVec 64 → V → SepProp}
    (hval : ∀ vp v, valRep24 vp v ⊢ |==> ptsToUninit vp 24)
    (n : BitVec 64) (kv : List (BitVec 8) × V) :
    rbNodePay72 nodeBlock dqBuf valRep24 n kv ⊢
      |==> (⌜n.toNat + 72 ≤ 2 ^ 64⌝ ∗ ptsToUninit (n + 25#64) 47 ∗ nodeBlock n 72) :=
  rbNodePayWithPad_to_uninit (nodeSize := 72) (by omega) (by omega)
    (rbSlice72ValPay_to_uninit dqBuf hval) n kv

theorem rbNodePay88_to_uninit {V : Type} (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    {valRep40 : BitVec 64 → V → SepProp}
    (hval : ∀ vp v, valRep40 vp v ⊢ |==> ptsToUninit vp 40)
    (n : BitVec 64) (kv : List (BitVec 8) × V) :
    rbNodePay88 nodeBlock dqBuf valRep40 n kv ⊢
      |==> (⌜n.toNat + 88 ≤ 2 ^ 64⌝ ∗ ptsToUninit (n + 25#64) 63 ∗ nodeBlock n 88) :=
  rbNodePayWithPad_to_uninit (nodeSize := 88) (by omega) (by omega)
    (rbSlice88ValPay_to_uninit dqBuf hval) n kv

/-- Reclaim a full `RbNodeFieldsOwn` (link fields `+0..+24` plus `RbNodePay`) into a contiguous
    `ptsToUninit n nodeSize ∗ nodeBlock n nodeSize` whenever `pay` reclaims `+25..(nodeSize-1)`. -/
theorem rbNodeFieldsOwn_to_uninit {α : Type} {nodeSize : Nat}
    {pay : BitVec 64 → α → SepProp} {nodeBlock : BitVec 64 → Nat → SepProp}
    (hge : 32 ≤ nodeSize) (hlt : nodeSize ≤ 2 ^ 64)
    (hpay : ∀ p a, RbNodeAddrWf p →
      pay p a ⊢ |==> (⌜p.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
        ptsToUninit (p + 25#64) (nodeSize - 25) ∗ nodeBlock p nodeSize))
    (n lPtr rPtr parPtr : BitVec 64) (isBlack : Bool) (data : α) :
    RbNodeFieldsOwn pay n lPtr rPtr parPtr isBlack data ⊢
      |==> (⌜RbNodeAddrWf n ∧ n.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
            ptsToUninit n nodeSize ∗ nodeBlock n nodeSize) := by
  unfold RbNodeFieldsOwn RbNodePay
  have h1 :
      (ptsTo n .full (leBytes64 lPtr) ∗
       ptsTo (n + 8#64) .full (leBytes64 rPtr) ∗
       ptsTo (n + 16#64) .full (leBytes64 parPtr) ∗
       ptsTo (n + 24#64) .full [if isBlack then 1#8 else 0#8] ∗
       (⌜RbNodeAddrWf n⌝ ∗ pay n data)) ⊢
      (⌜RbNodeAddrWf n⌝ ∗
        ptsTo n .full (leBytes64 lPtr) ∗
        ptsTo (n + 8#64) .full (leBytes64 rPtr) ∗
        ptsTo (n + 16#64) .full (leBytes64 parPtr) ∗
        ptsTo (n + 24#64) .full [if isBlack then 1#8 else 0#8] ∗
        pay n data) := by
    sep_perm
  refine Entails.trans h1 (pure_sepConj_elim_left fun hwf => ?_)
  have hu0 : ptsTo n .full (leBytes64 lPtr) ⊢ |==> ptsToUninit n 8 := by
    have hl : (leBytes64 lPtr).length = 8 := rfl
    simpa [hl] using ptsTo_uninit_of_full n (leBytes64 lPtr)
  have hu8 : ptsTo (n + 8#64) .full (leBytes64 rPtr) ⊢ |==> ptsToUninit (n + 8#64) 8 := by
    have hl : (leBytes64 rPtr).length = 8 := rfl
    simpa [hl] using ptsTo_uninit_of_full (n + 8#64) (leBytes64 rPtr)
  have hu16 : ptsTo (n + 16#64) .full (leBytes64 parPtr) ⊢ |==> ptsToUninit (n + 16#64) 8 := by
    have hl : (leBytes64 parPtr).length = 8 := rfl
    simpa [hl] using ptsTo_uninit_of_full (n + 16#64) (leBytes64 parPtr)
  have hu24 : ptsTo (n + 24#64) .full [if isBlack then 1#8 else 0#8] ⊢
      |==> ptsToUninit (n + 24#64) 1 := by
    simpa using ptsTo_uninit_of_full (n + 24#64) [if isBlack then 1#8 else 0#8]
  refine Entails.trans
    (sepConj_mono hu0 (sepConj_mono hu8 (sepConj_mono hu16
      (sepConj_mono hu24 (hpay n data hwf))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  have h2 :
      (ptsToUninit n 8 ∗ ptsToUninit (n + 8#64) 8 ∗ ptsToUninit (n + 16#64) 8 ∗
       ptsToUninit (n + 24#64) 1 ∗
       (⌜n.toNat + nodeSize ≤ 2 ^ 64⌝ ∗ ptsToUninit (n + 25#64) (nodeSize - 25) ∗
        nodeBlock n nodeSize)) ⊢
      (⌜n.toNat + nodeSize ≤ 2 ^ 64⌝ ∗
        (ptsToUninit n 8 ∗ ptsToUninit (n + 8#64) 8 ∗ ptsToUninit (n + 16#64) 8 ∗
         ptsToUninit (n + 24#64) 1 ∗ ptsToUninit (n + 25#64) (nodeSize - 25)) ∗
        nodeBlock n nodeSize) := by
    sep_perm
  refine Entails.trans h2 (pure_sepConj_elim_left fun hwrap => ?_)
  refine pure_sepConj_intro_left ⟨hwf, hwrap⟩ ?_
  have hm1 : (ptsToUninit n 8 ∗ ptsToUninit (n + 8#64) 8) = ptsToUninit n 16 :=
    ptsToUninit_remerge_eq (by omega) rfl (by omega)
  have hm2 : (ptsToUninit n 16 ∗ ptsToUninit (n + 16#64) 8) = ptsToUninit n 24 :=
    ptsToUninit_remerge_eq (by omega) rfl (by omega)
  have hm3 : (ptsToUninit n 24 ∗ ptsToUninit (n + 24#64) 1) = ptsToUninit n 25 :=
    ptsToUninit_remerge_eq (by omega) rfl (by omega)
  have hm4 : (ptsToUninit n 25 ∗ ptsToUninit (n + 25#64) (nodeSize - 25)) =
      ptsToUninit n nodeSize :=
    ptsToUninit_remerge_eq hlt rfl (by omega)
  rw [← hm4, ← hm3, ← hm2, ← hm1]
  sep_perm

end VerifiedLibraries.Libcxx

end
