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
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTreeSlice
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeSliceAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTreeOps
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Atoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Object.PlacementTransport
import VerifiedLibraries.Libcxx.Generated.RbInsertRange48Decomp

/-!
# LLVM 22 `libc++` 48-Byte `std::set<ByteSlice>` `__insert_range_unique` Hint Lambda

Placement-generic, allocator-parametric ProofLib V5 Tier 0 (`MidProg`) verification of LLVM 22
`libc++` `std::__1::__tree<ByteSlice>::__insert_range_unique` hint-insertion lambda
(`rbInsertRange48CanonAtom`, `548` B, `137` insns, `5` `.call26` relocs: `+0x4c, +0xf8` `malloc`,
`+0x84, +0x12c` `__tree_balance_after_insert`, dead `+0x220` `abort`):
- Takes a closure `{+0: treePtr, +8: hintPtr}` (where `*hintPtr` holds the rightmost node pointer
  of a non-empty sorted `CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t`) and a
  16-byte `{ptr, len}` byte slice at `keyPtr` (`a1 = keyPtr`, `a2 = keyPtr`).
- Fast path (`kMax < target`): allocates one 48-byte node via `malloc(48)`, attaches it as the
  right child of `*hintPtr`, calls `__tree_balance_after_insert`, increments `__size_`, and
  updates `*hintPtr` to the newly allocated rightmost node.
- Fallback path (`¬ (kMax < target)`): descends from `__end_node_.__left_` comparing byte slices
  with `lexLtBytes`; returns without allocating on duplicate, or allocates, links, updates
  `__begin_node_` when inserting at the leftmost position, calls `__tree_balance_after_insert`,
  and increments `__size_` while keeping `*hintPtr` at the unchanged rightmost node.
- Supports live-site-only veneers (`RbInsertRange48LiveVeneersLoaded` covering
  `[0x4c, 0x84, 0xf8, 0x12c]`, leaving the dead `abort` site at `0x220` unconstrained) as well as
  full `AtomVeneersLoaded`.
-/

set_option autoImplicit false
set_option maxRecDepth 400000

namespace VerifiedLibraries.Libcxx.RbTree

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.RbInsertRange48Decomp

/-! ## 1. Public Definitions: Rightmost Pointer, Live Veneers, & Specifications -/

public section

/-- Rightmost node pointer in `t`, or `endNode` when `t` is empty (the exact hint pointer
    maintained by `std::__tree::__insert_range_unique` across a non-empty tree). -/
@[expose] def rbRightmostPtr {α : Type} (endNode : BitVec 64) : RbPtrTree α → BitVec 64
  | .empty => endNode
  | .node n _ _ _ .empty => n
  | .node _ _ _ _ r => rbRightmostPtr endNode r

/-- Persistent bundle asserting that any linker range-extension veneers at the four live call
    sites (`0x4c`, `0xf8` `malloc`; `0x84`, `0x12c` `__tree_balance_after_insert`) of an atom
    matching `rbInsertRange48CanonAtom` are 4-byte aligned and loaded in executable memory,
    leaving the unreachable `abort` site (`0x220`) unconstrained. -/
@[expose] def RbInsertRange48LiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x4c ∨ r.offset = 0x84 ∨ r.offset = 0xf8 ∨ r.offset = 0x12c) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentRbInsertRange48LiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (RbInsertRange48LiveVeneersLoaded real pl) := by
  unfold RbInsertRange48LiveVeneersLoaded
  infer_instance

theorem RbInsertRange48LiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x4c ∨ r.offset = 0x84 ∨ r.offset = 0xf8 ∨ r.offset = 0x12c)
    (hven : pl.veneerAt real.id r.offset = some v) :
    RbInsertRange48LiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold RbInsertRange48LiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem, hkind, hoff, hven⟩ Entails.rfl)
    (AtomSep.IPM.IpmLogic.sepImp_mp_symm _ _)

/-- Discharge `RbInsertRange48LiveVeneersLoaded` from `veneerAt = none` at the 4 live sites
    (`0x4c`, `0x84`, `0xf8`, `0x12c`). -/
theorem rbInsertRange48LiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h4c : pl.veneerAt real.id 0x4c = none)
    (h84 : pl.veneerAt real.id 0x84 = none)
    (hf8 : pl.veneerAt real.id 0xf8 = none)
    (h12c : pl.veneerAt real.id 0x12c = none) :
    emp ⊢ RbInsertRange48LiveVeneersLoaded real pl := by
  unfold RbInsertRange48LiveVeneersLoaded
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨_, _, hOff, hVen⟩
  rcases hOff with hOff | hOff | hOff | hOff <;> rw [hOff] at hVen
  · rw [h4c] at hVen; cases hVen
  · rw [h84] at hVen; cases hVen
  · rw [hf8] at hVen; cases hVen
  · rw [h12c] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `RbInsertRange48LiveVeneersLoaded real pl`. -/
theorem rbInsertRange48LiveVeneersLoaded_of_atomVeneersLoaded {real : CodeAtom}
    {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ RbInsertRange48LiveVeneersLoaded real pl := by
  have hget := @AtomVeneersLoaded.get real pl
  unfold RbInsertRange48LiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, _, hven⟩
  ipm goal apply by (hget hmem hkind hven)
  ipm goal exact hV

/-- Allocator-parametric `CallSpec` for `malloc(48)`, returning a non-null 16-byte-aligned
    uninitialized 48-byte node with block token `nodeBlock p 48` and advancing
    `allocState k → allocState (k + 1)`. -/
@[expose] def rbInsertRange48MallocCallSpec (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp) (k mallocStack : Nat) : CallSpec :=
  .fn1 (stackNeed := mallocStack)
    (pre := fun szArg =>
      ⌜szArg = 48#64⌝ ∗
      allocState k)
    (post := fun _ p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 48 ≤ 2 ^ 64⌝ ∗
      ptsToUninit p 48 ∗
      nodeBlock p 48 ∗
      allocState (k + 1))

/-- Calling-convention-abstract `CallSpec` for the LLVM 22 `libc++` 48-byte `std::set<ByteSlice>`
    `__insert_range_unique` hint-insertion lambda (`rbInsertRange48CanonAtom`, `stackNeed = 64 + mallocStack`). -/
@[expose] def rbInsertRange48CallSpec
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (dqClos dqKey : Dfrac)
    (closurePtr treePtr hintPtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit))
    (target : List (BitVec 8))
    (k mallocStack : Nat) : CallSpec :=
  let inserted : Nat := if rbContainsKey target t.toEntries then 0 else 1
  .fn3_void (stackNeed := 64 + mallocStack)
    (pre := fun a0 a1 a2 =>
      ⌜a0 = closurePtr ∧ a1 = keyPtr ∧ a2 = keyPtr ∧
        t ≠ .empty ∧ RbPtrTreeSorted t ∧ t.size + 1 < 2 ^ 64⌝ ∗
      ptsTo closurePtr dqClos (leBytes64 treePtr ++ leBytes64 hintPtr) ∗
      ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
      CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t ∗
      CxxByteSliceRefAt keyPtr dqKey .discarded target ∗
      allocState k)
    (post := fun _ _ _ =>
      ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
        ⌜t' ≠ .empty ∧ RbPtrTreeSorted t' ∧
          t'.size = t.size + inserted ∧
          (∀ q, rbContainsKey q t'.toEntries =
            (decide (q = target) || rbContainsKey q t.toEntries))⌝ ∗
        ptsTo closurePtr dqClos (leBytes64 treePtr ++ leBytes64 hintPtr) ∗
        ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t')) ∗
        CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t' ∗
        CxxByteSliceRefAt keyPtr dqKey .discarded target ∗
        allocState (k + inserted))

/-- `AbiSpec` form of `rbInsertRange48CallSpec`. -/
@[expose] def rbInsertRange48Spec
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (dqClos dqKey : Dfrac)
    (closurePtr treePtr hintPtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit))
    (target : List (BitVec 8))
    (k mallocStack : Nat) : AbiSpec :=
  (rbInsertRange48CallSpec nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
    t target k mallocStack).toAbiSpec

end

/-! ## 2. Pure `rbRightmostPtr`, `RbZipperAllRight`, & Zipper Invariant Lemmas -/

private theorem list_getLast?_append_of_ne_nil {α : Type} (xs : List α) {ys : List α} (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction ys with
  | nil => exact absurd rfl hne
  | cons y ys _ =>
    rw [List.getLast?_append]
    cases h : (y :: ys).getLast? with
    | none => simp at h
    | some _ => rfl

private theorem rbRightmostPtr_eq_getLast? {α : Type} (endNode : BitVec 64) :
    ∀ (t : RbPtrTree α), rbRightmostPtr endNode t = (t.toEntries.getLast?.map Prod.fst).getD endNode
  | .empty => rfl
  | .node n _ a l .empty => by
    simp [rbRightmostPtr, RbPtrTree.toEntries, List.getLast?_append]
  | .node n _ a l (.node rn rb ra rl rr) => by
    have ih := rbRightmostPtr_eq_getLast? endNode (.node rn rb ra rl rr)
    have hrne : (RbPtrTree.node rn rb ra rl rr).toEntries ≠ [] := by
      simp [RbPtrTree.toEntries]
    dsimp only [rbRightmostPtr]
    rw [RbPtrTree.toEntries_node, list_getLast?_append_of_ne_nil _ hrne]
    exact ih

private theorem rbRightmostPtr_of_toEntries_eq {α : Type} (endNode : BitVec 64)
    {t1 t2 : RbPtrTree α} (heq : t2.toEntries = t1.toEntries) :
    rbRightmostPtr endNode t2 = rbRightmostPtr endNode t1 := by
  rw [rbRightmostPtr_eq_getLast?, rbRightmostPtr_eq_getLast?, heq]

private def RbZipperAllRight {α : Type} : List (RbPtrStep α) → Prop
  | [] => True
  | .right _ _ _ _ :: rest => RbZipperAllRight rest
  | .left _ _ _ _ :: _ => False

private theorem rbPlugEntries_allRight_getLast? {α : Type} :
    ∀ (zctx : List (RbPtrStep α)), RbZipperAllRight zctx →
      ∀ (mid : List (BitVec 64 × α)), mid ≠ [] →
        (rbPlugEntries zctx mid).getLast? = mid.getLast?
  | [], _, _, _ => rfl
  | .right p b d l :: rest, hall, mid, hne => by
    dsimp only [rbPlugEntries]
    have hne' : l.toEntries ++ [(p, d)] ++ mid ≠ [] := by
      intro h
      rw [List.append_eq_nil_iff] at h
      exact hne h.2
    rw [rbPlugEntries_allRight_getLast? rest hall _ hne', list_getLast?_append_of_ne_nil _ hne]
  | .left _ _ _ _ :: _, hall, _, _ => False.elim hall

private theorem rbInsertAtZipper_rightmostPtr_allRight {α : Type}
    {zctx : List (RbPtrStep α)} (endNode n : BitVec 64) (b : Bool) (a : α)
    (hall : RbZipperAllRight zctx) :
    rbRightmostPtr endNode (rbInsertAtZipper zctx n b a) = n := by
  unfold rbInsertAtZipper
  rw [rbRightmostPtr_eq_getLast?, rbPlugZipper_toEntries_eq]
  have hsub : (RbPtrTree.node n b a .empty .empty).toEntries = [(n, a)] := by
    simp [RbPtrTree.toEntries]
  rw [hsub, rbPlugEntries_allRight_getLast? zctx hall [(n, a)] (by simp)]
  rfl

private theorem rbPlugZipper_rightmostPtr_not_allRight {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (endNode : BitVec 64) (sub1 sub2 : RbPtrTree α),
      ¬ RbZipperAllRight zctx →
      rbRightmostPtr endNode (rbPlugZipper zctx sub1) =
        rbRightmostPtr endNode (rbPlugZipper zctx sub2)
  | [], _, _, _, hnot => absurd trivial hnot
  | .right p b a l :: rest, endNode, sub1, sub2, hnot =>
    rbPlugZipper_rightmostPtr_not_allRight rest endNode (.node p b a l sub1) (.node p b a l sub2) hnot
  | .left p b a r :: rest, endNode, sub1, sub2, _ => by
    have hlast :
        ∀ (z : List (RbPtrStep α)) (t1 t2 : RbPtrTree α),
          t1.toEntries.getLast? = t2.toEntries.getLast? →
          t1.toEntries ≠ [] →
          rbRightmostPtr endNode (rbPlugZipper z t1) =
            rbRightmostPtr endNode (rbPlugZipper z t2) := by
      intro z
      induction z with
      | nil =>
        intro t1 t2 hgl _
        simp only [rbPlugZipper, rbRightmostPtr_eq_getLast?, hgl]
      | cons s rs ih =>
        intro t1 t2 hgl hne
        apply ih
        · cases s with
          | left sp sb sa sr =>
            simp only [RbPtrStep.plug, RbPtrTree.toEntries_node]
            by_cases hr : sr.toEntries = []
            · simp [hr]
            · rw [list_getLast?_append_of_ne_nil _ hr, list_getLast?_append_of_ne_nil _ hr]
          | right sp sb sa sl =>
            simp only [RbPtrStep.plug, RbPtrTree.toEntries_node]
            have hne2 : t2.toEntries ≠ [] := by
              intro h2
              rw [h2, List.getLast?_nil] at hgl
              exact hne (List.getLast?_eq_none_iff.mp hgl)
            rw [list_getLast?_append_of_ne_nil _ hne, list_getLast?_append_of_ne_nil _ hne2, hgl]
        · cases s <;> simp [RbPtrStep.plug, RbPtrTree.toEntries_node]
    apply hlast rest (.node p b a sub1 r) (.node p b a sub2 r)
    · simp only [RbPtrTree.toEntries_node]
      by_cases hr : r.toEntries = []
      · simp [hr]
      · rw [list_getLast?_append_of_ne_nil _ hr, list_getLast?_append_of_ne_nil _ hr]
    · simp [RbPtrTree.toEntries_node]

private theorem rbInsertAtZipper_rightmostPtr_not_allRight {α : Type}
    {zctx : List (RbPtrStep α)} (endNode n : BitVec 64) (b : Bool) (a : α)
    (hnot : ¬ RbZipperAllRight zctx) :
    rbRightmostPtr endNode (rbInsertAtZipper zctx n b a) =
      rbRightmostPtr endNode (rbPlugZipper zctx .empty) :=
  rbPlugZipper_rightmostPtr_not_allRight zctx endNode (.node n b a .empty .empty) .empty hnot

private theorem rbPtrTree_decompose_rightmost {α : Type} :
    ∀ (t : RbPtrTree α), t ≠ .empty →
      ∃ (zRight : List (RbPtrStep α)) (rmPtr : BitVec 64) (rmB : Bool)
        (rmData : α) (rmL : RbPtrTree α),
        RbZipperAllRight zRight ∧
        t = rbPlugZipper zRight (.node rmPtr rmB rmData rmL .empty)
  | .empty, hne => absurd rfl hne
  | .node n b d l .empty, _ => ⟨[], n, b, d, l, trivial, rfl⟩
  | .node n b d l (.node rn rb rd rl rr), _ => by
    obtain ⟨z', rmPtr, rmB, rmData, rmL, hall, heq⟩ :=
      rbPtrTree_decompose_rightmost (.node rn rb rd rl rr) (by simp)
    refine ⟨z' ++ [.right n b d l], rmPtr, rmB, rmData, rmL, ?_, ?_⟩
    · clear heq
      induction z' with
      | nil => exact trivial
      | cons s rs ih =>
        cases s with
        | right _ _ _ _ => exact ih hall
        | left _ _ _ _ => exact False.elim hall
    · rw [rbPlugZipper_append, ← heq]
      rfl

private theorem rbPlugZipper_rightmost_getLast? {α : Type}
    {zRight : List (RbPtrStep α)} {rmPtr : BitVec 64} {rmB : Bool}
    {rmData : α} {rmL : RbPtrTree α}
    (hall : RbZipperAllRight zRight) :
    (rbPlugZipper zRight (.node rmPtr rmB rmData rmL .empty)).toEntries.getLast? =
      some (rmPtr, rmData) := by
  rw [rbPlugZipper_toEntries_eq,
    rbPlugEntries_allRight_getLast? zRight hall _ (by simp [RbPtrTree.toEntries])]
  simp [RbPtrTree.toEntries]

private theorem rbPlugZipper_rightmostPtr_eq {α : Type} (endNode : BitVec 64)
    {zRight : List (RbPtrStep α)} {rmPtr : BitVec 64} {rmB : Bool}
    {rmData : α} {rmL : RbPtrTree α}
    (hall : RbZipperAllRight zRight) :
    rbRightmostPtr endNode (rbPlugZipper zRight (.node rmPtr rmB rmData rmL .empty)) = rmPtr := by
  rw [rbRightmostPtr_eq_getLast?, rbPlugZipper_rightmost_getLast? hall]
  rfl

private theorem rbZipper_allRight_bounds_of_gt {V : Type}
    {zRight : List (RbPtrStep (List (BitVec 8) × V))} {rmPtr : BitVec 64} {rmB : Bool}
    {kMax : List (BitVec 8)} {v : V} {rmL : RbPtrTree (List (BitVec 8) × V)}
    {target : List (BitVec 8)}
    (hall : RbZipperAllRight zRight)
    (hsort : RbEntriesSorted (rbPlugZipper zRight (.node rmPtr rmB (kMax, v) rmL .empty)).toEntries)
    (hgt : lexLtBytes kMax target = true) :
    RbZipperBounds (.right rmPtr rmB (kMax, v) rmL :: zRight) target := by
  rcases rbPlugZipper_sorted_split zRight (.node rmPtr rmB (kMax, v) rmL .empty) hsort with
    ⟨_, hBndMax⟩
  have hMaxMem : (rmPtr, (kMax, v)) ∈ (RbPtrTree.node rmPtr rmB (kMax, v) rmL .empty).toEntries := by
    simp [RbPtrTree.toEntries]
  have hBndZ := hBndMax (rmPtr, (kMax, v)) hMaxMem
  refine ⟨hgt, ?_⟩
  clear hsort hBndMax hMaxMem
  induction zRight with
  | nil => trivial
  | cons s rest ih =>
    cases s with
    | right p b kv l =>
      exact ⟨lexLtBytes_trans hBndZ.1 hgt, ih hall hBndZ.2⟩
    | left _ _ _ _ => exact False.elim hall

private theorem rbZipper_not_allRight_of_le_max {V : Type}
    {zctx : List (RbPtrStep (List (BitVec 8) × V))} {rmPtr : BitVec 64}
    {kMax target : List (BitVec 8)} {v : V}
    (hlast : (rbPlugZipper zctx .empty).toEntries.getLast? = some (rmPtr, (kMax, v)))
    (hbnd : RbZipperBounds zctx target)
    (hnotGt : lexLtBytes kMax target = false) :
    ¬ RbZipperAllRight zctx := by
  intro hall
  cases zctx with
  | nil => simp [rbPlugZipper] at hlast
  | cons s rest =>
    cases s with
    | left _ _ _ _ => exact False.elim hall
    | right p b kv l =>
      have h1 : (rbPlugZipper (.right p b kv l :: rest) .empty).toEntries.getLast? =
          some (p, kv) := by
        rw [rbPlugZipper_toEntries_eq]
        dsimp only [rbPlugEntries]
        have hmid : l.toEntries ++ [(p, kv)] ++ RbPtrTree.empty.toEntries =
            l.toEntries ++ [(p, kv)] := by simp
        rw [hmid, rbPlugEntries_allRight_getLast? rest hall _ (by simp)]
        simp
      rw [h1, Option.some.injEq] at hlast
      have hkEq : kv.1 = kMax := by
        have := congrArg (fun e => e.2.1) hlast
        exact this
      have hlt : lexLtBytes kv.1 target = true := hbnd.1
      rw [hkEq, hnotGt] at hlt
      exact Bool.false_ne_true hlt

private theorem rbZipper_allLeft_split {α : Type} (endNode : BitVec 64) :
    ∀ {zctx : List (RbPtrStep α)},
      rbPlugZipper zctx .empty ≠ .empty →
      RbZipperAllLeft zctx →
      ∃ p b d r rest,
        zctx = .left p b d r :: rest ∧
        RbZipperAllLeft rest ∧
        (rbPlugZipper zctx .empty).leftmostPtr endNode = p
  | [], hne, _ => absurd rfl hne
  | .right _ _ _ _ :: _, _, hall => False.elim hall
  | .left p b d r :: rest, _, hall => by
    refine ⟨p, b, d, r, rest, rfl, hall, ?_⟩
    rw [RbPtrTree.leftmostPtr_eq_head?, rbPlugZipper_toEntries_eq]
    dsimp only [rbPlugEntries]
    have hmid : (RbPtrTree.empty : RbPtrTree α).toEntries ++ [(p, d)] ++ r.toEntries =
        (p, d) :: r.toEntries := by simp
    rw [hmid, rbPlugEntries_allLeft_cons rest hall (p, d) r.toEntries]
    rfl

private theorem rbPlugZipper_inv_extract {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (sub : RbPtrTree α),
      (rbPlugZipper zctx sub).RbInv →
      sub.ColorWf ∧
        ∃ bh, sub.blackHeight? = some bh ∧
          RbZipperColorWf zctx ∧ RbZipperBh zctx bh ∧ RbZipperCompat zctx sub.isBlackRoot
  | [], sub, ⟨hroot, hcwf, hbhSome⟩ => by
    obtain ⟨bh, hbh⟩ := Option.isSome_iff_exists.mp hbhSome
    exact ⟨hcwf, bh, hbh, trivial, trivial, hroot⟩
  | s :: rest, sub, hinv => by
    have ⟨hplugCwf, bhPlug, hplugBh, hzRestCwf, hzRestBh, hzRestCompat⟩ :=
      rbPlugZipper_inv_extract rest (s.plug sub) hinv
    cases s with
    | left p b d r =>
      dsimp only [RbPtrStep.plug] at hplugCwf hplugBh hzRestCompat
      rcases hplugCwf with ⟨hred, hsubCwf, hrCwf⟩
      obtain ⟨bc, hsubBh, hrBh, hsum⟩ := rbPtrTree_blackHeight?_node_inv hplugBh
      have hzCwf : RbZipperColorWf (.left p b d r :: rest) := by
        cases rest with
        | nil => exact ⟨hzRestCompat, hrCwf⟩
        | cons s2 rest2 =>
          refine ⟨hrCwf, fun hb => ⟨(hred hb).2, ?_⟩, hzRestCwf⟩
          cases hs2 : s2.isBlack with
          | true => rfl
          | false =>
            have hcontra := hzRestCompat hs2
            dsimp only [RbPtrStep.isBlack, RbPtrTree.isBlackRoot] at hb hcontra
            rw [hb] at hcontra; exact absurd hcontra (by decide)
      refine ⟨hsubCwf, bc, hsubBh, hzCwf, ⟨hrBh, ?_⟩, ?_⟩
      · dsimp only [RbPtrStep.isBlack]; exact hsum ▸ hzRestBh
      · intro hb
        exact (hred hb).1
    | right p b d l =>
      dsimp only [RbPtrStep.plug] at hplugCwf hplugBh hzRestCompat
      rcases hplugCwf with ⟨hred, hlCwf, hsubCwf⟩
      obtain ⟨bc, hlBh, hsubBh, hsum⟩ := rbPtrTree_blackHeight?_node_inv hplugBh
      have hzCwf : RbZipperColorWf (.right p b d l :: rest) := by
        cases rest with
        | nil => exact ⟨hzRestCompat, hlCwf⟩
        | cons s2 rest2 =>
          refine ⟨hlCwf, fun hb => ⟨(hred hb).1, ?_⟩, hzRestCwf⟩
          cases hs2 : s2.isBlack with
          | true => rfl
          | false =>
            have hcontra := hzRestCompat hs2
            dsimp only [RbPtrStep.isBlack, RbPtrTree.isBlackRoot] at hb hcontra
            rw [hb] at hcontra; exact absurd hcontra (by decide)
      refine ⟨hsubCwf, bc, hsubBh, hzCwf, ⟨hlBh, ?_⟩, ?_⟩
      · dsimp only [RbPtrStep.isBlack]; exact hsum ▸ hzRestBh
      · intro hb
        exact (hred hb).2

private theorem rbPlugEntries_mem_of_mem {α : Type} :
    ∀ (z : List (RbPtrStep α)) (ms : List (BitVec 64 × α)) (x : BitVec 64 × α),
      x ∈ ms → x ∈ rbPlugEntries z ms
  | [], _, _, hx => hx
  | .left _ _ _ _ :: rs, _, x, hx => rbPlugEntries_mem_of_mem rs _ x (by simp [hx])
  | .right _ _ _ _ :: rs, _, x, hx => rbPlugEntries_mem_of_mem rs _ x (by simp [hx])

private theorem rbInsertAtZipper_allPtrsNe {α : Type}
    {zctx : List (RbPtrStep α)} {endNode pNew : BitVec 64} {b : Bool} {a : α}
    (hall : (rbPlugZipper zctx .empty).AllPtrsNe endNode)
    (hne : pNew ≠ endNode) :
    (rbInsertAtZipper zctx pNew b a).AllPtrsNe endNode := by
  rw [RbPtrTree.allPtrsNe_iff_toEntries] at hall ⊢
  unfold rbInsertAtZipper
  rw [rbPlugZipper_toEntries_eq] at hall ⊢
  have hsub : (RbPtrTree.node pNew b a .empty .empty).toEntries = [(pNew, a)] := by
    simp [RbPtrTree.toEntries]
  rw [hsub]
  simp only [RbPtrTree.toEntries_empty] at hall
  have hgen :
      ∀ (z : List (RbPtrStep α)) (m1 m2 : List (BitVec 64 × α)),
        (∀ e ∈ rbPlugEntries z m1, e.1 ≠ endNode) →
        (∀ e ∈ m2, e.1 ≠ endNode) →
        ∀ e ∈ rbPlugEntries z m2, e.1 ≠ endNode := by
    intro z
    induction z with
    | nil => intro _ _ _ h2; exact h2
    | cons s rs ih =>
      intro m1 m2 h1 h2
      cases s with
      | left p pb pd r =>
        apply ih (m1 ++ [(p, pd)] ++ r.toEntries) (m2 ++ [(p, pd)] ++ r.toEntries) h1
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with (heM | rfl) | heR
        · exact h2 e heM
        · exact h1 (p, pd) (rbPlugEntries_mem_of_mem rs _ (p, pd) (by simp))
        · exact h1 e (rbPlugEntries_mem_of_mem rs _ e (by simp [heR]))
      | right p pb pd l =>
        apply ih (l.toEntries ++ [(p, pd)] ++ m1) (l.toEntries ++ [(p, pd)] ++ m2) h1
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with (heL | rfl) | heM
        · exact h1 e (rbPlugEntries_mem_of_mem rs _ e (by simp [heL]))
        · exact h1 (p, pd) (rbPlugEntries_mem_of_mem rs _ (p, pd) (by simp))
        · exact h2 e heM
  exact hgen zctx [] [(pNew, a)] hall (fun e he => by simp at he; rcases he with rfl; exact hne)

/-! ## 3. Spatial Helpers for Leftmost Peeking, 48B Node Split, & 16B Slice Load/Store -/

private theorem rbPtrTreeOwn_peek_leftmost_left0 {α : Type}
    (pay : BitVec 64 → α → SepProp) (endNode : BitVec 64) :
    ∀ (par : BitVec 64) (t : RbPtrTree α), t ≠ .empty →
      RbPtrTreeOwn pay par t ⊢
        ptsTo (t.leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (ptsTo (t.leftmostPtr endNode) .full (leBytes64 0#64) -∗ RbPtrTreeOwn pay par t)
  | _, .empty, hne => absurd rfl hne
  | par, .node n b a .empty r, _ => by
    dsimp only [RbPtrTree.leftmostPtr, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    refine Entails.trans (Q := ptsTo n .full (leBytes64 0#64) ∗
      (ptsTo (n + 8#64) .full (leBytes64 r.rootPtr) ∗
       ptsTo (n + 16#64) .full (leBytes64 par) ∗
       ptsTo (n + 24#64) .full [if b then 1#8 else 0#8] ∗
       RbNodePay pay n a ∗ emp ∗ RbPtrTreeOwn pay n r)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepImp_intro ?_)
    sep_perm
  | par, .node n b a (.node ln lb la ll lr) r, _ => by
    have ih := rbPtrTreeOwn_peek_leftmost_left0 pay endNode n (.node ln lb la ll lr) (by simp)
    dsimp only [RbPtrTree.leftmostPtr]
    rw [rbPtrTreeOwn_node_eq]
    refine Entails.trans (Q := RbPtrTreeOwn pay n (.node ln lb la ll lr) ∗
      (RbNodeFieldsOwn pay n (RbPtrTree.node ln lb la ll lr).rootPtr r.rootPtr par b a ∗
       RbPtrTreeOwn pay n r)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ ih) ?_
    refine Entails.trans (Q := ptsTo ((RbPtrTree.node ln lb la ll lr).leftmostPtr endNode) .full (leBytes64 0#64) ∗
      ((ptsTo ((RbPtrTree.node ln lb la ll lr).leftmostPtr endNode) .full (leBytes64 0#64) -∗
          RbPtrTreeOwn pay n (.node ln lb la ll lr)) ∗
       (RbNodeFieldsOwn pay n (RbPtrTree.node ln lb la ll lr).rootPtr r.rootPtr par b a ∗
        RbPtrTreeOwn pay n r))) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepImp_intro ?_)
    refine Entails.trans (Q :=
      ((ptsTo ((RbPtrTree.node ln lb la ll lr).leftmostPtr endNode) .full (leBytes64 0#64) -∗
          RbPtrTreeOwn pay n (.node ln lb la ll lr)) ∗
        ptsTo ((RbPtrTree.node ln lb la ll lr).leftmostPtr endNode) .full (leBytes64 0#64)) ∗
      (RbNodeFieldsOwn pay n (RbPtrTree.node ln lb la ll lr).rootPtr r.rootPtr par b a ∗
       RbPtrTreeOwn pay n r)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
    sep_perm

private theorem rbPtrZipperOwn_peek_leftmost_left0 {α : Type}
    (pay : BitVec 64 → α → SepProp) (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)) (holePtr : BitVec 64),
      ¬ RbZipperAllLeft zctx →
      RbPtrZipperOwn pay endNode holePtr zctx ⊢
        ptsTo ((rbPlugZipper zctx .empty).leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (ptsTo ((rbPlugZipper zctx .empty).leftmostPtr endNode) .full (leBytes64 0#64) -∗
          RbPtrZipperOwn pay endNode holePtr zctx)
  | [], _, hnot => absurd trivial hnot
  | .left p b d r :: rest, holePtr, hnot => by
    have hnotRest : ¬ RbZipperAllLeft rest := hnot
    have hlmEq : (rbPlugZipper (.left p b d r :: rest) .empty).leftmostPtr endNode =
        (rbPlugZipper rest .empty).leftmostPtr endNode :=
      rbPlugZipper_leftmostPtr_not_allLeft rest endNode (.node p b d .empty r) .empty hnotRest
    rw [hlmEq]
    dsimp only [RbPtrZipperOwn, RbPtrStep.nodePtr]
    have ih := rbPtrZipperOwn_peek_leftmost_left0 pay endNode rest p hnotRest
    refine Entails.trans (sepConj_mono_right _ ih) ?_
    refine Entails.trans (Q := ptsTo ((rbPlugZipper rest .empty).leftmostPtr endNode) .full (leBytes64 0#64) ∗
      (RbPtrStepOwn pay (rbZipperPar endNode rest) holePtr (.left p b d r) ∗
        (ptsTo ((rbPlugZipper rest .empty).leftmostPtr endNode) .full (leBytes64 0#64) -∗
          RbPtrZipperOwn pay endNode p rest))) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepImp_intro ?_)
    refine Entails.trans (Q := RbPtrStepOwn pay (rbZipperPar endNode rest) holePtr (.left p b d r) ∗
      ((ptsTo ((rbPlugZipper rest .empty).leftmostPtr endNode) .full (leBytes64 0#64) -∗
          RbPtrZipperOwn pay endNode p rest) ∗
        ptsTo ((rbPlugZipper rest .empty).leftmostPtr endNode) .full (leBytes64 0#64)))
      (by sep_perm) ?_
    exact sepConj_mono_right _ (sepImp_mp _ _)
  | .right p b d l :: rest, holePtr, _ => by
    by_cases hRestLeft : RbZipperAllLeft rest
    · have hlmAll : (rbPlugZipper (.right p b d l :: rest) .empty).leftmostPtr endNode =
          (RbPtrTree.node p b d l .empty).leftmostPtr endNode := by
        rw [RbPtrTree.leftmostPtr_eq_head?, RbPtrTree.leftmostPtr_eq_head?,
          rbPlugZipper_toEntries_eq]
        dsimp only [rbPlugEntries, RbPtrTree.toEntries]
        have hne : l.toEntries ++ [(p, d)] ++ [] ≠ [] := by simp
        cases hL : l.toEntries ++ [(p, d)] ++ [] with
        | nil => exact absurd hL hne
        | cons hd tl =>
          rw [rbPlugEntries_allLeft_cons rest hRestLeft hd tl]
          simp
      rw [hlmAll]
      cases l with
      | empty =>
        dsimp only [RbPtrTree.leftmostPtr, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn,
          RbPtrTreeOwn, RbPtrTree.rootPtr, RbPtrStep.nodePtr]
        refine Entails.trans (Q := ptsTo p .full (leBytes64 0#64) ∗
          ((ptsTo (p + 8#64) .full (leBytes64 holePtr) ∗
            ptsTo (p + 16#64) .full (leBytes64 (rbZipperPar endNode rest)) ∗
            ptsTo (p + 24#64) .full [if b then 1#8 else 0#8] ∗
            RbNodePay pay p d ∗ emp) ∗
           RbPtrZipperOwn pay endNode p rest)) (by sep_perm) ?_
        refine sepConj_mono_right _ (sepImp_intro ?_)
        sep_perm
      | node ln lb ld ll lr =>
        dsimp only [RbPtrTree.leftmostPtr, RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr]
        have ih := rbPtrTreeOwn_peek_leftmost_left0 pay endNode p (.node ln lb ld ll lr) (by simp)
        refine Entails.trans (Q := RbPtrTreeOwn pay p (.node ln lb ld ll lr) ∗
          (RbNodeFieldsOwn pay p (RbPtrTree.node ln lb ld ll lr).rootPtr holePtr
            (rbZipperPar endNode rest) b d ∗
           RbPtrZipperOwn pay endNode p rest)) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ ih) ?_
        refine Entails.trans (Q := ptsTo ((RbPtrTree.node ln lb ld ll lr).leftmostPtr endNode) .full (leBytes64 0#64) ∗
          ((ptsTo ((RbPtrTree.node ln lb ld ll lr).leftmostPtr endNode) .full (leBytes64 0#64) -∗
              RbPtrTreeOwn pay p (.node ln lb ld ll lr)) ∗
           RbNodeFieldsOwn pay p (RbPtrTree.node ln lb ld ll lr).rootPtr holePtr
             (rbZipperPar endNode rest) b d ∗
           RbPtrZipperOwn pay endNode p rest)) (by sep_perm) ?_
        refine sepConj_mono_right _ (sepImp_intro ?_)
        refine Entails.trans (Q :=
          ((ptsTo ((RbPtrTree.node ln lb ld ll lr).leftmostPtr endNode) .full (leBytes64 0#64) -∗
              RbPtrTreeOwn pay p (.node ln lb ld ll lr)) ∗
            ptsTo ((RbPtrTree.node ln lb ld ll lr).leftmostPtr endNode) .full (leBytes64 0#64)) ∗
          RbNodeFieldsOwn pay p (RbPtrTree.node ln lb ld ll lr).rootPtr holePtr
            (rbZipperPar endNode rest) b d ∗
          RbPtrZipperOwn pay endNode p rest) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
        sep_perm
    · have hlmEq : (rbPlugZipper (.right p b d l :: rest) .empty).leftmostPtr endNode =
          (rbPlugZipper rest .empty).leftmostPtr endNode :=
        rbPlugZipper_leftmostPtr_not_allLeft rest endNode (.node p b d l .empty) .empty hRestLeft
      rw [hlmEq]
      dsimp only [RbPtrZipperOwn, RbPtrStep.nodePtr]
      have ih := rbPtrZipperOwn_peek_leftmost_left0 pay endNode rest p hRestLeft
      refine Entails.trans (sepConj_mono_right _ ih) ?_
      refine Entails.trans (Q := ptsTo ((rbPlugZipper rest .empty).leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (RbPtrStepOwn pay (rbZipperPar endNode rest) holePtr (.right p b d l) ∗
          (ptsTo ((rbPlugZipper rest .empty).leftmostPtr endNode) .full (leBytes64 0#64) -∗
            RbPtrZipperOwn pay endNode p rest))) (by sep_perm) ?_
      refine sepConj_mono_right _ (sepImp_intro ?_)
      refine Entails.trans (Q := RbPtrStepOwn pay (rbZipperPar endNode rest) holePtr (.right p b d l) ∗
        ((ptsTo ((rbPlugZipper rest .empty).leftmostPtr endNode) .full (leBytes64 0#64) -∗
            RbPtrZipperOwn pay endNode p rest) ∗
          ptsTo ((rbPlugZipper rest .empty).leftmostPtr endNode) .full (leBytes64 0#64)))
        (by sep_perm) ?_
      exact sepConj_mono_right _ (sepImp_mp _ _)

private theorem ptsTo_pair64_eq_u128 (p : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    (ptsTo p dq (leBytes64 lo) ∗ ptsTo (p + 8#64) dq (leBytes64 hi)) =
      ptsToU128 p dq (hi ++ lo) := by
  dsimp only [ptsToU128]
  rw [ProofLib.Core.V5.leBytes128_append64]
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes64 lo) (bs2 := leBytes64 hi)
    (by show 8 + 8 ≤ 2 ^ 64; omega)
  have hlen : (leBytes64 lo).length = 8 := rfl
  simpa [hlen] using h.symm

private theorem ptsTo_leBytes128_pair64 (p : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsTo p dq (AsmCore.leBytes128 (hi ++ lo)) =
      (ptsTo p dq (leBytes64 lo) ∗ ptsTo (p + 8#64) dq (leBytes64 hi)) := by
  simpa [ptsToU128] using (ptsTo_pair64_eq_u128 p dq lo hi).symm

private theorem ptsTo_leBytes128_zero (p : BitVec 64) :
    ptsTo p .full (AsmCore.leBytes128 0#128) =
      (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 0#64)) := by
  have h0 : (0#64 ++ 0#64 : BitVec 128) = 0#128 := by decide
  rw [← h0]
  exact ptsTo_leBytes128_pair64 p .full 0#64 0#64

private theorem ptsToUninit48_split_node (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 1 ∗
       ptsToUninit (p + 25#64) 7 ∗ ptsToUninit (p + 32#64) 16) := by
  have h1 : ptsToUninit p 48 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 32) :=
    (ptsToUninit_remerge_eq (base := p) (addr2 := p + 16#64) (m := 16) (n := 32) (outCap := 48)
      (by omega) rfl (by omega)).symm
  have h2 : ptsToUninit (p + 16#64) 32 = (ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 24) :=
    (ptsToUninit_remerge_eq (base := p + 16#64) (addr2 := p + 24#64) (m := 8) (n := 24) (outCap := 32)
      (by omega) (by bv_omega) (by omega)).symm
  have h3 : ptsToUninit (p + 24#64) 24 = (ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) 23) :=
    (ptsToUninit_remerge_eq (base := p + 24#64) (addr2 := p + 25#64) (m := 1) (n := 23) (outCap := 24)
      (by omega) (by bv_omega) (by omega)).symm
  have h4 : ptsToUninit (p + 25#64) 23 = (ptsToUninit (p + 25#64) 7 ∗ ptsToUninit (p + 32#64) 16) :=
    (ptsToUninit_remerge_eq (base := p + 25#64) (addr2 := p + 32#64) (m := 7) (n := 16) (outCap := 23)
      (by omega) (by bv_omega) (by omega)).symm
  rw [h1, h2, h3, h4]

private theorem rbNodeAddrWf_of_malloc48 {p : BitVec 64}
    (hp0 : p ≠ 0#64) (hpAlign : p.toNat % 16 = 0) (hpWrap : p.toNat + 48 ≤ 2 ^ 64) :
    RbNodeAddrWf p ∧ (p + 32#64).toNat + 16 ≤ 2 ^ 64 := by
  have h32 : (p + 32#64).toNat = p.toNat + 32 := by bv_omega
  exact ⟨⟨hp0, by omega, by change p.toNat + 32 ≤ 2 ^ 64; omega⟩, by omega⟩

private theorem rbNodePay48_open_slice (nodeBlock : BitVec 64 → Nat → SepProp)
    (n : BitVec 64) (k : List (BitVec 8)) :
    RbNodePay (rbNodePay48 nodeBlock .discarded) n (k, ()) ⊢
      ∃ₛ dataPtr : BitVec 64,
        ⌜RbNodeAddrWf n ∧ k.length < 2 ^ 64 ∧ dataPtr.toNat + k.length ≤ 2 ^ 64⌝ ∗
        ptsTo dataPtr .discarded k ∗
        ptsTo (n + 32#64) .full (leBytes64 dataPtr) ∗
        ptsTo (n + 40#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
        ((ptsTo (n + 32#64) .full (leBytes64 dataPtr) ∗
          ptsTo (n + 40#64) .full (leBytes64 (BitVec.ofNat 64 k.length))) -∗
          RbNodePay (rbNodePay48 nodeBlock .discarded) n (k, ())) := by
  unfold RbNodePay rbNodePay48 rbNodePayWithPad rbSlice48ValPay CxxByteSliceRefAt CxxSliceHdrAt
  refine pure_sepConj_elim_left fun hwf => pure_sepConj_elim_left fun hwrap => ?_
  have h40 : n + 32#64 + 8#64 = n + 40#64 := by bv_omega
  conv => lhs; rw [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun dataPtr => ?_
  refine Entails.trans ?_ (sepExists_intro _ dataPtr)
  rw [h40]
  ipm enter as [hpad, ⟨⟨pure h1, hd0, hd8⟩, pers hbuf, pure h2⟩, hblk]
  rcases h1 with ⟨hn32, hkLen⟩
  ipm goal split; · exact ⟨hwf, hkLen, h2⟩
  ipm frame
  ipm intro [hd0', hd8']
  ipm goal split; · exact hwf
  ipm goal split; · exact hwrap
  ipm frame
  ipm goal exists dataPtr
  ipm goal split
  · ipm goal split; · exact ⟨hn32, hkLen⟩
    ipm frame
  · ipm goal split
    · ipm goal exact hbuf
    · exact h2

/-! ## 4. Lowering & Live-Veneer Transport Helpers -/

private theorem rbInsertRange48_cc_eq :
    rbInsertRange48_cc = aapcs64CallConv 3 0 0 0 false := by decide

private theorem rbInsertRange48_cc0 :
    rbInsertRange48_ccTable.lookup 0 = some (aapcs64CallConv 3 0 0 0 false) := by decide

private theorem rbInsertRange48_cc1 :
    rbInsertRange48_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem rbInsertRange48_cc2 :
    rbInsertRange48_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem rbInsertRange48_frame_eq :
    rbInsertRange48_hints.frameSize = 64 := by decide

private theorem rbInsertRange48_liveOffsets_check :
    rbInsertRange48CanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if rbInsertRange48_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x4c || r.offset == 0x84 || r.offset == 0xf8 || r.offset == 0x12c
        else true
      else true) = true := by
  decide

private theorem rbInsertRange48_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbInsertRange48Atom real balSym = true) :
    RbInsertRange48LiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded rbInsertRange48CanonAtom rbInsertRange48_hints
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbInsertRange48Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbInsertRange48Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := rbTreeIdMap1 canonRbInsertRange48Id real.id
  let symMap := rbTreeBalanceSymMap balSym
  let pl' := pullPlacement0 pl idMap symMap
  have hid : idMap rbInsertRange48CanonAtom.id = real.id := by
    have hcid : rbInsertRange48CanonAtom.id = canonRbInsertRange48Id := rfl
    rw [hcid]; simp [idMap, rbTreeIdMap1]
  have hget := @RbInsertRange48LiveVeneersLoaded.get real pl
  unfold AtomLiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hMem, hKind, hLive, hVen⟩
  have hAll := List.all_eq_true.mp rbInsertRange48_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : rbInsertRange48_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hOff : r.offset = 0x4c ∨ r.offset = 0x84 ∨ r.offset = 0xf8 ∨ r.offset = 0x12c := by
    rcases hAll with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hoff' : (remapReloc0 idMap symMap r).offset = 0x4c ∨
      (remapReloc0 idMap symMap r).offset = 0x84 ∨
      (remapReloc0 idMap symMap r).offset = 0xf8 ∨
      (remapReloc0 idMap symMap r).offset = 0x12c := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    change pl.veneerAt real.id r.offset = some v
    have hVen' : pl.veneerAt (idMap rbInsertRange48CanonAtom.id) r.offset = some v := hVen
    rwa [hid] at hVen'
  have hres : pl'.resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pl', pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hres]
  ipm goal apply by (hget hmem' hkind' hoff' hven')
  ipm goal exact hV

private def rbInsertRange48SymAddr (pl : LinkPlacement) (realId : AtomId) (balSym : String) :
    SymId → BitVec 64
  | 0 => pl.symAddr "malloc"
  | 1 => pl.symAddr balSym
  | _ => pl.atomAddr realId

private def rbInsertRange48StackOf (mallocStack : Nat) : SymId → Nat
  | 0 => mallocStack
  | 1 => 0
  | _ => 64 + mallocStack

private def rbInsertRange48Ext (symAddr : SymId → BitVec 64)
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : Nat → SepProp)
    (treePtr : BitVec 64) (target : List (BitVec 8))
    (k mallocStack : Nat) (needAlloc : Bool) : Arm64EnvCtx :=
  let base : Arm64EnvCtx := {
    symAddr := symAddr
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := rbInsertRange48_ccTable
  }
  let withBal := base.withCallFam 1 2
    (fun (p : BitVec 64 × List (RbPtrStep (List (BitVec 8) × Unit))) =>
      V4CallSpec.ofCallSpecExact 2 2 0
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
          p.1 (target, ()) .empty .empty p.2 0))
  if needAlloc then
    withBal.withCall 0 1
      (V4CallSpec.ofCallSpecExact 1 1 1
        (rbInsertRange48MallocCallSpec nodeBlock allocState k mallocStack))
  else
    withBal

private theorem rbInsertRange48Ext_sound {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {realId : AtomId} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : Nat → SepProp)
    (treePtr : BitVec 64) (t : RbPtrTree (List (BitVec 8) × Unit))
    (target : List (BitVec 8)) (k mallocStack : Nat)
    (hMalloc : rbContainsKey target t.toEntries = false →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
        (rbInsertRange48MallocCallSpec nodeBlock allocState k mallocStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
          xPtr (target, ()) .empty .empty zctx 0)) :
    Arm64ExtSound onExit ctx
      (rbInsertRange48Ext (rbInsertRange48SymAddr pl realId balSym)
        nodeBlock allocState treePtr target k mallocStack (!rbContainsKey target t.toEntries))
      (rbInsertRange48StackOf mallocStack) .sysv := by
  let symAddr := rbInsertRange48SymAddr pl realId balSym
  let stackOf := rbInsertRange48StackOf mallocStack
  let base : Arm64EnvCtx := {
    symAddr := symAddr
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := rbInsertRange48_ccTable
  }
  have hBase : Arm64ExtSound onExit ctx base stackOf .sysv := by
    intro _ _ _ _ _ h; exact False.elim h
  have hWithBal : Arm64ExtSound onExit ctx
      (base.withCallFam 1 2
        (fun (p : BitVec 64 × List (RbPtrStep (List (BitVec 8) × Unit))) =>
          V4CallSpec.ofCallSpecExact 2 2 0
            (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
              p.1 (target, ()) .empty .empty p.2 0)))
      stackOf .sysv :=
    arm64ExtSound_withCallFam_callSpec hBase rbInsertRange48_cc2
      (fun _ => rfl) (fun _ => Nat.le_refl 0) (fun p => hBal p.1 p.2)
  unfold rbInsertRange48Ext
  cases hC : rbContainsKey target t.toEntries with
  | true =>
    simpa [base] using hWithBal
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact arm64ExtSound_withCall_callSpec hWithBal rbInsertRange48_cc1
      rfl (Nat.le_refl mallocStack) (hMalloc hC)

private theorem rbInsertRange48_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (envCtx : Arm64EnvCtx) (mallocStack : Nat)
    (hMatch : isRbInsertRange48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ RbInsertRange48LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      rbInsertRange48_ccTable.lookup cId = some c →
      callConvToCallSig? c (rbInsertRange48StackOf mallocStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (rbInsertRange48SymAddr pl real.id balSym s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 3 0 0 0 false) (64 + mallocStack) .sysv rbInsertRange48_l2 := by
  let idMap := rbTreeIdMap1 canonRbInsertRange48Id real.id
  let symMap := rbTreeBalanceSymMap balSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded rbInsertRange48CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_rbInsertRange48_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded rbInsertRange48CanonAtom rbInsertRange48_hints pl' :=
    Entails.trans hVenLive (rbInsertRange48_pull_liveVeneers hMatch)
  let stackOf := rbInsertRange48StackOf mallocStack
  have hStackLe : ∀ d ∈ rbInsertRange48_hints.callees, stackOf d.sym ≤ mallocStack := by
    intro d hd
    simp only [rbInsertRange48_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have hLo := (rbInsertRange48_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
    mallocStack (fun d => stackOf d.sym) hCode' hVen' hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [rbInsertRange48_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "malloc" false) 0 = pl.symAddr "malloc" := by
          change pl'.symAddr "malloc" + 0#64 = pl.symAddr "malloc"
          rw [BitVec.add_zero]
          simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap, rbTreeBalanceAfterInsertSym]
        simpa [rbInsertRange48SymAddr, hSym] using hSpec
      · have hUndef : pl'.isUndefWeakTarget (.sym rbTreeBalanceAfterInsertSym true) = false := by
          change pl'.undefWeak rbTreeBalanceAfterInsertSym = false
          simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap, hBalDef]
        refine ⟨hUndef, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.symAddr rbTreeBalanceAfterInsertSym = pl.symAddr balSym := by
          simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap]
        dsimp only [rbTreeBalanceAfterInsertSym] at hSym
        have hRes : pl'.resolveTarget
            (.sym "_ZNSt3__127__tree_balance_after_insertB9nqn220108IPNS_16__tree_node_baseIPvEEEEvT_S5_" true) 0 =
            pl.symAddr balSym := by
          simp [LinkPlacement.resolveTarget, hSym]
        simpa [rbInsertRange48SymAddr, hRes] using hSpec)).forget
  have hEntryEq : pl'.atomAddr rbInsertRange48CanonAtom.id = pl.atomAddr real.id := by
    have hcid : rbInsertRange48CanonAtom.id = canonRbInsertRange48Id := rfl
    change pl.atomAddr (idMap rbInsertRange48CanonAtom.id) = pl.atomAddr real.id
    rw [hcid]; simp [idMap, rbTreeIdMap1]
  simpa only [hEntryEq, rbInsertRange48_cc_eq, rbInsertRange48_frame_eq] using hLo

/-! ## 5. V5 Tier 0 (`MidProg`) Block Proofs -/

private abbrev rbInsertRange48Prog : MidProg :=
  MidProg.add MidProg.empty 2 { fn := rbInsertRange48_l2, cc := 0 }

private def rbInsertRange48Post
    (nodeBlock : BitVec 64 → Nat → SepProp) (allocState : Nat → SepProp)
    (dqClos dqKey : Dfrac) (closurePtr treePtr hintPtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit)) (target : List (BitVec 8))
    (k : Nat) : List Val → SepProp :=
  let inserted : Nat := if rbContainsKey target t.toEntries then 0 else 1
  fun _ =>
    ∃ₛ t' : RbPtrTree (List (BitVec 8) × Unit),
      ⌜t' ≠ .empty ∧ RbPtrTreeSorted t' ∧
        t'.size = t.size + inserted ∧
        (∀ q, rbContainsKey q t'.toEntries =
          (decide (q = target) || rbContainsKey q t.toEntries))⌝ ∗
      ptsTo closurePtr dqClos (leBytes64 treePtr ++ leBytes64 hintPtr) ∗
      ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t')) ∗
      CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t' ∗
      CxxByteSliceRefAt keyPtr dqKey .discarded target ∗
      allocState (k + inserted)

private theorem rbInsertRange48_b18_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {treePtr newSz : BitVec 64} {oldSz : Nat} {R : SepProp}
    (hCont : (ptsTo (treePtr + 16#64) .full (leBytes64 newSz) ∗ R) ⊢ post []) :
    (ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 oldSz)) ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        18 [.int .w64 newSz, .int .w64 treePtr] := by
  prog_steps_block
  prog_steps_block
  exact hCont

private theorem bv64_ofNat_eq_zero_iff {k : Nat} (hlt : k < 2 ^ 64) :
    BitVec.ofNat 64 k = 0#64 ↔ k = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact this
  · intro h; subst h; rfl

private theorem bv64_ofNat_sub_one {k : Nat} (hk : 0 < k) (hlt : k < 2 ^ 64) :
    BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  bv_omega

private theorem bv64_rem_sub_one {len i : Nat} (_hlt : len < 2 ^ 64) (h : i + 1 < len) :
    BitVec.ofNat 64 (len - 1 - i) - 1#64 = BitVec.ofNat 64 (len - 1 - (i + 1)) := by
  have h1 : len - 1 - (i + 1) = len - 1 - i - 1 := by omega
  rw [h1]
  exact bv64_ofNat_sub_one (by omega) (by omega)

private theorem bv64_rem_eq_zero_of_beq {len i : Nat} (_hlt : len < 2 ^ 64)
    (h : (BitVec.ofNat 64 (len - 1 - i) == 0#64) = true) : len ≤ i + 1 := by
  have hz := (bv64_ofNat_eq_zero_iff (by omega)).mp (beq_iff_eq.mp h)
  omega

private theorem bv64_rem_lt_of_not_beq {len i : Nat} (_hlt : len < 2 ^ 64) (hi : i < len)
    (h : ¬ (BitVec.ofNat 64 (len - 1 - i) == 0#64) = true) : i + 1 < len := by
  refine Classical.byContradiction fun hle => ?_
  have hz : len - 1 - i = 0 := by omega
  exact h (beq_iff_eq.mpr ((bv64_ofNat_eq_zero_iff (by omega)).mpr hz))

private theorem bv8_zext32_ult_iff (x y : BitVec 8) :
    BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = decide (x < y) := by
  by_cases h : x < y
  · have hult : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show y.toNat < 2 ^ 32 by omega)]
      exact decide_eq_true h
    simp [h, hult]
  · have hult : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = false := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show y.toNat < 2 ^ 32 by omega)]
      exact decide_eq_false h
    simp [h, hult]

private theorem bv8_trunc32_zext64 (x : BitVec 8) :
    BitVec.truncate 32 (x.zeroExtend 64) = x.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega)]

private theorem bv8_lt_of_zext32_ult_true {x y : BitVec 8}
    (h : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true) : x < y := by
  rw [bv8_zext32_ult_iff] at h; exact of_decide_eq_true h

private theorem bv8_not_lt_of_zext32_ult_false {x y : BitVec 8}
    (h : ¬ BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true) : ¬ x < y := by
  rw [bv8_zext32_ult_iff] at h; exact of_decide_eq_false (Bool.eq_false_iff.mpr h)

private theorem bv8_lt_of_trunc32_zext64_ult_true {x y : BitVec 8}
    (h : BitVec.ult (BitVec.truncate 32 (x.zeroExtend 64))
      (BitVec.truncate 32 (y.zeroExtend 64)) = true) : x < y := by
  rw [bv8_trunc32_zext64, bv8_trunc32_zext64] at h
  exact bv8_lt_of_zext32_ult_true h

private theorem bv8_not_lt_of_trunc32_zext64_ult_false {x y : BitVec 8}
    (h : ¬ BitVec.ult (BitVec.truncate 32 (x.zeroExtend 64))
      (BitVec.truncate 32 (y.zeroExtend 64)) = true) : ¬ x < y := by
  rw [bv8_trunc32_zext64, bv8_trunc32_zext64] at h
  exact bv8_not_lt_of_zext32_ult_false h

private theorem rbInsertRange48_b2_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {nodeBlock : BitVec 64 → Nat → SepProp} {allocState : Nat → SepProp}
    {dqClos dqKey : Dfrac} {closurePtr treePtr hintPtr keyPtr targetPtr : BitVec 64}
    {t : RbPtrTree (List (BitVec 8) × Unit)} {target kMax : List (BitVec 8)}
    {k mallocStack : Nat}
    {zRight : List (RbPtrStep (List (BitVec 8) × Unit))}
    {rmPtr : BitVec 64} {rmB : Bool} {rmL : RbPtrTree (List (BitVec 8) × Unit)}
    (hAllR : RbZipperAllRight zRight)
    (htEq : t = rbPlugZipper zRight (.node rmPtr rmB (kMax, ()) rmL .empty))
    (hsort : RbPtrTreeSorted t)
    (hgt : lexLtBytes kMax target = true)
    (htree0 : treePtr ≠ 0#64) (htreeAl : treePtr.toNat % 8 = 0)
    (htreeW : treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hsz1 : t.size + 1 < 2 ^ 64) (htrb : t.RbInv)
    (hendWf : RbEndNodeWf (treePtr + 8#64)) (hallNe : t.AllPtrsNe (treePtr + 8#64))
    (hkeyWrap : keyPtr.toNat + 16 ≤ 2 ^ 64)
    (htargetLen : target.length < 2 ^ 64)
    (htargetBnd : targetPtr.toNat + target.length ≤ 2 ^ 64) :
    let ext := rbInsertRange48Ext symAddr nodeBlock allocState treePtr target k mallocStack
      (!rbContainsKey target t.toEntries)
    let post := fun rets => matchGprList 0 rets fun _ =>
      rbInsertRange48Post nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k []
    (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
     RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
     ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
     ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
     ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
     ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
     RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
     RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL ∗
     ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
     ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
     ptsTo targetPtr .discarded target ∗
     ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
     ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
     ptsTo hintPtr .full (leBytes64 rmPtr) ∗
     allocState k) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        2 [.int .w64 keyPtr, .int .w64 closurePtr, .int .w64 treePtr, .int .w64 rmPtr] := by
  intro ext post
  let zNew : List (RbPtrStep (List (BitVec 8) × Unit)) :=
    .right rmPtr rmB (kMax, ()) rmL :: zRight
  have htEmptyEq : t = rbPlugZipper zNew .empty := htEq
  have hBndNew : RbZipperBounds zNew target := by
    have hsort' : RbEntriesSorted (rbPlugZipper zRight (.node rmPtr rmB (kMax, ()) rmL .empty)).toEntries :=
      htEq ▸ hsort
    exact rbZipper_allRight_bounds_of_gt hAllR hsort' hgt
  have hNotIn : rbContainsKey target t.toEntries = false := by
    have hlk : rbLookupKey target t.toEntries = none := by
      rw [htEmptyEq]
      exact rbPlugZipper_empty_lookup (htEmptyEq ▸ hsort) hBndNew
    simp [rbContainsKey, hlk]
  have hExtMalloc : ext.calls 0 1
      (V4CallSpec.ofCallSpecExact 1 1 1
        (rbInsertRange48MallocCallSpec nodeBlock allocState k mallocStack)) := by
    dsimp only [ext, rbInsertRange48Ext]
    rw [hNotIn]
    exact Arm64EnvCtx.withCall_self _ _ _ _
  have hExtBal : ∀ (pNew : BitVec 64), ext.calls 1 2
      (V4CallSpec.ofCallSpecExact 2 2 0
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
          pNew (target, ()) .empty .empty zNew 0)) := by
    intro pNew
    dsimp only [ext, rbInsertRange48Ext]
    rw [hNotIn]
    exact Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (pNew, zNew))
  -- Step B2: call malloc(48)
  prog_steps_block
  prog_ext_call! hExtMalloc => pNew
  conv => lhs; dsimp only [CallSpec.a64, List.map, CallSpec.listGetD, AbiVal.as64]
  refine Entails.trans (Q :=
    ⌜pNew ≠ 0#64 ∧ pNew.toNat % 16 = 0 ∧ pNew.toNat + 48 ≤ 2 ^ 64⌝ ∗
    ptsToUninit pNew 48 ∗
    nodeBlock pNew 48 ∗
    allocState (k + 1) ∗
    ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
    ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
    ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
    RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
    ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
    ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
    ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
    ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
    RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
    RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL ∗
    ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
    ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
    ptsTo targetPtr .discarded target ∗
    ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
    ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
    ptsTo hintPtr .full (leBytes64 rmPtr)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hp0, hpAl, hpWrap⟩ => ?_
  prog_steps_block
  have hpBeq : (pNew == 0#64) = false := beq_false_of_ne hp0
  simp only [hpBeq, Bool.false_eq_true, ↓reduceIte]
  -- Now at B3! Split ptsToUninit pNew 48 and pack keyPtr as ptsToU128
  rw [ptsToUninit48_split_node pNew]
  have hKeyU128 := ptsTo_pair64_eq_u128 keyPtr dqKey targetPtr (BitVec.ofNat 64 target.length)
  refine Entails.trans (Q :=
    ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
    ptsToUninit pNew 16 ∗ ptsToUninit (pNew + 16#64) 8 ∗ ptsToUninit (pNew + 24#64) 1 ∗
    ptsToUninit (pNew + 25#64) 7 ∗ ptsToUninit (pNew + 32#64) 16 ∗
    nodeBlock pNew 48 ∗ allocState (k + 1) ∗
    ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
    ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
    ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
    RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
    ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
    ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
    ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
    ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
    RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
    RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL ∗
    ptsTo targetPtr .discarded target ∗
    ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
    ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
    ptsTo hintPtr .full (leBytes64 rmPtr)) (by rw [← hKeyU128]; sep_perm) ?_
  -- Step B3 up to `ldr x8, [x8]` (loading [begin_node])
  prog_steps_block
  -- Reassemble zNew and peek leftmost's left child (= 0#64)
  have hNotAllL : ¬ RbZipperAllLeft zNew := fun h => h
  have hZipNew :
      (ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
       ptsTo (rmPtr + 8#64) .full (leBytes64 pNew) ∗
       ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
       ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
       RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
       RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL ∗
       RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight) ⊢
      RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zNew := by
    dsimp only [zNew, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
    sep_perm
  have hPeek := rbPtrZipperOwn_peek_leftmost_left0 (rbNodePay48 nodeBlock .discarded)
    (treePtr + 8#64) zNew pNew hNotAllL
  rw [← htEmptyEq] at hPeek
  refine Entails.trans (Q :=
    ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) ∗
    (ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) -∗
      RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zNew) ∗
    ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
    ptsTo pNew .full (Val.encodeLE .w128 (.v128 0#128)) ∗
    ptsTo (pNew + 16#64) .full (leBytes64 rmPtr) ∗
    ptsToUninit (pNew + 24#64) 1 ∗
    ptsToUninit (pNew + 25#64) 7 ∗
    ptsTo (pNew + 32#64) .full (Val.encodeLE .w128 (.v128 (BitVec.ofNat 64 target.length ++ targetPtr))) ∗
    nodeBlock pNew 48 ∗ allocState (k + 1) ∗
    ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
    ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
    ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
    ptsTo targetPtr .discarded target ∗
    ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
    ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
    ptsTo hintPtr .full (leBytes64 rmPtr)) ?_ ?_
  · refine Entails.trans (Q :=
      (ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
       ptsTo (rmPtr + 8#64) .full (leBytes64 pNew) ∗
       ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
       ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
       RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
       RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL ∗
       RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight) ∗
      (ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
       ptsTo pNew .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (pNew + 16#64) .full (leBytes64 rmPtr) ∗
       ptsToUninit (pNew + 24#64) 1 ∗
       ptsToUninit (pNew + 25#64) 7 ∗
       ptsTo (pNew + 32#64) .full (Val.encodeLE .w128 (.v128 (BitVec.ofNat 64 target.length ++ targetPtr))) ∗
       nodeBlock pNew 48 ∗ allocState (k + 1) ∗
       ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 rmPtr))) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hZipNew hPeek)) ?_
    sep_perm
  -- Finish B3: loads 0#64 from [leftmostPtr], takes == 0 branch to B5!
  prog_steps_block
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true (by decide))).symm)
  -- Close wand back to RbPtrZipperOwn and expand pNew's 16-byte stores
  rw [ptsTo_leBytes128_zero pNew,
    ptsTo_leBytes128_pair64 (pNew + 32#64) .full targetPtr (BitVec.ofNat 64 target.length)]
  have ⟨hpNodeWf, hp32Wrap⟩ := rbNodeAddrWf_of_malloc48 hp0 hpAl hpWrap
  -- Extract pNew ≠ treePtr + 8#64
  refine entails_ptsTo_full_ne (p1 := pNew) (p2 := treePtr + 8#64)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 t.rootPtr) (by simp) (by simp)
    (by
      refine Entails.trans (Q := (ptsTo pNew .full (leBytes64 0#64) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr)) ∗ _) (by sep_perm)
        (sepConj_elim_left _ _))
    fun hpNeEnd => ?_
  -- Prepare refTree and balance preconditions
  let refTree := rbInsertAtZipper zNew pNew false (target, ())
  have hRefRoot : refTree.rootPtr = t.rootPtr := by
    dsimp only [refTree, rbInsertAtZipper]
    rw [htEmptyEq, rbPlugZipper_rootPtr, rbPlugZipper_rootPtr]
    rfl
  have hRefAllNe : refTree.AllPtrsNe (treePtr + 8#64) :=
    rbInsertAtZipper_allPtrsNe (htEmptyEq ▸ hallNe) hpNeEnd
  have ⟨_, _, hEmptyBh, hzNewCwf, hzNewBh, _⟩ :=
    rbPlugZipper_inv_extract zNew .empty (htEmptyEq ▸ htrb)
  simp only [RbPtrTree.blackHeight?_empty, Option.some.injEq] at hEmptyBh
  subst hEmptyBh
  have hNewPay :
      (ptsToUninit (pNew + 25#64) 7 ∗
       ptsTo (pNew + 32#64) .full (leBytes64 targetPtr) ∗
       ptsTo (pNew + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 target.length)) ∗
       ptsTo targetPtr .discarded target ∗
       nodeBlock pNew 48) ⊢
      RbNodePay (rbNodePay48 nodeBlock .discarded) pNew (target, ()) ∗
      ptsTo targetPtr .discarded target := by
    unfold RbNodePay rbNodePay48 rbNodePayWithPad rbSlice48ValPay CxxByteSliceRefAt CxxSliceHdrAt
    ipm enter as [hpad, hd0, hd8, pers hbuf, hblk]
    ipm frame
    ipm goal split; · exact hpNodeWf
    ipm goal split; · exact hpWrap
    ipm frame
    ipm goal exists targetPtr
    ipm goal split
    · ipm goal split; · exact ⟨hp32Wrap, htargetLen⟩
      ipm frame
    · ipm goal split
      · ipm goal exact hbuf
      · exact htargetBnd
  -- Step B5: load root, call __tree_balance_after_insert(root, pNew)
  refine Entails.trans (Q :=
    RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zNew ∗
    RbNodePay (rbNodePay48 nodeBlock .discarded) pNew (target, ()) ∗
    ptsTo pNew .full (leBytes64 0#64) ∗
    ptsTo (pNew + 8#64) .full (leBytes64 0#64) ∗
    ptsTo (pNew + 16#64) .full (leBytes64 rmPtr) ∗
    ptsToUninit (pNew + 24#64) 1 ∗
    ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
    ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
    ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
    ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
    ptsTo targetPtr .discarded target ∗
    ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
    ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
    ptsTo hintPtr .full (leBytes64 rmPtr) ∗
    allocState (k + 1)) ?_ ?_
  · rw [hRefRoot]
    refine Entails.trans (Q :=
      ((ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) -∗
          RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zNew) ∗
       ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64)) ∗
      (ptsToUninit (pNew + 25#64) 7 ∗
       ptsTo (pNew + 32#64) .full (leBytes64 targetPtr) ∗
       ptsTo (pNew + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 target.length)) ∗
       ptsTo targetPtr .discarded target ∗
       nodeBlock pNew 48) ∗
      (ptsTo pNew .full (leBytes64 0#64) ∗
       ptsTo (pNew + 8#64) .full (leBytes64 0#64) ∗
       ptsTo (pNew + 16#64) .full (leBytes64 rmPtr) ∗
       ptsToUninit (pNew + 24#64) 1 ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 rmPtr) ∗
       allocState (k + 1))) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (sepConj_mono_left _ hNewPay)) ?_
    sep_perm
  prog_steps_block
  prog_ext_call (hExtBal pNew) with
    (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
     ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
     ptsTo targetPtr .discarded target ∗
     ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
     ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
     ptsTo hintPtr .full (leBytes64 rmPtr) ∗
     allocState (k + 1))
  · dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, rbTreeBalanceCallSpec,
      CallSpec.fn2_void, CallSpec.a64, CallSig.c, CallSig.readArgs, matchGprList,
      List.map, CallSpec.listGetD, AbiVal.as64, rbZipperPar, zNew, RbPtrStep.nodePtr,
      RbPtrTreeOwn, RbPtrTree.rootPtr]
    refine Entails.trans (Q :=
      (ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
       RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zNew ∗
       ptsTo pNew .full (leBytes64 0#64) ∗
       ptsTo (pNew + 8#64) .full (leBytes64 0#64) ∗
       ptsTo (pNew + 16#64) .full (leBytes64 rmPtr) ∗
       ptsToUninit (pNew + 24#64) 1 ∗
       RbNodePay (rbNodePay48 nodeBlock .discarded) pNew (target, ()) ∗ emp ∗ emp) ∗
      (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 rmPtr) ∗
       allocState (k + 1))) (by sep_perm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, hendWf, rfl, rfl, trivial, trivial, rfl, rfl, hzNewCwf, hzNewBh, hRefAllNe⟩
      (Entails.refl _))
  · intro rets
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, rbTreeBalanceCallSpec,
      CallSpec.fn2_void, CallSpec.a64, CallSig.c, CallSig.readArgs]
    cases rets with
    | cons _ _ =>
      dsimp only [matchGprList]
      rw [sepConj_comm]
      exact pure_sepConj_elim_right (fun h => False.elim h)
    | nil =>
      dsimp only [matchGprList]
      prog_steps_block
      -- Jump to B18!
      refine Entails.trans (Q :=
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
        (RbBalPost (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) refTree ∗
         ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
         ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
         ptsTo targetPtr .discarded target ∗
         ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
         ptsTo hintPtr .full (leBytes64 pNew) ∗
         allocState (k + 1))) (by sep_perm) ?_
      refine rbInsertRange48_b18_wp ?_
      -- Close postcondition!
      have hRefSz : refTree.size = t.size + 1 := by
        dsimp only [refTree]; rw [htEmptyEq]; exact rbInsertAtZipper_size zNew pNew false (target, ())
      have hRefLm : refTree.leftmostPtr (treePtr + 8#64) = t.leftmostPtr (treePtr + 8#64) := by
        dsimp only [refTree]; rw [htEmptyEq]
        exact rbInsertAtZipper_leftmostPtr_not_allLeft (treePtr + 8#64) pNew false (target, ()) hNotAllL
      have hRefRm : rbRightmostPtr (treePtr + 8#64) refTree = pNew :=
        rbInsertAtZipper_rightmostPtr_allRight (treePtr + 8#64) pNew false (target, ()) hAllR
      have hRefSort : RbPtrTreeSorted refTree := by
        dsimp only [RbPtrTreeSorted, refTree]
        exact rbInsertAtZipper_sorted (htEmptyEq ▸ hsort) hBndNew
      have hSzBv : BitVec.ofNat 64 t.size + 1#64 = BitVec.ofNat 64 refTree.size := by
        rw [hRefSz]; apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hSzBv, ← hRefLm]
      have hJoin := cxxRbPtrTreeAt_of_rbBalPost (rbNodePay48 nodeBlock .discarded) treePtr refTree
        ⟨htree0, htreeAl, htreeW⟩ (by omega)
      refine Entails.trans (Q :=
        (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 refTree.size)) ∗
         RbBalPost (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) refTree) ∗
        (ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
         ptsTo targetPtr .discarded target ∗
         ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
         ptsTo hintPtr .full (leBytes64 pNew) ∗
         allocState (k + 1))) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hJoin) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun newTree => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hEntEq => ?_
      dsimp only [post, matchGprList, rbInsertRange48Post]
      rw [hNotIn]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ newTree)
      have hNewSz : newTree.size = t.size + 1 := by
        rw [size_of_toEntries_eq hEntEq, hRefSz]
      have hNewNe : newTree ≠ .empty := by
        intro h; rw [h, RbPtrTree.size] at hNewSz; omega
      have hNewSort : RbPtrTreeSorted newTree := rbPtrTreeSorted_of_toEntries_eq hEntEq hRefSort
      have hNewContains : ∀ q, rbContainsKey q newTree.toEntries =
          (decide (q = target) || rbContainsKey q t.toEntries) := by
        intro q
        rw [rbContainsKey_of_toEntries_eq q hEntEq]
        dsimp only [refTree]
        rw [htEmptyEq]
        exact rbInsertAtZipper_containsKey (htEmptyEq ▸ hsort) hBndNew
      have hNewRm : rbRightmostPtr (treePtr + 8#64) newTree = pNew := by
        rw [rbRightmostPtr_of_toEntries_eq (treePtr + 8#64) hEntEq, hRefRm]
      rw [hNewRm]
      refine pure_sepConj_intro_left ⟨hNewNe, hNewSort, hNewSz, hNewContains⟩ ?_
      have hClosJoin : (ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
          ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr)) =
          ptsTo closurePtr dqClos (leBytes64 treePtr ++ leBytes64 hintPtr) := by
        have h := ptsTo_append (addr := closurePtr) (dq := dqClos)
          (bs1 := leBytes64 treePtr) (bs2 := leBytes64 hintPtr) (by show 8 + 8 ≤ 2 ^ 64; omega)
        have hl : (leBytes64 treePtr).length = 8 := rfl
        simpa [hl] using h.symm
      have hKeyJoin :
          (ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
           ptsTo targetPtr .discarded target) ⊢
          CxxByteSliceRefAt keyPtr dqKey .discarded target := by
        rw [← hKeyU128]
        unfold CxxByteSliceRefAt CxxSliceHdrAt
        refine Entails.trans ?_ (sepExists_intro _ targetPtr)
        ipm enter as [⟨hk0, hk8⟩, pers hbuf]
        ipm goal split
        · ipm goal split; · exact ⟨hkeyWrap, htargetLen⟩
          ipm frame
        · ipm goal split
          · ipm goal exact hbuf
          · exact htargetBnd
      refine Entails.trans (Q :=
        (ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr)) ∗
        ptsTo hintPtr .full (leBytes64 pNew) ∗
        CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr newTree ∗
        (ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
         ptsTo targetPtr .discarded target) ∗
        allocState (k + 1)) (by sep_perm) ?_
      rw [hClosJoin]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hKeyJoin)))

/-- Fallback insert at `B14`: allocates a 48-byte node via `malloc(48)`, links it at the empty
    zipper hole `zctx = s :: rest` (with `slotPtr = parPtr` for `.left` or `parPtr + 8#64` for
    `.right`), updates `[treePtr]` iff `RbZipperAllLeft zctx`, calls `__tree_balance_after_insert`,
    and jumps to `B18`. -/
private theorem rbInsertRange48_b14_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {nodeBlock : BitVec 64 → Nat → SepProp} {allocState : Nat → SepProp}
    {dqClos dqKey : Dfrac} {closurePtr treePtr hintPtr keyPtr targetPtr : BitVec 64}
    {t : RbPtrTree (List (BitVec 8) × Unit)} {target : List (BitVec 8)}
    {k mallocStack : Nat}
    {s : RbPtrStep (List (BitVec 8) × Unit)}
    {rest : List (RbPtrStep (List (BitVec 8) × Unit))}
    {slotPtr : BitVec 64}
    (htEmptyEq : t = rbPlugZipper (s :: rest) .empty)
    (hslot : match s with
      | .left p _ _ _ => slotPtr = p
      | .right p _ _ _ => slotPtr = p + 8#64)
    (hsort : RbPtrTreeSorted t)
    (hbnd : RbZipperBounds (s :: rest) target)
    (hNotAllR : ¬ RbZipperAllRight (s :: rest))
    (htree0 : treePtr ≠ 0#64) (htreeAl : treePtr.toNat % 8 = 0)
    (htreeW : treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hsz1 : t.size + 1 < 2 ^ 64) (htrb : t.RbInv)
    (hendWf : RbEndNodeWf (treePtr + 8#64)) (hallNe : t.AllPtrsNe (treePtr + 8#64))
    (hkeyWrap : keyPtr.toNat + 16 ≤ 2 ^ 64)
    (htargetLen : target.length < 2 ^ 64)
    (htargetBnd : targetPtr.toNat + target.length ≤ 2 ^ 64) :
    let ext := rbInsertRange48Ext symAddr nodeBlock allocState treePtr target k mallocStack
      (!rbContainsKey target t.toEntries)
    let post := fun rets => matchGprList 0 rets fun _ =>
      rbInsertRange48Post nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k []
    (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
     RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) 0#64 (s :: rest) ∗
     ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
     ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
     ptsTo targetPtr .discarded target ∗
     ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
     ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
     ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
     allocState k) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        14 [.int .w64 keyPtr, .int .w64 s.nodePtr, .int .w64 treePtr, .int .w64 slotPtr] := by
  intro ext post
  let zctx := s :: rest
  have hNotIn : rbContainsKey target t.toEntries = false := by
    have hlk : rbLookupKey target t.toEntries = none := by
      rw [htEmptyEq]
      exact rbPlugZipper_empty_lookup (htEmptyEq ▸ hsort) hbnd
    simp [rbContainsKey, hlk]
  have hExtMalloc : ext.calls 0 1
      (V4CallSpec.ofCallSpecExact 1 1 1
        (rbInsertRange48MallocCallSpec nodeBlock allocState k mallocStack)) := by
    dsimp only [ext, rbInsertRange48Ext]
    rw [hNotIn]
    exact Arm64EnvCtx.withCall_self _ _ _ _
  have hExtBal : ∀ (pNew : BitVec 64), ext.calls 1 2
      (V4CallSpec.ofCallSpecExact 2 2 0
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
          pNew (target, ()) .empty .empty zctx 0)) := by
    intro pNew
    dsimp only [ext, rbInsertRange48Ext]
    rw [hNotIn]
    exact Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (pNew, zctx))
  -- Step B14: call malloc(48)
  prog_steps_block
  prog_ext_call! hExtMalloc => pNew
  conv => lhs; dsimp only [CallSpec.a64, List.map, CallSpec.listGetD, AbiVal.as64]
  refine Entails.trans (Q :=
    ⌜pNew ≠ 0#64 ∧ pNew.toNat % 16 = 0 ∧ pNew.toNat + 48 ≤ 2 ^ 64⌝ ∗
    ptsToUninit pNew 48 ∗
    nodeBlock pNew 48 ∗
    allocState (k + 1) ∗
    ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
    ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
    ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
    RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) 0#64 zctx ∗
    ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
    ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
    ptsTo targetPtr .discarded target ∗
    ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
    ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
    ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t))) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hp0, hpAl, hpWrap⟩ => ?_
  prog_steps_block
  have hpBeq : (pNew == 0#64) = false := beq_false_of_ne hp0
  simp only [hpBeq, Bool.false_eq_true, ↓reduceIte]
  -- Expose slotPtr from the head step `s` of `zctx`
  have hSlotOpen :
      RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) 0#64 zctx ⊢
        ptsTo slotPtr .full (leBytes64 0#64) ∗
        (ptsTo slotPtr .full (leBytes64 pNew) -∗
          RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx) := by
    cases s with
    | left p pb pd r =>
      dsimp only at hslot
      rw [hslot]
      dsimp only [zctx, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
      refine Entails.trans (Q := ptsTo p .full (leBytes64 0#64) ∗
        ((ptsTo (p + 8#64) .full (leBytes64 r.rootPtr) ∗
          ptsTo (p + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) rest)) ∗
          ptsTo (p + 24#64) .full [if pb then 1#8 else 0#8] ∗
          RbNodePay (rbNodePay48 nodeBlock .discarded) p pd ∗
          RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) p r) ∗
         RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) p rest)) (by sep_perm) ?_
      refine sepConj_mono_right _ (sepImp_intro ?_)
      sep_perm
    | right p pb pd l =>
      dsimp only at hslot
      rw [hslot]
      dsimp only [zctx, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
      refine Entails.trans (Q := ptsTo (p + 8#64) .full (leBytes64 0#64) ∗
        ((ptsTo p .full (leBytes64 l.rootPtr) ∗
          ptsTo (p + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) rest)) ∗
          ptsTo (p + 24#64) .full [if pb then 1#8 else 0#8] ∗
          RbNodePay (rbNodePay48 nodeBlock .discarded) p pd ∗
          RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) p l) ∗
         RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) p rest)) (by sep_perm) ?_
      refine sepConj_mono_right _ (sepImp_intro ?_)
      sep_perm
  -- Split ptsToUninit pNew 48 and pack keyPtr as ptsToU128
  rw [ptsToUninit48_split_node pNew]
  have hKeyU128 := ptsTo_pair64_eq_u128 keyPtr dqKey targetPtr (BitVec.ofNat 64 target.length)
  refine Entails.trans (Q :=
    ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
    ptsToUninit pNew 16 ∗ ptsToUninit (pNew + 16#64) 8 ∗ ptsToUninit (pNew + 24#64) 1 ∗
    ptsToUninit (pNew + 25#64) 7 ∗ ptsToUninit (pNew + 32#64) 16 ∗
    ptsTo slotPtr .full (leBytes64 0#64) ∗
    (ptsTo slotPtr .full (leBytes64 pNew) -∗
      RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx) ∗
    nodeBlock pNew 48 ∗ allocState (k + 1) ∗
    ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
    ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
    ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
    ptsTo targetPtr .discarded target ∗
    ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
    ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
    ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t))) ?_ ?_
  · refine Entails.trans (Q :=
      RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) 0#64 zctx ∗
      ((ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
        ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length))) ∗
       ptsToUninit pNew 16 ∗ ptsToUninit (pNew + 16#64) 8 ∗ ptsToUninit (pNew + 24#64) 1 ∗
       ptsToUninit (pNew + 25#64) 7 ∗ ptsToUninit (pNew + 32#64) 16 ∗
       nodeBlock pNew 48 ∗ allocState (k + 1) ∗
       ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)))) (by sep_perm) ?_
    rw [hKeyU128]
    refine Entails.trans (sepConj_mono_left _ hSlotOpen) ?_
    sep_perm
  -- Step B15 up to `ldr x8, [x8]` (loading [begin_node] after writing [slotPtr] = pNew)
  prog_steps_block
  -- Prepare common B17 continuation helper!
  let refTree := rbInsertAtZipper zctx pNew false (target, ())
  have hRefRoot : refTree.rootPtr = t.rootPtr := by
    dsimp only [refTree, rbInsertAtZipper]
    rw [htEmptyEq, rbPlugZipper_rootPtr, rbPlugZipper_rootPtr]
    rfl
  have hRefSz : refTree.size = t.size + 1 := by
    dsimp only [refTree]; rw [htEmptyEq]; exact rbInsertAtZipper_size zctx pNew false (target, ())
  have hRefRm : rbRightmostPtr (treePtr + 8#64) refTree = rbRightmostPtr (treePtr + 8#64) t := by
    dsimp only [refTree]; rw [htEmptyEq]
    exact rbInsertAtZipper_rightmostPtr_not_allRight (treePtr + 8#64) pNew false (target, ()) hNotAllR
  have hRefSort : RbPtrTreeSorted refTree := by
    dsimp only [RbPtrTreeSorted, refTree]
    exact rbInsertAtZipper_sorted (htEmptyEq ▸ hsort) hbnd
  have ⟨_, _, hEmptyBh, hzCwf, hzBh, _⟩ :=
    rbPlugZipper_inv_extract zctx .empty (htEmptyEq ▸ htrb)
  simp only [RbPtrTree.blackHeight?_empty, Option.some.injEq] at hEmptyBh
  subst hEmptyBh
  have ⟨hpNodeWf, hp32Wrap⟩ := rbNodeAddrWf_of_malloc48 hp0 hpAl hpWrap
  have hB17 :
      (RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx ∗
       ptsTo pNew .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (pNew + 16#64) .full (leBytes64 s.nodePtr) ∗
       ptsToUninit (pNew + 24#64) 1 ∗
       ptsToUninit (pNew + 25#64) 7 ∗
       ptsTo (pNew + 32#64) .full (Val.encodeLE .w128 (.v128 (BitVec.ofNat 64 target.length ++ targetPtr))) ∗
       nodeBlock pNew 48 ∗ allocState (k + 1) ∗
       ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t))) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        17 [.int .w64 pNew, .int .w64 treePtr] := by
    dsimp only [Val.encodeLE]
    rw [ptsTo_leBytes128_zero pNew,
      ptsTo_leBytes128_pair64 (pNew + 32#64) .full targetPtr (BitVec.ofNat 64 target.length)]
    refine entails_ptsTo_full_ne (p1 := pNew) (p2 := treePtr + 8#64)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 t.rootPtr) (by simp) (by simp)
      (by
        refine Entails.trans (Q := (ptsTo pNew .full (leBytes64 0#64) ∗
          ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr)) ∗ _) (by sep_perm)
          (sepConj_elim_left _ _))
      fun hpNeEnd => ?_
    have hRefAllNe : refTree.AllPtrsNe (treePtr + 8#64) :=
      rbInsertAtZipper_allPtrsNe (htEmptyEq ▸ hallNe) hpNeEnd
    have hNewPay :
        (ptsToUninit (pNew + 25#64) 7 ∗
         ptsTo (pNew + 32#64) .full (leBytes64 targetPtr) ∗
         ptsTo (pNew + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 target.length)) ∗
         ptsTo targetPtr .discarded target ∗
         nodeBlock pNew 48) ⊢
        RbNodePay (rbNodePay48 nodeBlock .discarded) pNew (target, ()) ∗
        ptsTo targetPtr .discarded target := by
      unfold RbNodePay rbNodePay48 rbNodePayWithPad rbSlice48ValPay CxxByteSliceRefAt CxxSliceHdrAt
      ipm enter as [hpad, hd0, hd8, pers hbuf, hblk]
      ipm frame
      ipm goal split; · exact hpNodeWf
      ipm goal split; · exact hpWrap
      ipm frame
      ipm goal exists targetPtr
      ipm goal split
      · ipm goal split; · exact ⟨hp32Wrap, htargetLen⟩
        ipm frame
      · ipm goal split
        · ipm goal exact hbuf
        · exact htargetBnd
    refine Entails.trans (Q :=
      RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx ∗
      RbNodePay (rbNodePay48 nodeBlock .discarded) pNew (target, ()) ∗
      ptsTo pNew .full (leBytes64 0#64) ∗
      ptsTo (pNew + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (pNew + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
      ptsToUninit (pNew + 24#64) 1 ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
      ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
      ptsTo targetPtr .discarded target ∗
      ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
      ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
      ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
      allocState (k + 1)) ?_ ?_
    · rw [hRefRoot]
      refine Entails.trans (Q :=
        (ptsToUninit (pNew + 25#64) 7 ∗
         ptsTo (pNew + 32#64) .full (leBytes64 targetPtr) ∗
         ptsTo (pNew + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 target.length)) ∗
         ptsTo targetPtr .discarded target ∗
         nodeBlock pNew 48) ∗
        (RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx ∗
         ptsTo pNew .full (leBytes64 0#64) ∗
         ptsTo (pNew + 8#64) .full (leBytes64 0#64) ∗
         ptsTo (pNew + 16#64) .full (leBytes64 s.nodePtr) ∗
         ptsToUninit (pNew + 24#64) 1 ∗
         ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
         ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
         ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
         ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
         ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
         allocState (k + 1))) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hNewPay) ?_
      sep_perm
    prog_steps_block
    prog_ext_call (hExtBal pNew) with
      (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
       allocState (k + 1))
    · dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, rbTreeBalanceCallSpec,
        CallSpec.fn2_void, CallSpec.a64, CallSig.c, CallSig.readArgs, matchGprList,
        List.map, CallSpec.listGetD, AbiVal.as64, RbPtrTreeOwn, RbPtrTree.rootPtr]
      refine Entails.trans (Q :=
        (ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
         RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx ∗
         ptsTo pNew .full (leBytes64 0#64) ∗
         ptsTo (pNew + 8#64) .full (leBytes64 0#64) ∗
         ptsTo (pNew + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
         ptsToUninit (pNew + 24#64) 1 ∗
         RbNodePay (rbNodePay48 nodeBlock .discarded) pNew (target, ()) ∗ emp ∗ emp) ∗
        (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
         ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
         ptsTo targetPtr .discarded target ∗
         ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
         ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
         allocState (k + 1))) (by sep_perm) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, rfl, hendWf, rfl, rfl, trivial, trivial, rfl, rfl, hzCwf, hzBh, hRefAllNe⟩
        (Entails.refl _))
    · intro rets
      dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, rbTreeBalanceCallSpec,
        CallSpec.fn2_void, CallSpec.a64, CallSig.c, CallSig.readArgs]
      cases rets with
      | cons _ _ =>
        dsimp only [matchGprList]
        rw [sepConj_comm]
        exact pure_sepConj_elim_right (fun h => False.elim h)
      | nil =>
        dsimp only [matchGprList]
        prog_steps_block
        refine Entails.trans (Q :=
          ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
          (RbBalPost (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) refTree ∗
           ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
           ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
           ptsTo targetPtr .discarded target ∗
           ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
           ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
           ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
           allocState (k + 1))) (by sep_perm) ?_
        refine rbInsertRange48_b18_wp ?_
        have hSzBv : BitVec.ofNat 64 t.size + 1#64 = BitVec.ofNat 64 refTree.size := by
          rw [hRefSz]; apply BitVec.eq_of_toNat_eq; bv_omega
        rw [hSzBv]
        have hJoin := cxxRbPtrTreeAt_of_rbBalPost (rbNodePay48 nodeBlock .discarded) treePtr refTree
          ⟨htree0, htreeAl, htreeW⟩ (by omega)
        refine Entails.trans (Q :=
          (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
           ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 refTree.size)) ∗
           RbBalPost (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) refTree) ∗
          (ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
           ptsTo targetPtr .discarded target ∗
           ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
           ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
           ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
           allocState (k + 1))) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ hJoin) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun newTree => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hEntEq => ?_
        dsimp only [post, matchGprList, rbInsertRange48Post]
        rw [hNotIn]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (sepExists_intro _ newTree)
        have hNewSz : newTree.size = t.size + 1 := by
          rw [size_of_toEntries_eq hEntEq, hRefSz]
        have hNewNe : newTree ≠ .empty := by
          intro h; rw [h, RbPtrTree.size] at hNewSz; omega
        have hNewSort : RbPtrTreeSorted newTree := rbPtrTreeSorted_of_toEntries_eq hEntEq hRefSort
        have hNewContains : ∀ q, rbContainsKey q newTree.toEntries =
            (decide (q = target) || rbContainsKey q t.toEntries) := by
          intro q
          rw [rbContainsKey_of_toEntries_eq q hEntEq]
          dsimp only [refTree]
          rw [htEmptyEq]
          exact rbInsertAtZipper_containsKey (htEmptyEq ▸ hsort) hbnd
        have hNewRm : rbRightmostPtr (treePtr + 8#64) newTree = rbRightmostPtr (treePtr + 8#64) t := by
          rw [rbRightmostPtr_of_toEntries_eq (treePtr + 8#64) hEntEq, hRefRm]
        rw [hNewRm]
        refine pure_sepConj_intro_left ⟨hNewNe, hNewSort, hNewSz, hNewContains⟩ ?_
        have hClosJoin : (ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
            ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr)) =
            ptsTo closurePtr dqClos (leBytes64 treePtr ++ leBytes64 hintPtr) := by
          have h := ptsTo_append (addr := closurePtr) (dq := dqClos)
            (bs1 := leBytes64 treePtr) (bs2 := leBytes64 hintPtr) (by show 8 + 8 ≤ 2 ^ 64; omega)
          have hl : (leBytes64 treePtr).length = 8 := rfl
          simpa [hl] using h.symm
        have hKeyJoin :
            (ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
             ptsTo targetPtr .discarded target) ⊢
            CxxByteSliceRefAt keyPtr dqKey .discarded target := by
          rw [← hKeyU128]
          unfold CxxByteSliceRefAt CxxSliceHdrAt
          refine Entails.trans ?_ (sepExists_intro _ targetPtr)
          ipm enter as [⟨hk0, hk8⟩, pers hbuf]
          ipm goal split
          · ipm goal split; · exact ⟨hkeyWrap, htargetLen⟩
            ipm frame
          · ipm goal split
            · ipm goal exact hbuf
            · exact htargetBnd
        refine Entails.trans (Q :=
          (ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
           ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr)) ∗
          ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
          CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr newTree ∗
          (ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
           ptsTo targetPtr .discarded target) ∗
          allocState (k + 1)) (by sep_perm) ?_
        rw [hClosJoin]
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hKeyJoin)))
  -- Now finish B15 by splitting on `RbZipperAllLeft zctx`!
  by_cases hAllL : RbZipperAllLeft zctx
  · -- All-left: slotPtr = oldBegin, so [oldBegin] is now pNew ≠ 0 → B16 updates [treePtr] = pNew → B17!
    have htNe : t ≠ .empty := by
      rw [htEmptyEq]; cases s <;> simp [rbPlugZipper, RbPtrStep.plug]
      all_goals
        have hne : ∀ (zs : List (RbPtrStep (List (BitVec 8) × Unit))) (u : RbPtrTree (List (BitVec 8) × Unit)),
            u ≠ .empty → rbPlugZipper zs u ≠ .empty := by
          intro zs
          induction zs with
          | nil => intro u hu; exact hu
          | cons s0 rs0 ih => intro u _; exact ih _ (by cases s0 <;> simp [RbPtrStep.plug])
        exact hne rest _ (by simp)
    obtain ⟨pL, bL, dL, rL, restL, hzEq, _, hLmEq⟩ :=
      rbZipper_allLeft_split (treePtr + 8#64) (htEmptyEq ▸ htNe) hAllL
    have hsEq : s = .left pL bL dL rL := (List.cons.inj hzEq).1
    have hSlotEq : slotPtr = pL := by
      cases s with
      | left _ _ _ _ => cases hsEq; exact hslot
      | right _ _ _ _ => cases hsEq
    have hLmSlot : t.leftmostPtr (treePtr + 8#64) = slotPtr := by
      rw [htEmptyEq, hLmEq, hSlotEq]
    have hRefLm : refTree.leftmostPtr (treePtr + 8#64) = pNew :=
      rbInsertAtZipper_leftmostPtr_allLeft (treePtr + 8#64) pNew false (target, ()) hAllL
    rw [hLmSlot]
    prog_steps_block
    simp only [hpBeq, Bool.false_eq_true, ↓reduceIte]
    -- B16: writes [treePtr] = pNew and jumps to B17!
    prog_steps_block
    conv => lhs; dsimp only [Val.encodeLE]
    refine Entails.trans (Q :=
      ((ptsTo slotPtr .full (leBytes64 pNew) -∗
          RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx) ∗
       ptsTo slotPtr .full (leBytes64 pNew)) ∗
      (ptsTo pNew .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (pNew + 16#64) .full (leBytes64 s.nodePtr) ∗
       ptsToUninit (pNew + 24#64) 1 ∗
       ptsToUninit (pNew + 25#64) 7 ∗
       ptsTo (pNew + 32#64) .full (Val.encodeLE .w128 (.v128 (BitVec.ofNat 64 target.length ++ targetPtr))) ∗
       nodeBlock pNew 48 ∗ allocState (k + 1) ∗
       ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)))) (by rw [hRefLm]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
    exact hB17
  · -- Not all-left: close slotPtr wand into RbPtrZipperOwn, peek [oldBegin] = 0#64 → B17 directly!
    have hRefLm : refTree.leftmostPtr (treePtr + 8#64) = t.leftmostPtr (treePtr + 8#64) := by
      dsimp only [refTree]; rw [htEmptyEq]
      exact rbInsertAtZipper_leftmostPtr_not_allLeft (treePtr + 8#64) pNew false (target, ()) hAllL
    have hPeek := rbPtrZipperOwn_peek_leftmost_left0 (rbNodePay48 nodeBlock .discarded)
      (treePtr + 8#64) zctx pNew hAllL
    rw [← htEmptyEq] at hPeek
    refine Entails.trans (Q :=
      ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) ∗
      (ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) -∗
        RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx) ∗
      ptsTo pNew .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (pNew + 16#64) .full (leBytes64 s.nodePtr) ∗
      ptsToUninit (pNew + 24#64) 1 ∗
      ptsToUninit (pNew + 25#64) 7 ∗
      ptsTo (pNew + 32#64) .full (Val.encodeLE .w128 (.v128 (BitVec.ofNat 64 target.length ++ targetPtr))) ∗
      nodeBlock pNew 48 ∗ allocState (k + 1) ∗
      ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
      ptsTo targetPtr .discarded target ∗
      ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
      ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
      ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t))) ?_ ?_
    · refine Entails.trans (Q :=
        ((ptsTo slotPtr .full (leBytes64 pNew) -∗
            RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx) ∗
         ptsTo slotPtr .full (leBytes64 pNew)) ∗
        (ptsTo pNew .full (Val.encodeLE .w128 (.v128 0#128)) ∗
         ptsTo (pNew + 16#64) .full (leBytes64 s.nodePtr) ∗
         ptsToUninit (pNew + 24#64) 1 ∗
         ptsToUninit (pNew + 25#64) 7 ∗
         ptsTo (pNew + 32#64) .full (Val.encodeLE .w128 (.v128 (BitVec.ofNat 64 target.length ++ targetPtr))) ∗
         nodeBlock pNew 48 ∗ allocState (k + 1) ∗
         ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
         ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
         ptsTo targetPtr .discarded target ∗
         ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
         ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)))) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepImp_mp _ _) hPeek)) ?_
      sep_perm
    prog_steps_block
    refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true (by decide))).symm)
    rw [← hRefLm]
    refine Entails.trans (Q :=
      ((ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) -∗
          RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) pNew zctx) ∗
       ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64)) ∗
      (ptsTo pNew .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (pNew + 16#64) .full (leBytes64 s.nodePtr) ∗
       ptsToUninit (pNew + 24#64) 1 ∗
       ptsToUninit (pNew + 25#64) 7 ∗
       ptsTo (pNew + 32#64) .full (Val.encodeLE .w128 (.v128 (BitVec.ofNat 64 target.length ++ targetPtr))) ∗
       nodeBlock pNew 48 ∗ allocState (k + 1) ∗
       ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       ptsToU128 keyPtr dqKey (BitVec.ofNat 64 target.length ++ targetPtr) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)))) (by rw [hRefLm]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
    exact hB17

/-- Fast-path byte-comparison loop `B6 → B7 → B8 → B9 → B10 → B7` comparing `kMax` vs `target`,
    routing `lexLtBytes kMax target = true` to `B2` and `false` to `B12`. -/
private theorem rbInsertRange48_b6_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {rmPtr rmDataPtr targetPtr keyPtr closurePtr treePtr : BitVec 64}
    {kMax target : List (BitVec 8)} {R : SepProp}
    (hkMaxPos : 0 < kMax.length) (htargetPos : 0 < target.length)
    (hkMaxLen : kMax.length < 2 ^ 64) (htargetLen : target.length < 2 ^ 64)
    (hLt : lexLtBytes kMax target = true →
      (ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
       ptsTo rmDataPtr .discarded kMax ∗
       ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        2 [.int .w64 keyPtr, .int .w64 closurePtr, .int .w64 treePtr, .int .w64 rmPtr])
    (hNotLt : lexLtBytes kMax target = false →
      (ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
       ptsTo rmDataPtr .discarded kMax ∗
       ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        12 [.int .w64 (BitVec.ofNat 64 target.length),
            .int .w64 (BitVec.zeroExtend 64
              (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
            .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 treePtr]) :
    (ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
     ptsTo rmDataPtr .discarded kMax ∗
     ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        6 [.int .w64 (BitVec.ofNat 64 target.length),
           .int .w64 (BitVec.zeroExtend 64
             (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
           .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 kMax.length),
           .int .w64 keyPtr, .int .w64 closurePtr, .int .w64 treePtr, .int .w64 rmPtr] := by
  let P := ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
    ptsTo rmDataPtr .discarded kMax ∗
    ptsTo targetPtr .discarded target ∗ R
  let targetNz64 : BitVec 64 :=
    BitVec.zeroExtend 64 (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)
  have hB1 : ∀ (res : Bool), lexLtBytes kMax target = res →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        1 [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
           .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 closurePtr,
           .int .w64 treePtr, .int .w64 rmPtr,
           .int .w64 (BitVec.zeroExtend 64 (if res then 1#32 else 0#32))] := by
    intro res hres
    prog_steps_block
    cases res with
    | false =>
      refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true (by decide))).symm)
      exact hNotLt hres
    | true =>
      refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false (by decide))).symm)
      exact hLt hres
  prog_steps_block
  -- Now at B7 with i = 0! Prove loop by strong Nat induction on min (kMax.length - 1 - i) (target.length - 1 - i)
  have hSubA : BitVec.ofNat 64 kMax.length - 1#64 = BitVec.ofNat 64 (kMax.length - 1 - 0) :=
    bv64_ofNat_sub_one hkMaxPos hkMaxLen
  have hSubB : BitVec.ofNat 64 target.length - 1#64 = BitVec.ofNat 64 (target.length - 1 - 0) :=
    bv64_ofNat_sub_one htargetPos htargetLen
  have hAdd0A : rmDataPtr = rmDataPtr + BitVec.ofNat 64 0 := by bv_omega
  have hAdd0B : targetPtr = targetPtr + BitVec.ofNat 64 0 := by bv_omega
  have hLoop : ∀ (n : Nat) (args : List Val),
      (∃ i : Nat,
        i < kMax.length ∧ i < target.length ∧
        n = min (kMax.length - 1 - i) (target.length - 1 - i) ∧
        lexLtBytes (kMax.drop i) (target.drop i) = lexLtBytes kMax target ∧
        args = [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
          .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 (kMax.length - 1 - i)),
          .int .w64 keyPtr, .int .w64 closurePtr, .int .w64 treePtr, .int .w64 rmPtr,
          .int .w64 (rmDataPtr + BitVec.ofNat 64 i),
          .int .w64 (BitVec.ofNat 64 (target.length - 1 - i)),
          .int .w64 (targetPtr + BitVec.ofNat 64 i)]) →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o) 7 args := by
    let inv : Nat → List Val → SepProp := fun n args =>
      ⌜∃ i : Nat,
        i < kMax.length ∧ i < target.length ∧
        n = min (kMax.length - 1 - i) (target.length - 1 - i) ∧
        lexLtBytes (kMax.drop i) (target.drop i) = lexLtBytes kMax target ∧
        args = [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
          .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 (kMax.length - 1 - i)),
          .int .w64 keyPtr, .int .w64 closurePtr, .int .w64 treePtr, .int .w64 rmPtr,
          .int .w64 (rmDataPtr + BitVec.ofNat 64 i),
          .int .w64 (BitVec.ofNat 64 (target.length - 1 - i)),
          .int .w64 (targetPtr + BitVec.ofNat 64 i)]⌝ ∗ P
    have hGen := wpBlockTerm_loop_gen
      (A := progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
      (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rbInsertRange48_l2)
      (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
      (loopBlk := 7) (inv := inv) (fun n args ih => by
        dsimp only [inv, P]
        refine pure_sepConj_elim_left fun ⟨i, hiA, hiB, hn, hDropEq, hArgs⟩ => ?_
        rw [hArgs]
        -- Step B7: loads kMax[i] and target[i]
        prog_steps_block
        by_cases hlt1 : BitVec.ult (kMax[i].zeroExtend 32) (target[i].zeroExtend 32) = true
        · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hlt1)).symm)
          have hByteLt : kMax[i] < target[i] := bv8_lt_of_zext32_ult_true hlt1
          have hRes : lexLtBytes kMax target = true := by
            rw [← hDropEq]; exact lexLtBytes_drop_lt hiA hiB hByteLt
          exact hLt hRes
        · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hlt1)).symm)
          have hNotByteLt : ¬ kMax[i] < target[i] := bv8_not_lt_of_zext32_ult_false hlt1
          -- Step B8: compare target[i] < kMax[i]
          prog_steps_block
          by_cases hlt2 : BitVec.ult (BitVec.truncate 32 (target[i].zeroExtend 64))
              (BitVec.truncate 32 (kMax[i].zeroExtend 64)) = true
          · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hlt2)).symm)
            have hByteGt : target[i] < kMax[i] := bv8_lt_of_trunc32_zext64_ult_true hlt2
            have hRes : lexLtBytes kMax target = false := by
              rw [← hDropEq]; exact lexLtBytes_drop_gt hiA hiB hByteGt
            exact hNotLt hRes
          · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hlt2)).symm)
            have hNotByteGt : ¬ target[i] < kMax[i] := bv8_not_lt_of_trunc32_zext64_ult_false hlt2
            have hByteEq : kMax[i] = target[i] := BitVec.eq_of_toNat_eq (by
              have h1 : ¬ kMax[i].toNat < target[i].toNat := hNotByteLt
              have h2 : ¬ target[i].toNat < kMax[i].toNat := hNotByteGt
              omega)
            have hDropNext : lexLtBytes (kMax.drop (i + 1)) (target.drop (i + 1)) = lexLtBytes kMax target := by
              rw [← hDropEq]; exact (lexLtBytes_drop_eq hiA hiB hByteEq).symm
            -- Step B9: check remA == 0
            prog_steps_block
            by_cases hRemA0 : (BitVec.ofNat 64 (kMax.length - 1 - i) == 0#64) = true
            · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hRemA0)).symm)
              have hEndA : kMax.length ≤ i + 1 := bv64_rem_eq_zero_of_beq hkMaxLen hRemA0
              have hLexDone : lexLtBytes kMax target = decide (i + 1 < target.length) := by
                rw [← hDropNext]; exact lexLtBytes_drop_left_done hEndA
              by_cases hRemB0 : (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true
              · have hEndB : target.length ≤ i + 1 := bv64_rem_eq_zero_of_beq htargetLen hRemB0
                have hResF : lexLtBytes kMax target = false := by
                  rw [hLexDone]; exact decide_eq_false (by omega)
                have hCond : (if (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                    (if false then 1#32 else 0#32) := by rw [ite_eq_left_of_eq_true _ _ (eq_true hRemB0)]; rfl
                rw [hCond]
                exact hB1 false hResF
              · have hMoreB : i + 1 < target.length := bv64_rem_lt_of_not_beq htargetLen hiB hRemB0
                have hResT : lexLtBytes kMax target = true := by
                  rw [hLexDone]; exact decide_eq_true hMoreB
                have hCond : (if (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                    (if true then 1#32 else 0#32) := by rw [ite_eq_right_of_eq_false _ _ (eq_false hRemB0)]; rfl
                rw [hCond]
                exact hB1 true hResT
            · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hRemA0)).symm)
              have hMoreA : i + 1 < kMax.length := bv64_rem_lt_of_not_beq hkMaxLen hiA hRemA0
              -- Step B10: check remB != 0
              prog_steps_block
              by_cases hRemBNe : (BitVec.ofNat 64 (target.length - 1 - i) != 0#64) = true
              · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hRemBNe)).symm)
                have hNotB0 : ¬ (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true := by
                  intro h0; simp [bne, h0] at hRemBNe
                have hMoreB : i + 1 < target.length := bv64_rem_lt_of_not_beq htargetLen hiB hNotB0
                have hNextM : min (kMax.length - 1 - (i + 1)) (target.length - 1 - (i + 1)) < n := by omega
                have hStepA := bv64_rem_sub_one hkMaxLen hMoreA
                have hStepB := bv64_rem_sub_one htargetLen hMoreB
                have hPtrA : rmDataPtr + BitVec.ofNat 64 i + 1#64 = rmDataPtr + BitVec.ofNat 64 (i + 1) := by
                  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                have hPtrB : targetPtr + BitVec.ofNat 64 i + 1#64 = targetPtr + BitVec.ofNat 64 (i + 1) := by
                  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                rw [hStepA, hStepB, hPtrA, hPtrB]
                refine Entails.trans (pure_sepConj_intro_left
                  ⟨i + 1, hMoreA, hMoreB, rfl, hDropNext, rfl⟩ (Entails.refl P))
                  (ih _ _ hNextM)
              · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hRemBNe)).symm)
                have hRemB0 : (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true := by
                  cases h0 : (BitVec.ofNat 64 (target.length - 1 - i) == 0#64)
                  · exfalso; exact hRemBNe (by simp [bne, h0])
                  · rfl
                have hEndB : target.length ≤ i + 1 := bv64_rem_eq_zero_of_beq htargetLen hRemB0
                have hResF : lexLtBytes kMax target = false := by
                  rw [← hDropNext]; exact lexLtBytes_drop_right_done hEndB
                -- Step B11 → B1 with w15 = 0
                prog_steps_block
                have hCond : (if (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                    (if false then 1#32 else 0#32) := by rw [ite_eq_left_of_eq_true _ _ (eq_true hRemB0)]; rfl
                rw [hCond]
                exact hB1 false hResF)
    intro n args hEx
    exact Entails.trans (pure_sepConj_intro_left hEx (Entails.refl P)) (hGen n args)
  rw [hSubA, hSubB]
  have hArgs0 :
      ([.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
        .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 (kMax.length - 1 - 0)),
        .int .w64 keyPtr, .int .w64 closurePtr, .int .w64 treePtr, .int .w64 rmPtr,
        .int .w64 rmDataPtr, .int .w64 (BitVec.ofNat 64 (target.length - 1 - 0)),
        .int .w64 targetPtr] : List Val) =
      [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
       .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 (kMax.length - 1 - 0)),
       .int .w64 keyPtr, .int .w64 closurePtr, .int .w64 treePtr, .int .w64 rmPtr,
       .int .w64 (rmDataPtr + BitVec.ofNat 64 0),
       .int .w64 (BitVec.ofNat 64 (target.length - 1 - 0)),
       .int .w64 (targetPtr + BitVec.ofNat 64 0)] := by
    rw [← hAdd0A, ← hAdd0B]
  exact hLoop _ _ ⟨0, hkMaxPos, htargetPos, rfl, by simp, hArgs0⟩

/-- Second byte-comparison inside the BST search (`B29 → B30 → B31 → B32..B36`):
    compares `curKey` vs `target`, routing `lexLtBytes curKey target = true` to `B37`
    and `false` to `B19` (duplicate found). -/
private theorem rbInsertRange48_b29_cmp2_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {curPtr curDataPtr targetPtr keyPtr treePtr : BitVec 64}
    {curKey target : List (BitVec 8)} {R : SepProp}
    (hcurLen : curKey.length < 2 ^ 64) (htargetLen : target.length < 2 ^ 64)
    (hLt : lexLtBytes curKey target = true →
      (ptsTo curDataPtr .discarded curKey ∗ ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        37 [.int .w64 (BitVec.ofNat 64 target.length),
            .int .w64 (BitVec.zeroExtend 64
              (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
            .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr])
    (hNotLt : lexLtBytes curKey target = false →
      (ptsTo curDataPtr .discarded curKey ∗ ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o) 19 []) :
    (ptsTo curDataPtr .discarded curKey ∗ ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        29 [.int .w64 (BitVec.ofNat 64 target.length),
            .int .w64 (BitVec.zeroExtend 64
              (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
            .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 curKey.length),
            .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr, .int .w64 curDataPtr] := by
  let P := ptsTo curDataPtr .discarded curKey ∗ ptsTo targetPtr .discarded target ∗ R
  let targetNz64 : BitVec 64 :=
    BitVec.zeroExtend 64 (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)
  have hB36 : ∀ (res : Bool), lexLtBytes curKey target = res →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        36 [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
            .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
            .int .w64 (BitVec.zeroExtend 64 (if res then 1#32 else 0#32))] := by
    intro res hres
    prog_steps_block
    cases res with
    | false =>
      refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true (by decide))).symm)
      exact hNotLt hres
    | true =>
      refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false (by decide))).symm)
      exact hLt hres
  prog_steps_block
  by_cases ht0 : (BitVec.ofNat 64 target.length == 0#64) = true
  · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true ht0)).symm)
    have htl0 : target.length = 0 := (bv64_ofNat_eq_zero_iff htargetLen).mp (beq_iff_eq.mp ht0)
    have hResF : lexLtBytes curKey target = false := by
      have : target = [] := List.eq_nil_of_length_eq_zero htl0
      rw [this]; exact lexLtBytes_nil_right curKey
    have hCond : targetNz64 = BitVec.zeroExtend 64 (if false then 1#32 else 0#32) := by
      dsimp only [targetNz64]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht0)]
      rfl
    refine Entails.trans (hB36 false hResF) (Entails.of_eq (congrArg
      (wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o) 36) ?_))
    simp only [List.cons.injEq, true_and, and_true]
    exact ⟨rfl, congrArg (Val.int .w64) hCond.symm⟩
  · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false ht0)).symm)
    have htargetPos : 0 < target.length := by
      have hne : target.length ≠ 0 := fun h => ht0 (beq_iff_eq.mpr (by rw [h]))
      omega
    -- Step B30: check curLen == 0
    prog_steps_block
    by_cases hc0 : (BitVec.ofNat 64 curKey.length == 0#64) = true
    · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hc0)).symm)
      have hcl0 : curKey.length = 0 := (bv64_ofNat_eq_zero_iff hcurLen).mp (beq_iff_eq.mp hc0)
      have hResT : lexLtBytes curKey target = true := by
        have : curKey = [] := List.eq_nil_of_length_eq_zero hcl0
        rw [this, lexLtBytes_nil_left]; exact decide_eq_true htargetPos
      have hCond : targetNz64 = BitVec.zeroExtend 64 (if true then 1#32 else 0#32) := by
        dsimp only [targetNz64]
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht0)]
        rfl
      refine Entails.trans (hB36 true hResT) (Entails.of_eq (congrArg
        (wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
          .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o) 36) ?_))
      simp only [List.cons.injEq, true_and, and_true]
      exact ⟨rfl, congrArg (Val.int .w64) hCond.symm⟩
    · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hc0)).symm)
      have hcurPos : 0 < curKey.length := by
        have hne : curKey.length ≠ 0 := fun h => hc0 (beq_iff_eq.mpr (by rw [h]))
        omega
      -- Step B31 → B32!
      prog_steps_block
      have hSubA : BitVec.ofNat 64 curKey.length - 1#64 = BitVec.ofNat 64 (curKey.length - 1 - 0) :=
        bv64_ofNat_sub_one hcurPos hcurLen
      have hSubB : BitVec.ofNat 64 target.length - 1#64 = BitVec.ofNat 64 (target.length - 1 - 0) :=
        bv64_ofNat_sub_one htargetPos htargetLen
      have hAdd0A : curDataPtr = curDataPtr + BitVec.ofNat 64 0 := by bv_omega
      have hAdd0B : targetPtr = targetPtr + BitVec.ofNat 64 0 := by bv_omega
      have hLoop : ∀ (n : Nat) (args : List Val),
          (∃ i : Nat,
            i < curKey.length ∧ i < target.length ∧
            n = min (curKey.length - 1 - i) (target.length - 1 - i) ∧
            lexLtBytes (curKey.drop i) (target.drop i) = lexLtBytes curKey target ∧
            args = [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
              .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
              .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
              .int .w64 (curDataPtr + BitVec.ofNat 64 i),
              .int .w64 (BitVec.ofNat 64 (target.length - 1 - i)),
              .int .w64 (targetPtr + BitVec.ofNat 64 i)]) →
          P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
            .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o) 32 args := by
        let inv : Nat → List Val → SepProp := fun n args =>
          ⌜∃ i : Nat,
            i < curKey.length ∧ i < target.length ∧
            n = min (curKey.length - 1 - i) (target.length - 1 - i) ∧
            lexLtBytes (curKey.drop i) (target.drop i) = lexLtBytes curKey target ∧
            args = [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
              .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
              .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
              .int .w64 (curDataPtr + BitVec.ofNat 64 i),
              .int .w64 (BitVec.ofNat 64 (target.length - 1 - i)),
              .int .w64 (targetPtr + BitVec.ofNat 64 i)]⌝ ∗ P
        have hGen := wpBlockTerm_loop_gen
          (A := progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
          (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rbInsertRange48_l2)
          (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
          (loopBlk := 32) (inv := inv) (fun n args ih => by
            dsimp only [inv, P]
            refine pure_sepConj_elim_left fun ⟨i, hiA, hiB, hn, hDropEq, hArgs⟩ => ?_
            rw [hArgs]
            -- Step B32: loads curKey[i] and target[i]
            prog_steps_block
            by_cases hlt1 : BitVec.ult (curKey[i].zeroExtend 32) (target[i].zeroExtend 32) = true
            · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hlt1)).symm)
              have hByteLt : curKey[i] < target[i] := bv8_lt_of_zext32_ult_true hlt1
              have hRes : lexLtBytes curKey target = true := by
                rw [← hDropEq]; exact lexLtBytes_drop_lt hiA hiB hByteLt
              exact hLt hRes
            · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hlt1)).symm)
              have hNotByteLt : ¬ curKey[i] < target[i] := bv8_not_lt_of_zext32_ult_false hlt1
              -- Step B33: compare target[i] < curKey[i]
              prog_steps_block
              by_cases hlt2 : BitVec.ult (BitVec.truncate 32 (target[i].zeroExtend 64))
                  (BitVec.truncate 32 (curKey[i].zeroExtend 64)) = true
              · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hlt2)).symm)
                have hByteGt : target[i] < curKey[i] := bv8_lt_of_trunc32_zext64_ult_true hlt2
                have hRes : lexLtBytes curKey target = false := by
                  rw [← hDropEq]; exact lexLtBytes_drop_gt hiA hiB hByteGt
                exact hNotLt hRes
              · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hlt2)).symm)
                have hNotByteGt : ¬ target[i] < curKey[i] := bv8_not_lt_of_trunc32_zext64_ult_false hlt2
                have hByteEq : curKey[i] = target[i] := BitVec.eq_of_toNat_eq (by
                  have h1 : ¬ curKey[i].toNat < target[i].toNat := hNotByteLt
                  have h2 : ¬ target[i].toNat < curKey[i].toNat := hNotByteGt
                  omega)
                have hDropNext : lexLtBytes (curKey.drop (i + 1)) (target.drop (i + 1)) = lexLtBytes curKey target := by
                  rw [← hDropEq]; exact (lexLtBytes_drop_eq hiA hiB hByteEq).symm
                -- Step B34: check remA == 0
                prog_steps_block
                by_cases hRemA0 : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true
                · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hRemA0)).symm)
                  have hEndA : curKey.length ≤ i + 1 := bv64_rem_eq_zero_of_beq hcurLen hRemA0
                  have hLexDone : lexLtBytes curKey target = decide (i + 1 < target.length) := by
                    rw [← hDropNext]; exact lexLtBytes_drop_left_done hEndA
                  by_cases hRemB0 : (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true
                  · have hEndB : target.length ≤ i + 1 := bv64_rem_eq_zero_of_beq htargetLen hRemB0
                    have hResF : lexLtBytes curKey target = false := by
                      rw [hLexDone]; exact decide_eq_false (by omega)
                    have hCond : (if (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                        (if false then 1#32 else 0#32) := by rw [ite_eq_left_of_eq_true _ _ (eq_true hRemB0)]; rfl
                    rw [hCond]
                    exact hB36 false hResF
                  · have hMoreB : i + 1 < target.length := bv64_rem_lt_of_not_beq htargetLen hiB hRemB0
                    have hResT : lexLtBytes curKey target = true := by
                      rw [hLexDone]; exact decide_eq_true hMoreB
                    have hCond : (if (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                        (if true then 1#32 else 0#32) := by rw [ite_eq_right_of_eq_false _ _ (eq_false hRemB0)]; rfl
                    rw [hCond]
                    exact hB36 true hResT
                · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hRemA0)).symm)
                  have hMoreA : i + 1 < curKey.length := bv64_rem_lt_of_not_beq hcurLen hiA hRemA0
                  -- Step B35: check remB != 0
                  prog_steps_block
                  by_cases hRemBNe : (BitVec.ofNat 64 (target.length - 1 - i) != 0#64) = true
                  · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hRemBNe)).symm)
                    have hNotB0 : ¬ (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true := by
                      intro h0; simp [bne, h0] at hRemBNe
                    have hMoreB : i + 1 < target.length := bv64_rem_lt_of_not_beq htargetLen hiB hNotB0
                    have hNextM : min (curKey.length - 1 - (i + 1)) (target.length - 1 - (i + 1)) < n := by omega
                    have hStepA := bv64_rem_sub_one hcurLen hMoreA
                    have hStepB := bv64_rem_sub_one htargetLen hMoreB
                    have hPtrA : curDataPtr + BitVec.ofNat 64 i + 1#64 = curDataPtr + BitVec.ofNat 64 (i + 1) := by
                      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                    have hPtrB : targetPtr + BitVec.ofNat 64 i + 1#64 = targetPtr + BitVec.ofNat 64 (i + 1) := by
                      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                    rw [hStepA, hStepB, hPtrA, hPtrB]
                    refine Entails.trans (pure_sepConj_intro_left
                      ⟨i + 1, hMoreA, hMoreB, rfl, hDropNext, rfl⟩ (Entails.refl P))
                      (ih _ _ hNextM)
                  · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hRemBNe)).symm)
                    have hRemB0 : (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true := by
                      cases h0 : (BitVec.ofNat 64 (target.length - 1 - i) == 0#64)
                      · exfalso; exact hRemBNe (by simp [bne, h0])
                      · rfl
                    have hEndB : target.length ≤ i + 1 := bv64_rem_eq_zero_of_beq htargetLen hRemB0
                    have hResF : lexLtBytes curKey target = false := by
                      rw [← hDropNext]; exact lexLtBytes_drop_right_done hEndB
                    have hCond : (if (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                        (if false then 1#32 else 0#32) := by rw [ite_eq_left_of_eq_true _ _ (eq_true hRemB0)]; rfl
                    rw [hCond]
                    exact hB36 false hResF)
        intro n args hEx
        exact Entails.trans (pure_sepConj_intro_left hEx (Entails.refl P)) (hGen n args)
      rw [hSubA, hSubB]
      have hArgs0 :
          ([.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
            .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - 0)),
            .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
            .int .w64 curDataPtr, .int .w64 (BitVec.ofNat 64 (target.length - 1 - 0)),
            .int .w64 targetPtr] : List Val) =
          [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
           .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - 0)),
           .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
           .int .w64 (curDataPtr + BitVec.ofNat 64 0),
           .int .w64 (BitVec.ofNat 64 (target.length - 1 - 0)),
           .int .w64 (targetPtr + BitVec.ofNat 64 0)] := by
        rw [← hAdd0A, ← hAdd0B]
      exact hLoop _ _ ⟨0, hcurPos, htargetPos, rfl, by simp, hArgs0⟩

/-- First byte-comparison inside the BST search (`B21 → B22 → B23 → B24..B28`):
    loads `(curDataPtr, curKey.length)` from `[curPtr + 0x20]`, compares `target` vs `curKey`,
    routing `lexLtBytes target curKey = true` to `B20` and `false` to `B29`. -/
private theorem rbInsertRange48_b21_cmp1_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {curPtr curDataPtr targetPtr keyPtr treePtr : BitVec 64}
    {curKey target : List (BitVec 8)} {R : SepProp}
    (hcurLen : curKey.length < 2 ^ 64) (htargetLen : target.length < 2 ^ 64)
    (hLt : lexLtBytes target curKey = true →
      (ptsTo (curPtr + 32#64) .full (leBytes64 curDataPtr) ∗
       ptsTo (curPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
       ptsTo curDataPtr .discarded curKey ∗ ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        20 [.int .w64 (BitVec.ofNat 64 target.length),
            .int .w64 (BitVec.zeroExtend 64
              (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
            .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr])
    (hNotLt : lexLtBytes target curKey = false →
      (ptsTo (curPtr + 32#64) .full (leBytes64 curDataPtr) ∗
       ptsTo (curPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
       ptsTo curDataPtr .discarded curKey ∗ ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        29 [.int .w64 (BitVec.ofNat 64 target.length),
            .int .w64 (BitVec.zeroExtend 64
              (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
            .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 curKey.length),
            .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr, .int .w64 curDataPtr]) :
    (ptsTo (curPtr + 32#64) .full (leBytes64 curDataPtr) ∗
     ptsTo (curPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
     ptsTo curDataPtr .discarded curKey ∗ ptsTo targetPtr .discarded target ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        21 [.int .w64 (BitVec.ofNat 64 target.length),
            .int .w64 (BitVec.zeroExtend 64
              (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
            .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 treePtr, .int .w64 curPtr] := by
  let P := ptsTo (curPtr + 32#64) .full (leBytes64 curDataPtr) ∗
    ptsTo (curPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
    ptsTo curDataPtr .discarded curKey ∗ ptsTo targetPtr .discarded target ∗ R
  let targetNz64 : BitVec 64 :=
    BitVec.zeroExtend 64 (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)
  have hB28 : ∀ (res : Bool), lexLtBytes target curKey = res →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        28 [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
            .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 curKey.length),
            .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr, .int .w64 curDataPtr,
            .int .w64 (BitVec.zeroExtend 64 (if res then 1#32 else 0#32))] := by
    intro res hres
    prog_steps_block
    cases res with
    | true =>
      refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true (by decide))).symm)
      exact hLt hres
    | false =>
      refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false (by decide))).symm)
      exact hNotLt hres
  prog_steps_block
  by_cases ht0 : (BitVec.ofNat 64 target.length == 0#64) = true
  · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true ht0)).symm)
    have htl0 : target.length = 0 := (bv64_ofNat_eq_zero_iff htargetLen).mp (beq_iff_eq.mp ht0)
    have htNil : target = [] := List.eq_nil_of_length_eq_zero htl0
    by_cases hc0 : (BitVec.ofNat 64 curKey.length == 0#64) = true
    · have hcl0 : curKey.length = 0 := (bv64_ofNat_eq_zero_iff hcurLen).mp (beq_iff_eq.mp hc0)
      have hResF : lexLtBytes target curKey = false := by
        rw [htNil, List.eq_nil_of_length_eq_zero hcl0]; rfl
      have hCond : (if (BitVec.ofNat 64 curKey.length == 0#64) = true then 0#32 else 1#32) =
          (if false then 1#32 else 0#32) := by rw [ite_eq_left_of_eq_true _ _ (eq_true hc0)]; rfl
      rw [hCond]
      exact hB28 false hResF
    · have hcurPos : 0 < curKey.length := by
        have hne : curKey.length ≠ 0 := fun h => hc0 (beq_iff_eq.mpr (by rw [h]))
        omega
      have hResT : lexLtBytes target curKey = true := by
        rw [htNil, lexLtBytes_nil_left]; exact decide_eq_true hcurPos
      have hCond : (if (BitVec.ofNat 64 curKey.length == 0#64) = true then 0#32 else 1#32) =
          (if true then 1#32 else 0#32) := by rw [ite_eq_right_of_eq_false _ _ (eq_false hc0)]; rfl
      rw [hCond]
      exact hB28 true hResT
  · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false ht0)).symm)
    have htargetPos : 0 < target.length := by
      have hne : target.length ≠ 0 := fun h => ht0 (beq_iff_eq.mpr (by rw [h]))
      omega
    -- Step B22: check curLen == 0
    prog_steps_block
    by_cases hc0 : (BitVec.ofNat 64 curKey.length == 0#64) = true
    · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hc0)).symm)
      have hcl0 : curKey.length = 0 := (bv64_ofNat_eq_zero_iff hcurLen).mp (beq_iff_eq.mp hc0)
      have hResF : lexLtBytes target curKey = false := by
        rw [List.eq_nil_of_length_eq_zero hcl0]; exact lexLtBytes_nil_right target
      have hCond : (if (BitVec.ofNat 64 curKey.length == 0#64) = true then 0#32 else 1#32) =
          (if false then 1#32 else 0#32) := by rw [ite_eq_left_of_eq_true _ _ (eq_true hc0)]; rfl
      rw [hCond]
      exact hB28 false hResF
    · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hc0)).symm)
      have hcurPos : 0 < curKey.length := by
        have hne : curKey.length ≠ 0 := fun h => hc0 (beq_iff_eq.mpr (by rw [h]))
        omega
      -- Step B23 → B24!
      prog_steps_block
      have hSubA : BitVec.ofNat 64 target.length - 1#64 = BitVec.ofNat 64 (target.length - 1 - 0) :=
        bv64_ofNat_sub_one htargetPos htargetLen
      have hSubB : BitVec.ofNat 64 curKey.length - 1#64 = BitVec.ofNat 64 (curKey.length - 1 - 0) :=
        bv64_ofNat_sub_one hcurPos hcurLen
      have hAdd0A : targetPtr = targetPtr + BitVec.ofNat 64 0 := by bv_omega
      have hAdd0B : curDataPtr = curDataPtr + BitVec.ofNat 64 0 := by bv_omega
      have hLoop : ∀ (n : Nat) (args : List Val),
          (∃ i : Nat,
            i < target.length ∧ i < curKey.length ∧
            n = min (target.length - 1 - i) (curKey.length - 1 - i) ∧
            lexLtBytes (target.drop i) (curKey.drop i) = lexLtBytes target curKey ∧
            args = [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
              .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 curKey.length),
              .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
              .int .w64 (targetPtr + BitVec.ofNat 64 i), .int .w64 curDataPtr,
              .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
              .int .w64 (BitVec.ofNat 64 (target.length - 1 - i)),
              .int .w64 (curDataPtr + BitVec.ofNat 64 i)]) →
          P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
            .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o) 24 args := by
        let inv : Nat → List Val → SepProp := fun n args =>
          ⌜∃ i : Nat,
            i < target.length ∧ i < curKey.length ∧
            n = min (target.length - 1 - i) (curKey.length - 1 - i) ∧
            lexLtBytes (target.drop i) (curKey.drop i) = lexLtBytes target curKey ∧
            args = [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
              .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 curKey.length),
              .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
              .int .w64 (targetPtr + BitVec.ofNat 64 i), .int .w64 curDataPtr,
              .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
              .int .w64 (BitVec.ofNat 64 (target.length - 1 - i)),
              .int .w64 (curDataPtr + BitVec.ofNat 64 i)]⌝ ∗ P
        have hGen := wpBlockTerm_loop_gen
          (A := progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
          (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rbInsertRange48_l2)
          (ab := ab) (post := post) (tailPost := post) (onExit := fun o _ => onExit o)
          (loopBlk := 24) (inv := inv) (fun n args ih => by
            dsimp only [inv, P]
            refine pure_sepConj_elim_left fun ⟨i, hiA, hiB, hn, hDropEq, hArgs⟩ => ?_
            rw [hArgs]
            -- Step B24: loads target[i] and curKey[i]
            prog_steps_block
            by_cases hlt1 : BitVec.ult (target[i].zeroExtend 32) (curKey[i].zeroExtend 32) = true
            · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hlt1)).symm)
              have hByteLt : target[i] < curKey[i] := bv8_lt_of_zext32_ult_true hlt1
              have hRes : lexLtBytes target curKey = true := by
                rw [← hDropEq]; exact lexLtBytes_drop_lt hiA hiB hByteLt
              exact hLt hRes
            · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hlt1)).symm)
              have hNotByteLt : ¬ target[i] < curKey[i] := bv8_not_lt_of_zext32_ult_false hlt1
              -- Step B25: compare curKey[i] < target[i]
              prog_steps_block
              by_cases hlt2 : BitVec.ult (BitVec.truncate 32 (curKey[i].zeroExtend 64))
                  (BitVec.truncate 32 (target[i].zeroExtend 64)) = true
              · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hlt2)).symm)
                have hByteGt : curKey[i] < target[i] := bv8_lt_of_trunc32_zext64_ult_true hlt2
                have hRes : lexLtBytes target curKey = false := by
                  rw [← hDropEq]; exact lexLtBytes_drop_gt hiA hiB hByteGt
                exact hNotLt hRes
              · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hlt2)).symm)
                have hNotByteGt : ¬ curKey[i] < target[i] := bv8_not_lt_of_trunc32_zext64_ult_false hlt2
                have hByteEq : target[i] = curKey[i] := BitVec.eq_of_toNat_eq (by
                  have h1 : ¬ target[i].toNat < curKey[i].toNat := hNotByteLt
                  have h2 : ¬ curKey[i].toNat < target[i].toNat := hNotByteGt
                  omega)
                have hDropNext : lexLtBytes (target.drop (i + 1)) (curKey.drop (i + 1)) = lexLtBytes target curKey := by
                  rw [← hDropEq]; exact (lexLtBytes_drop_eq hiA hiB hByteEq).symm
                -- Step B26: check remTgt == 0
                prog_steps_block
                by_cases hRemA0 : (BitVec.ofNat 64 (target.length - 1 - i) == 0#64) = true
                · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hRemA0)).symm)
                  have hEndA : target.length ≤ i + 1 := bv64_rem_eq_zero_of_beq htargetLen hRemA0
                  have hLexDone : lexLtBytes target curKey = decide (i + 1 < curKey.length) := by
                    rw [← hDropNext]; exact lexLtBytes_drop_left_done hEndA
                  by_cases hRemB0 : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true
                  · have hEndB : curKey.length ≤ i + 1 := bv64_rem_eq_zero_of_beq hcurLen hRemB0
                    have hResF : lexLtBytes target curKey = false := by
                      rw [hLexDone]; exact decide_eq_false (by omega)
                    have hCond : (if (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                        (if false then 1#32 else 0#32) := by rw [ite_eq_left_of_eq_true _ _ (eq_true hRemB0)]; rfl
                    rw [hCond]
                    exact hB28 false hResF
                  · have hMoreB : i + 1 < curKey.length := bv64_rem_lt_of_not_beq hcurLen hiB hRemB0
                    have hResT : lexLtBytes target curKey = true := by
                      rw [hLexDone]; exact decide_eq_true hMoreB
                    have hCond : (if (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                        (if true then 1#32 else 0#32) := by rw [ite_eq_right_of_eq_false _ _ (eq_false hRemB0)]; rfl
                    rw [hCond]
                    exact hB28 true hResT
                · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hRemA0)).symm)
                  have hMoreA : i + 1 < target.length := bv64_rem_lt_of_not_beq htargetLen hiA hRemA0
                  -- Step B27: check remCur != 0
                  prog_steps_block
                  by_cases hRemBNe : (BitVec.ofNat 64 (curKey.length - 1 - i) != 0#64) = true
                  · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hRemBNe)).symm)
                    have hNotB0 : ¬ (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true := by
                      intro h0; simp [bne, h0] at hRemBNe
                    have hMoreB : i + 1 < curKey.length := bv64_rem_lt_of_not_beq hcurLen hiB hNotB0
                    have hNextM : min (target.length - 1 - (i + 1)) (curKey.length - 1 - (i + 1)) < n := by omega
                    have hStepA := bv64_rem_sub_one htargetLen hMoreA
                    have hStepB := bv64_rem_sub_one hcurLen hMoreB
                    have hPtrA : targetPtr + BitVec.ofNat 64 i + 1#64 = targetPtr + BitVec.ofNat 64 (i + 1) := by
                      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                    have hPtrB : curDataPtr + BitVec.ofNat 64 i + 1#64 = curDataPtr + BitVec.ofNat 64 (i + 1) := by
                      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
                    rw [hStepA, hStepB, hPtrA, hPtrB]
                    refine Entails.trans (pure_sepConj_intro_left
                      ⟨i + 1, hMoreA, hMoreB, rfl, hDropNext, rfl⟩ (Entails.refl P))
                      (ih _ _ hNextM)
                  · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false hRemBNe)).symm)
                    have hRemB0 : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true := by
                      cases h0 : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64)
                      · exfalso; exact hRemBNe (by simp [bne, h0])
                      · rfl
                    have hEndB : curKey.length ≤ i + 1 := bv64_rem_eq_zero_of_beq hcurLen hRemB0
                    have hResF : lexLtBytes target curKey = false := by
                      rw [← hDropNext]; exact lexLtBytes_drop_right_done hEndB
                    have hCond : (if (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true then 0#32 else 1#32) =
                        (if false then 1#32 else 0#32) := by rw [ite_eq_left_of_eq_true _ _ (eq_true hRemB0)]; rfl
                    rw [hCond]
                    exact hB28 false hResF)
        intro n args hEx
        exact Entails.trans (pure_sepConj_intro_left hEx (Entails.refl P)) (hGen n args)
      rw [hSubA, hSubB]
      have hArgs0 :
          ([.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
            .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 curKey.length),
            .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
            .int .w64 targetPtr, .int .w64 curDataPtr,
            .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - 0)),
            .int .w64 (BitVec.ofNat 64 (target.length - 1 - 0)),
            .int .w64 curDataPtr] : List Val) =
          [.int .w64 (BitVec.ofNat 64 target.length), .int .w64 targetNz64,
           .int .w64 targetPtr, .int .w64 (BitVec.ofNat 64 curKey.length),
           .int .w64 keyPtr, .int .w64 curPtr, .int .w64 treePtr,
           .int .w64 (targetPtr + BitVec.ofNat 64 0), .int .w64 curDataPtr,
           .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - 0)),
           .int .w64 (BitVec.ofNat 64 (target.length - 1 - 0)),
           .int .w64 (curDataPtr + BitVec.ofNat 64 0)] := by
        rw [← hAdd0A, ← hAdd0B]
      exact hLoop _ _ ⟨0, htargetPos, hcurPos, rfl, by simp, hArgs0⟩

/-- BST search loop at `B21` by structural induction on the focused non-empty subtree `sub`:
    descends left/right via `rbInsertRange48_b21_cmp1_wp` and `rbInsertRange48_b29_cmp2_wp`,
    returns untouched at `B19` on duplicate, or delegates to `rbInsertRange48_b14_wp` on miss. -/
private theorem rbInsertRange48_b21_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {nodeBlock : BitVec 64 → Nat → SepProp} {allocState : Nat → SepProp}
    {dqClos dqKey : Dfrac} {closurePtr treePtr hintPtr keyPtr targetPtr : BitVec 64}
    {t : RbPtrTree (List (BitVec 8) × Unit)} {target kMax : List (BitVec 8)}
    {rmPtr : BitVec 64} {k mallocStack : Nat}
    (htne : t ≠ .empty) (hsort : RbPtrTreeSorted t)
    (hlast : t.toEntries.getLast? = some (rmPtr, (kMax, ())))
    (hnotGt : lexLtBytes kMax target = false)
    (htree0 : treePtr ≠ 0#64) (htreeAl : treePtr.toNat % 8 = 0)
    (htreeW : treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hsz1 : t.size + 1 < 2 ^ 64) (htrb : t.RbInv)
    (hendWf : RbEndNodeWf (treePtr + 8#64)) (hallNe : t.AllPtrsNe (treePtr + 8#64))
    (hkeyWrap : keyPtr.toNat + 16 ≤ 2 ^ 64)
    (htargetLen : target.length < 2 ^ 64)
    (htargetBnd : targetPtr.toNat + target.length ≤ 2 ^ 64) :
    let ext := rbInsertRange48Ext symAddr nodeBlock allocState treePtr target k mallocStack
      (!rbContainsKey target t.toEntries)
    let post := fun rets => matchGprList 0 rets fun _ =>
      rbInsertRange48Post nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k []
    ∀ (sub : RbPtrTree (List (BitVec 8) × Unit))
      (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
      sub ≠ .empty →
      t = rbPlugZipper zctx sub →
      RbZipperBounds zctx target →
      (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) sub.rootPtr zctx ∗
       RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) (rbZipperPar (treePtr + 8#64) zctx) sub ∗
       ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
       ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
       allocState k) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
          .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
          21 [.int .w64 (BitVec.ofNat 64 target.length),
              .int .w64 (BitVec.zeroExtend 64
                (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
              .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 treePtr, .int .w64 sub.rootPtr] := by
  intro ext post sub
  induction sub with
  | empty => intro _ hne; exact absurd rfl hne
  | node cur curB curData curL curR ihL ihR =>
    rcases curData with ⟨curKey, ⟨⟩⟩
    intro zctx _ htSubEq hbnd
    dsimp only [RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
    -- Open cur's slice payload
    refine Entails.trans (Q :=
      (∃ₛ curDataPtr : BitVec 64,
        ⌜RbNodeAddrWf cur ∧ curKey.length < 2 ^ 64 ∧ curDataPtr.toNat + curKey.length ≤ 2 ^ 64⌝ ∗
        ptsTo curDataPtr .discarded curKey ∗
        ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
        ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
        ((ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
          ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length))) -∗
          RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()))) ∗
      (ptsTo cur .full (leBytes64 curL.rootPtr) ∗
       ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
       ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
       ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
       RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
       RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR ∗
       ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
       ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
       ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
       ptsTo targetPtr .discarded target ∗
       ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
       ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
       ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
       allocState k)) ?_ ?_
    · refine Entails.trans (Q := RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
        (ptsTo cur .full (leBytes64 curL.rootPtr) ∗
         ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
         ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
         ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
         RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
         RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR ∗
         ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
         RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
         ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
         ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
         ptsTo targetPtr .discarded target ∗
         ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
         ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
         allocState k)) (by sep_perm) ?_
      exact sepConj_mono_left _ (rbNodePay48_open_slice nodeBlock cur curKey)
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun curDataPtr => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨_, hcurLen, _⟩ => ?_
    -- Reorder for rbInsertRange48_b21_cmp1_wp
    let Rest :=
      ((ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
        ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length))) -∗
        RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ())) ∗
      ptsTo cur .full (leBytes64 curL.rootPtr) ∗
      ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
      ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
      ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
      RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
      RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR ∗
      ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
      ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
      ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
      ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
      ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
      ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
      allocState k
    refine Entails.trans (Q :=
      ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
      ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
      ptsTo curDataPtr .discarded curKey ∗
      ptsTo targetPtr .discarded target ∗ Rest) (by dsimp only [Rest]; sep_perm) ?_
    refine rbInsertRange48_b21_cmp1_wp hcurLen htargetLen ?_ ?_
    · -- Branch 1: target < curKey → B20 (descend left!)
      intro hTgtLtCur
      -- Close cur's slice wand back into RbNodePay
      refine Entails.trans (Q :=
        ptsTo cur .full (leBytes64 curL.rootPtr) ∗
        RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
        ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
        ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
        ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
        RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
        RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR ∗
        ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
        RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
        ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
        ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
        ptsTo targetPtr .discarded target ∗
        ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
        ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
        ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
        allocState k) ?_ ?_
      · refine Entails.trans (Q :=
          (((ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
             ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length))) -∗
            RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ())) ∗
           (ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
            ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)))) ∗ _)
          (by dsimp only [Rest]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
        sep_perm
      -- Step B20: load curL.rootPtr from [cur]
      prog_steps_block
      let sL : RbPtrStep (List (BitVec 8) × Unit) := .left cur curB (curKey, ()) curR
      have hZipL :
          (ptsTo cur .full (leBytes64 curL.rootPtr) ∗
           ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
           ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
           RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR ∗
           RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx) ⊢
          RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) curL.rootPtr (sL :: zctx) := by
        dsimp only [sL, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
        sep_perm
      cases curL with
      | empty =>
        dsimp only [RbPtrTree.rootPtr, RbPtrTreeOwn]
        refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true (by decide))).symm)
        have htEmptyL : t = rbPlugZipper (sL :: zctx) .empty := htSubEq
        have hNotAllRL : ¬ RbZipperAllRight (sL :: zctx) := fun h => h
        refine Entails.trans ?_
          (rbInsertRange48_b14_wp (s := sL) (rest := zctx) (slotPtr := cur)
            htEmptyL rfl hsort ⟨hTgtLtCur, hbnd⟩ hNotAllRL
            htree0 htreeAl htreeW hsz1 htrb hendWf hallNe hkeyWrap htargetLen htargetBnd)
        refine Entails.trans (Q :=
          (ptsTo cur .full (leBytes64 0#64) ∗
           ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
           ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
           RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR ∗
           RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx) ∗ _)
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ hZipL) ?_
        sep_perm
      | node ln lb ld ll lr =>
        dsimp only [RbPtrTree.rootPtr]
        refine Entails.trans (Q :=
          RbNodeFieldsOwn (rbNodePay48 nodeBlock .discarded) ln ll.rootPtr lr.rootPtr cur lb ld ∗ _)
          (by rw [rbPtrTreeOwn_node_eq]; sep_perm) ?_
        refine rbNodeFieldsOwn_addrWf fun hlnWf => ?_
        have hlnBeq : (ln == 0#64) = false := beq_false_of_ne hlnWf.1
        refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false (by rw [hlnBeq]; decide))).symm)
        refine Entails.trans ?_
          (ihL (sL :: zctx) (by simp) htSubEq ⟨hTgtLtCur, hbnd⟩)
        refine Entails.trans (Q :=
          (ptsTo cur .full (leBytes64 ln) ∗
           ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
           ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
           RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR ∗
           RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx) ∗
          (RbNodeFieldsOwn (rbNodePay48 nodeBlock .discarded) ln ll.rootPtr lr.rootPtr cur lb ld ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) ln ll ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) ln lr) ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ hZipL) ?_
        dsimp only [rbZipperPar, sL, RbPtrStep.nodePtr]
        rw [← rbPtrTreeOwn_node_eq]
        sep_perm
    · -- Branch 2: ¬ (target < curKey) → B29 (compare curKey < target!)
      intro hNotTgtLtCur
      refine Entails.trans (Q :=
        ptsTo curDataPtr .discarded curKey ∗
        ptsTo targetPtr .discarded target ∗
        (ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
         ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗ Rest))
        (by sep_perm) ?_
      refine rbInsertRange48_b29_cmp2_wp hcurLen htargetLen ?_ ?_
      · -- Branch 2a: curKey < target → B37 (descend right!)
        intro hCurLtTgt
        -- Close cur's slice wand back into RbNodePay
        refine Entails.trans (Q :=
          ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
          RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
          ptsTo cur .full (leBytes64 curL.rootPtr) ∗
          ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
          ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
          RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
          RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR ∗
          ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
          ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
          ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
          RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
          ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
          ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
          ptsTo targetPtr .discarded target ∗
          ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
          ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
          ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
          allocState k) ?_ ?_
        · refine Entails.trans (Q :=
            (((ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
               ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length))) -∗
              RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ())) ∗
             (ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
              ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)))) ∗ _)
            (by dsimp only [Rest]; sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
          sep_perm
        -- Step B37: load curR.rootPtr from [cur + 8]
        prog_steps_block
        let sR : RbPtrStep (List (BitVec 8) × Unit) := .right cur curB (curKey, ()) curL
        have hZipR :
            (ptsTo cur .full (leBytes64 curL.rootPtr) ∗
             ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
             ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
             ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
             RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
             RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx) ⊢
            RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) curR.rootPtr (sR :: zctx) := by
          dsimp only [sR, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
          sep_perm
        cases curR with
        | empty =>
          dsimp only [RbPtrTree.rootPtr, RbPtrTreeOwn]
          refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false (by decide))).symm)
          -- Step B38 → B14!
          prog_steps_block
          have htEmptyR : t = rbPlugZipper (sR :: zctx) .empty := htSubEq
          have hNotAllRR : ¬ RbZipperAllRight (sR :: zctx) :=
            rbZipper_not_allRight_of_le_max (htEmptyR ▸ hlast) ⟨hCurLtTgt, hbnd⟩ hnotGt
          refine Entails.trans ?_
            (rbInsertRange48_b14_wp (s := sR) (rest := zctx) (slotPtr := cur + 8#64)
              htEmptyR rfl hsort ⟨hCurLtTgt, hbnd⟩ hNotAllRR
              htree0 htreeAl htreeW hsz1 htrb hendWf hallNe hkeyWrap htargetLen htargetBnd)
          refine Entails.trans (Q :=
            (ptsTo cur .full (leBytes64 curL.rootPtr) ∗
             ptsTo (cur + 8#64) .full (leBytes64 0#64) ∗
             ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
             ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
             RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
             RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx) ∗ _)
            (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ hZipR) ?_
          sep_perm
        | node rn rb rd rl rr =>
          dsimp only [RbPtrTree.rootPtr]
          refine Entails.trans (Q :=
            RbNodeFieldsOwn (rbNodePay48 nodeBlock .discarded) rn rl.rootPtr rr.rootPtr cur rb rd ∗ _)
            (by rw [rbPtrTreeOwn_node_eq]; sep_perm) ?_
          refine rbNodeFieldsOwn_addrWf fun hrnWf => ?_
          have hrnBne : (rn != 0#64) = true := by
            simp [bne, beq_false_of_ne hrnWf.1]
          refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hrnBne)).symm)
          refine Entails.trans ?_
            (ihR (sR :: zctx) (by simp) htSubEq ⟨hCurLtTgt, hbnd⟩)
          refine Entails.trans (Q :=
            (ptsTo cur .full (leBytes64 curL.rootPtr) ∗
             ptsTo (cur + 8#64) .full (leBytes64 rn) ∗
             ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
             ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
             RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
             RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx) ∗
            (RbNodeFieldsOwn (rbNodePay48 nodeBlock .discarded) rn rl.rootPtr rr.rootPtr cur rb rd ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rn rl ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rn rr) ∗ _) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ hZipR) ?_
          dsimp only [rbZipperPar, sR, RbPtrStep.nodePtr]
          rw [← rbPtrTreeOwn_node_eq]
          sep_perm
      · -- Branch 2b: ¬ (curKey < target) → duplicate! target = curKey → B19 (ret [] untouched!)
        intro hNotCurLtTgt
        have hKeyEq : target = curKey := lexLtBytes_trichotomy hNotTgtLtCur hNotCurLtTgt
        have hContains : rbContainsKey target t.toEntries = true := by
          rw [htSubEq]
          have hlk : rbLookupKey target
              (rbPlugZipper zctx (.node cur curB (curKey, ()) curL curR)).toEntries =
              some (cur, ()) := by
            rw [rbPlugZipper_lookup_focus zctx _ target (htSubEq ▸ hsort) hbnd, hKeyEq]
            have hsubSort := (rbPlugZipper_sorted_split zctx _ (htSubEq ▸ hsort)).1
            exact rbLookupKey_node_eq hsubSort
          simp [rbContainsKey, hlk]
        -- Step B19: ret []!
        prog_steps_block
        dsimp only [post, matchGprList, rbInsertRange48Post]
        rw [hContains]
        simp only [↓reduceIte, Nat.add_zero]
        refine Entails.trans ?_ (sepExists_intro _ t)
        have hContPost : ∀ q, rbContainsKey q t.toEntries =
            (decide (q = target) || rbContainsKey q t.toEntries) := by
          intro q
          by_cases hqt : q = target
          · subst hqt; simp [hContains]
          · simp [hqt]
        refine pure_sepConj_intro_left ⟨htne, hsort, rfl, hContPost⟩ ?_
        -- Reassemble closure, key, and CxxRbPtrTreeAt t!
        have hClosJoin : (ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
            ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr)) =
            ptsTo closurePtr dqClos (leBytes64 treePtr ++ leBytes64 hintPtr) := by
          have h := ptsTo_append (addr := closurePtr) (dq := dqClos)
            (bs1 := leBytes64 treePtr) (bs2 := leBytes64 hintPtr) (by show 8 + 8 ≤ 2 ^ 64; omega)
          have hl : (leBytes64 treePtr).length = 8 := rfl
          simpa [hl] using h.symm
        have hKeyJoin :
            (ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
             ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
             ptsTo targetPtr .discarded target) ⊢
            CxxByteSliceRefAt keyPtr dqKey .discarded target := by
          unfold CxxByteSliceRefAt CxxSliceHdrAt
          refine Entails.trans ?_ (sepExists_intro _ targetPtr)
          ipm enter as [hk0, hk8, pers hbuf]
          ipm goal split
          · ipm goal split; · exact ⟨hkeyWrap, htargetLen⟩
            ipm frame
          · ipm goal split
            · ipm goal exact hbuf
            · exact htargetBnd
        have hTreeRejoin :
            (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
             ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
             ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
             RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
             ptsTo cur .full (leBytes64 curL.rootPtr) ∗
             ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
             ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
             ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
             RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR) ⊢
            CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t := by
          unfold CxxRbPtrTreeAt CxxRbHeaderAt
          have hOwn :
              (RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
               ptsTo cur .full (leBytes64 curL.rootPtr) ∗
               ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
               ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
               ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
               RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
               RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
               RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR) ⊢
              RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) t := by
            conv => rhs; rw [htSubEq]
            rw [rbPtrZipperOwn_plug_eq]
            dsimp only [RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
            sep_perm
          refine Entails.trans (Q :=
            (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
             ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
             ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size))) ∗
            (RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
             ptsTo cur .full (leBytes64 curL.rootPtr) ∗
             ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
             ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
             ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
             RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
             RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR)) (by sep_perm) ?_
          exact sepConj_mono
            (pure_sepConj_intro_left ⟨htree0, htreeAl, htreeW, by omega⟩ (Entails.refl _))
            (pure_sepConj_intro_right ⟨htrb, hendWf⟩ hOwn)
        -- Close cur's slice wand and apply hTreeRejoin + hKeyJoin + hClosJoin
        refine Entails.trans (Q :=
          (((ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
             ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length))) -∗
            RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ())) ∗
           (ptsTo (cur + 32#64) .full (leBytes64 curDataPtr) ∗
            ptsTo (cur + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)))) ∗ _)
          (by dsimp only [Rest]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
        refine Entails.trans (Q :=
          (ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
           ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr)) ∗
          ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
          (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
           ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
           ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
           RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) cur zctx ∗
           ptsTo cur .full (leBytes64 curL.rootPtr) ∗
           ptsTo (cur + 8#64) .full (leBytes64 curR.rootPtr) ∗
           ptsTo (cur + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsTo (cur + 24#64) .full [if curB then 1#8 else 0#8] ∗
           RbNodePay (rbNodePay48 nodeBlock .discarded) cur (curKey, ()) ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curL ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) cur curR) ∗
          (ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
           ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
           ptsTo targetPtr .discarded target) ∗
          allocState k) (by sep_perm) ?_
        rw [hClosJoin]
        exact sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono hTreeRejoin (sepConj_mono_left _ hKeyJoin)))

/-- Fallback entry at `B12`: loads root `[treePtr + 8]` (non-null since `t ≠ .empty`) and enters
    the BST search loop `rbInsertRange48_b21_wp`. -/
private theorem rbInsertRange48_b12_wp {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {nodeBlock : BitVec 64 → Nat → SepProp} {allocState : Nat → SepProp}
    {dqClos dqKey : Dfrac} {closurePtr treePtr hintPtr keyPtr targetPtr : BitVec 64}
    {t : RbPtrTree (List (BitVec 8) × Unit)} {target kMax : List (BitVec 8)}
    {rmPtr : BitVec 64} {k mallocStack : Nat}
    (htne : t ≠ .empty) (hsort : RbPtrTreeSorted t)
    (hlast : t.toEntries.getLast? = some (rmPtr, (kMax, ())))
    (hnotGt : lexLtBytes kMax target = false)
    (htree0 : treePtr ≠ 0#64) (htreeAl : treePtr.toNat % 8 = 0)
    (htreeW : treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hsz1 : t.size + 1 < 2 ^ 64) (htrb : t.RbInv)
    (hendWf : RbEndNodeWf (treePtr + 8#64)) (hallNe : t.AllPtrsNe (treePtr + 8#64))
    (hkeyWrap : keyPtr.toNat + 16 ≤ 2 ^ 64)
    (htargetLen : target.length < 2 ^ 64)
    (htargetBnd : targetPtr.toNat + target.length ≤ 2 ^ 64) :
    let ext := rbInsertRange48Ext symAddr nodeBlock allocState treePtr target k mallocStack
      (!rbContainsKey target t.toEntries)
    let post := fun rets => matchGprList 0 rets fun _ =>
      rbInsertRange48Post nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k []
    (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
     RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) t ∗
     ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
     ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
     ptsTo targetPtr .discarded target ∗
     ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
     ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
     ptsTo hintPtr .full (leBytes64 (rbRightmostPtr (treePtr + 8#64) t)) ∗
     allocState k) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
        .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
        12 [.int .w64 (BitVec.ofNat 64 target.length),
            .int .w64 (BitVec.zeroExtend 64
              (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
            .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 treePtr] := by
  intro ext post
  cases t with
  | empty => exact absurd rfl htne
  | node rn rb rd rl rr =>
    dsimp only [RbPtrTree.rootPtr]
    refine Entails.trans (Q :=
      RbNodeFieldsOwn (rbNodePay48 nodeBlock .discarded) rn rl.rootPtr rr.rootPtr (treePtr + 8#64) rb rd ∗ _)
      (by rw [rbPtrTreeOwn_node_eq]; sep_perm) ?_
    refine rbNodeFieldsOwn_addrWf fun hrnWf => ?_
    have hrnBne : (rn != 0#64) = true := by
      simp [bne, beq_false_of_ne hrnWf.1]
    prog_steps_block
    refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hrnBne)).symm)
    refine Entails.trans ?_
      (rbInsertRange48_b21_wp htne hsort hlast hnotGt htree0 htreeAl htreeW hsz1 htrb hendWf hallNe
        hkeyWrap htargetLen htargetBnd (.node rn rb rd rl rr) [] (by simp) rfl trivial)
    dsimp only [RbPtrZipperOwn, rbZipperPar, RbPtrTree.rootPtr]
    rw [rbPtrTreeOwn_node_eq]
    sep_perm

private theorem rbInsertRange48_wp_entry {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {cfg : Arm64CallCfg}
    {nodeBlock : BitVec 64 → Nat → SepProp} {allocState : Nat → SepProp}
    {dqClos dqKey : Dfrac} {closurePtr treePtr hintPtr keyPtr : BitVec 64}
    {t : RbPtrTree (List (BitVec 8) × Unit)} {target : List (BitVec 8)}
    {k mallocStack : Nat} (args : List Val) :
    (V4CallSpec.ofCallSpecExact 0 3 0
      (rbInsertRange48CallSpec nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k mallocStack)).pre args ⊢
      wpProgCall arm64V4Arch .erased rbInsertRange48Prog
        (rbInsertRange48Ext symAddr nodeBlock allocState treePtr target k mallocStack
          (!rbContainsKey target t.toEntries))
        cfg (fun o _ => onExit o) 2 0 args
        ((V4CallSpec.ofCallSpecExact 0 3 0
          (rbInsertRange48CallSpec nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
            t target k mallocStack)).post args) := by
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, rbInsertRange48CallSpec,
    CallSpec.fn3_void, CallSpec.a64, CallSig.c, CallSig.readArgs]
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
  · exact pure_elim False.elim
  · cases v0 <;> try exact pure_elim False.elim
    rename_i w0 _; cases w0 <;> exact pure_elim False.elim
  · cases v0 <;> try exact pure_elim False.elim
    rename_i w0 _; cases w0 <;> try exact pure_elim False.elim
    cases v1 <;> try exact pure_elim False.elim
    rename_i w1 _; cases w1 <;> exact pure_elim False.elim
  · cases v0 <;> try exact pure_elim False.elim
    rename_i w0 a0
    cases w0 <;> try exact pure_elim False.elim
    cases v1 <;> try exact pure_elim False.elim
    rename_i w1 a1
    cases w1 <;> try exact pure_elim False.elim
    cases v2 <;> try exact pure_elim False.elim
    rename_i w2 a2
    cases w2 <;> try exact pure_elim False.elim
    dsimp only [matchGprList, List.map, CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, htne, hsort, hsz1⟩ => ?_
    rw [ha0, ha1, ha2]
    prog_inline
    intro ab _
    obtain ⟨zRight, rmPtr, rmB, rmData, rmL, hAllR, htEq⟩ :=
      rbPtrTree_decompose_rightmost t htne
    rcases rmData with ⟨kMax, ⟨⟩⟩
    have hRmPtr : rbRightmostPtr (treePtr + 8#64) t = rmPtr := by
      rw [htEq]; exact rbPlugZipper_rightmostPtr_eq (treePtr + 8#64) hAllR
    have hClosSplit : ptsTo closurePtr dqClos (leBytes64 treePtr ++ leBytes64 hintPtr) =
        (ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr)) := by
      have h := ptsTo_append (addr := closurePtr) (dq := dqClos)
        (bs1 := leBytes64 treePtr) (bs2 := leBytes64 hintPtr) (by show 8 + 8 ≤ 2 ^ 64; omega)
      have hl : (leBytes64 treePtr).length = 8 := rfl
      simpa [hl] using h
    have hKeyOpen : CxxByteSliceRefAt keyPtr dqKey .discarded target ⊢
        ∃ₛ targetPtr : BitVec 64,
          ⌜keyPtr.toNat + 16 ≤ 2 ^ 64 ∧ target.length < 2 ^ 64 ∧
            targetPtr.toNat + target.length ≤ 2 ^ 64⌝ ∗
          ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
          ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
          ptsTo targetPtr .discarded target := by
      unfold CxxByteSliceRefAt CxxSliceHdrAt
      refine sepExists_elim fun targetPtr => ?_
      refine Entails.trans ?_ (sepExists_intro _ targetPtr)
      ipm enter as [⟨⟨pure h1, hk0, hk8⟩, pers hbuf, pure h2⟩]
      ipm goal split; · exact ⟨h1.1, h1.2, h2⟩
      ipm frame
    refine Entails.trans (Q :=
      (∃ₛ targetPtr : BitVec 64,
        ⌜keyPtr.toNat + 16 ≤ 2 ^ 64 ∧ target.length < 2 ^ 64 ∧
          targetPtr.toNat + target.length ≤ 2 ^ 64⌝ ∗
        ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
        ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
        ptsTo targetPtr .discarded target) ∗
      ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
      ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
      ptsTo hintPtr .full (leBytes64 rmPtr) ∗
      CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t ∗
      allocState k) ?_ ?_
    · rw [hRmPtr, hClosSplit]
      refine Entails.trans (Q := CxxByteSliceRefAt keyPtr dqKey .discarded target ∗
        (ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
         ptsTo hintPtr .full (leBytes64 rmPtr) ∗
         CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t ∗
         allocState k)) (by sep_perm) ?_
      exact sepConj_mono_left _ hKeyOpen
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun targetPtr => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hkeyWrap, htargetLen, htargetBnd⟩ => ?_
    have hTreeSplit : CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t ⊢
        ⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
          t.size < 2 ^ 64 ∧ t.RbInv ∧ RbEndNodeWf (treePtr + 8#64) ∧
          t.AllPtrsNe (treePtr + 8#64)⌝ ∗
        ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
        RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
        ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
        ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
        ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
        ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
        RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
        RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL := by
      conv => lhs; rw [htEq]
      refine Entails.trans (cxxRbPtrTreeAt_split_zipper _ treePtr zRight
        (.node rmPtr rmB (kMax, ()) rmL .empty)) ?_
      rw [← htEq]
      dsimp only [RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
      sep_perm
    refine Entails.trans (Q :=
      (∃ₛ rmDataPtr : BitVec 64,
        ⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
          t.size < 2 ^ 64 ∧ t.RbInv ∧ RbEndNodeWf (treePtr + 8#64) ∧
          t.AllPtrsNe (treePtr + 8#64) ∧
          RbNodeAddrWf rmPtr ∧ kMax.length < 2 ^ 64 ∧ rmDataPtr.toNat + kMax.length ≤ 2 ^ 64⌝ ∗
        ptsTo rmDataPtr .discarded kMax ∗
        ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
        ptsTo (rmPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 kMax.length)) ∗
        ((ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
          ptsTo (rmPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 kMax.length))) -∗
          RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ())) ∗
        ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
        RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
        ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
        ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
        ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
        ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
        RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL ∗
        ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
        ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
        ptsTo targetPtr .discarded target ∗
        ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
        ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
        ptsTo hintPtr .full (leBytes64 rmPtr) ∗
        allocState k)) ?_ ?_
    · refine Entails.trans (Q :=
        CxxRbPtrTreeAt (rbNodePay48 nodeBlock .discarded) treePtr t ∗
        (ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
         ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
         ptsTo targetPtr .discarded target ∗
         ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
         ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
         ptsTo hintPtr .full (leBytes64 rmPtr) ∗
         allocState k)) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hTreeSplit) ?_
      refine Entails.trans (Q :=
        ⌜treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 ∧
          t.size < 2 ^ 64 ∧ t.RbInv ∧ RbEndNodeWf (treePtr + 8#64) ∧
          t.AllPtrsNe (treePtr + 8#64)⌝ ∗
        (RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
          (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
           ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
           ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
           RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
           ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
           ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
           ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
           ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL ∗
           ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
           ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
           ptsTo targetPtr .discarded target ∗
           ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
           ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
           ptsTo hintPtr .full (leBytes64 rmPtr) ∗
           allocState k))) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hT => ?_
      refine Entails.trans (sepConj_mono_left _ (rbNodePay48_open_slice nodeBlock rmPtr kMax)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rmDataPtr => ?_
      refine Entails.trans ?_ (sepExists_intro _ rmDataPtr)
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hR => ?_
      refine pure_sepConj_intro_left ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1,
        hT.2.2.2.2.2.1, hT.2.2.2.2.2.2, hR.1, hR.2.1, hR.2.2⟩ ?_
      sep_perm
    refine sepExists_elim fun rmDataPtr => ?_
    refine pure_sepConj_elim_left fun ⟨htree0, htreeAl, htreeW, htsz, htrb, hendWf, hallNe,
      hrmWf, hkMaxLen, hrmBnd⟩ => ?_
    -- Prepare fast-path (B2) and fallback (B12) handlers closing rmPtr's slice wand
    have hLast : t.toEntries.getLast? = some (rmPtr, (kMax, ())) := by
      rw [htEq]; exact rbPlugZipper_rightmost_getLast? hAllR
    let Rest0 :=
      ((ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
        ptsTo (rmPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 kMax.length))) -∗
        RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ())) ∗
      ptsTo (rmPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 kMax.length)) ∗
      ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
      ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
      ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
      ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
      RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL ∗
      ptsTo keyPtr dqKey (leBytes64 targetPtr) ∗
      ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 target.length)) ∗
      ptsTo closurePtr dqClos (leBytes64 treePtr) ∗
      ptsTo (closurePtr + 8#64) dqClos (leBytes64 hintPtr) ∗
      ptsTo hintPtr .full (leBytes64 rmPtr) ∗
      allocState k
    let ext := rbInsertRange48Ext symAddr nodeBlock allocState treePtr target k mallocStack
      (!rbContainsKey target t.toEntries)
    let post := fun rets => matchGprList 0 rets fun _ =>
      rbInsertRange48Post nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k []
    have hGoB2 : lexLtBytes kMax target = true →
        (ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
         ptsTo rmDataPtr .discarded kMax ∗
         ptsTo targetPtr .discarded target ∗ Rest0) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
          .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
          2 [.int .w64 keyPtr, .int .w64 closurePtr, .int .w64 treePtr, .int .w64 rmPtr] := by
      intro hgt
      refine Entails.trans ?_
        (rbInsertRange48_b2_wp hAllR htEq hsort hgt htree0 htreeAl htreeW hsz1 htrb hendWf hallNe
          hkeyWrap htargetLen htargetBnd)
      refine Entails.trans (Q :=
        (((ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
           ptsTo (rmPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 kMax.length))) -∗
          RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ())) ∗
         (ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
          ptsTo (rmPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 kMax.length)))) ∗ _)
        (by dsimp only [Rest0]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
      sep_perm
    have hGoB12 : lexLtBytes kMax target = false →
        (ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
         ptsTo rmDataPtr .discarded kMax ∗
         ptsTo targetPtr .discarded target ∗ Rest0) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased rbInsertRange48Prog ext cfg (fun o _ => onExit o))
          .erased ext cfg rbInsertRange48_l2 ab post post (fun o _ => onExit o)
          12 [.int .w64 (BitVec.ofNat 64 target.length),
              .int .w64 (BitVec.zeroExtend 64
                (if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32)),
              .int .w64 targetPtr, .int .w64 keyPtr, .int .w64 treePtr] := by
      intro hnotGt
      refine Entails.trans ?_
        (rbInsertRange48_b12_wp htne hsort hLast hnotGt htree0 htreeAl htreeW hsz1 htrb hendWf hallNe
          hkeyWrap htargetLen htargetBnd)
      rw [hRmPtr]
      have hRejoinTree :
          (RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
           ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
           ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
           ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
           ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
           RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
           RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL) ⊢
          RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) t := by
        conv => rhs; rw [htEq]
        rw [rbPtrZipperOwn_plug_eq]
        dsimp only [RbPtrTree.rootPtr, RbPtrTreeOwn, RbNodeFieldsOwn]
        sep_perm
      refine Entails.trans (Q :=
        (((ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
           ptsTo (rmPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 kMax.length))) -∗
          RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ())) ∗
         (ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
          ptsTo (rmPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 kMax.length)))) ∗ _)
        (by dsimp only [Rest0]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
      refine Entails.trans (Q :=
        (RbPtrZipperOwn (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64) rmPtr zRight ∗
         ptsTo rmPtr .full (leBytes64 rmL.rootPtr) ∗
         ptsTo (rmPtr + 8#64) .full (leBytes64 0#64) ∗
         ptsTo (rmPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zRight)) ∗
         ptsTo (rmPtr + 24#64) .full [if rmB then 1#8 else 0#8] ∗
         RbNodePay (rbNodePay48 nodeBlock .discarded) rmPtr (kMax, ()) ∗
         RbPtrTreeOwn (rbNodePay48 nodeBlock .discarded) rmPtr rmL) ∗ _)
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hRejoinTree) ?_
      sep_perm
    -- Step B0!
    refine Entails.trans (Q :=
      ptsTo (rmPtr + 32#64) .full (leBytes64 rmDataPtr) ∗
      ptsTo rmDataPtr .discarded kMax ∗
      ptsTo targetPtr .discarded target ∗ Rest0) (by dsimp only [Rest0]; sep_perm) ?_
    dsimp only [Rest0]
    prog_steps_block
    by_cases hZeroAny : (BitVec.ofNat 64 kMax.length == 0#64 || BitVec.ofNat 64 target.length == 0#64) = true
    · -- At least one slice is empty → B1!
      have hCondTrue :
          (if (BitVec.ofNat 64 kMax.length != 0#64) = true then
            (BitVec.ofNat 64 target.length == 0#64)
           else true) = true := by
        simp only [Bool.or_eq_true] at hZeroAny
        rcases hZeroAny with h1 | h2
        · simp [bne, h1]
        · cases h1 : (BitVec.ofNat 64 kMax.length != 0#64) <;> simp [h2]
      refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hCondTrue)).symm)
      -- Step B1!
      prog_steps_block
      by_cases ht0 : (BitVec.ofNat 64 target.length == 0#64) = true
      · have htl0 : target.length = 0 := (bv64_ofNat_eq_zero_iff htargetLen).mp (beq_iff_eq.mp ht0)
        have hResF : lexLtBytes kMax target = false := by
          rw [List.eq_nil_of_length_eq_zero htl0]; exact lexLtBytes_nil_right kMax
        have hB1T : ((if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32) == 0#32) = true := by
          rw [ite_eq_left_of_eq_true _ _ (eq_true ht0)]; decide
        refine Entails.trans ?_ (Entails.of_eq (ite_eq_left_of_eq_true _ _ (eq_true hB1T)).symm)
        exact hGoB12 hResF
      · have htargetPos : 0 < target.length := by
          have hne : target.length ≠ 0 := fun h => ht0 (beq_iff_eq.mpr (by rw [h]))
          omega
        have hk0 : (BitVec.ofNat 64 kMax.length == 0#64) = true := by
          simp only [Bool.or_eq_true] at hZeroAny
          exact hZeroAny.resolve_right ht0
        have hkl0 : kMax.length = 0 := (bv64_ofNat_eq_zero_iff hkMaxLen).mp (beq_iff_eq.mp hk0)
        have hResT : lexLtBytes kMax target = true := by
          rw [List.eq_nil_of_length_eq_zero hkl0, lexLtBytes_nil_left]
          exact decide_eq_true htargetPos
        have hB1F : ((if (BitVec.ofNat 64 target.length == 0#64) = true then 0#32 else 1#32) == 0#32) = false := by
          rw [ite_eq_right_of_eq_false _ _ (eq_false ht0)]; decide
        refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false (by rw [hB1F]; decide))).symm)
        exact hGoB2 hResT
    · -- Both slices non-empty → B6!
      have hkNot0 : (BitVec.ofNat 64 kMax.length == 0#64) = false := by
        cases h1 : (BitVec.ofNat 64 kMax.length == 0#64)
        · rfl
        · exfalso; exact hZeroAny (by simp [h1])
      have htNot0 : (BitVec.ofNat 64 target.length == 0#64) = false := by
        cases h2 : (BitVec.ofNat 64 target.length == 0#64)
        · rfl
        · exfalso; exact hZeroAny (by simp [h2])
      have hCondFalse :
          (if (BitVec.ofNat 64 kMax.length != 0#64) = true then
            (BitVec.ofNat 64 target.length == 0#64)
           else true) = false := by
        simp [bne, hkNot0, htNot0]
      refine Entails.trans ?_ (Entails.of_eq (ite_eq_right_of_eq_false _ _ (eq_false (by rw [hCondFalse]; decide))).symm)
      have hkMaxPos : 0 < kMax.length := by
        have hne : kMax.length ≠ 0 := fun h => by rw [h] at hkNot0; simp at hkNot0
        omega
      have htargetPos : 0 < target.length := by
        have hne : target.length ≠ 0 := fun h => by rw [h] at htNot0; simp at htNot0
        omega
      exact rbInsertRange48_b6_wp hkMaxPos htargetPos hkMaxLen htargetLen hGoB2 hGoB12
  · cases v0 <;> try exact pure_elim False.elim
    rename_i w0 _; cases w0 <;> try exact pure_elim False.elim
    cases v1 <;> try exact pure_elim False.elim
    rename_i w1 _; cases w1 <;> try exact pure_elim False.elim
    cases v2 <;> try exact pure_elim False.elim
    rename_i w2 _; cases w2 <;> exact pure_elim False.elim

/-! ## 6. Public Parametric Exports (`FnSpecAt` & `AbiCallOk`, Live-Veneers & `AtomVeneersLoaded`) -/

public section

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any LLVM 22 `libc++` 48-byte
    `std::set<ByteSlice>` `std::__1::__tree::__insert_range_unique` hint-insertion lambda atom
    matching `rbInsertRange48CanonAtom`, requiring only live-site veneers
    (`0x4c`, `0x84`, `0xf8`, `0x12c`; dead `abort` at `0x220` unconstrained). -/
theorem libcxx_rbTree_insertRange48_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (dqClos dqKey : Dfrac)
    (closurePtr treePtr hintPtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit))
    (target : List (BitVec 8))
    (k mallocStack : Nat)
    (hMatch : isRbInsertRange48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ RbInsertRange48LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hMalloc : rbContainsKey target t.toEntries = false →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
        (rbInsertRange48MallocCallSpec nodeBlock allocState k mallocStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
          xPtr (target, ()) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbInsertRange48CallSpec nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k mallocStack) := by
  have hEntrySym : (rbInsertRange48Ext (rbInsertRange48SymAddr pl real.id balSym)
      nodeBlock allocState treePtr target k mallocStack (!rbContainsKey target t.toEntries)).symAddr 2 =
      pl.atomAddr real.id := by
    dsimp only [rbInsertRange48Ext]
    cases rbContainsKey target t.toEntries <;>
      simp [Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr, rbInsertRange48SymAddr]
  have hSymEq : ∀ s, (rbInsertRange48Ext (rbInsertRange48SymAddr pl real.id balSym)
      nodeBlock allocState treePtr target k mallocStack (!rbContainsKey target t.toEntries)).symAddr s =
      rbInsertRange48SymAddr pl real.id balSym s := by
    intro s
    dsimp only [rbInsertRange48Ext]
    cases rbContainsKey target t.toEntries <;>
      simp [Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr]
  have hExt := rbInsertRange48Ext_sound (realId := real.id) (balSym := balSym)
    nodeBlock allocState treePtr t target k mallocStack hMalloc hBal
  have hFn := fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := rbInsertRange48Ext (rbInsertRange48SymAddr pl real.id balSym)
      nodeBlock allocState treePtr target k mallocStack (!rbContainsKey target t.toEntries))
    (stackOf := rbInsertRange48StackOf mallocStack)
    (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 0) (sn := 64 + mallocStack)
    (fn := rbInsertRange48_l2)
    (spec := rbInsertRange48CallSpec nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr
      keyPtr t target k mallocStack)
    hExt
    (by
      dsimp only [rbInsertRange48Ext]
      cases rbContainsKey target t.toEntries <;>
        simpa [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs] using rbInsertRange48_cc0)
    rfl (Nat.le_refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      rw [hEntrySym]
      exact rbInsertRange48_lower_liveVeneers envCtx mallocStack hMatch hCode hVenLive hBalDef
        (fun s cId c sig sp hLk hSig hCall => by
          have hLk' : (rbInsertRange48Ext (rbInsertRange48SymAddr pl real.id balSym)
              nodeBlock allocState treePtr target k mallocStack
              (!rbContainsKey target t.toEntries)).callConvs.lookup cId = some c := by
            dsimp only [rbInsertRange48Ext]
            cases rbContainsKey target t.toEntries <;>
              simpa [Arm64EnvCtx.withCall_callConvs, Arm64EnvCtx.withCallFam_callConvs] using hLk
          rw [← hSymEq s]
          exact hEnvCalls s cId c sig sp hLk' hSig hCall))
    (fun args => rbInsertRange48_wp_entry args)
  rwa [hEntrySym] at hFn

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for any LLVM 22 `libc++` 48-byte
    `std::set<ByteSlice>` `__insert_range_unique` hint-insertion lambda atom with live-site
    veneers (`0x4c`, `0x84`, `0xf8`, `0x12c`). -/
theorem libcxx_rbTree_insertRange48_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (dqClos dqKey : Dfrac)
    (closurePtr treePtr hintPtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit))
    (target : List (BitVec 8))
    (k mallocStack : Nat)
    (hMatch : isRbInsertRange48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ RbInsertRange48LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hMalloc : rbContainsKey target t.toEntries = false →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
        (rbInsertRange48MallocCallSpec nodeBlock allocState k mallocStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
          xPtr (target, ()) .empty .empty zctx 0)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbInsertRange48Spec nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k mallocStack) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_insertRange48_liveVeneers_fnSpecAt nodeBlock allocState dqClos dqKey
      closurePtr treePtr hintPtr keyPtr t target k mallocStack
      hMatch hCode hVenLive hBalDef hMalloc hBal)

/-- Placement-generic ProofLib V5 Tier 0 `FnSpecAt` for any LLVM 22 `libc++` 48-byte
    `std::set<ByteSlice>` `__insert_range_unique` hint-insertion lambda atom
    (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_insertRange48_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (dqClos dqKey : Dfrac)
    (closurePtr treePtr hintPtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit))
    (target : List (BitVec 8))
    (k mallocStack : Nat)
    (hMatch : isRbInsertRange48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hMalloc : rbContainsKey target t.toEntries = false →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
        (rbInsertRange48MallocCallSpec nodeBlock allocState k mallocStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
          xPtr (target, ()) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbInsertRange48CallSpec nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k mallocStack) :=
  libcxx_rbTree_insertRange48_liveVeneers_fnSpecAt nodeBlock allocState dqClos dqKey
    closurePtr treePtr hintPtr keyPtr t target k mallocStack
    hMatch hCode (Entails.trans hVen rbInsertRange48LiveVeneersLoaded_of_atomVeneersLoaded)
    hBalDef hMalloc hBal

/-- Placement-generic ProofLib V5 Tier 0 `AbiCallOk` for any LLVM 22 `libc++` 48-byte
    `std::set<ByteSlice>` `__insert_range_unique` hint-insertion lambda atom
    (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_insertRange48_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocState : Nat → SepProp)
    (dqClos dqKey : Dfrac)
    (closurePtr treePtr hintPtr keyPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × Unit))
    (target : List (BitVec 8))
    (k mallocStack : Nat)
    (hMatch : isRbInsertRange48Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hMalloc : rbContainsKey target t.toEntries = false →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
        (rbInsertRange48MallocCallSpec nodeBlock allocState k mallocStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × Unit))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay48 nodeBlock .discarded) (treePtr + 8#64)
          xPtr (target, ()) .empty .empty zctx 0)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbInsertRange48Spec nodeBlock allocState dqClos dqKey closurePtr treePtr hintPtr keyPtr
        t target k mallocStack) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_insertRange48_fnSpecAt nodeBlock allocState dqClos dqKey
      closurePtr treePtr hintPtr keyPtr t target k mallocStack
      hMatch hCode hVen hBalDef hMalloc hBal)

end

end VerifiedLibraries.Libcxx.RbTree
