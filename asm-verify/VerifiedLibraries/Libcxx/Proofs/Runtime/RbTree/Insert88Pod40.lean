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
import ProofLib.Arm64.SymExec.InvFrame
import ProofLib.Arm64.Object.PlacementTransport
import VerifiedLibraries.Libcxx.Generated.RbTryKeyExtract88Pod40Decomp

/-!
# LLVM 22 `libc++` 88-Byte `std::map<ByteSlice, Pod40>` Insertion Proof (`VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Insert88Pod40`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) verification (`FnSpecAt` and `AbiCallOk`) of LLVM
22 `libc++` `std::__1::__try_key_extraction_impl` for 88-byte `std::map<ByteSlice, Pod40>` nodes
copying a 56-byte `{Slice16 key, Pod40 val}` pair into node offsets `+32..+87`
(`rbTryKeyExtract88Pod40CanonAtom`, `396` B, `99` insns, `64`-byte stack frame, `2` `.call26`
relocations: `+0x11c` `_Znwm`, `+0x160` `__tree_balance_after_insert`):

- **Allocator-parametric**: parameterized over `nodeBlock : BitVec 64 → Nat → SepProp`,
  `allocPre allocPost : SepProp`, and any `_Znwm(88)` contract (`rbTreeNewNode88CallSpec`),
  only invoked when `keyBytes` is absent from the tree.
- **Value-representation-parametric**: parameterized over any 40-byte payload predicate
  `valRep40 : BitVec 64 → V → SepProp` given a pure ownership lift
  `ptsTo p .full valBs ⊢ valRep40 p newVal` (with a convenience specialization for raw 40-byte POD
  `rbSlice88Pod40ValPay`).
- **Live-only veneers**: supports both `RbTryKeyExtract88Pod40LiveVeneersLoaded` (covering
  `[0x11c, 0x160]`) and full `AtomVeneersLoaded`.
- **Both outcomes**:
  - Existing key: returns `(existingNodePtr, 0)`, preserving `CxxRbPtrTreeAt`, the input pair,
    the key buffer, and `allocPre` untouched.
  - Absent key: allocates an 88-byte node via `_Znwm(88)`, copies the 16-byte key header and
    40-byte POD value to `+32..+87`, links the node into the tree, updates `__begin_node_` and
    `__size_`, rebalances via `__tree_balance_after_insert`, and returns `(newNodePtr, 1)` with
    `CxxRbPtrTreeAt`, `RbInv`, `RbPtrTreeSorted`, exact `rbLookupKey` / `rbContainsKey`
    semantics, and `allocPost`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.RbTree

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.RbTryKeyExtract88Pod40Decomp

/-! ## 1. Public Specifications & Live-Veneer Predicate -/

public section

/-- Live-site veneer obligation for `rbTryKeyExtract88Pod40CanonAtom` covering only the two
    `.call26` sites at `+0x11c` (`_Znwm`) and `+0x160` (`__tree_balance_after_insert`). -/
@[expose] def RbTryKeyExtract88Pod40LiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ r : RelocSite, ∀ₛ v : BitVec 64,
      ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        (r.offset = 0x11c ∨ r.offset = 0x160) ∧
        pl.veneerAt real.id r.offset = some v⌝ -∗
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))

instance instSepPersistentRbTryKeyExtract88Pod40LiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (RbTryKeyExtract88Pod40LiveVeneersLoaded real pl) := by
  unfold RbTryKeyExtract88Pod40LiveVeneersLoaded
  infer_instance

theorem RbTryKeyExtract88Pod40LiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x11c ∨ r.offset = 0x160)
    (hven : pl.veneerAt real.id r.offset = some v) :
    RbTryKeyExtract88Pod40LiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold RbTryKeyExtract88Pod40LiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem, hkind, hoff, hven⟩ Entails.rfl)
    (AtomSep.IPM.IpmLogic.sepImp_mp_symm _ _)

/-- Discharge `RbTryKeyExtract88Pod40LiveVeneersLoaded` from `veneerAt = none` at `0x11c` and
    `0x160`. -/
theorem rbTryKeyExtract88Pod40LiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h11c : pl.veneerAt real.id 0x11c = none)
    (h160 : pl.veneerAt real.id 0x160 = none) :
    emp ⊢ RbTryKeyExtract88Pod40LiveVeneersLoaded real pl := by
  unfold RbTryKeyExtract88Pod40LiveVeneersLoaded
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨_, _, hOff, hVen⟩
  rcases hOff with hOff | hOff <;> rw [hOff] at hVen
  · rw [h11c] at hVen; cases hVen
  · rw [h160] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `RbTryKeyExtract88Pod40LiveVeneersLoaded real pl`. -/
theorem rbTryKeyExtract88Pod40LiveVeneersLoaded_of_atomVeneersLoaded {real : CodeAtom}
    {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ RbTryKeyExtract88Pod40LiveVeneersLoaded real pl := by
  have hget := @AtomVeneersLoaded.get real pl
  unfold RbTryKeyExtract88Pod40LiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, _, hven⟩
  ipm goal apply by (hget hmem hkind hven)
  ipm goal exact hV

/-- Allocator-parametric `CallSpec` for `operator new(size_t)` (`_Znwm`) allocating an 8-byte
    aligned 88-byte tree node and advancing `allocPre` to `allocPost`. -/
@[expose] def rbTreeNewNode88CallSpec (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) (newStack : Nat) : CallSpec :=
  .fn1 (stackNeed := newStack)
    (pre := fun szArg =>
      ⌜szArg = 88#64⌝ ∗
      allocPre)
    (post := fun _ p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 88 ≤ 2 ^ 64⌝ ∗
      ptsToUninit p 88 ∗
      nodeBlock p 88 ∗
      allocPost)

/-- Calling-convention-abstract `CallSpec` for LLVM 22 `libc++` 88-byte
    `std::map<ByteSlice, Pod40>` `std::__1::__try_key_extraction_impl`:
    `x1 = treePtr`, `x3 = pairPtr` pointing to `{Slice16 key, Pod40 val}`;
    returns `(nodePtr, inserted)` in `(x0, x1)` (`0` if `keyBytes` was already present,
    `1` if a fresh 88-byte node was allocated, populated, linked, and rebalanced). -/
@[expose] def rbTryKeyExtract88Pod40CallSpec {V : Type}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (newStack : Nat) : CallSpec :=
  .fn4_pair (stackNeed := 64 + newStack)
    (pre := fun _ a1 _ a3 =>
      ⌜a1 = treePtr ∧ a3 = pairPtr ∧
        RbPtrTreeSorted t ∧
        t.size + 1 < 2 ^ 64 ∧
        keyDataPtr.toNat + keyBytes.length ≤ 2 ^ 64 ∧
        valBs.length = 40⌝ ∗
      CxxRbPtrTreeAt (rbNodePay88 nodeBlock dqBuf valRep40) treePtr t ∗
      CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
      ptsTo (pairPtr + 16#64) dqPair valBs ∗
      ptsTo keyDataPtr dqBuf keyBytes ∗
      allocPre)
    (post := fun _ _ _ _ r0 r1 =>
      ∃ₛ (t' : RbPtrTree (List (BitVec 8) × V)) (inserted : Bool),
        ⌜r1 = (if inserted then 1#64 else 0#64) ∧
          (inserted = true ↔ rbLookupKey keyBytes t.toEntries = none) ∧
          RbPtrTreeSorted t' ∧
          t'.size = (if inserted then t.size + 1 else t.size) ∧
          (inserted = false →
            t' = t ∧ ∃ v, rbLookupKey keyBytes t.toEntries = some (r0, v)) ∧
          (inserted = true →
            rbLookupKey keyBytes t'.toEntries = some (r0, newVal) ∧
            (∀ q, q ≠ keyBytes → rbLookupKey q t'.toEntries = rbLookupKey q t.toEntries) ∧
            (∀ q, rbContainsKey q t'.toEntries =
              (decide (q = keyBytes) || rbContainsKey q t.toEntries)))⌝ ∗
        CxxRbPtrTreeAt (rbNodePay88 nodeBlock dqBuf valRep40) treePtr t' ∗
        CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
        ptsTo (pairPtr + 16#64) dqPair valBs ∗
        (if inserted then emp else ptsTo keyDataPtr dqBuf keyBytes) ∗
        (if inserted then allocPost else allocPre))

/-- `AbiSpec` form of `rbTryKeyExtract88Pod40CallSpec`. -/
@[expose] def rbTryKeyExtract88Pod40Spec {V : Type}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (newStack : Nat) : AbiSpec :=
  (rbTryKeyExtract88Pod40CallSpec nodeBlock dqBuf dqPair valRep40 allocPre allocPost
    treePtr pairPtr keyDataPtr t keyBytes newVal valBs newStack).toAbiSpec

end

/-! ## 2. Pure & Spatial Helpers -/

private theorem rbTryKeyExtract88Pod40LiveVeneers_transport {real : CodeAtom}
    {pl : LinkPlacement} {balSym : String}
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true) :
    RbTryKeyExtract88Pod40LiveVeneersLoaded real pl ⊢
      AtomVeneersLoaded rbTryKeyExtract88Pod40CanonAtom
        (pullPlacement0 pl (rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract88Pod40Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  have hid : real.id = rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id real.id
      rbTryKeyExtract88Pod40CanonAtom.id := by
    dsimp only [rbTryKeyExtract88Pod40CanonAtom]
    simp [rbTreeIdMap1, canonRbTryKeyExtract88Pod40Id]
  have hget := @RbTryKeyExtract88Pod40LiveVeneersLoaded.get real pl
  unfold AtomVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, hven⟩
  have hOff : r.offset = 0x11c ∨ r.offset = 0x160 := by
    dsimp only [rbTryKeyExtract88Pod40CanonAtom] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id real.id
  let symMap := rbTreeBalanceSymMap balSym
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hmem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hkind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x11c ∨
      (remapReloc0 idMap symMap r).offset = 0x160 := by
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

/-- Child pointer slot address for inserting at the hole of an upward zipper `zctx`. -/
private def rbZipperSlotPtr {α : Type} (endNode : BitVec 64) : List (RbPtrStep α) → BitVec 64
  | [] => endNode
  | .left p _ _ _ :: _ => p
  | .right p _ _ _ :: _ => p + 8#64

private theorem rbZipperAllLeft_leftmostPtr_empty {α : Type} (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)), RbZipperAllLeft zctx →
      (rbPlugZipper zctx .empty).leftmostPtr endNode = rbZipperPar endNode zctx
  | [], _ => rfl
  | .left p b a r :: rest, hall => by
    have hall' : RbZipperAllLeft rest := hall
    rw [RbPtrTree.leftmostPtr_eq_head?, rbPlugZipper_toEntries_eq]
    change (((rbPlugEntries rest ((RbPtrTree.node p b a .empty r).toEntries)).head?).map Prod.fst).getD endNode = p
    have hsub : (RbPtrTree.node p b a .empty r).toEntries = (p, a) :: r.toEntries := by
      simp [RbPtrTree.toEntries]
    rw [hsub, rbPlugEntries_allLeft_cons rest hall' (p, a) r.toEntries]
    rfl
  | .right _ _ _ _ :: _, hall => False.elim hall

private theorem rbZipperAllLeft_slotPtr_eq_par {α : Type} (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)), RbZipperAllLeft zctx →
      rbZipperSlotPtr endNode zctx = rbZipperPar endNode zctx
  | [], _ => rfl
  | .left _ _ _ _ :: _, _ => rfl
  | .right _ _ _ _ :: _, hall => False.elim hall

private theorem sepConj_focus_wand {A B P : SepProp} (h : P ⊢ A ∗ B) (hback : A ∗ B ⊢ P) :
    P ⊢ A ∗ (A -∗ P) :=
  Entails.trans h (sepConj_mono_right _ (sepImp_intro (Entails.trans (by sep_perm) hback)))

private theorem sepConj_focus_wand_left {A B C : SepProp}
    (h : A ⊢ B ∗ (B -∗ A)) :
    (A ∗ C) ⊢ B ∗ (B -∗ (A ∗ C)) := by
  refine Entails.trans (sepConj_mono_left _ h) ?_
  refine Entails.trans (by sep_perm : (B ∗ (B -∗ A)) ∗ C ⊢ B ∗ ((B -∗ A) ∗ C)) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans (by sep_perm : ((B -∗ A) ∗ C) ∗ B ⊢ ((B -∗ A) ∗ B) ∗ C) ?_
  exact sepConj_mono_left _ (sepImp_mp B A)

private theorem sepConj_focus_wand_right {A B C : SepProp}
    (h : A ⊢ B ∗ (B -∗ A)) :
    (C ∗ A) ⊢ B ∗ (B -∗ (C ∗ A)) := by
  refine Entails.trans (sepConj_mono_right _ h) ?_
  refine Entails.trans (by sep_perm : C ∗ (B ∗ (B -∗ A)) ⊢ B ∗ (C ∗ (B -∗ A))) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  refine Entails.trans (by sep_perm : (C ∗ (B -∗ A)) ∗ B ⊢ C ∗ ((B -∗ A) ∗ B)) ?_
  exact sepConj_mono_right _ (sepImp_mp B A)

private theorem rbPtrTreeOwn_focus_leftmost_zero {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (par : BitVec 64) (t : RbPtrTree α), t ≠ .empty →
      RbPtrTreeOwn pay par t ⊢
        ptsTo (t.leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (ptsTo (t.leftmostPtr endNode) .full (leBytes64 0#64) -∗ RbPtrTreeOwn pay par t)
  | _, .empty, hne => absurd rfl hne
  | par, .node n b a l r, _ => by
    rw [rbPtrTreeOwn_node_eq]
    cases l with
    | empty =>
      simp only [RbPtrTree.leftmostPtr, RbPtrTree.rootPtr, RbNodeFieldsOwn]
      exact sepConj_focus_wand (by sep_perm) (by sep_perm)
    | node ln lb la ll lr =>
      have hlm : (RbPtrTree.node n b a (.node ln lb la ll lr) r).leftmostPtr endNode =
          (RbPtrTree.node ln lb la ll lr).leftmostPtr endNode := rfl
      rw [hlm]
      have ih := rbPtrTreeOwn_focus_leftmost_zero pay endNode n (.node ln lb la ll lr) (by simp)
      exact sepConj_focus_wand_right (sepConj_focus_wand_left ih)

private theorem rbPtrZipperOwn_focus_leftmost_zero {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (focusPtr : BitVec 64) (zctx : List (RbPtrStep α)), ¬ RbZipperAllLeft zctx →
      RbPtrZipperOwn pay endNode focusPtr zctx ⊢
        ptsTo ((rbPlugZipper zctx .empty).leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (ptsTo ((rbPlugZipper zctx .empty).leftmostPtr endNode) .full (leBytes64 0#64) -∗
          RbPtrZipperOwn pay endNode focusPtr zctx)
  | _, [], hnot => absurd trivial hnot
  | focusPtr, .left p b a r :: rest, hnot => by
    have hnot' : ¬ RbZipperAllLeft rest := fun h => hnot h
    have hlm : (rbPlugZipper (.left p b a r :: rest) .empty).leftmostPtr endNode =
        (rbPlugZipper rest .empty).leftmostPtr endNode :=
      rbPlugZipper_leftmostPtr_not_allLeft rest endNode (.node p b a .empty r) .empty hnot'
    rw [hlm]
    have ih := rbPtrZipperOwn_focus_leftmost_zero pay endNode p rest hnot'
    simp only [RbPtrZipperOwn]
    exact sepConj_focus_wand_right ih
  | focusPtr, .right p b a l :: rest, _ => by
    by_cases hrest : RbZipperAllLeft rest
    · have hlm : (rbPlugZipper (.right p b a l :: rest) .empty).leftmostPtr endNode =
          (RbPtrTree.node p b a l .empty).leftmostPtr endNode := by
        change (rbPlugZipper rest (.node p b a l .empty)).leftmostPtr endNode = _
        rw [RbPtrTree.leftmostPtr_eq_head?, rbPlugZipper_toEntries_eq, RbPtrTree.leftmostPtr_eq_head?]
        cases hL : l.toEntries with
        | nil =>
          have hsub : (RbPtrTree.node p b a l .empty).toEntries = [(p, a)] := by
            simp [RbPtrTree.toEntries, hL]
          rw [hsub, rbPlugEntries_allLeft_cons rest hrest (p, a) []]
          rfl
        | cons hd tl =>
          have hsub : (RbPtrTree.node p b a l .empty).toEntries = hd :: (tl ++ [(p, a)]) := by
            simp [RbPtrTree.toEntries, hL]
          rw [hsub, rbPlugEntries_allLeft_cons rest hrest hd (tl ++ [(p, a)])]
          rfl
      rw [hlm]
      simp only [RbPtrZipperOwn]
      rw [rbPtrStepOwn_right_eq]
      cases l with
      | empty =>
        simp only [RbPtrTree.leftmostPtr, RbPtrTree.rootPtr, RbNodeFieldsOwn]
        exact sepConj_focus_wand (by sep_perm) (by sep_perm)
      | node ln lb la ll lr =>
        have hlm2 : (RbPtrTree.node p b a (.node ln lb la ll lr) .empty).leftmostPtr endNode =
            (RbPtrTree.node ln lb la ll lr).leftmostPtr endNode := rfl
        rw [hlm2]
        have ih := rbPtrTreeOwn_focus_leftmost_zero pay endNode p (.node ln lb la ll lr) (by simp)
        exact sepConj_focus_wand_left (sepConj_focus_wand_right ih)
    · have hlm : (rbPlugZipper (.right p b a l :: rest) .empty).leftmostPtr endNode =
          (rbPlugZipper rest .empty).leftmostPtr endNode :=
        rbPlugZipper_leftmostPtr_not_allLeft rest endNode (.node p b a l .empty) .empty hrest
      rw [hlm]
      have ih := rbPtrZipperOwn_focus_leftmost_zero pay endNode p rest hrest
      simp only [RbPtrZipperOwn]
      exact sepConj_focus_wand_right ih

private theorem rbPtrTree_allPtrsNe_plug_empty_to_node {α : Type} (endNode newNode : BitVec 64)
    (a : α) :
    ∀ (zctx : List (RbPtrStep α)),
      (rbPlugZipper zctx .empty).AllPtrsNe endNode →
      newNode ≠ endNode →
      (rbInsertAtZipper zctx newNode false a).AllPtrsNe endNode := by
  intro zctx hall hne
  unfold rbInsertAtZipper
  rw [RbPtrTree.allPtrsNe_iff_toEntries] at hall ⊢
  rw [rbPlugZipper_toEntries_eq] at hall ⊢
  have hsub1 : (RbPtrTree.node newNode false a .empty .empty).toEntries = [(newNode, a)] := by
    simp [RbPtrTree.toEntries]
  rw [hsub1]
  rw [RbPtrTree.toEntries_empty] at hall
  have hgen :
      ∀ (z : List (RbPtrStep α)) (m1 m2 : List (BitVec 64 × α)),
        (∀ e ∈ rbPlugEntries z m1, e.1 ≠ endNode) →
        (∀ e ∈ m2, e.1 ≠ endNode) →
        ∀ e ∈ rbPlugEntries z m2, e.1 ≠ endNode := by
    have hsub : ∀ (z' : List (RbPtrStep α)) (xs : List (BitVec 64 × α)),
        ∀ x ∈ xs, x ∈ rbPlugEntries z' xs := by
      intro z'
      induction z' with
      | nil => intro _ _ hx; exact hx
      | cons s' rs' ih' =>
        intro xs x hx
        cases s' with
        | left _ _ _ _ =>
          simp only [rbPlugEntries]
          exact ih' _ x (List.mem_append_left _ (List.mem_append_left _ hx))
        | right _ _ _ _ =>
          simp only [rbPlugEntries]
          exact ih' _ x (List.mem_append_right _ hx)
    intro z
    induction z with
    | nil => intro _ _ _ hm2; exact hm2
    | cons s rs ih =>
      intro m1 m2 h1 hm2
      cases s with
      | left p b d r =>
        simp only [rbPlugEntries] at h1 ⊢
        apply ih (m1 ++ [(p, d)] ++ r.toEntries) (m2 ++ [(p, d)] ++ r.toEntries) h1
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with (he | rfl) | he
        · exact hm2 e he
        · exact h1 (p, d) (hsub rs _ (p, d)
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
        · exact h1 e (hsub rs _ e (List.mem_append_right _ he))
      | right p b d l =>
        simp only [rbPlugEntries] at h1 ⊢
        apply ih (l.toEntries ++ [(p, d)] ++ m1) (l.toEntries ++ [(p, d)] ++ m2) h1
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with (he | rfl) | he
        · exact h1 e (hsub rs _ e (List.mem_append_left _ (List.mem_append_left _ he)))
        · exact h1 (p, d) (hsub rs _ (p, d)
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
        · exact hm2 e he
  exact hgen zctx [] [(newNode, a)] hall (by simp [hne])

/-- Split a 40-byte `ptsTo` into `16 + 16 + 8` bytes matching `ldp q0, q1` / `ldr q2` / `ldr x8`. -/
private theorem ptsTo40_split (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 40) :
    ptsTo p dq bs =
      ptsTo p dq (bs.take 16) ∗
      ptsTo (p + 16#64) dq ((bs.drop 16).take 16) ∗
      ptsTo (p + 32#64) dq (bs.drop 32) := by
  have h1 : bs.take 16 ++ bs.drop 16 = bs := List.take_append_drop 16 bs
  have h2 : (bs.drop 16).take 16 ++ bs.drop 32 = bs.drop 16 := by
    simpa [List.drop_drop] using List.take_append_drop 16 (bs.drop 16)
  have hl1 : (bs.take 16).length = 16 := by simp [hlen]
  have hl2 : ((bs.drop 16).take 16).length = 16 := by simp [hlen]
  have hl3 : (bs.drop 16).length = 24 := by simp [hlen]
  have hl4 : (bs.drop 32).length = 8 := by simp [hlen]
  have ha : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have hs1 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16) (bs2 := bs.drop 16)
    (by omega)
  have hs2 := ptsTo_append (addr := p + 16#64) (dq := dq)
    (bs1 := (bs.drop 16).take 16) (bs2 := bs.drop 32) (by omega)
  rw [h1, hl1] at hs1
  rw [h2, hl2, ha] at hs2
  rw [hs1, hs2]

/-- Split an uninitialized 88-byte node allocation into the exact field chunks written by
    `rbTryKeyExtract88Pod40CanonAtom`. -/
private theorem ptsToUninit88_split (p : BitVec 64) :
    ptsToUninit p 88 =
      ptsToUninit p 16 ∗
      ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 1 ∗
      ptsToUninit (p + 25#64) 7 ∗
      ptsToUninit (p + 32#64) 16 ∗
      ptsToUninit (p + 48#64) 16 ∗
      ptsToUninit (p + 64#64) 16 ∗
      ptsToUninit (p + 80#64) 8 := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 72) (by omega)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 64) (by omega)
  have h3 := ptsToUninit_add (addr := p + 24#64) (m := 1) (n := 63) (by omega)
  have h4 := ptsToUninit_add (addr := p + 25#64) (m := 7) (n := 56) (by omega)
  have h5 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 40) (by omega)
  have h6 := ptsToUninit_add (addr := p + 48#64) (m := 16) (n := 24) (by omega)
  have h7 := ptsToUninit_add (addr := p + 64#64) (m := 16) (n := 8) (by omega)
  have a2 : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
  have a3 : p + 24#64 + 1#64 = p + 25#64 := by bv_omega
  have a4 : p + 25#64 + 7#64 = p + 32#64 := by bv_omega
  have a5 : p + 32#64 + 16#64 = p + 48#64 := by bv_omega
  have a6 : p + 48#64 + 16#64 = p + 64#64 := by bv_omega
  have a7 : p + 64#64 + 16#64 = p + 80#64 := by bv_omega
  rw [a2] at h2; rw [a3] at h3; rw [a4] at h4; rw [a5] at h5; rw [a6] at h6; rw [a7] at h7
  exact h1.trans (congrArg (ptsToUninit p 16 ∗ ·)
    (h2.trans (congrArg (ptsToUninit (p + 16#64) 8 ∗ ·)
      (h3.trans (congrArg (ptsToUninit (p + 24#64) 1 ∗ ·)
        (h4.trans (congrArg (ptsToUninit (p + 25#64) 7 ∗ ·)
          (h5.trans (congrArg (ptsToUninit (p + 32#64) 16 ∗ ·)
            (h6.trans (congrArg (ptsToUninit (p + 48#64) 16 ∗ ·) h7)))))))))))

private theorem ptsTo_w128_zero_eq_pair64 (p : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 0#128)) =
      ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 0#64) := by
  have hbytes : Val.encodeLE .w128 (.v128 0#128) = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  rw [hbytes]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64)
    (by show 8 + 8 ≤ 2 ^ 64; omega)
  have hl : (leBytes64 0#64).length = 8 := rfl
  simpa [hl] using h

private theorem ptsTo40_split_at16 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 40) :
    ptsTo (p + 16#64) dq bs =
      ptsTo (p + 16#64) dq (bs.take 16) ∗
      ptsTo (p + 32#64) dq ((bs.drop 16).take 16) ∗
      ptsTo (p + 48#64) dq (bs.drop 32) := by
  have h := ptsTo40_split (p + 16#64) dq bs hlen
  have a1 : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have a2 : p + 16#64 + 32#64 = p + 48#64 := by bv_omega
  rwa [a1, a2] at h

private theorem ptsTo40_remerge_at48 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 40) :
    (ptsTo (p + 48#64) .full (bs.take 16) ∗
     ptsTo (p + 64#64) .full ((bs.drop 16).take 16) ∗
     ptsTo (p + 80#64) .full (bs.drop 32)) =
      ptsTo (p + 48#64) .full bs := by
  have h := ptsTo40_split (p + 48#64) .full bs hlen
  have a1 : p + 48#64 + 16#64 = p + 64#64 := by bv_omega
  have a2 : p + 48#64 + 32#64 = p + 80#64 := by bv_omega
  rw [a1, a2] at h
  exact h.symm

/-! ## 3. ProofLib V5 Tier-0 (`MidProg`) Setup & Insertion/Rebalance Block (`block23_wp`) -/

private def rbInsertSymAddr (pl : LinkPlacement) (entry : BitVec 64) : SymId → BitVec 64
  | 0 => pl.symAddr "_Znwm"
  | 1 => pl.symAddr rbTreeBalanceAfterInsertSym
  | 2 => entry
  | _ => 0#64

private def rbInsertStackOf (newStack : Nat) : SymId → Nat
  | 0 => newStack
  | 1 => 0
  | 2 => 64 + newStack
  | _ => 0

private def rbInsertProg : MidProg :=
  MidProg.empty.add 2 { fn := rbTryKeyExtract88Pod40_l2, cc := 0 }

private theorem rbInsert_cc0 :
    rbTryKeyExtract88Pod40_ccTable.lookup 0 = some (aapcs64CallConv 4 2 0 0 false) := rfl

private theorem rbInsert_cc1 :
    rbTryKeyExtract88Pod40_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := rfl

private theorem rbInsert_cc2 :
    rbTryKeyExtract88Pod40_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := rfl

private def rbInsertNewV4Spec (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) (absent : Prop) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [sz] => ⌜absent ∧ sz = 88#64⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [p] =>
        ⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 88 ≤ 2 ^ 64⌝ ∗
        ptsToUninit p 88 ∗
        nodeBlock p 88 ∗
        allocPost
      | _ => ⌜False⌝)

private def rbInsertBalV4SpecFam {V : Type}
    (pay : BitVec 64 → List (BitVec 8) × V → SepProp)
    (endNode : BitVec 64) (keyBytes : List (BitVec 8)) (newVal : V) :
    (BitVec 64 × List (RbPtrStep (List (BitVec 8) × V))) → V4CallSpec SepProp :=
  fun xz =>
    V4CallSpec.ofCallSpecExact 2 2 0
      (rbTreeBalanceCallSpec pay endNode xz.1 (keyBytes, newVal) .empty .empty xz.2 0)

private def rbInsertExt {V : Type} (pl : LinkPlacement) (entry : BitVec 64)
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr : BitVec 64) (keyBytes : List (BitVec 8)) (newVal : V) (absent : Prop) :
    Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (rbInsertSymAddr pl entry) rbTryKeyExtract88Pod40_ccTable
  let e1 := e0.withCall 0 1 (rbInsertNewV4Spec nodeBlock allocPre allocPost absent)
  e1.withCallFam 1 2
    (rbInsertBalV4SpecFam (rbNodePay88 nodeBlock dqBuf valRep40) (treePtr + 8#64) keyBytes newVal)

private def rbInsertPost {V : Type}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8)) :
    List Val → SepProp
  | [.int .w64 r0, .int .w64 r1] =>
    ∃ₛ (t' : RbPtrTree (List (BitVec 8) × V)) (inserted : Bool),
      ⌜r1 = (if inserted then 1#64 else 0#64) ∧
        (inserted = true ↔ rbLookupKey keyBytes t.toEntries = none) ∧
        RbPtrTreeSorted t' ∧
        t'.size = (if inserted then t.size + 1 else t.size) ∧
        (inserted = false →
          t' = t ∧ ∃ v, rbLookupKey keyBytes t.toEntries = some (r0, v)) ∧
        (inserted = true →
          rbLookupKey keyBytes t'.toEntries = some (r0, newVal) ∧
          (∀ q, q ≠ keyBytes → rbLookupKey q t'.toEntries = rbLookupKey q t.toEntries) ∧
          (∀ q, rbContainsKey q t'.toEntries =
            (decide (q = keyBytes) || rbContainsKey q t.toEntries)))⌝ ∗
      CxxRbPtrTreeAt (rbNodePay88 nodeBlock dqBuf valRep40) treePtr t' ∗
      CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
      ptsTo (pairPtr + 16#64) dqPair valBs ∗
      (if inserted then emp else ptsTo keyDataPtr dqBuf keyBytes) ∗
      (if inserted then allocPost else allocPre)
  | _ => ⌜False⌝

/-- Shared rebalance + `__size_` increment + return `(newNode, 1)` continuation at Block 25. -/
private theorem block25_wp {V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ab : AllocaId → BitVec 64}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr newNode : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (zctx : List (RbPtrStep (List (BitVec 8) × V)))
    (htEq : t = rbPlugZipper zctx .empty)
    (htreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hend : RbEndNodeWf (treePtr + 8#64))
    (hsz : t.size + 1 < 2 ^ 64)
    (hsort : RbPtrTreeSorted t)
    (hbnd : RbZipperBounds zctx keyBytes)
    (hzCwf : RbZipperColorWf zctx)
    (hzBh : RbZipperBh zctx 0)
    (hallNe : t.AllPtrsNe (treePtr + 8#64)) :
    let pay := rbNodePay88 nodeBlock dqBuf valRep40
    let refTree := rbInsertAtZipper zctx newNode false (keyBytes, newVal)
    let ext := rbInsertExt pl entry nodeBlock dqBuf valRep40 allocPre allocPost
      treePtr keyBytes newVal (rbLookupKey keyBytes t.toEntries = none)
    let post := rbInsertPost nodeBlock dqBuf dqPair valRep40 allocPre allocPost
      treePtr pairPtr keyDataPtr t keyBytes newVal valBs
    (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
     RbPtrZipperOwn pay (treePtr + 8#64) newNode zctx ∗
     ptsTo newNode .full (leBytes64 0#64) ∗
     ptsTo (newNode + 8#64) .full (leBytes64 0#64) ∗
     ptsTo (newNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
     ptsToUninit (newNode + 24#64) 1 ∗
     RbNodePay pay newNode (keyBytes, newVal) ∗
     CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
     ptsTo (pairPtr + 16#64) dqPair valBs ∗
     allocPost) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
        post post (fun o _ => onExit o) 25
        [.int .w64 treePtr, .int .w64 newNode] := by
  intro pay refTree ext post
  -- Derive `newNode ≠ treePtr + 8#64` from disjoint `.full` 8-byte ownership
  have hNeEnd :
      (ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
       ptsTo newNode .full (leBytes64 0#64)) ⊢
      (ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
       ptsTo newNode .full (leBytes64 0#64)) ∗ ⌜newNode ≠ treePtr + 8#64⌝ :=
    entails_ptsTo_full_ne (by show 0 < 8; omega) (by show 0 < 8; omega) Entails.rfl fun hne =>
      pure_sepConj_intro_right (Ne.symm hne) Entails.rfl
  ipm enter as [hBeg, hRoot, hSz, hZip, hN0, hN8, hN16, hN24, hNPay, hPairHdr, hPairVal, hAllocPost]
  ipm have [[hRoot2, hN02], pure hNewNeEnd] consuming [hRoot, hN0] by hNeEnd
  ipm exit
  have hRefAllNe : refTree.AllPtrsNe (treePtr + 8#64) :=
    rbPtrTree_allPtrsNe_plug_empty_to_node (treePtr + 8#64) newNode (keyBytes, newVal) zctx
      (htEq ▸ hallNe) hNewNeEnd
  have habs : rbLookupKey keyBytes t.toEntries = none := by
    rw [htEq]
    exact rbPlugZipper_empty_lookup (htEq ▸ hsort) hbnd
  prog_steps_block
  have hBalCall : ext.calls 1 2
      (rbInsertBalV4SpecFam pay (treePtr + 8#64) keyBytes newVal (newNode, zctx)) :=
    Arm64EnvCtx.withCallFam_self _ 1 2 _ (newNode, zctx)
  have hBalPure :
      refTree.rootPtr = refTree.rootPtr ∧
      newNode = newNode ∧
      RbEndNodeWf (treePtr + 8#64) ∧
      (RbPtrTree.empty : RbPtrTree (List (BitVec 8) × V)).isBlackRoot = true ∧
      (RbPtrTree.empty : RbPtrTree (List (BitVec 8) × V)).isBlackRoot = true ∧
      (RbPtrTree.empty : RbPtrTree (List (BitVec 8) × V)).ColorWf ∧
      (RbPtrTree.empty : RbPtrTree (List (BitVec 8) × V)).ColorWf ∧
      (RbPtrTree.empty : RbPtrTree (List (BitVec 8) × V)).blackHeight? = some 0 ∧
      (RbPtrTree.empty : RbPtrTree (List (BitVec 8) × V)).blackHeight? = some 0 ∧
      RbZipperColorWf zctx ∧
      RbZipperBh zctx 0 ∧
      refTree.AllPtrsNe (treePtr + 8#64) :=
    ⟨rfl, rfl, hend, rfl, rfl, trivial, trivial, rfl, rfl, hzCwf, hzBh, hRefAllNe⟩
  -- Unfold `rbInsertBalV4SpecFam` / `V4CallSpec.ofCallSpecExact` for `prog_ext_call!`
  have hBalPre :
      (ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
       RbPtrZipperOwn pay (treePtr + 8#64) newNode zctx ∗
       ptsTo newNode .full (leBytes64 0#64) ∗
       ptsTo (newNode + 8#64) .full (leBytes64 0#64) ∗
       ptsTo (newNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
       ptsToUninit (newNode + 24#64) 1 ∗
       RbNodePay pay newNode (keyBytes, newVal)) ⊢
      (rbInsertBalV4SpecFam pay (treePtr + 8#64) keyBytes newVal (newNode, zctx)).pre
        [.int .w64 refTree.rootPtr, .int .w64 newNode] := by
    dsimp only [rbInsertBalV4SpecFam, V4CallSpec.ofCallSpecExact, rbTreeBalanceCallSpec,
      CallSpec.fn2_void, CallSpec.a64, RbPtrTreeOwn, RbPtrTree.rootPtr]
    refine pure_sepConj_intro_left hBalPure ?_
    sep_perm
  prog_ext_call hBalCall
  · exact Entails.trans (by sep_perm) (sepConj_mono_left _ hBalPre)
  · intro rets
    dsimp only [rbInsertBalV4SpecFam, V4CallSpec.ofCallSpecExact, mkV4GprSpec, rbTreeBalanceCallSpec,
      CallSpec.fn2_void]
    cases rets with
    | cons _ _ =>
      dsimp only [matchGprList]
      refine Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
    | nil =>
      dsimp only [matchGprList]
      prog_steps
      -- Now at Block 26 -> ret [newNode, 1#64]
      have hSzAdd : BitVec.ofNat 64 t.size + 1#64 = BitVec.ofNat 64 refTree.size := by
        have hRefSz : refTree.size = t.size + 1 := by
          rw [htEq]; exact rbInsertAtZipper_size zctx newNode false (keyBytes, newVal)
        rw [hRefSz, ← BitVec.ofNat_add]
      have hRefSzLt : refTree.size < 2 ^ 64 := by
        have hRefSz : refTree.size = t.size + 1 := by
          rw [htEq]; exact rbInsertAtZipper_size zctx newNode false (keyBytes, newVal)
        omega
      rw [hSzAdd]
      ipm enter as [hSzPost, hBal, hRest]
      ipm have [pers hEmp, hBeg2, hPairHdr2, hPairVal2, hAlloc2] from hyp hRest
      ipm have ⟨newTree, [pure hEntriesEq, hTreeNew]⟩ consuming [hBeg2, hSzPost, hBal] by
        (cxxRbPtrTreeAt_of_rbBalPost pay treePtr refTree htreePtr hRefSzLt)
      ipm exit
      dsimp only [post, rbInsertPost]
      refine Entails.trans ?_ (sepExists_intro _ newTree)
      refine Entails.trans ?_ (sepExists_intro _ true)
      have hRefSort : RbEntriesSorted refTree.toEntries :=
        rbInsertAtZipper_sorted (htEq ▸ hsort) hbnd
      have hNewSort : RbPtrTreeSorted newTree :=
        rbPtrTreeSorted_of_toEntries_eq hEntriesEq hRefSort
      have hNewSz : newTree.size = t.size + 1 := by
        rw [size_of_toEntries_eq hEntriesEq, htEq]
        exact rbInsertAtZipper_size zctx newNode false (keyBytes, newVal)
      have hLookupSelf : rbLookupKey keyBytes newTree.toEntries = some (newNode, newVal) := by
        rw [rbLookupKey_of_toEntries_eq keyBytes hEntriesEq]
        exact rbInsertAtZipper_lookup_self (htEq ▸ hsort) hbnd
      have hLookupNe : ∀ q, q ≠ keyBytes →
          rbLookupKey q newTree.toEntries = rbLookupKey q t.toEntries := by
        intro q hne
        rw [rbLookupKey_of_toEntries_eq q hEntriesEq, htEq]
        exact rbInsertAtZipper_lookup_ne zctx newNode false keyBytes q newVal (Ne.symm hne)
      have hContains : ∀ q, rbContainsKey q newTree.toEntries =
          (decide (q = keyBytes) || rbContainsKey q t.toEntries) := by
        intro q
        rw [rbContainsKey_of_toEntries_eq q hEntriesEq, htEq]
        exact rbInsertAtZipper_containsKey (htEq ▸ hsort) hbnd
      simp only [↓reduceIte, true_iff, Bool.true_eq_false, false_implies, forall_const, true_and]
      refine pure_sepConj_intro_left ⟨habs, hNewSort, hNewSz, hLookupSelf, hLookupNe, hContains⟩ ?_
      ipm enter
      ipm frame!

/-- Shared insertion & rebalancing continuation starting at Block 23 for any empty zipper hole
    `zctx` of `t = rbPlugZipper zctx .empty`. -/
private theorem block23_wp {V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ab : AllocaId → BitVec 64}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (hVal : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full valBs ⊢ valRep40 p newVal)
    (zctx : List (RbPtrStep (List (BitVec 8) × V)))
    (htEq : t = rbPlugZipper zctx .empty)
    (htreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hend : RbEndNodeWf (treePtr + 8#64))
    (hsz : t.size + 1 < 2 ^ 64)
    (hkeyWrap : keyDataPtr.toNat + keyBytes.length ≤ 2 ^ 64)
    (hvalLen : valBs.length = 40)
    (hsort : RbPtrTreeSorted t)
    (hbnd : RbZipperBounds zctx keyBytes)
    (hzCwf : RbZipperColorWf zctx)
    (hzBh : RbZipperBh zctx 0)
    (hallNe : t.AllPtrsNe (treePtr + 8#64)) :
    let pay := rbNodePay88 nodeBlock dqBuf valRep40
    let ext := rbInsertExt pl entry nodeBlock dqBuf valRep40 allocPre allocPost
      treePtr keyBytes newVal (rbLookupKey keyBytes t.toEntries = none)
    let post := rbInsertPost nodeBlock dqBuf dqPair valRep40 allocPre allocPost
      treePtr pairPtr keyDataPtr t keyBytes newVal valBs
    (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
     ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
     ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
     RbPtrZipperOwn pay (treePtr + 8#64) 0#64 zctx ∗
     CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
     ptsTo (pairPtr + 16#64) dqPair valBs ∗
     ptsTo keyDataPtr dqBuf keyBytes ∗
     allocPre) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
        post post (fun o _ => onExit o) 23
        [.int .w64 treePtr, .int .w64 pairPtr,
         .int .w64 (rbZipperSlotPtr (treePtr + 8#64) zctx),
         .int .w64 (rbZipperPar (treePtr + 8#64) zctx)] := by
  intro pay ext post
  have habs : rbLookupKey keyBytes t.toEntries = none := by
    rw [htEq]
    exact rbPlugZipper_empty_lookup (htEq ▸ hsort) hbnd
  have hPairHdrEq : CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ⊢
      ⌜pairPtr.toNat + 16 ≤ 2 ^ 64 ∧ keyBytes.length < 2 ^ 64⌝ ∗
      ptsTo pairPtr dqPair (leBytes64 keyDataPtr ++ leBytes64 (BitVec.ofNat 64 keyBytes.length)) := by
    unfold CxxSliceHdrAt
    refine pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp ?_
    have h := ptsTo_append (addr := pairPtr) (dq := dqPair)
      (bs1 := leBytes64 keyDataPtr) (bs2 := leBytes64 (BitVec.ofNat 64 keyBytes.length))
      (by show 8 + 8 ≤ 2 ^ 64; omega)
    have hl : (leBytes64 keyDataPtr).length = 8 := rfl
    rw [hl] at h
    exact Entails.of_eq h.symm
  ipm enter as [hBeg, hRoot, hSz, hZip, hPairHdr, hPairVal, hKeyBuf, hAlloc]
  ipm have [pure hHdrPure, hPairKey16] consuming hPairHdr by hPairHdrEq
  rcases hHdrPure with ⟨hPair16, hKeyLenLt⟩
  ipm have [hVal0, hVal1, hVal2] consuming hPairVal by
    (Entails.of_eq (ptsTo40_split_at16 pairPtr dqPair valBs hvalLen))
  ipm exit
  prog_steps_block
  have hNewCall : ext.calls 0 1 (rbInsertNewV4Spec nodeBlock allocPre allocPost
      (rbLookupKey keyBytes t.toEntries = none)) :=
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 0 1 _)
  prog_ext_call! hNewCall => newNode
  change BitVec 64 at newNode
  ipm enter as [[pure hNewWf, hNewUninit, hNewBlk, hAllocPost], hRest]
  rcases hNewWf with ⟨hNewNe, hNewAlign, hNewWrap⟩
  ipm have [hU0, hU16, hU24, hU25, hU32, hU48, hU64, hU80] consuming hNewUninit by
    (Entails.of_eq (ptsToUninit88_split newNode))
  ipm exit
  have hKey16Len : (leBytes64 keyDataPtr ++ leBytes64 (BitVec.ofNat 64 keyBytes.length)).length = 16 := rfl
  have hVal0Len : (valBs.take 16).length = 16 := by simp [hvalLen]
  have hVal1Len : ((valBs.drop 16).take 16).length = 16 := by simp [hvalLen]
  have hVal2Len : (valBs.drop 32).length = 8 := by simp [hvalLen]
  prog_steps
  -- Normalize decoded/encoded bytes back to original slices and assemble `RbNodePay` + `CxxSliceHdrAt`
  have hEncKey : Val.encodeLE .w128 (Val.decodeLE .w128
      (List.take 16 (List.drop 0 (leBytes64 keyDataPtr ++ leBytes64 (BitVec.ofNat 64 keyBytes.length))))) =
      leBytes64 keyDataPtr ++ leBytes64 (BitVec.ofNat 64 keyBytes.length) := by
    rw [List.drop_zero, List.take_of_length_le (by omega), Val.encodeLE_decodeLE .w128 hKey16Len]
  have hEncV0 : Val.encodeLE .w128 (Val.decodeLE .w128
      (List.take 16 (List.drop 0 (valBs.take 16)))) = valBs.take 16 := by
    rw [List.drop_zero, List.take_of_length_le (by omega), Val.encodeLE_decodeLE .w128 hVal0Len]
  have hEncV1 : Val.encodeLE .w128 (Val.decodeLE .w128
      (List.take 16 (List.drop 0 ((valBs.drop 16).take 16)))) = (valBs.drop 16).take 16 := by
    rw [List.drop_zero, List.take_of_length_le (by omega), Val.encodeLE_decodeLE .w128 hVal1Len]
  have hEncV2 : Val.encodeLE .w64 (Val.decodeLE .w64
      (List.take 8 (List.drop 0 (valBs.drop 32)))) = valBs.drop 32 := by
    rw [List.drop_zero, List.take_of_length_le (by omega), Val.encodeLE_decodeLE .w64 hVal2Len]
  rw [hEncKey, hEncV0, hEncV1, hEncV2]
  have hNewNodeAddrWf : RbNodeAddrWf newNode := ⟨hNewNe, hNewAlign, by show newNode.toNat + 32 ≤ 2 ^ 64; omega⟩
  have hNew32Wrap : (newNode + 32#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hNew48Ne : newNode + 48#64 ≠ 0#64 := by bv_omega
  have hNew48Align : (newNode + 48#64).toNat % 8 = 0 := by bv_omega
  have hNew48Wrap : (newNode + 48#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
  have hNew32Add16 : newNode + 32#64 + 16#64 = newNode + 48#64 := by bv_omega
  have hPackNewPay :
      (ptsToUninit (newNode + 25#64) 7 ∗
       ptsTo (newNode + 32#64) .full (leBytes64 keyDataPtr ++ leBytes64 (BitVec.ofNat 64 keyBytes.length)) ∗
       ptsTo keyDataPtr dqBuf keyBytes ∗
       ptsTo (newNode + 48#64) .full (valBs.take 16) ∗
       ptsTo (newNode + 64#64) .full ((valBs.drop 16).take 16) ∗
       ptsTo (newNode + 80#64) .full (valBs.drop 32) ∗
       nodeBlock newNode 88) ⊢
      RbNodePay pay newNode (keyBytes, newVal) := by
    unfold RbNodePay pay rbNodePay88 rbNodePayWithPad rbSlice88ValPay CxxByteSliceRefAt
    refine pure_sepConj_intro_left hNewNodeAddrWf ?_
    refine pure_sepConj_intro_left hNewWrap ?_
    have hValMerge :
        (ptsTo (newNode + 48#64) .full (valBs.take 16) ∗
         ptsTo (newNode + 64#64) .full ((valBs.drop 16).take 16) ∗
         ptsTo (newNode + 80#64) .full (valBs.drop 32)) ⊢
        valRep40 (newNode + 32#64 + 16#64) newVal := by
      rw [ptsTo40_remerge_at48 newNode valBs hvalLen, hNew32Add16]
      exact hVal (newNode + 48#64) hNew48Ne hNew48Align hNew48Wrap
    have hKeySlice :
        (ptsTo (newNode + 32#64) .full (leBytes64 keyDataPtr ++ leBytes64 (BitVec.ofNat 64 keyBytes.length)) ∗
         ptsTo keyDataPtr dqBuf keyBytes) ⊢
        ∃ₛ dp : BitVec 64,
          CxxSliceHdrAt (newNode + 32#64) .full dp keyBytes.length ∗
          ptsTo dp dqBuf keyBytes ∗ ⌜dp.toNat + keyBytes.length ≤ 2 ^ 64⌝ := by
      refine Entails.trans ?_ (sepExists_intro _ keyDataPtr)
      refine sepConj_mono (ptsTo16_to_cxxSliceHdrAt (newNode + 32#64) .full keyDataPtr keyBytes.length
        hNew32Wrap hKeyLenLt) (pure_sepConj_intro_right hkeyWrap Entails.rfl)
    refine Entails.trans (by sep_perm)
      (sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono hKeySlice hValMerge) Entails.rfl))
  have hPackPair :
      (ptsTo pairPtr dqPair (leBytes64 keyDataPtr ++ leBytes64 (BitVec.ofNat 64 keyBytes.length)) ∗
       ptsTo (pairPtr + 16#64) dqPair (valBs.take 16) ∗
       ptsTo (pairPtr + 32#64) dqPair ((valBs.drop 16).take 16) ∗
       ptsTo (pairPtr + 48#64) dqPair (valBs.drop 32)) ⊢
      CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
      ptsTo (pairPtr + 16#64) dqPair valBs := by
    rw [ptsTo40_split_at16 pairPtr dqPair valBs hvalLen]
    exact sepConj_mono (ptsTo16_to_cxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length hPair16 hKeyLenLt)
      Entails.rfl
  have hSplitNew0 : ptsTo newNode .full (leBytes128 0#128) =
      (ptsTo newNode .full (leBytes64 0#64) ∗ ptsTo (newNode + 8#64) .full (leBytes64 0#64)) :=
    ptsTo_w128_zero_eq_pair64 newNode
  -- Re-bundle `newNode`'s payload & `pairPtr` before writing `[slotPtr] := newNode`
  rw [hSplitNew0]
  ipm enter as [hN64, hN48, hN32, hN80, hN16, [hN0, hN8], pers hEmp1,
    [[[hNBlk, hAllocP], pers hEmp2, [[[[[[[[hBeg2, hRoot2], hSz2], hZip2], hKeyB2], hPK16], hPV0], hPV1], hPV2]],
      hU24_2], hU25_2]
  ipm have hNewPay consuming [hU25_2, hN32, hKeyB2, hN48, hN64, hN80, hNBlk] by hPackNewPay
  ipm have [hPairHdr2, hPairVal2] consuming [hPK16, hPV0, hPV1, hPV2] by hPackPair
  ipm exit
  -- Now link `[slotPtr] := newNode` and update `__begin_node_` by cases on `zctx`!
  cases zctx with
  | nil =>
    subst htEq
    simp only [rbZipperSlotPtr, rbZipperPar, rbPlugZipper, RbPtrTree.rootPtr,
      RbPtrTree.leftmostPtr, RbPtrZipperOwn]
    prog_steps_block
    have hBeqFalse : (newNode == 0#64) = false := beq_false_of_ne hNewNe
    rw [hBeqFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have h25 := block25_wp (onExit := onExit) (pl := pl) (entry := entry) (ab := ab)
      nodeBlock dqBuf dqPair valRep40 allocPre allocPost treePtr pairPtr keyDataPtr newNode
      .empty keyBytes newVal valBs [] rfl htreePtr hend hsz hsort hbnd hzCwf hzBh hallNe
    refine Entails.trans ?_ h25
    dsimp only [rbInsertAtZipper, rbPlugZipper, RbPtrTree.leftmostPtr, RbPtrTree.rootPtr,
      RbPtrZipperOwn, rbZipperPar]
    sep_perm
  | cons step rest =>
    cases step with
    | left p pb pa pr =>
      simp only [rbZipperSlotPtr, RbPtrZipperOwn]
      rw [rbPtrStepOwn_left_eq]
      dsimp only [RbNodeFieldsOwn]
      prog_steps
      -- `[p]` now holds `newNode`! Check whether `RbZipperAllLeft (.left p pb pa pr :: rest)`
      by_cases hall : RbZipperAllLeft (.left p pb pa pr :: rest)
      · have hlmOld : t.leftmostPtr (treePtr + 8#64) = p := by
          rw [htEq]; exact rbZipperAllLeft_leftmostPtr_empty (treePtr + 8#64) _ hall
        rw [hlmOld]
        prog_steps_block
        have hBeqFalse : (newNode == 0#64) = false := beq_false_of_ne hNewNe
        rw [hBeqFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hlmNew : (rbInsertAtZipper (.left p pb pa pr :: rest) newNode false (keyBytes, newVal)).leftmostPtr
            (treePtr + 8#64) = newNode :=
          rbInsertAtZipper_leftmostPtr_allLeft (treePtr + 8#64) newNode false (keyBytes, newVal) hall
        have hRootEq : (rbInsertAtZipper (.left p pb pa pr :: rest) newNode false (keyBytes, newVal)).rootPtr =
            t.rootPtr := by
          rw [htEq]; unfold rbInsertAtZipper
          rw [rbPlugZipper_rootPtr, rbPlugZipper_rootPtr]
          simp [rbZipperRootPtr]
        have h25 := block25_wp (onExit := onExit) (pl := pl) (entry := entry) (ab := ab)
          nodeBlock dqBuf dqPair valRep40 allocPre allocPost treePtr pairPtr keyDataPtr newNode
          t keyBytes newVal valBs (.left p pb pa pr :: rest) htEq htreePtr hend hsz hsort hbnd
          hzCwf hzBh hallNe
        refine Entails.trans ?_ h25
        rw [hlmNew, hRootEq]
        simp only [RbPtrZipperOwn]
        rw [rbPtrStepOwn_left_eq]
        dsimp only [RbNodeFieldsOwn]
        sep_perm
      · -- Not all-left: repack `RbPtrZipperOwn` with `newNode`, focus `[oldBegin] = 0#64`, load 0!
        have hPackZip :
            (ptsTo p .full (leBytes64 newNode) ∗
             ptsTo (p + 8#64) .full (leBytes64 pr.rootPtr) ∗
             ptsTo (p + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) rest)) ∗
             ptsTo (p + 24#64) .full [if pb then 1#8 else 0#8] ∗
             RbNodePay pay p pa ∗
             RbPtrTreeOwn pay p pr ∗
             RbPtrZipperOwn pay (treePtr + 8#64) p rest) ⊢
            RbPtrZipperOwn pay (treePtr + 8#64) newNode (.left p pb pa pr :: rest) := by
          simp only [RbPtrZipperOwn]
          rw [rbPtrStepOwn_left_eq]
          dsimp only [RbNodeFieldsOwn]
          sep_perm
        have hFocus := rbPtrZipperOwn_focus_leftmost_zero pay (treePtr + 8#64) newNode
          (.left p pb pa pr :: rest) hall
        rw [← htEq] at hFocus
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (Entails.trans hPackZip hFocus)) ?_)
        prog_steps_block
        -- Loaded `0#64`, skips Block 24 directly to Block 25!
        have hlmNew : (rbInsertAtZipper (.left p pb pa pr :: rest) newNode false (keyBytes, newVal)).leftmostPtr
            (treePtr + 8#64) = t.leftmostPtr (treePtr + 8#64) := by
          rw [htEq]; exact rbInsertAtZipper_leftmostPtr_not_allLeft (treePtr + 8#64) newNode false
            (keyBytes, newVal) hall
        have hRootEq : (rbInsertAtZipper (.left p pb pa pr :: rest) newNode false (keyBytes, newVal)).rootPtr =
            t.rootPtr := by
          rw [htEq]; unfold rbInsertAtZipper
          rw [rbPlugZipper_rootPtr, rbPlugZipper_rootPtr]
          simp [rbZipperRootPtr]
        have h25 := block25_wp (onExit := onExit) (pl := pl) (entry := entry) (ab := ab)
          nodeBlock dqBuf dqPair valRep40 allocPre allocPost treePtr pairPtr keyDataPtr newNode
          t keyBytes newVal valBs (.left p pb pa pr :: rest) htEq htreePtr hend hsz hsort hbnd
          hzCwf hzBh hallNe
        refine Entails.trans ?_ h25
        rw [hlmNew, hRootEq]
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) -∗
                RbPtrZipperOwn pay (treePtr + 8#64) newNode (.left p pb pa pr :: rest)) ∗
              ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
        sep_perm
    | right p pb pa plSib =>
      simp only [rbZipperSlotPtr, RbPtrZipperOwn]
      rw [rbPtrStepOwn_right_eq]
      dsimp only [RbNodeFieldsOwn]
      prog_steps
      have hnotAll : ¬ RbZipperAllLeft (.right p pb pa plSib :: rest) := fun h => h
      have hPackZip :
          (ptsTo p .full (leBytes64 plSib.rootPtr) ∗
           ptsTo (p + 8#64) .full (leBytes64 newNode) ∗
           ptsTo (p + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) rest)) ∗
           ptsTo (p + 24#64) .full [if pb then 1#8 else 0#8] ∗
           RbNodePay pay p pa ∗
           RbPtrTreeOwn pay p plSib ∗
           RbPtrZipperOwn pay (treePtr + 8#64) p rest) ⊢
          RbPtrZipperOwn pay (treePtr + 8#64) newNode (.right p pb pa plSib :: rest) := by
        simp only [RbPtrZipperOwn]
        rw [rbPtrStepOwn_right_eq]
        dsimp only [RbNodeFieldsOwn]
        sep_perm
      have hFocus := rbPtrZipperOwn_focus_leftmost_zero pay (treePtr + 8#64) newNode
        (.right p pb pa plSib :: rest) hnotAll
      rw [← htEq] at hFocus
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (Entails.trans hPackZip hFocus)) ?_)
      prog_steps_block
      have hlmNew : (rbInsertAtZipper (.right p pb pa plSib :: rest) newNode false (keyBytes, newVal)).leftmostPtr
          (treePtr + 8#64) = t.leftmostPtr (treePtr + 8#64) := by
        rw [htEq]; exact rbInsertAtZipper_leftmostPtr_not_allLeft (treePtr + 8#64) newNode false
          (keyBytes, newVal) hnotAll
      have hRootEq : (rbInsertAtZipper (.right p pb pa plSib :: rest) newNode false (keyBytes, newVal)).rootPtr =
          t.rootPtr := by
        rw [htEq]; unfold rbInsertAtZipper
        rw [rbPlugZipper_rootPtr, rbPlugZipper_rootPtr]
        simp [rbZipperRootPtr]
      have h25 := block25_wp (onExit := onExit) (pl := pl) (entry := entry) (ab := ab)
        nodeBlock dqBuf dqPair valRep40 allocPre allocPost treePtr pairPtr keyDataPtr newNode
        t keyBytes newVal valBs (.right p pb pa plSib :: rest) htEq htreePtr hend hsz hsort hbnd
        hzCwf hzBh hallNe
      refine Entails.trans ?_ h25
      rw [hlmNew, hRootEq]
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64) -∗
              RbPtrZipperOwn pay (treePtr + 8#64) newNode (.right p pb pa plSib :: rest)) ∗
            ptsTo (t.leftmostPtr (treePtr + 8#64)) .full (leBytes64 0#64)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
      sep_perm

/-! ## 4. Inlined Lexicographical Byte-Comparison Loops (`block6_wp` & `block14_wp`) -/

private theorem bv8_ult32_iff (a b : BitVec 8) :
    BitVec.ult (a.zeroExtend 32) (b.zeroExtend 32) = decide (a < b) := by
  by_cases h : a < b
  · have hu : BitVec.ult (a.zeroExtend 32) (b.zeroExtend 32) = true := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
      exact decide_eq_true h
    simp [h, hu]
  · have hu : BitVec.ult (a.zeroExtend 32) (b.zeroExtend 32) = false := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega)]
      exact decide_eq_false h
    simp [h, hu]

private theorem bv8_trunc32_zext64_eq (a : BitVec 8) :
    BitVec.truncate 32 (a.zeroExtend 64) = a.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega)]

private theorem bv64_rem_sub1 {n i : Nat} (hi : i + 1 < n) :
    BitVec.ofNat 64 (n - 1 - i) - 1#64 = BitVec.ofNat 64 (n - 1 - (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  bv_omega

private theorem bv64_rem_beq_zero_iff {n i : Nat} (hlt : n < 2 ^ 64) (hi : i < n) :
    (BitVec.ofNat 64 (n - 1 - i) == 0#64) = decide (n ≤ i + 1) := by
  by_cases h : n ≤ i + 1
  · have hz : n - 1 - i = 0 := by omega
    simp [h, hz]
  · have hnz : BitVec.ofNat 64 (n - 1 - i) ≠ 0#64 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 - i < 2 ^ 64)] at this
      omega
    simp [h, beq_false_of_ne hnz]

private theorem bv64_add_succ (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
  bv_omega

/-- First inlined byte-comparison loop (Blocks `6 → 7 → 8 → 9 → 10`):
    computes `lexLtBytes keyBytes nodeKey`, jumping to Block 2 on `true` and Block 11 on `false`
    while preserving the entire spatial state `P` unchanged. -/
private theorem block6_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {dqA dqB : Dfrac} {keyDataPtr nodeDataPtr : BitVec 64}
    {keyBytes nodeKey : List (BitVec 8)}
    {treePtr pairPtr curPtr keyLenV keyLenM1 keyNonEmpty nodeLenV : BitVec 64}
    {P F1 F2 : SepProp}
    (hPullA : P ⊢ ptsTo keyDataPtr dqA keyBytes ∗ F1)
    (hPullB : P ⊢ ptsTo nodeDataPtr dqB nodeKey ∗ F2)
    (hBackA : ptsTo keyDataPtr dqA keyBytes ∗ F1 ⊢ P)
    (hBackB : ptsTo nodeDataPtr dqB nodeKey ∗ F2 ⊢ P)
    (hLenA : keyBytes.length < 2 ^ 64)
    (hLenB : nodeKey.length < 2 ^ 64)
    (hTrue : lexLtBytes keyBytes nodeKey = true →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post tailPost (fun o _ => onExit o) 2
        [.int .w64 treePtr, .int .w64 pairPtr, .int .w64 curPtr,
         .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty])
    (hFalse : lexLtBytes keyBytes nodeKey = false →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post tailPost (fun o _ => onExit o) 11
        [.int .w64 treePtr, .int .w64 pairPtr, .int .w64 nodeDataPtr, .int .w64 curPtr,
         .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty,
         .int .w64 nodeLenV]) :
    ∀ (rem i : Nat),
      i < keyBytes.length → i < nodeKey.length →
      rem = nodeKey.length - i →
      lexLtBytes keyBytes nodeKey = lexLtBytes (keyBytes.drop i) (nodeKey.drop i) →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post tailPost (fun o _ => onExit o) 6
        [.int .w64 treePtr, .int .w64 pairPtr, .int .w64 nodeDataPtr, .int .w64 curPtr,
         .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty,
         .int .w64 nodeLenV,
         .int .w64 (keyDataPtr + BitVec.ofNat 64 i),
         .int .w64 (BitVec.ofNat 64 (nodeKey.length - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (keyBytes.length - 1 - i)),
         .int .w64 (nodeDataPtr + BitVec.ofNat 64 i)] := by
  intro rem
  induction rem with
  | zero => intro i _ hiB hrem _; omega
  | succ rem ih =>
    intro i hiA hiB hrem hInv
    prog_enter
    prog_pure_n 2
    refine Entails.trans hPullA ?_
    prog_steps_block
    refine Entails.trans hBackA ?_
    refine Entails.trans hPullB ?_
    prog_steps_block
    refine Entails.trans hBackB ?_
    rw [bv8_ult32_iff]
    by_cases hlt : keyBytes[i] < nodeKey[i]
    · simp only [hlt, decide_true, ↓reduceIte]
      exact hTrue (by rw [hInv]; exact lexLtBytes_drop_lt hiA hiB hlt)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [bv8_trunc32_zext64_eq, bv8_trunc32_zext64_eq, bv8_ult32_iff]
      by_cases hgt : nodeKey[i] < keyBytes[i]
      · simp only [hgt, decide_true, ↓reduceIte]
        exact hFalse (by rw [hInv]; exact lexLtBytes_drop_gt hiA hiB hgt)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hEqByte : keyBytes[i] = nodeKey[i] := by bv_omega
        have hInv' : lexLtBytes keyBytes nodeKey =
            lexLtBytes (keyBytes.drop (i + 1)) (nodeKey.drop (i + 1)) := by
          rw [hInv]; exact lexLtBytes_drop_eq hiA hiB hEqByte
        prog_steps_block
        rw [bv64_rem_beq_zero_iff hLenB hiB, bv64_rem_beq_zero_iff hLenA hiA]
        by_cases hEndA : keyBytes.length ≤ i + 1
        · simp only [hEndA, decide_true, ↓reduceIte]
          prog_steps_block
          by_cases hEndB : nodeKey.length ≤ i + 1
          · simp only [hEndB, decide_true, ↓reduceIte]
            have hCmp : lexLtBytes keyBytes nodeKey = false := by
              rw [hInv', lexLtBytes_drop_left_done hEndA]; exact decide_eq_false (by omega)
            exact hFalse hCmp
          · simp only [hEndB, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hCmp : lexLtBytes keyBytes nodeKey = true := by
              rw [hInv', lexLtBytes_drop_left_done hEndA]; exact decide_eq_true (by omega)
            exact hTrue hCmp
        · simp only [hEndA, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          by_cases hEndB : nodeKey.length ≤ i + 1
          · have hZeroB : BitVec.ofNat 64 (nodeKey.length - 1 - i) = 0#64 := by
              have : nodeKey.length - 1 - i = 0 := by omega
              rw [this]
            simp only [hEndB, decide_true, hZeroB, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hCmp : lexLtBytes keyBytes nodeKey = false := by
              rw [hInv', lexLtBytes_drop_right_done hEndB]
            exact hFalse hCmp
          · have hNzB : (BitVec.ofNat 64 (nodeKey.length - 1 - i) != 0#64) = true := by
              rw [bne_iff_ne]
              intro hz
              have := congrArg BitVec.toNat hz
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nodeKey.length - 1 - i < 2 ^ 64)] at this
              omega
            simp only [hNzB, ↓reduceIte]
            rw [bv64_add_succ, bv64_add_succ,
              bv64_rem_sub1 (by omega), bv64_rem_sub1 (by omega)]
            exact ih (i + 1) (by omega) (by omega) (by omega) hInv'

/-- Second inlined byte-comparison loop (Blocks `14 → 15 → 16 → 17 → 18`):
    computes `lexLtBytes nodeKey keyBytes`, jumping to Block 19 on `true` and Block 21 on `false`
    while preserving the entire spatial state `P` unchanged. -/
private theorem block14_wp {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {dqA dqB : Dfrac} {keyDataPtr nodeDataPtr : BitVec 64}
    {keyBytes nodeKey : List (BitVec 8)}
    {treePtr pairPtr curPtr keyLenV keyLenM1 keyNonEmpty : BitVec 64}
    {P F1 F2 : SepProp}
    (hPullA : P ⊢ ptsTo keyDataPtr dqA keyBytes ∗ F1)
    (hPullB : P ⊢ ptsTo nodeDataPtr dqB nodeKey ∗ F2)
    (hBackA : ptsTo keyDataPtr dqA keyBytes ∗ F1 ⊢ P)
    (hBackB : ptsTo nodeDataPtr dqB nodeKey ∗ F2 ⊢ P)
    (hLenA : keyBytes.length < 2 ^ 64)
    (hLenB : nodeKey.length < 2 ^ 64)
    (hTrue : lexLtBytes nodeKey keyBytes = true →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post tailPost (fun o _ => onExit o) 19
        [.int .w64 treePtr, .int .w64 pairPtr, .int .w64 curPtr,
         .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty])
    (hFalse : lexLtBytes nodeKey keyBytes = false →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post tailPost (fun o _ => onExit o) 21
        [.int .w64 curPtr]) :
    ∀ (rem i : Nat),
      i < keyBytes.length → i < nodeKey.length →
      rem = keyBytes.length - i →
      lexLtBytes nodeKey keyBytes = lexLtBytes (nodeKey.drop i) (keyBytes.drop i) →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post tailPost (fun o _ => onExit o) 14
        [.int .w64 treePtr, .int .w64 pairPtr,
         .int .w64 (nodeDataPtr + BitVec.ofNat 64 i), .int .w64 curPtr,
         .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty,
         .int .w64 (BitVec.ofNat 64 (nodeKey.length - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (keyBytes.length - 1 - i)),
         .int .w64 (keyDataPtr + BitVec.ofNat 64 i)] := by
  intro rem
  induction rem with
  | zero => intro i hiA _ hrem _; omega
  | succ rem ih =>
    intro i hiA hiB hrem hInv
    prog_enter
    prog_pure_n 2
    refine Entails.trans hPullB ?_
    prog_steps_block
    refine Entails.trans hBackB ?_
    refine Entails.trans hPullA ?_
    prog_steps_block
    refine Entails.trans hBackA ?_
    rw [bv8_ult32_iff]
    by_cases hlt : nodeKey[i] < keyBytes[i]
    · simp only [hlt, decide_true, ↓reduceIte]
      exact hTrue (by rw [hInv]; exact lexLtBytes_drop_lt hiB hiA hlt)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [bv8_trunc32_zext64_eq, bv8_trunc32_zext64_eq, bv8_ult32_iff]
      by_cases hgt : keyBytes[i] < nodeKey[i]
      · simp only [hgt, decide_true, ↓reduceIte]
        exact hFalse (by rw [hInv]; exact lexLtBytes_drop_gt hiB hiA hgt)
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hEqByte : nodeKey[i] = keyBytes[i] := by bv_omega
        have hInv' : lexLtBytes nodeKey keyBytes =
            lexLtBytes (nodeKey.drop (i + 1)) (keyBytes.drop (i + 1)) := by
          rw [hInv]; exact lexLtBytes_drop_eq hiB hiA hEqByte
        prog_steps_block
        rw [bv64_rem_beq_zero_iff hLenA hiA, bv64_rem_beq_zero_iff hLenB hiB]
        by_cases hEndB : nodeKey.length ≤ i + 1
        · simp only [hEndB, decide_true, ↓reduceIte]
          prog_steps_block
          by_cases hEndA : keyBytes.length ≤ i + 1
          · simp only [hEndA, decide_true, ↓reduceIte]
            have hCmp : lexLtBytes nodeKey keyBytes = false := by
              rw [hInv', lexLtBytes_drop_left_done hEndB]; exact decide_eq_false (by omega)
            exact hFalse hCmp
          · simp only [hEndA, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hCmp : lexLtBytes nodeKey keyBytes = true := by
              rw [hInv', lexLtBytes_drop_left_done hEndB]; exact decide_eq_true (by omega)
            exact hTrue hCmp
        · simp only [hEndB, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          by_cases hEndA : keyBytes.length ≤ i + 1
          · have hZeroA : BitVec.ofNat 64 (keyBytes.length - 1 - i) = 0#64 := by
              have : keyBytes.length - 1 - i = 0 := by omega
              rw [this]
            simp only [hEndA, decide_true, hZeroA, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hCmp : lexLtBytes nodeKey keyBytes = false := by
              rw [hInv', lexLtBytes_drop_right_done hEndA]
            exact hFalse hCmp
          · have hNzA : (BitVec.ofNat 64 (keyBytes.length - 1 - i) != 0#64) = true := by
              rw [bne_iff_ne]
              intro hz
              have := congrArg BitVec.toNat hz
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : keyBytes.length - 1 - i < 2 ^ 64)] at this
              omega
            simp only [hNzA, ↓reduceIte]
            rw [bv64_add_succ, bv64_add_succ,
              bv64_rem_sub1 (by omega), bv64_rem_sub1 (by omega)]
            exact ih (i + 1) (by omega) (by omega) (by omega) hInv'

/-! ## 5. Outer BST Search Loop (`block3_wp`) & Entry (`entry_wp`) -/

private theorem rbZipperColorWf_cons_left {α : Type} {zctx : List (RbPtrStep α)}
    {p : BitVec 64} {b : Bool} {a : α} {l r : RbPtrTree α}
    (hzCwf : RbZipperColorWf zctx)
    (hzCompat : RbZipperCompat zctx b)
    (hSubCwf : (RbPtrTree.node p b a l r).ColorWf) :
    RbZipperColorWf (.left p b a r :: zctx) := by
  rcases hSubCwf with ⟨hred, _, hrCwf⟩
  cases zctx with
  | nil =>
    exact ⟨hzCompat, hrCwf⟩
  | cons s2 rest =>
    refine ⟨hrCwf, fun hb => ⟨(hred hb).2, ?_⟩, hzCwf⟩
    cases hs2 : s2.isBlack
    · exfalso
      have := hzCompat hs2
      dsimp only [RbPtrStep.isBlack] at hb
      rw [hb] at this
      exact Bool.noConfusion this
    · rfl

private theorem rbZipperColorWf_cons_right {α : Type} {zctx : List (RbPtrStep α)}
    {p : BitVec 64} {b : Bool} {a : α} {l r : RbPtrTree α}
    (hzCwf : RbZipperColorWf zctx)
    (hzCompat : RbZipperCompat zctx b)
    (hSubCwf : (RbPtrTree.node p b a l r).ColorWf) :
    RbZipperColorWf (.right p b a l :: zctx) := by
  rcases hSubCwf with ⟨hred, hlCwf, _⟩
  cases zctx with
  | nil =>
    exact ⟨hzCompat, hlCwf⟩
  | cons s2 rest =>
    refine ⟨hlCwf, fun hb => ⟨(hred hb).1, ?_⟩, hzCwf⟩
    cases hs2 : s2.isBlack
    · exfalso
      have := hzCompat hs2
      dsimp only [RbPtrStep.isBlack] at hb
      rw [hb] at this
      exact Bool.noConfusion this
    · rfl

private theorem bv64_ofNat_beq_zero_iff {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact h this
    simp [h, beq_false_of_ne hne]

private theorem entails_ite_true {P Q R : SepProp} {c : Prop} [Decidable c]
    (hc : c) (h : P ⊢ Q) : P ⊢ if c then Q else R := by
  simpa [hc] using h

private theorem entails_ite_false {P Q R : SepProp} {c : Prop} [Decidable c]
    (hc : ¬ c) (h : P ⊢ R) : P ⊢ if c then Q else R := by
  simpa [hc] using h

private theorem bv64_ofNat_sub_one_eq {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  bv_omega

/-- Outer BST descent loop starting at Block 3, proved by structural induction on `sub`. -/
private theorem block3_wp {V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ab : AllocaId → BitVec 64}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (hVal : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full valBs ⊢ valRep40 p newVal)
    (htreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧ treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hend : RbEndNodeWf (treePtr + 8#64))
    (hsz : t.size + 1 < 2 ^ 64)
    (hkeyLenLt : keyBytes.length < 2 ^ 64)
    (hkeyWrap : keyDataPtr.toNat + keyBytes.length ≤ 2 ^ 64)
    (hvalLen : valBs.length = 40)
    (hsort : RbPtrTreeSorted t)
    (hinv : t.RbInv)
    (hallNe : t.AllPtrsNe (treePtr + 8#64)) :
    let pay := rbNodePay88 nodeBlock dqBuf valRep40
    let ext := rbInsertExt pl entry nodeBlock dqBuf valRep40 allocPre allocPost
      treePtr keyBytes newVal (rbLookupKey keyBytes t.toEntries = none)
    let post := rbInsertPost nodeBlock dqBuf dqPair valRep40 allocPre allocPost
      treePtr pairPtr keyDataPtr t keyBytes newVal valBs
    let keyLenV : BitVec 64 := BitVec.ofNat 64 keyBytes.length
    let keyLenM1 : BitVec 64 := keyLenV - 1#64
    let keyNonEmpty : BitVec 64 := if keyBytes.length = 0 then 0#64 else 1#64
    ∀ (sub : RbPtrTree (List (BitVec 8) × V))
      (zctx : List (RbPtrStep (List (BitVec 8) × V))) (bhSub : Nat),
      sub ≠ .empty →
      t = rbPlugZipper zctx sub →
      RbZipperBounds zctx keyBytes →
      sub.ColorWf →
      sub.blackHeight? = some bhSub →
      RbZipperColorWf zctx →
      RbZipperBh zctx bhSub →
      RbZipperCompat zctx sub.isBlackRoot →
      (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
       ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
       ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
       RbPtrZipperOwn pay (treePtr + 8#64) sub.rootPtr zctx ∗
       RbPtrTreeOwn pay (rbZipperPar (treePtr + 8#64) zctx) sub ∗
       CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
       ptsTo (pairPtr + 16#64) dqPair valBs ∗
       ptsTo keyDataPtr dqBuf keyBytes ∗
       allocPre) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post post (fun o _ => onExit o) 3
          [.int .w64 treePtr, .int .w64 pairPtr, .int .w64 sub.rootPtr,
           .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty] := by
  intro pay ext post keyLenV keyLenM1 keyNonEmpty sub
  induction sub with
  | empty => intro _ _ hne; exact absurd rfl hne
  | node curPtr curBlack curKV l r ihl ihr =>
    intro zctx bhSub _ htEq hbnd hSubCwf hSubBh hzCwf hzBh hzCompat
    rcases curKV with ⟨curKey, curVal⟩
    -- Unpack `RbPtrTreeOwn` at `curPtr` and extract `curKeyDataPtr` + `CxxSliceHdrAt` + `ptsTo curKeyDataPtr`
    rw [rbPtrTreeOwn_node_eq]
    dsimp only [RbPtrTree.rootPtr, RbNodeFieldsOwn, RbNodePay, pay, rbNodePay88, rbNodePayWithPad,
      rbSlice88ValPay, CxxByteSliceRefAt, CxxSliceHdrAt]
    ipm enter as [hBeg, hRoot, hSz, hZip,
      [[hCurL, hCurR, hCurP, hCurC, [pure hCurAddrWf, pure hCurWrap, hCurPad,
        [⟨curKeyDataPtr, [[pure hCurHdrPure, hCurKeyPtr, hCurKeyLen], hCurKeyBuf, pure hCurKeyWrap]⟩, hCurVal],
        hCurBlk]], hLeftOwn, hRightOwn],
      hPairHdr, hPairVal, hKeyBuf, hAlloc]
    rcases hCurHdrPure with ⟨hCur32Wrap, hCurKeyLenLt⟩
    have hCur40 : curPtr + 32#64 + 8#64 = curPtr + 40#64 := by bv_omega
    -- Step Block 3: load `curKeyDataPtr` and `curKey.length`
    ipm exit
    -- Note: `curPtr + 32#64 + 8#64` matches `[curPtr + 32 + 8]` directly in Block 3!
    have hPackNode :
        (ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
         ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
         ptsTo curKeyDataPtr dqBuf curKey ∗
         ptsToUninit (curPtr + 25#64) 7 ∗
         valRep40 (curPtr + 32#64 + 16#64) curVal ∗
         nodeBlock curPtr 88) ⊢
        RbNodePay pay curPtr (curKey, curVal) := by
      unfold RbNodePay pay rbNodePay88 rbNodePayWithPad rbSlice88ValPay CxxByteSliceRefAt CxxSliceHdrAt
      refine pure_sepConj_intro_left hCurAddrWf ?_
      refine pure_sepConj_intro_left hCurWrap ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (curPtr + 25#64) 7 ∗
            (((ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
               ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length))) ∗
              ptsTo curKeyDataPtr dqBuf curKey) ∗
             valRep40 (curPtr + 32#64 + 16#64) curVal) ∗
            nodeBlock curPtr 88) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono ?_ Entails.rfl) Entails.rfl)
      refine Entails.trans ?_ (sepExists_intro _ curKeyDataPtr)
      exact sepConj_mono (pure_sepConj_intro_left ⟨hCur32Wrap, hCurKeyLenLt⟩ Entails.rfl)
        (pure_sepConj_intro_right hCurKeyWrap Entails.rfl)
    -- Prepare the Block 2 (go left) and Block 11 (go right or equal) continuations!
    obtain ⟨bhChild, hlBh, hrBh, hBhEq⟩ := rbPtrTree_blackHeight?_node_inv hSubBh
    have hGoLeft : lexLtBytes keyBytes curKey = true →
        (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
         RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx ∗
         ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
         ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
         ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
         ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
         ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
         ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
         ptsTo curKeyDataPtr dqBuf curKey ∗
         ptsToUninit (curPtr + 25#64) 7 ∗
         valRep40 (curPtr + 32#64 + 16#64) curVal ∗
         nodeBlock curPtr 88 ∗
         RbPtrTreeOwn pay curPtr l ∗
         RbPtrTreeOwn pay curPtr r ∗
         CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
         ptsTo (pairPtr + 16#64) dqPair valBs ∗
         ptsTo keyDataPtr dqBuf keyBytes ∗
         allocPre) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post post (fun o _ => onExit o) 2
          [.int .w64 treePtr, .int .w64 pairPtr, .int .w64 curPtr,
           .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty] := by
      intro hLt
      prog_steps_block
      have hzCwfL : RbZipperColorWf (.left curPtr curBlack (curKey, curVal) r :: zctx) :=
        rbZipperColorWf_cons_left hzCwf hzCompat hSubCwf
      have hzBhL : RbZipperBh (.left curPtr curBlack (curKey, curVal) r :: zctx) bhChild :=
        ⟨hrBh, hBhEq ▸ hzBh⟩
      have hbndL : RbZipperBounds (.left curPtr curBlack (curKey, curVal) r :: zctx) keyBytes :=
        ⟨hLt, hbnd⟩
      have htEqL : t = rbPlugZipper (.left curPtr curBlack (curKey, curVal) r :: zctx) l := htEq
      have hPackZipL :
          (ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
           ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
           ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
           ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
           ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
           ptsTo curKeyDataPtr dqBuf curKey ∗
           ptsToUninit (curPtr + 25#64) 7 ∗
           valRep40 (curPtr + 32#64 + 16#64) curVal ∗
           nodeBlock curPtr 88 ∗
           RbPtrTreeOwn pay curPtr r ∗
           RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx) ⊢
          RbPtrZipperOwn pay (treePtr + 8#64) l.rootPtr
            (.left curPtr curBlack (curKey, curVal) r :: zctx) := by
        simp only [RbPtrZipperOwn]
        rw [rbPtrStepOwn_left_eq]
        dsimp only [RbNodeFieldsOwn]
        refine Entails.trans (by sep_perm)
          (sepConj_mono (sepConj_mono (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hPackNode)))) Entails.rfl) Entails.rfl)
      cases l with
      | empty =>
        simp only [RbPtrTree.rootPtr, beq_self_eq_true, ↓reduceIte, RbPtrTreeOwn]
        have hbh0 : bhChild = 0 := by
          simp only [RbPtrTree.blackHeight?, Option.some.injEq] at hlBh; exact hlBh.symm
        subst hbh0
        have h23 := block23_wp (onExit := onExit) (pl := pl) (entry := entry) (ab := ab)
          nodeBlock dqBuf dqPair valRep40 allocPre allocPost treePtr pairPtr keyDataPtr
          t keyBytes newVal valBs hVal (.left curPtr curBlack (curKey, curVal) r :: zctx)
          htEqL htreePtr hend hsz hkeyWrap hvalLen hsort hbndL hzCwfL hzBhL hallNe
        dsimp only [rbZipperSlotPtr, rbZipperPar, RbPtrStep.nodePtr] at h23
        refine Entails.trans ?_ h23
        refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_left _ hPackZipL))))
      | node ln lb la ll lr =>
        -- Extract `ln ≠ 0#64` from `RbPtrTreeOwn`
        rw [rbPtrTreeOwn_node_eq]
        dsimp only [RbPtrTree.rootPtr, RbNodeFieldsOwn, RbNodePay]
        ipm enter as [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
          [[hLL, hLR, hLP, hLC, [pure hLnWf, hLPay]], hLLOwn, hLROwn], h16, h17, h18, h19, h20]
        ipm exit
        have hLnBeq : (ln == 0#64) = false := beq_false_of_ne hLnWf.1
        refine entails_ite_false (by rw [hLnBeq]; decide) ?_
        have hRec := ihl (.left curPtr curBlack (curKey, curVal) r :: zctx) bhChild
          (by simp) htEqL hbndL hSubCwf.2.1 hlBh hzCwfL hzBhL (fun hred => (hSubCwf.1 hred).1)
        dsimp only [RbPtrTree.rootPtr, rbZipperPar, RbPtrStep.nodePtr] at hRec
        refine Entails.trans ?_ hRec
        rw [rbPtrTreeOwn_node_eq]
        dsimp only [RbNodeFieldsOwn, RbNodePay]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine Entails.trans (by sep_perm)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono hPackZipL (sepConj_mono_left _ (sepConj_mono_left _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (pure_sepConj_intro_left hLnWf Entails.rfl)))))))))))
    have hGoRight : lexLtBytes curKey keyBytes = true →
        (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
         RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx ∗
         ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
         ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
         ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
         ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
         ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
         ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
         ptsTo curKeyDataPtr dqBuf curKey ∗
         ptsToUninit (curPtr + 25#64) 7 ∗
         valRep40 (curPtr + 32#64 + 16#64) curVal ∗
         nodeBlock curPtr 88 ∗
         RbPtrTreeOwn pay curPtr l ∗
         RbPtrTreeOwn pay curPtr r ∗
         CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
         ptsTo (pairPtr + 16#64) dqPair valBs ∗
         ptsTo keyDataPtr dqBuf keyBytes ∗
         allocPre) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post post (fun o _ => onExit o) 19
          [.int .w64 treePtr, .int .w64 pairPtr, .int .w64 curPtr,
           .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty] := by
      intro hGt
      prog_steps_block
      have hzCwfR : RbZipperColorWf (.right curPtr curBlack (curKey, curVal) l :: zctx) :=
        rbZipperColorWf_cons_right hzCwf hzCompat hSubCwf
      have hzBhR : RbZipperBh (.right curPtr curBlack (curKey, curVal) l :: zctx) bhChild :=
        ⟨hlBh, hBhEq ▸ hzBh⟩
      have hbndR : RbZipperBounds (.right curPtr curBlack (curKey, curVal) l :: zctx) keyBytes :=
        ⟨hGt, hbnd⟩
      have htEqR : t = rbPlugZipper (.right curPtr curBlack (curKey, curVal) l :: zctx) r := htEq
      have hPackZipR :
          (ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
           ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
           ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
           ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
           ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
           ptsTo curKeyDataPtr dqBuf curKey ∗
           ptsToUninit (curPtr + 25#64) 7 ∗
           valRep40 (curPtr + 32#64 + 16#64) curVal ∗
           nodeBlock curPtr 88 ∗
           RbPtrTreeOwn pay curPtr l ∗
           RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx) ⊢
          RbPtrZipperOwn pay (treePtr + 8#64) r.rootPtr
            (.right curPtr curBlack (curKey, curVal) l :: zctx) := by
        simp only [RbPtrZipperOwn]
        rw [rbPtrStepOwn_right_eq]
        dsimp only [RbNodeFieldsOwn]
        refine Entails.trans (by sep_perm)
          (sepConj_mono (sepConj_mono (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hPackNode)))) Entails.rfl) Entails.rfl)
      cases r with
      | empty =>
        simp only [RbPtrTree.rootPtr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, RbPtrTreeOwn]
        prog_steps_block
        have hbh0 : bhChild = 0 := by
          simp only [RbPtrTree.blackHeight?, Option.some.injEq] at hrBh; exact hrBh.symm
        subst hbh0
        have h23 := block23_wp (onExit := onExit) (pl := pl) (entry := entry) (ab := ab)
          nodeBlock dqBuf dqPair valRep40 allocPre allocPost treePtr pairPtr keyDataPtr
          t keyBytes newVal valBs hVal (.right curPtr curBlack (curKey, curVal) l :: zctx)
          htEqR htreePtr hend hsz hkeyWrap hvalLen hsort hbndR hzCwfR hzBhR hallNe
        dsimp only [rbZipperSlotPtr, rbZipperPar, RbPtrStep.nodePtr] at h23
        refine Entails.trans ?_ h23
        refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_left _ hPackZipR))))
      | node rn rb ra rl rr =>
        rw [rbPtrTreeOwn_node_eq]
        dsimp only [RbPtrTree.rootPtr, RbNodeFieldsOwn, RbNodePay]
        ipm enter as [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
          [[hRL, hRR, hRP, hRC, [pure hRnWf, hRPay]], hRLOwn, hRROwn], h17, h18, h19, h20]
        ipm exit
        have hRnBne : (rn != 0#64) = true := bne_iff_ne.mpr hRnWf.1
        refine entails_ite_true hRnBne ?_
        have hRec := ihr (.right curPtr curBlack (curKey, curVal) l :: zctx) bhChild
          (by simp) htEqR hbndR hSubCwf.2.2 hrBh hzCwfR hzBhR (fun hred => (hSubCwf.1 hred).2)
        dsimp only [RbPtrTree.rootPtr, rbZipperPar, RbPtrStep.nodePtr] at hRec
        refine Entails.trans ?_ hRec
        rw [rbPtrTreeOwn_node_eq]
        dsimp only [RbNodeFieldsOwn, RbNodePay]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine Entails.trans (by sep_perm)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono hPackZipR (sepConj_mono_left _ (sepConj_mono_left _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (pure_sepConj_intro_left hRnWf Entails.rfl)))))))))))
    have hFoundEq : lexLtBytes keyBytes curKey = false → lexLtBytes curKey keyBytes = false →
        (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
         RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx ∗
         ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
         ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
         ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
         ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
         ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
         ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
         ptsTo curKeyDataPtr dqBuf curKey ∗
         ptsToUninit (curPtr + 25#64) 7 ∗
         valRep40 (curPtr + 32#64 + 16#64) curVal ∗
         nodeBlock curPtr 88 ∗
         RbPtrTreeOwn pay curPtr l ∗
         RbPtrTreeOwn pay curPtr r ∗
         CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
         ptsTo (pairPtr + 16#64) dqPair valBs ∗
         ptsTo keyDataPtr dqBuf keyBytes ∗
         allocPre) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post post (fun o _ => onExit o) 21 [.int .w64 curPtr] := by
      intro hNotLt hNotGt
      have hKeyEq : keyBytes = curKey := lexLtBytes_trichotomy hNotLt hNotGt
      prog_steps
      dsimp only [post, rbInsertPost]
      refine Entails.trans ?_ (sepExists_intro _ t)
      refine Entails.trans ?_ (sepExists_intro _ false)
      have hLookup : rbLookupKey keyBytes t.toEntries = some (curPtr, curVal) := by
        rw [htEq, rbPlugZipper_lookup_focus zctx _ keyBytes (htEq ▸ hsort) hbnd, hKeyEq]
        have hSubSort := (rbPlugZipper_sorted_split zctx _ (htEq ▸ hsort)).1
        exact rbLookupKey_node_eq hSubSort
      have hNotNone : rbLookupKey keyBytes t.toEntries ≠ none := by rw [hLookup]; simp
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff, forall_const, false_implies, true_and,
        and_true]
      refine pure_sepConj_intro_left ⟨hNotNone, hsort, curVal, hLookup⟩ ?_
      -- Repack `CxxRbPtrTreeAt pay treePtr t`
      have hPackTree :
          (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
           ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
           ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
           RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx ∗
           ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
           ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
           ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
           ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
           ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
           ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
           ptsTo curKeyDataPtr dqBuf curKey ∗
           ptsToUninit (curPtr + 25#64) 7 ∗
           valRep40 (curPtr + 32#64 + 16#64) curVal ∗
           nodeBlock curPtr 88 ∗
           RbPtrTreeOwn pay curPtr l ∗
           RbPtrTreeOwn pay curPtr r) ⊢
          CxxRbPtrTreeAt pay treePtr t := by
        unfold CxxRbPtrTreeAt CxxRbHeaderAt
        have hTreeOwn :
            (RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx ∗
             ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
             ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
             ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
             ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
             ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
             ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
             ptsTo curKeyDataPtr dqBuf curKey ∗
             ptsToUninit (curPtr + 25#64) 7 ∗
             valRep40 (curPtr + 32#64 + 16#64) curVal ∗
             nodeBlock curPtr 88 ∗
             RbPtrTreeOwn pay curPtr l ∗
             RbPtrTreeOwn pay curPtr r) ⊢
            RbPtrTreeOwn pay (treePtr + 8#64) t := by
          rw [htEq, rbPtrZipperOwn_plug_eq, rbPtrTreeOwn_node_eq]
          dsimp only [RbPtrTree.rootPtr, RbNodeFieldsOwn]
          refine Entails.trans (by sep_perm)
            (sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl hPackNode)))) Entails.rfl))
        refine Entails.trans (by sep_perm)
          (sepConj_mono (pure_sepConj_intro_left ⟨htreePtr.1, htreePtr.2.1, htreePtr.2.2, by omega⟩
            Entails.rfl)
            (pure_sepConj_intro_right ⟨hinv, hend⟩ hTreeOwn))
      refine Entails.trans (by sep_perm) (sepConj_mono hPackTree Entails.rfl)
    -- Continuation for Block 11 (when `lexLtBytes keyBytes curKey = false`)
    have hBlk11 : lexLtBytes keyBytes curKey = false →
        (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
         ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
         ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
         RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx ∗
         ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
         ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
         ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
         ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
         ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
         ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
         ptsTo curKeyDataPtr dqBuf curKey ∗
         ptsToUninit (curPtr + 25#64) 7 ∗
         valRep40 (curPtr + 32#64 + 16#64) curVal ∗
         nodeBlock curPtr 88 ∗
         RbPtrTreeOwn pay curPtr l ∗
         RbPtrTreeOwn pay curPtr r ∗
         CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
         ptsTo (pairPtr + 16#64) dqPair valBs ∗
         ptsTo keyDataPtr dqBuf keyBytes ∗
         allocPre) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } rbTryKeyExtract88Pod40_l2 ab
          post post (fun o _ => onExit o) 11
          [.int .w64 treePtr, .int .w64 pairPtr, .int .w64 curKeyDataPtr, .int .w64 curPtr,
           .int .w64 keyLenV, .int .w64 keyDataPtr, .int .w64 keyLenM1, .int .w64 keyNonEmpty,
           .int .w64 (BitVec.ofNat 64 curKey.length)] := by
      intro hNotLt
      prog_steps_block
      by_cases hKey0 : keyBytes.length = 0
      · have hKeyEq0 : (keyLenV == 0#64) = true := by
          dsimp only [keyLenV]; rw [bv64_ofNat_beq_zero_iff hkeyLenLt]; exact decide_eq_true hKey0
        have hKeyNE0 : keyNonEmpty = 0#64 := by dsimp only [keyNonEmpty]; simp [hKey0]
        refine entails_ite_true hKeyEq0 ?_
        prog_steps_block
        refine entails_ite_true (by rw [hKeyNE0]; decide) ?_
        have hNotGt : lexLtBytes curKey keyBytes = false := by
          have hkNil : keyBytes = [] := List.eq_nil_of_length_eq_zero hKey0
          rw [hkNil]; exact lexLtBytes_nil_right curKey
        exact hFoundEq hNotLt hNotGt
      · have hKeyEq0 : (keyLenV == 0#64) = false := by
          dsimp only [keyLenV]; rw [bv64_ofNat_beq_zero_iff hkeyLenLt]; exact decide_eq_false hKey0
        have hKeyNE1 : keyNonEmpty = 1#64 := by dsimp only [keyNonEmpty]; simp [hKey0]
        refine entails_ite_false (by rw [hKeyEq0]; decide) ?_
        prog_steps_block
        by_cases hCur0 : curKey.length = 0
        · have hCurEq0 : (BitVec.ofNat 64 curKey.length == 0#64) = true := by
            rw [bv64_ofNat_beq_zero_iff hCurKeyLenLt]; exact decide_eq_true hCur0
          refine entails_ite_true hCurEq0 ?_
          prog_steps_block
          refine entails_ite_false (by rw [hKeyNE1]; decide) ?_
          have hGt : lexLtBytes curKey keyBytes = true := by
            have hcNil : curKey = [] := List.eq_nil_of_length_eq_zero hCur0
            rw [hcNil, lexLtBytes_nil_left]; exact decide_eq_true (by omega)
          exact hGoRight hGt
        · have hCurEq0 : (BitVec.ofNat 64 curKey.length == 0#64) = false := by
            rw [bv64_ofNat_beq_zero_iff hCurKeyLenLt]; exact decide_eq_false hCur0
          refine entails_ite_false (by rw [hCurEq0]; decide) ?_
          prog_steps_block
          have hB14 := block14_wp (onExit := onExit) (ext := ext) (ab := ab)
            (post := post) (tailPost := post)
            (dqA := dqBuf) (dqB := dqBuf) (keyDataPtr := keyDataPtr) (nodeDataPtr := curKeyDataPtr)
            (keyBytes := keyBytes) (nodeKey := curKey)
            (treePtr := treePtr) (pairPtr := pairPtr) (curPtr := curPtr)
            (keyLenV := keyLenV) (keyLenM1 := keyLenM1) (keyNonEmpty := keyNonEmpty)
            (hPullA := by sep_perm) (hPullB := by sep_perm)
            (hBackA := by sep_perm) (hBackB := by sep_perm)
            hkeyLenLt hCurKeyLenLt hGoRight (hFoundEq hNotLt)
            keyBytes.length 0 (by omega) (by omega) (by omega) (by simp)
          have hNodeM1 : BitVec.ofNat 64 curKey.length - 1#64 = BitVec.ofNat 64 (curKey.length - 1 - 0) :=
            bv64_ofNat_sub_one_eq (by omega) hCurKeyLenLt
          have hKeyM1Eq : keyLenM1 = BitVec.ofNat 64 (keyBytes.length - 1 - 0) :=
            bv64_ofNat_sub_one_eq (by omega) hkeyLenLt
          have hAdd0A : keyDataPtr + BitVec.ofNat 64 0 = keyDataPtr := by bv_omega
          have hAdd0B : curKeyDataPtr + BitVec.ofNat 64 0 = curKeyDataPtr := by bv_omega
          rw [hAdd0A, hAdd0B, ← hNodeM1, ← hKeyM1Eq] at hB14
          exact hB14
    -- Now step Block 3 -> Block 4 -> Block 5 -> Block 6 (or Block 10)
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (by
      dsimp only [RbPtrTree.rootPtr, CxxSliceHdrAt]
      sep_perm :
      _ ⊢ ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
          ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
          ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
          RbPtrZipperOwn pay (treePtr + 8#64) curPtr zctx ∗
          ptsTo curPtr .full (leBytes64 l.rootPtr) ∗
          ptsTo (curPtr + 8#64) .full (leBytes64 r.rootPtr) ∗
          ptsTo (curPtr + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
          ptsTo (curPtr + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
          ptsTo (curPtr + 32#64) .full (leBytes64 curKeyDataPtr) ∗
          ptsTo (curPtr + 32#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
          ptsTo curKeyDataPtr dqBuf curKey ∗
          ptsToUninit (curPtr + 25#64) 7 ∗
          valRep40 (curPtr + 32#64 + 16#64) curVal ∗
          nodeBlock curPtr 88 ∗
          RbPtrTreeOwn pay curPtr l ∗
          RbPtrTreeOwn pay curPtr r ∗
          CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
          ptsTo (pairPtr + 16#64) dqPair valBs ∗
          ptsTo keyDataPtr dqBuf keyBytes ∗
          allocPre) ?_
    prog_steps_block
    by_cases hKey0 : keyBytes.length = 0
    · have hKeyEq0 : (keyLenV == 0#64) = true := by
        dsimp only [keyLenV]; rw [bv64_ofNat_beq_zero_iff hkeyLenLt]; exact decide_eq_true hKey0
      refine entails_ite_true hKeyEq0 ?_
      prog_steps_block
      by_cases hCur0 : curKey.length = 0
      · have hCurEq0 : (BitVec.ofNat 64 curKey.length == 0#64) = true := by
          rw [bv64_ofNat_beq_zero_iff hCurKeyLenLt]; exact decide_eq_true hCur0
        refine entails_ite_false (by rw [hCurEq0]; decide) ?_
        have hNotLt : lexLtBytes keyBytes curKey = false := by
          have hkNil : keyBytes = [] := List.eq_nil_of_length_eq_zero hKey0
          have hcNil : curKey = [] := List.eq_nil_of_length_eq_zero hCur0
          rw [hkNil, hcNil]; rfl
        exact hBlk11 hNotLt
      · have hCurEq0 : (BitVec.ofNat 64 curKey.length == 0#64) = false := by
          rw [bv64_ofNat_beq_zero_iff hCurKeyLenLt]; exact decide_eq_false hCur0
        refine entails_ite_true (by rw [hCurEq0]; decide) ?_
        have hLt : lexLtBytes keyBytes curKey = true := by
          have hkNil : keyBytes = [] := List.eq_nil_of_length_eq_zero hKey0
          rw [hkNil, lexLtBytes_nil_left]; exact decide_eq_true (by omega)
        exact hGoLeft hLt
    · have hKeyEq0 : (keyLenV == 0#64) = false := by
        dsimp only [keyLenV]; rw [bv64_ofNat_beq_zero_iff hkeyLenLt]; exact decide_eq_false hKey0
      refine entails_ite_false (by rw [hKeyEq0]; decide) ?_
      prog_steps_block
      by_cases hCur0 : curKey.length = 0
      · have hCurEq0 : (BitVec.ofNat 64 curKey.length == 0#64) = true := by
          rw [bv64_ofNat_beq_zero_iff hCurKeyLenLt]; exact decide_eq_true hCur0
        refine entails_ite_true hCurEq0 ?_
        prog_steps_block
        refine entails_ite_false (by rw [hCurEq0]; decide) ?_
        have hNotLt : lexLtBytes keyBytes curKey = false := by
          have hcNil : curKey = [] := List.eq_nil_of_length_eq_zero hCur0
          rw [hcNil]; exact lexLtBytes_nil_right keyBytes
        exact hBlk11 hNotLt
      · have hCurEq0 : (BitVec.ofNat 64 curKey.length == 0#64) = false := by
          rw [bv64_ofNat_beq_zero_iff hCurKeyLenLt]; exact decide_eq_false hCur0
        refine entails_ite_false (by rw [hCurEq0]; decide) ?_
        prog_steps_block
        have hB6 := block6_wp (onExit := onExit) (ext := ext) (ab := ab)
          (post := post) (tailPost := post)
          (dqA := dqBuf) (dqB := dqBuf) (keyDataPtr := keyDataPtr) (nodeDataPtr := curKeyDataPtr)
          (keyBytes := keyBytes) (nodeKey := curKey)
          (treePtr := treePtr) (pairPtr := pairPtr) (curPtr := curPtr)
          (keyLenV := keyLenV) (keyLenM1 := keyLenM1) (keyNonEmpty := keyNonEmpty)
          (nodeLenV := BitVec.ofNat 64 curKey.length)
          (hPullA := by sep_perm) (hPullB := by sep_perm)
          (hBackA := by sep_perm) (hBackB := by sep_perm)
          hkeyLenLt hCurKeyLenLt hGoLeft hBlk11
          curKey.length 0 (by omega) (by omega) (by omega) (by simp)
        have hNodeM1 : BitVec.ofNat 64 curKey.length - 1#64 = BitVec.ofNat 64 (curKey.length - 1 - 0) :=
          bv64_ofNat_sub_one_eq (by omega) hCurKeyLenLt
        have hKeyM1Eq : keyLenM1 = BitVec.ofNat 64 (keyBytes.length - 1 - 0) :=
          bv64_ofNat_sub_one_eq (by omega) hkeyLenLt
        have hAdd0A : keyDataPtr + BitVec.ofNat 64 0 = keyDataPtr := by bv_omega
        have hAdd0B : curKeyDataPtr + BitVec.ofNat 64 0 = curKeyDataPtr := by bv_omega
        rw [hAdd0A, hAdd0B, ← hNodeM1, ← hKeyM1Eq] at hB6
        exact hB6

/-- Top-level `wpProgCall` proof for `rbTryKeyExtract88Pod40_l2` (Blocks 0, 1, 22 -> `block23_wp` / `block3_wp`). -/
private theorem rbTryKeyExtract88Pod40_wp {V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (hVal : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full valBs ⊢ valRep40 p newVal)
    (a0 a2 : BitVec 64)
    (hsort : RbPtrTreeSorted t)
    (hsz : t.size + 1 < 2 ^ 64)
    (hkeyWrap : keyDataPtr.toNat + keyBytes.length ≤ 2 ^ 64)
    (hvalLen : valBs.length = 40) :
    let pay := rbNodePay88 nodeBlock dqBuf valRep40
    let ext := rbInsertExt pl entry nodeBlock dqBuf valRep40 allocPre allocPost
      treePtr keyBytes newVal (rbLookupKey keyBytes t.toEntries = none)
    let post := rbInsertPost nodeBlock dqBuf dqPair valRep40 allocPre allocPost
      treePtr pairPtr keyDataPtr t keyBytes newVal valBs
    (CxxRbPtrTreeAt pay treePtr t ∗
     CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
     ptsTo (pairPtr + 16#64) dqPair valBs ∗
     ptsTo keyDataPtr dqBuf keyBytes ∗
     allocPre) ⊢
      wpProgCall arm64V4Arch .erased rbInsertProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 2 0
        [.int .w64 a0, .int .w64 treePtr, .int .w64 a2, .int .w64 pairPtr] post := by
  intro pay ext post
  prog_inline
  intro ab _
  ipm enter as [hTree, hPairHdr, hPairVal, hKeyBuf, hAlloc]
  ipm have [pure hTreePure, hBeg, hRoot, hSz, hTreeOwn] consuming hTree by
    (cxxRbPtrTreeAt_split pay treePtr t)
  rcases hTreePure with ⟨htNe, htAlign, htWrap, _, hInv, hend, hallNe⟩
  ipm exit
  prog_steps_block
  cases t with
  | empty =>
    simp only [RbPtrTree.rootPtr, beq_self_eq_true, ↓reduceIte, RbPtrTreeOwn]
    prog_steps_block
    have h23 := block23_wp (onExit := onExit) (pl := pl) (entry := entry) (ab := ab)
      nodeBlock dqBuf dqPair valRep40 allocPre allocPost treePtr pairPtr keyDataPtr
      .empty keyBytes newVal valBs hVal [] rfl ⟨htNe, htAlign, htWrap⟩ hend hsz hkeyWrap hvalLen
      hsort trivial trivial trivial hallNe
    dsimp only [rbZipperSlotPtr, rbZipperPar, RbPtrZipperOwn, RbPtrTree.rootPtr] at h23
    refine Entails.trans ?_ h23
    sep_perm
  | node rootPtr rootBlack rootKV rl rr =>
    rw [rbPtrTreeOwn_node_eq]
    dsimp only [RbPtrTree.rootPtr, RbNodeFieldsOwn, RbNodePay]
    ipm enter as [pers hEmp,
      [[[[[[hPairHdr, hPairVal], hKeyBuf], hAlloc], hBeg], hRoot], hSz],
      [[hRL, hRR, hRP, hRC, [pure hRootWf, hRPay]], hRLOwn, hRROwn]]
    ipm ctx unfold [CxxSliceHdrAt]
    ipm have [pure hHdrPure, hPKPtr, hPKLen] from hyp hPairHdr
    rcases hHdrPure with ⟨hPair16, hKeyLenLt⟩
    ipm exit
    have hRootBeq : (rootPtr == 0#64) = false := beq_false_of_ne hRootWf.1
    refine entails_ite_false (by rw [hRootBeq]; decide) ?_
    prog_steps_block
    -- Normalize `cset w11, hs` (`¬ BitVec.ult (ofNat 64 keyBytes.length) 1#64`)
    have hCset : BitVec.zeroExtend 64
        (if BitVec.ult (BitVec.ofNat 64 keyBytes.length) 1#64 = true then 0#32 else 1#32) =
        if keyBytes.length = 0 then 0#64 else 1#64 := by
      by_cases h0 : keyBytes.length = 0
      · rw [h0]; decide
      · have hult : BitVec.ult (BitVec.ofNat 64 keyBytes.length) 1#64 = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKeyLenLt, decide_eq_false_iff_not]
          omega
        simp [h0, hult]
    rw [hCset]
    obtain ⟨hBlackRoot, hCwf, hBhSome⟩ := hInv
    obtain ⟨bhRoot, hBhRoot⟩ := Option.isSome_iff_exists.mp hBhSome
    have hB3 := block3_wp (onExit := onExit) (pl := pl) (entry := entry) (ab := ab)
      nodeBlock dqBuf dqPair valRep40 allocPre allocPost treePtr pairPtr keyDataPtr
      (.node rootPtr rootBlack rootKV rl rr) keyBytes newVal valBs hVal
      ⟨htNe, htAlign, htWrap⟩ hend hsz hKeyLenLt hkeyWrap hvalLen hsort
      ⟨hBlackRoot, hCwf, hBhSome⟩ hallNe
      (.node rootPtr rootBlack rootKV rl rr) [] bhRoot (by simp) rfl trivial
      hCwf hBhRoot trivial trivial hBlackRoot
    dsimp only [RbPtrTree.rootPtr, RbPtrZipperOwn, rbZipperPar] at hB3
    refine Entails.trans ?_ hB3
    rw [rbPtrTreeOwn_node_eq]
    dsimp only [RbNodeFieldsOwn, RbNodePay, CxxSliceHdrAt, RbPtrTree.rootPtr]
    ipm enter
    ipm frame!

/-! ## 6. Machine-Code Linking & Public Exports -/

private theorem rbInsertExt_sound {V : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {entry : BitVec 64}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr : BitVec 64) (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (newStack : Nat)
    (hNew : rbLookupKey keyBytes t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNode88CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr rbTreeBalanceAfterInsertSym)
        (rbTreeBalanceCallSpec (rbNodePay88 nodeBlock dqBuf valRep40)
          (treePtr + 8#64) xPtr (keyBytes, newVal) .empty .empty zctx 0)) :
    Arm64ExtSound onExit ctx
      (rbInsertExt pl entry nodeBlock dqBuf valRep40 allocPre allocPost
        treePtr keyBytes newVal (rbLookupKey keyBytes t.toEntries = none))
      (rbInsertStackOf newStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (rbInsertSymAddr pl entry) rbTryKeyExtract88Pod40_ccTable)
      (rbInsertStackOf newStack) .sysv :=
    arm64ExtSound_empty (rbInsertSymAddr pl entry) rbTryKeyExtract88Pod40_ccTable
      (rbInsertStackOf newStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (rbInsertNewV4Spec nodeBlock allocPre allocPost
          (rbLookupKey keyBytes t.toEntries = none))) := by
    by_cases hAbs : rbLookupKey keyBytes t.toEntries = none
    · have hNewOk : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
          (rbTreeNewNode88CallSpec nodeBlock allocPre allocPost newStack).toAbiSpec .sysv :=
        abiCallOk_of_fnSpecAt (hNew hAbs)
      refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hNewOk
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, rbInsertNewV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, rbTreeNewNode88CallSpec, CallSpec.toAbiSpec, CallSpec.fn1,
          CallSpec.a64]
        rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
        dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList,
          CallSpec.listGetD, AbiVal.as64]
        exact pure_sepConj_elim_left fun ⟨_, hsz⟩ => pure_sepConj_intro_left hsz Entails.rfl
      · intro _ rb' _
        dsimp only [V4CallSpec.toCallSpec, rbInsertNewV4Spec, mkV4GprSpec, CallSig.c,
          CallSig.readArgs, CallSig.readRets, rbTreeNewNode88CallSpec, CallSpec.toAbiSpec,
          CallSpec.fn1, CallSpec.a64]
        rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
        dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList,
          CallSpec.listGetD, AbiVal.as64]
        exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, rbInsertNewV4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hAbs', _⟩
      exact (hAbs hAbs').elim
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := rbInsertNewV4Spec nodeBlock allocPre allocPost
      (rbLookupKey keyBytes t.toEntries = none))
    rbInsert_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  exact arm64ExtSound_withCallFam_callSpec h1 (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 0)
    (sn := fun _ => 0)
    (specFam := fun (xz : BitVec 64 × List (RbPtrStep (List (BitVec 8) × V))) =>
      rbTreeBalanceCallSpec (rbNodePay88 nodeBlock dqBuf valRep40)
        (treePtr + 8#64) xz.1 (keyBytes, newVal) .empty .empty xz.2 0)
    rbInsert_cc2 (fun _ => rfl) (fun _ => Nat.le_refl 0)
    (fun xz => hBal xz.1 xz.2)

private theorem rbInsert_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (envCtx : Arm64EnvCtx) (newStack : Nat)
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ RbTryKeyExtract88Pod40LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      rbTryKeyExtract88Pod40_ccTable.lookup cId = some c →
      callConvToCallSig? c (rbInsertStackOf newStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit
        (rbInsertSymAddr (pullPlacement0 pl (rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id real.id)
          (rbTreeBalanceSymMap balSym)) (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 4 2 0 0 false) (64 + newStack) .sysv
      rbTryKeyExtract88Pod40_l2 := by
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id real.id
  let symMap := rbTreeBalanceSymMap balSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded rbTryKeyExtract88Pod40CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_rbTryKeyExtract88Pod40_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded rbTryKeyExtract88Pod40CanonAtom pl' :=
    Entails.trans hVenLive (rbTryKeyExtract88Pod40LiveVeneers_transport hMatch)
  have hStackLe : ∀ d ∈ rbTryKeyExtract88Pod40_hints.callees,
      rbInsertStackOf newStack d.sym ≤ newStack := by
    intro d hd
    simp only [rbTryKeyExtract88Pod40_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have hLowerWith := rbTryKeyExtract88Pod40_lowerSoundWith onExit pl' ctx envCtx
    newStack (fun d => rbInsertStackOf newStack d.sym) hCode' hVen' hStackLe
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [rbTryKeyExtract88Pod40_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hTarget : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl'.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl'.symAddr "_Znwm"
          exact BitVec.add_zero _
        rw [hTarget]
        simpa [pl', idMap, symMap, rbInsertSymAddr] using
          hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall
      · refine ⟨?_, ?_⟩
        · change pl'.undefWeak rbTreeBalanceAfterInsertSym = false
          dsimp only [pl', pullPlacement0, symMap, rbTreeBalanceSymMap]
          simpa using hBalDef
        · have hTarget : pl'.resolveTarget
              (.sym "_ZNSt3__127__tree_balance_after_insertB9nqn220108IPNS_16__tree_node_baseIPvEEEEvT_S5_" true) 0 =
              pl'.symAddr rbTreeBalanceAfterInsertSym := by
            change pl'.symAddr rbTreeBalanceAfterInsertSym + 0#64 =
              pl'.symAddr rbTreeBalanceAfterInsertSym
            exact BitVec.add_zero _
          rw [hTarget]
          simpa [pl', idMap, symMap, rbInsertSymAddr] using
            hEnvCalls 1 2 calleeCc sig spec hCc hSig hCall)
  have hEntry : pl'.atomAddr rbTryKeyExtract88Pod40CanonAtom.id = pl.atomAddr real.id := by
    dsimp only [pl', pullPlacement0, idMap, rbTryKeyExtract88Pod40CanonAtom]
    simp [rbTreeIdMap1, canonRbTryKeyExtract88Pod40Id]
  rw [hEntry] at hLowerWith
  have hFrameEq : rbTryKeyExtract88Pod40_hints.frameSize + newStack = 64 + newStack := rfl
  rw [hFrameEq] at hLowerWith
  exact hLowerWith.forget

public section

/-- Placement-generic `AbiCallOk` for LLVM 22 `libc++` 88-byte `std::map<ByteSlice, Pod40>`
    `std::__1::__try_key_extraction_impl` matching `rbTryKeyExtract88Pod40CanonAtom` with
    live-site veneers (`0x11c`, `0x160`). -/
theorem libcxx_rbTree_tryKeyExtract88Pod40_liveVeneers_abi_ok {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (newStack : Nat)
    (hVal : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full valBs ⊢ valRep40 p newVal)
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract88Pod40LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey keyBytes t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNode88CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay88 nodeBlock dqBuf valRep40)
          (treePtr + 8#64) xPtr (keyBytes, newVal) .empty .empty zctx 0)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract88Pod40Spec nodeBlock dqBuf dqPair valRep40 allocPre allocPost
        treePtr pairPtr keyDataPtr t keyBytes newVal valBs newStack) .sysv := by
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id real.id
  let symMap := rbTreeBalanceSymMap balSym
  let pl' := pullPlacement0 pl idMap symMap
  have hNewSym : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap, rbTreeBalanceAfterInsertSym]
  have hBalSym : pl'.symAddr rbTreeBalanceAfterInsertSym = pl.symAddr balSym := by
    simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap]
  let ext := rbInsertExt pl' (pl.atomAddr real.id) nodeBlock dqBuf valRep40 allocPre allocPost
    treePtr keyBytes newVal (rbLookupKey keyBytes t.toEntries = none)
  have hExtSound : Arm64ExtSound onExit ctx ext (rbInsertStackOf newStack) .sysv :=
    rbInsertExt_sound nodeBlock dqBuf valRep40 allocPre allocPost treePtr t keyBytes newVal newStack
      (fun hAbs => by rw [hNewSym]; exact hNew hAbs)
      (fun xPtr zctx => by rw [hBalSym]; exact hBal xPtr zctx)
  have hLinked : Arm64ProgLinked onExit ctx rbInsertProg ext (rbInsertStackOf newStack) .sysv :=
    (arm64ProgLinked_empty hExtSound).add (sym := 2)
      (mf := { fn := rbTryKeyExtract88Pod40_l2, cc := 0 }) rbInsert_cc0
      (fun envCtx _ _ _ hCalls =>
        arm64NoTpidr_to_with (rbInsert_lower_liveVeneers (onExit := onExit) (pl := pl) (ctx := ctx)
          envCtx newStack hMatch hCode hVen hBalDef hCalls))
  refine abiCallOk_of_wpProgCall_gpr (P := rbInsertProg) (ext := ext) (tp := 0#64)
    (stackOf := rbInsertStackOf newStack) (sym := 2) (ccId := 0) (nArgs := 4) (nRets := 2)
    hLinked rbInsert_cc0 (Nat.le_refl _)
    (fun xs =>
      match xs with
      | [_, a1, _, a3] =>
        ⌜a1 = treePtr ∧ a3 = pairPtr ∧
          RbPtrTreeSorted t ∧
          t.size + 1 < 2 ^ 64 ∧
          keyDataPtr.toNat + keyBytes.length ≤ 2 ^ 64 ∧
          valBs.length = 40⌝ ∗
        CxxRbPtrTreeAt (rbNodePay88 nodeBlock dqBuf valRep40) treePtr t ∗
        CxxSliceHdrAt pairPtr dqPair keyDataPtr keyBytes.length ∗
        ptsTo (pairPtr + 16#64) dqPair valBs ∗
        ptsTo keyDataPtr dqBuf keyBytes ∗
        allocPre
      | _ => ⌜False⌝)
    (fun _ rs =>
      rbInsertPost nodeBlock dqBuf dqPair valRep40 allocPre allocPost
        treePtr pairPtr keyDataPtr t keyBytes newVal valBs (rs.map (Val.int .w64)))
    (fun rb => by
      dsimp only [rbTryKeyExtract88Pod40Spec, rbTryKeyExtract88Pod40CallSpec, CallSpec.toAbiSpec,
        CallSpec.fn4_pair, CallSig.c, CallSig.readArgs, CallSpec.a64, aapcs64GprVals, RegLoc.gprs,
        RegLoc.read, List.map]
      exact Entails.rfl)
    (fun _ rb' => by
      dsimp only [rbTryKeyExtract88Pod40Spec, rbTryKeyExtract88Pod40CallSpec, CallSpec.toAbiSpec,
        CallSpec.fn4_pair, CallSig.c, CallSig.readRets, CallSpec.a64, aapcs64GprVals, RegLoc.gprs,
        RegLoc.read, List.map, rbInsertPost]
      exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [a0, a1, a2, a3], _ =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_elim_left fun ⟨ha1, ha3, hsort, hsz, hkeyWrap, hvalLen⟩ => ?_
        subst a1; subst a3
        have hWp := rbTryKeyExtract88Pod40_wp (onExit := onExit) (pl := pl')
          (entry := pl.atomAddr real.id) nodeBlock dqBuf dqPair valRep40 allocPre allocPost
          treePtr pairPtr keyDataPtr t keyBytes newVal valBs hVal a0 a2 hsort hsz hkeyWrap hvalLen
        refine Entails.trans hWp (wpProgCall_mono_sep fun rets => ?_)
        dsimp only [rbInsertPost]
        cases rets with
        | nil => exact pure_elim False.elim
        | cons v0 rest =>
          cases v0 with
          | int w0 r0 =>
            cases w0 <;> try exact pure_elim False.elim
            cases rest with
            | nil => exact pure_elim False.elim
            | cons v1 rest2 =>
              cases v1 with
              | int w1 r1 =>
                cases w1 <;> try exact pure_elim False.elim
                cases rest2 with
                | nil => exact Entails.rfl
                | cons _ _ => exact pure_elim False.elim
              | _ => exact pure_elim False.elim
          | _ => exact pure_elim False.elim)

/-- Placement-generic `FnSpecAt` for LLVM 22 `libc++` 88-byte `std::map<ByteSlice, Pod40>`
    `std::__1::__try_key_extraction_impl` with live-site veneers (`0x11c`, `0x160`). -/
theorem libcxx_rbTree_tryKeyExtract88Pod40_liveVeneers_fnSpecAt {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (newStack : Nat)
    (hVal : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full valBs ⊢ valRep40 p newVal)
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract88Pod40LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey keyBytes t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNode88CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay88 nodeBlock dqBuf valRep40)
          (treePtr + 8#64) xPtr (keyBytes, newVal) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract88Pod40CallSpec nodeBlock dqBuf dqPair valRep40 allocPre allocPost
        treePtr pairPtr keyDataPtr t keyBytes newVal valBs newStack) :=
  fnSpecAt_of_abiCallOk
    (libcxx_rbTree_tryKeyExtract88Pod40_liveVeneers_abi_ok nodeBlock dqBuf dqPair valRep40
      allocPre allocPost treePtr pairPtr keyDataPtr t keyBytes newVal valBs newStack hVal
      hMatch hCode hVen hBalDef hNew hBal)

/-- Placement-generic `AbiCallOk` for LLVM 22 `libc++` 88-byte `std::map<ByteSlice, Pod40>`
    `std::__1::__try_key_extraction_impl` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_tryKeyExtract88Pod40_abi_ok {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (newStack : Nat)
    (hVal : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full valBs ⊢ valRep40 p newVal)
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey keyBytes t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNode88CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay88 nodeBlock dqBuf valRep40)
          (treePtr + 8#64) xPtr (keyBytes, newVal) .empty .empty zctx 0)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract88Pod40Spec nodeBlock dqBuf dqPair valRep40 allocPre allocPost
        treePtr pairPtr keyDataPtr t keyBytes newVal valBs newStack) .sysv :=
  libcxx_rbTree_tryKeyExtract88Pod40_liveVeneers_abi_ok nodeBlock dqBuf dqPair valRep40
    allocPre allocPost treePtr pairPtr keyDataPtr t keyBytes newVal valBs newStack hVal
    hMatch hCode (Entails.trans hVen rbTryKeyExtract88Pod40LiveVeneersLoaded_of_atomVeneersLoaded)
    hBalDef hNew hBal

/-- Placement-generic `FnSpecAt` for LLVM 22 `libc++` 88-byte `std::map<ByteSlice, Pod40>`
    `std::__1::__try_key_extraction_impl` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_tryKeyExtract88Pod40_fnSpecAt {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (valRep40 : BitVec 64 → V → SepProp)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V))
    (keyBytes : List (BitVec 8)) (newVal : V) (valBs : List (BitVec 8))
    (newStack : Nat)
    (hVal : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 40 ≤ 2 ^ 64 →
      ptsTo p .full valBs ⊢ valRep40 p newVal)
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey keyBytes t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNode88CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec (rbNodePay88 nodeBlock dqBuf valRep40)
          (treePtr + 8#64) xPtr (keyBytes, newVal) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract88Pod40CallSpec nodeBlock dqBuf dqPair valRep40 allocPre allocPost
        treePtr pairPtr keyDataPtr t keyBytes newVal valBs newStack) :=
  fnSpecAt_of_abiCallOk
    (libcxx_rbTree_tryKeyExtract88Pod40_abi_ok nodeBlock dqBuf dqPair valRep40
      allocPre allocPost treePtr pairPtr keyDataPtr t keyBytes newVal valBs newStack hVal
      hMatch hCode hVen hBalDef hNew hBal)

/-- Convenience specialization of `libcxx_rbTree_tryKeyExtract88Pod40_liveVeneers_fnSpecAt`
    for raw 40-byte POD values (`fun vp bs => ⌜bs.length = 40⌝ ∗ ptsTo vp .full bs`). -/
theorem libcxx_rbTree_tryKeyExtract88Pod40_raw_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf dqPair : Dfrac)
    (allocPre allocPost : SepProp)
    (treePtr pairPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × List (BitVec 8)))
    (keyBytes valBs : List (BitVec 8))
    (newStack : Nat)
    (hValLen : valBs.length = 40)
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ RbTryKeyExtract88Pod40LiveVeneersLoaded real pl)
    (hBalDef : pl.undefWeak balSym = false)
    (hNew : rbLookupKey keyBytes t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNewNode88CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × List (BitVec 8)))),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (rbTreeBalanceCallSpec
          (rbNodePay88 nodeBlock dqBuf (fun vp bs => ⌜bs.length = 40⌝ ∗ ptsTo vp .full bs))
          (treePtr + 8#64) xPtr (keyBytes, valBs) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract88Pod40CallSpec nodeBlock dqBuf dqPair
        (fun vp bs => ⌜bs.length = 40⌝ ∗ ptsTo vp .full bs) allocPre allocPost
        treePtr pairPtr keyDataPtr t keyBytes valBs valBs newStack) :=
  libcxx_rbTree_tryKeyExtract88Pod40_liveVeneers_fnSpecAt nodeBlock dqBuf dqPair
    (fun vp bs => ⌜bs.length = 40⌝ ∗ ptsTo vp .full bs) allocPre allocPost
    treePtr pairPtr keyDataPtr t keyBytes valBs valBs newStack
    (fun _ _ _ _ => pure_sepConj_intro_left hValLen Entails.rfl)
    hMatch hCode hVen hBalDef hNew hBal

end

end VerifiedLibraries.Libcxx.RbTree

