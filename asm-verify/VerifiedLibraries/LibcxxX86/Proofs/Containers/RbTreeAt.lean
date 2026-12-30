/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.SepProp
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTree
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.ElemRep
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# Parametric LLVM `libc++` `std::__tree` Separation-Logic Representations (`VerifiedLibraries.LibcxxX86.Proofs.Containers.RbTreeAt`)

Higher-order separation-logic representations for LLVM `libc++` `std::__tree` on x86-64:
- `CxxRbNodeHdrAt`: 32-byte `__tree_node_base<void*>` link header (`+0` left, `+8` right,
  `+16` parent, `+24` `is_black` byte + 7 tail padding bytes).
- `CxxRbSubtreeAt`: recursive linked red-black subtree parametric over `valOff`, `nodeBlock`,
  and `kvRep : BitVec 64 → K → V → X86.SepProp`.
- `CxxRbTreeAtPtr`, `CxxRbTreeAt`, `CxxRbTreeRbAt`, and `CxxRbTreeInvAt`: 24-byte `std::__tree`
  header (`__begin_node_`, `__pair1_` end-node, `__size_`) + subtree.
- Ramified-frame `CxxFocus` lookup & in-place value update (`rbUpdateAt`,
  `cxxRbSubtreeAt_focus_root_kv`, `cxxRbSubtreeAt_lookup_acc`, `cxxRbTreeAt_lookup_acc`).
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86
open VerifiedLibraries.Libcxx.Pure
open scoped X86.SepNotation

/-! ## 1. Pure In-Place Value Update Along In-Order Lookup (`rbUpdateAt`) -/

/-- Replace the value at the first in-order node matching `key` under `cmp`, preserving shape,
    keys, and colors. -/
@[expose] def rbUpdateAt {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V) :
    RbTree K V → RbTree K V
  | .nil => .nil
  | .node c l k v r =>
    if (l.toList.find? (fun p => cmp key p.1 == .eq)).isSome then
      .node c (rbUpdateAt cmp key v' l) k v r
    else if cmp key k == .eq then
      .node c l k v' r
    else
      .node c l k v (rbUpdateAt cmp key v' r)

@[simp] theorem rbUpdateAt_nil {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V) :
    rbUpdateAt cmp key v' (.nil : RbTree K V) = .nil := rfl

theorem rbUpdateAt_size {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V)
    (t : RbTree K V) : (rbUpdateAt cmp key v' t).size = t.size := by
  induction t with
  | nil => rfl
  | node c l k v r ihl ihr =>
    simp only [rbUpdateAt]; split
    · simp [ihl]
    · split <;> simp [ihr]

theorem rbUpdateAt_keys {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V)
    (t : RbTree K V) : (rbUpdateAt cmp key v' t).keys = t.keys := by
  induction t with
  | nil => rfl
  | node c l k v r ihl ihr =>
    simp only [rbUpdateAt]; split
    · simp [RbTree.keys_node, ihl]
    · split <;> simp [RbTree.keys_node, ihr]

theorem rbUpdateAt_rbInv {K V : Type} (cmp : K → K → Ordering) (key : K) (v' : V)
    {t : RbTree K V} (hrb : t.RbInv) : (rbUpdateAt cmp key v' t).RbInv := by
  have hisBlk : ∀ s : RbTree K V, (rbUpdateAt cmp key v' s).isBlackRoot = s.isBlackRoot := by
    intro s; cases s with
    | nil => rfl
    | node c l k v r =>
      simp only [rbUpdateAt]
      split
      · cases c <;> simp
      · split <;> cases c <;> simp
  have hbh : ∀ s : RbTree K V, (rbUpdateAt cmp key v' s).blackHeight = s.blackHeight := by
    intro s; induction s with
    | nil => rfl
    | node c l k v r ihl _ =>
      simp only [rbUpdateAt]; split
      · cases c <;> simp [ihl]
      · split <;> cases c <;> simp
  have hrec : ∀ s : RbTree K V, RbTree.RedInv s → RbTree.BhInv s →
      RbTree.RedInv (rbUpdateAt cmp key v' s) ∧ RbTree.BhInv (rbUpdateAt cmp key v' s) := by
    intro s; induction s with
    | nil => intro hc hb; exact ⟨hc, hb⟩
    | node c l k v r ihl ihr =>
      intro hcw hbw
      cases c with
      | red =>
        rw [RbTree.redInv_node_red] at hcw
        rw [RbTree.bhInv_node] at hbw
        obtain ⟨hbl, hbr, hcl, hcr⟩ := hcw
        obtain ⟨hbeq, hbhL, hbhR⟩ := hbw
        simp only [rbUpdateAt]
        split
        · obtain ⟨hcl', hbhL'⟩ := ihl hcl hbhL
          exact ⟨by rw [RbTree.redInv_node_red]; exact ⟨by rw [hisBlk]; exact hbl, hbr, hcl', hcr⟩,
            by rw [RbTree.bhInv_node]; exact ⟨by rw [hbh]; exact hbeq, hbhL', hbhR⟩⟩
        · split
          · exact ⟨by rw [RbTree.redInv_node_red]; exact ⟨hbl, hbr, hcl, hcr⟩,
              by rw [RbTree.bhInv_node]; exact ⟨hbeq, hbhL, hbhR⟩⟩
          · obtain ⟨hcr', hbhR'⟩ := ihr hcr hbhR
            exact ⟨by rw [RbTree.redInv_node_red]; exact ⟨hbl, by rw [hisBlk]; exact hbr, hcl, hcr'⟩,
              by rw [RbTree.bhInv_node]; exact ⟨by rw [hbh]; exact hbeq, hbhL, hbhR'⟩⟩
      | black =>
        rw [RbTree.redInv_node_black] at hcw
        rw [RbTree.bhInv_node] at hbw
        obtain ⟨hcl, hcr⟩ := hcw
        obtain ⟨hbeq, hbhL, hbhR⟩ := hbw
        simp only [rbUpdateAt]
        split
        · obtain ⟨hcl', hbhL'⟩ := ihl hcl hbhL
          exact ⟨by rw [RbTree.redInv_node_black]; exact ⟨hcl', hcr⟩,
            by rw [RbTree.bhInv_node]; exact ⟨by rw [hbh]; exact hbeq, hbhL', hbhR⟩⟩
        · split
          · exact ⟨by rw [RbTree.redInv_node_black]; exact ⟨hcl, hcr⟩,
              by rw [RbTree.bhInv_node]; exact ⟨hbeq, hbhL, hbhR⟩⟩
          · obtain ⟨hcr', hbhR'⟩ := ihr hcr hbhR
            exact ⟨by rw [RbTree.redInv_node_black]; exact ⟨hcl, hcr'⟩,
              by rw [RbTree.bhInv_node]; exact ⟨by rw [hbh]; exact hbeq, hbhL, hbhR'⟩⟩
  obtain ⟨hroot, hcw, hbw⟩ := hrb
  obtain ⟨hcw', hbw'⟩ := hrec t hcw hbw
  exact ⟨by rw [hisBlk]; exact hroot, hcw', hbw'⟩

/-! ## 2. 32-Byte Node Header & Recursive Subtree Predicates -/

/-- 32-byte LLVM `libc++` `__tree_node_base<void*>` link header at `nodePtr`:
    - `+0`: `__left_`, `+8`: `__right_`, `+16`: `__parent_`,
    - `+24`: `__is_black_` byte (`0#8` red, `1#8` black), `+25..31`: 7 padding bytes. -/
@[expose] def CxxRbNodeHdrAt (nodePtr leftPtr rightPtr parentPtr : BitVec 64)
    (color : RBColor) : X86.SepProp :=
  X86.ptsToU64 nodePtr .full leftPtr ∗
  X86.ptsToU64 (nodePtr + 8#64) .full rightPtr ∗
  X86.ptsToU64 (nodePtr + 16#64) .full parentPtr ∗
  X86.ptsToU8 (nodePtr + 24#64) .full (isBlackByte color) ∗
  X86.ptsToUninit (nodePtr + 25#64) 7

/-- Recursive linked red-black subtree rooted at `rootPtr` with parent `parentPtr`,
    parametric over payload offset `valOff`, node allocator token `nodeBlock`, and `kvRep`. -/
@[expose] def CxxRbSubtreeAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (rootPtr parentPtr : BitVec 64) : RbTree K V → X86.SepProp
  | .nil => ⌜rootPtr = 0#64⌝
  | .node c l k v r =>
      ⌜rootPtr ≠ 0#64⌝ ∗
      ∃ₛ (leftPtr rightPtr : BitVec 64),
        CxxRbNodeHdrAt rootPtr leftPtr rightPtr parentPtr c ∗
        kvRep (rootPtr + BitVec.ofNat 64 valOff) k v ∗
        nodeBlock rootPtr ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep leftPtr rootPtr l ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep rightPtr rootPtr r

/-- 24-byte `std::__tree` header (`__begin_node_`, `__pair1_` end-node, `__size_`) + subtree. -/
@[expose] def CxxRbTreeAtPtr {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (treePtr beginPtr rootPtr : BitVec 64) (t : RbTree K V) : X86.SepProp :=
  ⌜(t = .nil → beginPtr = treePtr + 8#64 ∧ rootPtr = 0#64) ∧
    (t ≠ .nil → rootPtr ≠ 0#64 ∧ beginPtr ≠ 0#64)⌝ ∗
  X86.ptsToU64 treePtr .full beginPtr ∗
  X86.ptsToU64 (treePtr + 8#64) .full rootPtr ∗
  X86.ptsToU64 (treePtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
  CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr (treePtr + 8#64) t

/-- Existential `std::__tree` hiding `beginPtr` and `rootPtr`. -/
@[expose] def CxxRbTreeAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (treePtr : BitVec 64) (t : RbTree K V) : X86.SepProp :=
  ∃ₛ (beginPtr rootPtr : BitVec 64),
    CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr beginPtr rootPtr t

/-- `std::__tree` bundled with the red-black balance invariant `t.RbInv`. -/
@[expose] def CxxRbTreeRbAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (treePtr : BitVec 64) (t : RbTree K V) : X86.SepProp :=
  ⌜t.RbInv⌝ ∗ CxxRbTreeAt valOff nodeBlock kvRep treePtr t

/-- `std::__tree` bundled with both `t.RbInv` and `t.BstInv lt`. -/
@[expose] def CxxRbTreeInvAt {K V : Type} (lt : K → K → Prop) (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (treePtr : BitVec 64) (t : RbTree K V) : X86.SepProp :=
  ⌜t.RbInv ∧ t.BstInv lt⌝ ∗ CxxRbTreeAt valOff nodeBlock kvRep treePtr t

/-! ## 3. Structural Lemmas & Ramified-Frame Lookup Focus -/

theorem cxxRbTreeAt_empty {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (treePtr : BitVec 64) :
    (X86.ptsToU64 treePtr .full (treePtr + 8#64) ∗
      X86.ptsToU64 (treePtr + 8#64) .full 0#64 ∗
      X86.ptsToU64 (treePtr + 16#64) .full 0#64) ⊢
      CxxRbTreeAt valOff nodeBlock kvRep treePtr .nil := by
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun b => ∃ₛ r, CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr b r .nil)
      (treePtr + 8#64))
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun r => CxxRbTreeAtPtr valOff nodeBlock kvRep treePtr (treePtr + 8#64) r .nil)
      0#64)
  unfold CxxRbTreeAtPtr CxxRbSubtreeAt
  rw [RbTree.size_nil]
  refine X86.pure_sepConj_intro_left ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩ ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left (rfl : (0#64 : BitVec 64) = 0#64) X86.Entails.rfl) ?_
  sep_perm

theorem cxxRbSubtreeAt_focus_root_kv {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (rootPtr parentPtr : BitVec 64) (c : RBColor) (l : RbTree K V) (k : K) (v : V)
    (r : RbTree K V) :
    CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr parentPtr (.node c l k v r) ⊢
      CxxFocus (CxxRbSubtreeAt valOff nodeBlock kvRep rootPtr parentPtr)
        (fun p v' => kvRep p k v') (rootPtr + BitVec.ofNat 64 valOff) v
        (fun v' => .node c l k v' r) := by
  unfold CxxRbSubtreeAt
  refine X86.pure_sepConj_elim_left fun hne => ?_
  refine X86.sepExists_elim fun leftPtr => X86.sepExists_elim fun rightPtr => ?_
  refine CxxFocus.intro
    (R := CxxRbNodeHdrAt rootPtr leftPtr rightPtr parentPtr c ∗
      nodeBlock rootPtr ∗
      CxxRbSubtreeAt valOff nodeBlock kvRep leftPtr rootPtr l ∗
      CxxRbSubtreeAt valOff nodeBlock kvRep rightPtr rootPtr r)
    (by sep_perm) (fun v' => ?_)
  refine X86.pure_sepConj_intro_left hne ?_
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun lp => ∃ₛ rp,
      CxxRbNodeHdrAt rootPtr lp rp parentPtr c ∗ kvRep (rootPtr + BitVec.ofNat 64 valOff) k v' ∗
      nodeBlock rootPtr ∗ CxxRbSubtreeAt valOff nodeBlock kvRep lp rootPtr l ∗
      CxxRbSubtreeAt valOff nodeBlock kvRep rp rootPtr r) leftPtr)
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun rp =>
      CxxRbNodeHdrAt rootPtr leftPtr rp parentPtr c ∗ kvRep (rootPtr + BitVec.ofNat 64 valOff) k v' ∗
      nodeBlock rootPtr ∗ CxxRbSubtreeAt valOff nodeBlock kvRep leftPtr rootPtr l ∗
      CxxRbSubtreeAt valOff nodeBlock kvRep rp rootPtr r) rightPtr)
  sep_perm

end VerifiedLibraries.LibcxxX86

end
