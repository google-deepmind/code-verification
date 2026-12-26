/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Hoare
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbPtrTree
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.RbTreeAt
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# Pointer-Labeled `std::__tree` Spatial Predicates (`VerifiedLibraries.LibcxxX86.Proofs.Containers.RbPtrTreeAt`)

Parametric separation-logic ownership predicates for pointer-labeled red-black trees and upward
zippers over arbitrary node payload predicates `pay : BitVec 64 → α → X86.SepProp`:
- `RbNodePay`, `RbNodeFieldsOwn`, `RbPtrTreeOwn`, `RbPtrStepOwn`, `RbPtrZipperOwn`.
- Rebalancing and removal postconditions (`RbBalPost`, `RbUnlinkedNodeOwn`, `RbRemTreePost`,
  `RbRemPost`).
- Exclusive `.full` `ptsTo` non-aliasing in `X86.Reaches` (`reaches_ptsToU64_ne`).
- Bidirectional conversion (`cxxRbNodePay`, `rbPtrTreeOwn_to_cxxRbSubtreeAt`,
  `cxxRbSubtreeAt_to_rbPtrTreeOwn`) to `CxxRbSubtreeAt`.
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86
open VerifiedLibraries.Libcxx.Pure
open scoped X86.SepNotation

/-! ## 1. Node, Subtree, & Upward-Zipper Spatial Predicates -/

/-- Node address well-formedness bundled with opaque payload ownership `pay n a`. -/
@[expose] def RbNodePay {α : Type} (pay : BitVec 64 → α → X86.SepProp) (n : BitVec 64) (a : α) :
    X86.SepProp :=
  ⌜RbNodeAddrWf n⌝ ∗ pay n a

/-- Exclusive ownership of a single `__tree_node_base<void*>` link header (`+0` left, `+8` right,
    `+16` parent, `+24` `is_black` byte) together with `RbNodePay pay n data`. -/
@[expose] def RbNodeFieldsOwn {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (n lPtr rPtr parPtr : BitVec 64) (isBlack : Bool) (data : α) : X86.SepProp :=
  X86.ptsToU64 n .full lPtr ∗
  X86.ptsToU64 (n + 8#64) .full rPtr ∗
  X86.ptsToU64 (n + 16#64) .full parPtr ∗
  X86.ptsToU8 (n + 24#64) .full (if isBlack then 1#8 else 0#8) ∗
  RbNodePay pay n data

/-- Spatial ownership of a `libc++` red-black subtree `t` whose root parent pointer is `parentPtr`. -/
@[expose] def RbPtrTreeOwn {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (parentPtr : BitVec 64) : RbPtrTree α → X86.SepProp
  | .empty => X86.emp
  | .node n isBlack a l r =>
      RbNodeFieldsOwn pay n l.rootPtr r.rootPtr parentPtr isBlack a ∗
      RbPtrTreeOwn pay n l ∗
      RbPtrTreeOwn pay n r

/-- Spatial ownership of a single upward zipper step whose focused child slot holds `holePtr`. -/
@[expose] def RbPtrStepOwn {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (parentPtr holePtr : BitVec 64) : RbPtrStep α → X86.SepProp
  | .left p pBlack pData rSib =>
      RbNodeFieldsOwn pay p holePtr rSib.rootPtr parentPtr pBlack pData ∗
      RbPtrTreeOwn pay p rSib
  | .right p pBlack pData lSib =>
      RbNodeFieldsOwn pay p lSib.rootPtr holePtr parentPtr pBlack pData ∗
      RbPtrTreeOwn pay p lSib

/-- Spatial ownership of an entire upward zipper `zctx` from the focused hole up to `endNode`. -/
@[expose] def RbPtrZipperOwn {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode holePtr : BitVec 64) : List (RbPtrStep α) → X86.SepProp
  | [] => X86.emp
  | s :: rest =>
      RbPtrStepOwn pay (rbZipperPar endNode rest) holePtr s ∗
      RbPtrZipperOwn pay endNode s.nodePtr rest

/-! ## 2. Rebalancing & Removal Postconditions -/

/-- Postcondition of `__tree_balance_after_insert`: same in-order entries as `refTree`,
    `RbInv`, `AllPtrsNe endNode`, and `[endNode] = newTree.rootPtr`. -/
@[expose] def RbBalPost {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode : BitVec 64) (refTree : RbPtrTree α) : X86.SepProp :=
  ∃ₛ newTree : RbPtrTree α,
    ⌜newTree.toEntries = refTree.toEntries ∧ newTree.RbInv ∧ newTree.AllPtrsNe endNode⌝ ∗
    X86.ptsToU64 endNode .full newTree.rootPtr ∗
    RbPtrTreeOwn pay endNode newTree

/-- Ownership of a single unlinked `__tree_node_base` header together with intact `RbNodePay`. -/
@[expose] def RbUnlinkedNodeOwn {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (z : BitVec 64) (zData : α) : X86.SepProp :=
  ∃ₛ (lOut rOut parOut : BitVec 64) (bOut : Bool),
    RbNodeFieldsOwn pay z lOut rOut parOut bOut zData

/-- Remaining-tree postcondition of `__tree_remove`. -/
@[expose] def RbRemTreePost {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode : BitVec 64) (remEntries : List (BitVec 64 × α)) : X86.SepProp :=
  ∃ₛ newTree : RbPtrTree α,
    ⌜newTree.toEntries = remEntries ∧ newTree.RbInv ∧ newTree.AllPtrsNe endNode⌝ ∗
    X86.ptsToU64 endNode .full newTree.rootPtr ∗
    RbPtrTreeOwn pay endNode newTree

/-- Full postcondition of `__tree_remove(root, z)`: unlinked node `z` plus remaining tree. -/
@[expose] def RbRemPost {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode z : BitVec 64) (zData : α) (remEntries : List (BitVec 64 × α)) : X86.SepProp :=
  RbUnlinkedNodeOwn pay z zData ∗ RbRemTreePost pay endNode remEntries

theorem rbUnlinkedNodeOwn_intro {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (z lOut rOut parOut : BitVec 64) (bOut : Bool) (zData : α) :
    RbNodeFieldsOwn pay z lOut rOut parOut bOut zData ⊢ RbUnlinkedNodeOwn pay z zData := by
  unfold RbUnlinkedNodeOwn
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun l => ∃ₛ r par b, RbNodeFieldsOwn pay z l r par b zData) lOut)
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun r => ∃ₛ par b, RbNodeFieldsOwn pay z lOut r par b zData) rOut)
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun par => ∃ₛ b, RbNodeFieldsOwn pay z lOut rOut par b zData) parOut)
  exact X86.sepExists_intro (fun b => RbNodeFieldsOwn pay z lOut rOut parOut b zData) bOut

/-! ## 3. Zipper Plugging & Exclusive `ptsToU64` Non-Aliasing -/

theorem rbPtrZipperOwn_plug {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode : BitVec 64) (zctx : List (RbPtrStep α)) (t : RbPtrTree α) :
    (RbPtrTreeOwn pay (rbZipperPar endNode zctx) t ∗
      RbPtrZipperOwn pay endNode t.rootPtr zctx) ⊢
      RbPtrTreeOwn pay endNode (rbPlugZipper zctx t) := by
  induction zctx generalizing t with
  | nil => simp [RbPtrZipperOwn, rbPlugZipper, rbZipperPar]; exact X86.Entails.rfl
  | cons s rest ih =>
    cases s with
    | left p pBlack pData rSib =>
      simp only [RbPtrZipperOwn, RbPtrStepOwn, rbPlugZipper, rbZipperPar]
      refine X86.Entails.trans ?_ (ih (.node p pBlack pData t rSib))
      simp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbPtrStep.nodePtr]; sep_perm
    | right p pBlack pData lSib =>
      simp only [RbPtrZipperOwn, RbPtrStepOwn, rbPlugZipper, rbZipperPar]
      refine X86.Entails.trans ?_ (ih (.node p pBlack pData lSib t))
      simp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbPtrStep.nodePtr]; sep_perm

/-- Derive `a ≠ b` inside `X86.Reaches` from two exclusive `ptsToU64` assertions. -/
theorem reaches_ptsToU64_ne {cfg : RunCfg} {pc a b v1 v2 : BitVec 64}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : a ≠ b → X86.Reaches cfg pc (X86.ptsToU64 a .full v1 ∗ X86.ptsToU64 b .full v2 ∗ R) post) :
    X86.Reaches cfg pc (X86.ptsToU64 a .full v1 ∗ X86.ptsToU64 b .full v2 ∗ R) post := by
  by_cases hab : a = b
  · subst hab
    refine X86.Reaches.bupd_left
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit a (AsmCore.leBytes64 v1)))
        (X86.bupd_frame_r _ _)) ?_
    have hdisj : (X86.ptsToUninit a (AsmCore.leBytes64 v1).length ∗
        X86.ptsTo a .full (AsmCore.leBytes64 v2)) ⊢ ⌜False⌝ := by
      refine X86.Entails.trans X86.ptsToUninit_disjoint_ptsTo (X86.pure_elim fun hd => ?_)
      simp only [AsmCore.leBytes64, List.length_cons, List.length_nil] at hd
      exact X86.pure_intro (by omega)
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit a (AsmCore.leBytes64 v1).length ∗
              X86.ptsTo a .full (AsmCore.leBytes64 v2)) ∗ R))
        (X86.sepConj_mono_left _ hdisj)) ?_
    exact X86.reaches_pure_elim False.elim
  · exact h hab

/-! ## 4. Bidirectional Correspondence to `CxxRbSubtreeAt` -/

/-- Payload predicate packaging `CxxRbSubtreeAt`'s 7-byte header padding, `kvRep`, and `nodeBlock`. -/
@[expose] def cxxRbNodePay {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (n : BitVec 64) (kv : K × V) : X86.SepProp :=
  X86.ptsToUninit (n + 25#64) 7 ∗ kvRep (n + BitVec.ofNat 64 valOff) kv.1 kv.2 ∗ nodeBlock n

theorem rbPtrTreeOwn_to_cxxRbSubtreeAt {K V : Type} (valOff : Nat)
    (nodeBlock : BitVec 64 → X86.SepProp) (kvRep : BitVec 64 → K → V → X86.SepProp)
    (parentPtr : BitVec 64) (t : RbPtrTree (K × V)) :
    RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) parentPtr t ⊢
      CxxRbSubtreeAt valOff nodeBlock kvRep t.rootPtr parentPtr t.toPureTree := by
  induction t generalizing parentPtr with
  | empty =>
    simp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbPtrTree.toPureTree, CxxRbSubtreeAt]
    exact X86.pure_intro trivial
  | node n isBlack kv l r ihl ihr =>
    simp only [RbPtrTreeOwn, RbPtrTree.rootPtr, RbPtrTree.toPureTree, CxxRbSubtreeAt,
      RbNodeFieldsOwn, RbNodePay, cxxRbNodePay]
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜RbNodeAddrWf n⌝ ∗
          (X86.ptsToU64 n .full l.rootPtr ∗ X86.ptsToU64 (n + 8#64) .full r.rootPtr ∗
            X86.ptsToU64 (n + 16#64) .full parentPtr ∗
            X86.ptsToU8 (n + 24#64) .full (if isBlack then 1#8 else 0#8) ∗
            X86.ptsToUninit (n + 25#64) 7) ∗
          kvRep (n + BitVec.ofNat 64 valOff) kv.1 kv.2 ∗ nodeBlock n ∗
          RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) n l ∗
          RbPtrTreeOwn (cxxRbNodePay valOff nodeBlock kvRep) n r)) ?_
    refine X86.pure_sepConj_elim_left fun hwf => ?_
    have hcol : (if isBlack then 1#8 else 0#8) = isBlackByte (if isBlack then RBColor.black else RBColor.red) := by
      cases isBlack <;> simp
    refine X86.pure_sepConj_intro_left hwf.1 ?_
    refine X86.Entails.trans ?_
      (X86.sepExists_intro (fun lp => ∃ₛ rp,
        CxxRbNodeHdrAt n lp rp parentPtr (if isBlack then RBColor.black else RBColor.red) ∗
        kvRep (n + BitVec.ofNat 64 valOff) kv.1 kv.2 ∗ nodeBlock n ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep lp n l.toPureTree ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep rp n r.toPureTree) l.rootPtr)
    refine X86.Entails.trans ?_
      (X86.sepExists_intro (fun rp =>
        CxxRbNodeHdrAt n l.rootPtr rp parentPtr (if isBlack then RBColor.black else RBColor.red) ∗
        kvRep (n + BitVec.ofNat 64 valOff) kv.1 kv.2 ∗ nodeBlock n ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep l.rootPtr n l.toPureTree ∗
        CxxRbSubtreeAt valOff nodeBlock kvRep rp n r.toPureTree) r.rootPtr)
    unfold CxxRbNodeHdrAt
    rw [← hcol]
    exact X86.sepConj_mono (by sep_perm)
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono (ihl n) (ihr n))))

end VerifiedLibraries.LibcxxX86

end
