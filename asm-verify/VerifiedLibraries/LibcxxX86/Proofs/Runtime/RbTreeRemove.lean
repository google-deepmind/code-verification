/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.RbPtrTreeAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeAtoms

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRemoveRot
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRemoveFixup

/-!
# LLVM `libc++` `std::__tree_remove` Verification (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRemove`)

Machine-code verification of `treeRemoveCanonAtom`
(`_ZNSt3__113__tree_removeB9nin220108IPNS_16__tree_node_baseIPvEEEEvT_S5_`):
- Phase-1 splice, `__tree_min` left-spine descent, successor swap, and post-splice dispatch
  (`0x000..0x0d1`), composing with `RbTreeRemoveFixup` (`0x0e0..0x217`) and `RbTreeRemoveRot`
  (`0x218..0x33c`)
- Public contracts: `rbTreeRemoveSpec`, `libcxx_tree_remove_fnSpecAt`,
  `rbTreeRemoveLeftmostSpec`, `libcxx_tree_remove_leftmost_fnSpecAt`
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open AsmCore.Process X86 X86.Obj X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

public section

/-! ## 1. Pure Zipper & Tree Helpers -/

private def isEmptyByte {α : Type} : RbPtrTree α → BitVec 8
  | .empty => 1#8
  | .node .. => 0#8

private def ySibPtr {α : Type} (zln : BitVec 64) : List (RbPtrStep α) → BitVec 64
  | [] => zln
  | s :: _ => s.sib.rootPtr

private theorem readReg64_of_regs_eq {r1 r2 : X86Regs} {fl : RFlags}
    (h : r1.regs = ({ r2 with rflags := fl } : X86Regs).regs) (r : Reg64) :
    r1.readReg64 r = r2.readReg64 r := by
  simp only [X86Regs.readReg64, h]

private theorem readReg8_of_regs_eq {r1 r2 : X86Regs} {fl : RFlags}
    (h : r1.regs = ({ r2 with rflags := fl } : X86Regs).regs) (r : Reg8) :
    r1.readReg8 r = r2.readReg8 r := by
  simp only [X86Regs.readReg8, h]

private theorem rbPlugEntries_subset {α : Type} :
    ∀ (zs : List (RbPtrStep α)) {xs ys : List (BitVec 64 × α)},
      (∀ a, a ∈ xs → a ∈ ys) → ∀ a, a ∈ rbPlugEntries zs xs → a ∈ rbPlugEntries zs ys
  | [], _, _, h, a, ha => h a ha
  | .left _ _ _ _ :: r, _, _, h, a, ha => by
    dsimp only [rbPlugEntries] at ha ⊢
    refine rbPlugEntries_subset r (fun b hb => ?_) a ha
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    rcases hb with (h1 | h2) | h3
    · exact Or.inl (Or.inl (h b h1))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  | .right _ _ _ _ :: r, _, _, h, a, ha => by
    dsimp only [rbPlugEntries] at ha ⊢
    refine rbPlugEntries_subset r (fun b hb => ?_) a ha
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    rcases hb with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (h b h3)

private theorem rbAllPtrsNe_of_mem_subset {α : Type} {addr : BitVec 64} {t1 t2 : RbPtrTree α}
    (hsub : ∀ e, e ∈ t2.toEntries → e ∈ t1.toEntries) (hall : t1.AllPtrsNe addr) :
    t2.AllPtrsNe addr := by
  rw [RbPtrTree.allPtrsNe_iff_toEntries] at hall ⊢
  exact fun e he => hall e (hsub e he)

private theorem rbNode_empty_left_bh {α : Type} {n : BitVec 64} {b : Bool} {d : α}
    {x : RbPtrTree α} {bh : Nat}
    (hcwf : (RbPtrTree.node n b d .empty x).ColorWf)
    (hbh : (RbPtrTree.node n b d .empty x).blackHeight? = some bh) :
    x.ColorWf ∧ x.blackHeight? = some 0 ∧ bh = (if b then 1 else 0) ∧ (b = false → x = .empty) := by
  have ⟨_, hlBh, hrBh, hEq⟩ := rbPtrTree_blackHeight?_node_inv hbh
  simp only [RbPtrTree.blackHeight?, Option.some.injEq] at hlBh; subst hlBh
  refine ⟨hcwf.2.2, hrBh, by simpa using hEq, fun hb => ?_⟩
  subst hb; have hch := hcwf.1; simp at hch
  rcases rbPtrTree_of_bh_zero hcwf.2.2 hrBh with rfl | ⟨_, _, rfl⟩
  · rfl
  · simp [RbPtrTree.isBlackRoot] at hch

private theorem rbNode_empty_right_bh {α : Type} {n : BitVec 64} {b : Bool} {d : α}
    {x : RbPtrTree α} {bh : Nat}
    (hcwf : (RbPtrTree.node n b d x .empty).ColorWf)
    (hbh : (RbPtrTree.node n b d x .empty).blackHeight? = some bh) :
    x.ColorWf ∧ x.blackHeight? = some 0 ∧ bh = (if b then 1 else 0) ∧ (b = false → x = .empty) := by
  have ⟨_, hlBh, hrBh, hEq⟩ := rbPtrTree_blackHeight?_node_inv hbh
  simp only [RbPtrTree.blackHeight?, Option.some.injEq] at hrBh; subst hrBh
  refine ⟨hcwf.2.1, hlBh, by simpa using hEq, fun hb => ?_⟩
  subst hb; have hch := hcwf.1; simp at hch
  rcases rbPtrTree_of_bh_zero hcwf.2.1 hlBh with rfl | ⟨_, _, rfl⟩
  · rfl
  · simp [RbPtrTree.isBlackRoot] at hch

private theorem rbNode_bh_zero_red {α : Type} {n : BitVec 64} {b : Bool} {d : α}
    {l r : RbPtrTree α}
    (hcwf : (RbPtrTree.node n b d l r).ColorWf)
    (hbh : (RbPtrTree.node n b d l r).blackHeight? = some 0) :
    b = false ∧ l = .empty ∧ r = .empty := by
  have ⟨_, hlBh, hrBh, hEq⟩ := rbPtrTree_blackHeight?_node_inv hbh
  cases b with
  | true => simp at hEq
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hEq; subst hEq
    have hch := hcwf.1; simp at hch
    refine ⟨rfl, ?_, ?_⟩
    · rcases rbPtrTree_of_bh_zero hcwf.2.1 hlBh with rfl | ⟨_, _, rfl⟩
      · rfl
      · simp [RbPtrTree.isBlackRoot] at hch
    · rcases rbPtrTree_of_bh_zero hcwf.2.2 hrBh with rfl | ⟨_, _, rfl⟩
      · rfl
      · simp [RbPtrTree.isBlackRoot] at hch

private theorem rbZipperPar_append_cons {α : Type} (endNode : BitVec 64)
    (ySteps : List (RbPtrStep α)) (s : RbPtrStep α) (zctx : List (RbPtrStep α)) :
    rbZipperPar endNode (ySteps ++ s :: zctx) = rbZipperPar s.nodePtr ySteps := by
  cases ySteps <;> rfl

private theorem rbZipperRootPtr_append_cons {α : Type} (hole : BitVec 64)
    (ySteps : List (RbPtrStep α)) (s : RbPtrStep α) (zctx : List (RbPtrStep α)) :
    rbZipperRootPtr hole (ySteps ++ s :: zctx) = rbZipperRootPtr s.nodePtr zctx := by
  induction ySteps generalizing hole with
  | nil => rfl
  | cons a rest ih => exact ih a.nodePtr

private theorem rbZipperColorWf_replace_node {α : Type} :
    ∀ (ySteps : List (RbPtrStep α)) {z y : BitVec 64} {zB : Bool} {zd yd : α}
      {zl : RbPtrTree α} {zctx : List (RbPtrStep α)},
      RbZipperColorWf (ySteps ++ .right z zB zd zl :: zctx) →
      RbZipperColorWf (ySteps ++ .right y zB yd zl :: zctx)
  | [], _, _, _, _, _, _, [], h => h
  | [], _, _, _, _, _, _, _ :: _, h => h
  | [_], _, _, _, _, _, _, _, ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, rbZipperColorWf_replace_node [] h3⟩
  | _ :: b :: rest, _, _, _, _, _, _, _, ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, rbZipperColorWf_replace_node (b :: rest) h3⟩

private theorem rbZipperBh_replace_node {α : Type} :
    ∀ (ySteps : List (RbPtrStep α)) {z y : BitVec 64} {zB : Bool} {zd yd : α}
      {zl : RbPtrTree α} {zctx : List (RbPtrStep α)} {bh : Nat},
      RbZipperBh (ySteps ++ .right z zB zd zl :: zctx) bh →
      RbZipperBh (ySteps ++ .right y zB yd zl :: zctx) bh
  | [], _, _, _, _, _, _, _, _, h => h
  | _ :: rest, _, _, _, _, _, _, _, _, ⟨h1, h2⟩ =>
    ⟨h1, rbZipperBh_replace_node rest h2⟩

private theorem rbPtrZipperOwn_append_cons {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {endNode : BitVec 64} {s : RbPtrStep α} {zctx : List (RbPtrStep α)} :
    ∀ {hole : BitVec 64} (ySteps : List (RbPtrStep α)),
      RbPtrZipperOwn pay s.nodePtr hole ySteps ∗
        RbPtrStepOwn pay (rbZipperPar endNode zctx) (rbZipperRootPtr hole ySteps) s ∗
        RbPtrZipperOwn pay endNode s.nodePtr zctx ⊢
      RbPtrZipperOwn pay endNode hole (ySteps ++ s :: zctx)
  | _, [] => by
    dsimp only [List.nil_append, RbPtrZipperOwn, rbZipperRootPtr]; sep_perm
  | hole, a :: rest => by
    dsimp only [List.cons_append, RbPtrZipperOwn, rbZipperRootPtr]
    rw [rbZipperPar_append_cons]
    have hih := rbPtrZipperOwn_append_cons (pay := pay) (endNode := endNode) (s := s) (zctx := zctx) (hole := a.nodePtr) rest
    exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_mono_right (RbPtrStepOwn pay (rbZipperPar s.nodePtr rest) hole a) hih)

private theorem rbZipperColorWf_push_left {α : Type} {n : BitVec 64} {b : Bool} {d : α}
    {l r : RbPtrTree α} {ctx : List (RbPtrStep α)}
    (hcwf : (RbPtrTree.node n b d l r).ColorWf)
    (hcompat : RbZipperCompat ctx b) (hctx : RbZipperColorWf ctx) :
    RbZipperColorWf (.left n b d r :: ctx) := by
  cases ctx with
  | nil =>
    have hb : b = true := hcompat
    exact ⟨hb, hcwf.2.2⟩
  | cons s2 rest =>
    refine ⟨hcwf.2.2, fun hb => ⟨?_, ?_⟩, hctx⟩
    · dsimp only [RbPtrStep.isBlack] at hb
      have := hcwf.1; simp [hb] at this; exact this.2
    · dsimp only [RbPtrStep.isBlack] at hb
      cases hs2 : s2.isBlack with
      | true => rfl
      | false => exact absurd (hcompat hs2) (by rw [hb]; decide)

private theorem rbZipperColorWf_push_right {α : Type} {n : BitVec 64} {b : Bool} {d : α}
    {l r : RbPtrTree α} {ctx : List (RbPtrStep α)}
    (hcwf : (RbPtrTree.node n b d l r).ColorWf)
    (hcompat : RbZipperCompat ctx b) (hctx : RbZipperColorWf ctx) :
    RbZipperColorWf (.right n b d l :: ctx) := by
  cases ctx with
  | nil =>
    have hb : b = true := hcompat
    exact ⟨hb, hcwf.2.1⟩
  | cons s2 rest =>
    refine ⟨hcwf.2.1, fun hb => ⟨?_, ?_⟩, hctx⟩
    · dsimp only [RbPtrStep.isBlack] at hb
      have := hcwf.1; simp [hb] at this; exact this.1
    · dsimp only [RbPtrStep.isBlack] at hb
      cases hs2 : s2.isBlack with
      | true => rfl
      | false => exact absurd (hcompat hs2) (by rw [hb]; decide)

/-! ## 2. Local Step Macros & Separation Helpers -/

private theorem not_logic8_zf (b : BitVec 8) (df : Bool) :
    (!(computeLogicFlags .B8 (b.zeroExtend 64 &&& b.zeroExtend 64) df).1.zf) = !(b == 0#8) :=
  evalCond_ne_logic8_self b df

private theorem logic8_zf (b : BitVec 8) (df : Bool) :
    (computeLogicFlags .B8 (b.zeroExtend 64 &&& b.zeroExtend 64) df).1.zf = (b == 0#8) :=
  evalCond_e_logic8_self b df

private theorem not_logic64_zf (v : BitVec 64) (df : Bool) :
    (!(computeLogicFlags .Q64 (v &&& v) df).1.zf) = !(v == 0#64) := by
  rw [BitVec.and_self]
  simpa [evalCond, bne] using evalCond_ne_logic64 v df

private theorem sep_dup_node_wf {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {par n : BitVec 64} {b : Bool} {d : α} {l r : RbPtrTree α} {A B F : X86.SepProp} :
    A ∗ B ∗ RbPtrTreeOwn pay par (.node n b d l r) ∗ F ⊢
    ⌜RbNodeAddrWf n⌝ ∗ A ∗ B ∗ RbPtrTreeOwn pay par (.node n b d l r) ∗ F :=
  X86.Entails.trans (by sep_perm)
    (X86.Entails.trans
      (X86.sepConj_mono_left _ (rbPtrTreeOwn_node_wf_dup (pay := pay) (par := par) (n := n) (b := b) (d := d) (l := l) (r := r)))
      (by sep_perm))

private theorem sep_dup_pay_wf {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {n : BitVec 64} {d : α} {A B F : X86.SepProp} :
    A ∗ B ∗ RbNodePay pay n d ∗ F ⊢
    ⌜RbNodeAddrWf n⌝ ∗ A ∗ B ∗ RbNodePay pay n d ∗ F :=
  X86.Entails.trans (by sep_perm)
    (X86.Entails.trans
      (X86.sepConj_mono_left _ (rbNodePay_wf_dup (pay := pay) (n := n) (d := d)))
      (by sep_perm))

private theorem reaches_ptsToU64_ne_mid {cfg : RunCfg} {pc a b v1 v2 : BitVec 64}
    {A B R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : a ≠ b → X86.Reaches cfg pc (A ∗ B ∗ X86.ptsToU64 a .full v1 ∗ X86.ptsToU64 b .full v2 ∗ R) post) :
    X86.Reaches cfg pc (A ∗ B ∗ X86.ptsToU64 a .full v1 ∗ X86.ptsToU64 b .full v2 ∗ R) post :=
  X86.Reaches.mono_pre (by sep_perm)
    (reaches_ptsToU64_ne (a := a) (b := b) (v1 := v1) (v2 := v2)
      fun hne => X86.Reaches.mono_pre (by sep_perm) (h hne))

private theorem reaches_zipper_root_wf {α : Type} {cfg : RunCfg} {pc : BitVec 64}
    {pay : BitVec 64 → α → X86.SepProp} {endNode : BitVec 64} :
    ∀ {hole : BitVec 64} {s : RbPtrStep α} {rest : List (RbPtrStep α)}
      {A B R : X86.SepProp} {post : BitVec 64 → X86.SepProp},
      (RbNodeAddrWf (rbZipperRootPtr hole (s :: rest)) →
        X86.Reaches cfg pc (A ∗ B ∗ RbPtrZipperOwn pay endNode hole (s :: rest) ∗ R) post) →
      X86.Reaches cfg pc (A ∗ B ∗ RbPtrZipperOwn pay endNode hole (s :: rest) ∗ R) post
  | hole, s, [], A, B, R, _, h => by
    cases s with
    | left n b d sib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, RbPtrStep.nodePtr] at h ⊢
      refine X86.Reaches.mono_pre
        (X86.Entails.trans (by sep_perm : _ ⊢ A ∗ B ∗ RbNodePay pay n d ∗
            (X86.ptsToU64 n .full hole ∗ X86.ptsToU64 (n + 8#64) .full sib.rootPtr ∗
              X86.ptsToU64 (n + 16#64) .full endNode ∗ X86.ptsToU8 (n + 24#64) .full (if b then 1#8 else 0#8) ∗
              RbPtrTreeOwn pay n sib ∗ R))
          (sep_dup_pay_wf (pay := pay) (n := n) (d := d) (A := A) (B := B)))
        (X86.reaches_pure_elim fun hwf => X86.Reaches.mono_pre (by sep_perm) (h hwf))
    | right n b d sib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, RbPtrStep.nodePtr] at h ⊢
      refine X86.Reaches.mono_pre
        (X86.Entails.trans (by sep_perm : _ ⊢ A ∗ B ∗ RbNodePay pay n d ∗
            (X86.ptsToU64 n .full sib.rootPtr ∗ X86.ptsToU64 (n + 8#64) .full hole ∗
              X86.ptsToU64 (n + 16#64) .full endNode ∗ X86.ptsToU8 (n + 24#64) .full (if b then 1#8 else 0#8) ∗
              RbPtrTreeOwn pay n sib ∗ R))
          (sep_dup_pay_wf (pay := pay) (n := n) (d := d) (A := A) (B := B)))
        (X86.reaches_pure_elim fun hwf => X86.Reaches.mono_pre (by sep_perm) (h hwf))
  | hole, s, s2 :: rest', A, B, R, _, h => by
    have hrt : rbZipperRootPtr hole (s :: s2 :: rest') = rbZipperRootPtr s.nodePtr (s2 :: rest') := rfl
    rw [RbPtrZipperOwn] at h ⊢; rw [hrt] at h
    exact X86.Reaches.mono_pre (by sep_perm)
      (reaches_zipper_root_wf (pay := pay) (endNode := endNode) (hole := s.nodePtr) (s := s2) (rest := rest') (A := A) (B := B)
        (R := RbPtrStepOwn pay (rbZipperPar endNode (s2 :: rest')) hole s ∗ R)
        fun hwf => X86.Reaches.mono_pre (by sep_perm) (h hwf))

private theorem reaches_zipper_root_ne_aux {α : Type} {cfg : RunCfg} {pc : BitVec 64}
    {pay : BitVec 64 → α → X86.SepProp} {endNode p v : BitVec 64} :
    ∀ {child : BitVec 64} {s : RbPtrStep α} {rest : List (RbPtrStep α)}
      {A B R : X86.SepProp} {post : BitVec 64 → X86.SepProp},
      (p ≠ rbZipperRootPtr child (s :: rest) →
        X86.Reaches cfg pc (A ∗ B ∗ X86.ptsToU64 p .full v ∗ RbPtrZipperOwn pay endNode child (s :: rest) ∗ R) post) →
      X86.Reaches cfg pc (A ∗ B ∗ X86.ptsToU64 p .full v ∗ RbPtrZipperOwn pay endNode child (s :: rest) ∗ R) post
  | child, s, [], _, _, _, _, h => by
    cases s with
    | left gp gpB gpd gpSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, RbPtrStep.nodePtr] at h ⊢
      exact X86.Reaches.mono_pre (by sep_perm)
        (reaches_ptsToU64_ne (a := p) (b := gp) (v1 := v) (v2 := child)
          fun hne => X86.Reaches.mono_pre (by sep_perm) (h hne))
    | right gp gpB gpd gpSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, RbPtrStep.nodePtr] at h ⊢
      exact X86.Reaches.mono_pre (by sep_perm)
        (reaches_ptsToU64_ne (a := p) (b := gp) (v1 := v) (v2 := gpSib.rootPtr)
          fun hne => X86.Reaches.mono_pre (by sep_perm) (h hne))
  | child, s, s2 :: rest', A, B, R, _, h => by
    have hrt : rbZipperRootPtr child (s :: s2 :: rest') = rbZipperRootPtr s.nodePtr (s2 :: rest') := rfl
    rw [RbPtrZipperOwn] at h ⊢; rw [hrt] at h
    exact X86.Reaches.mono_pre (by sep_perm)
      (reaches_zipper_root_ne_aux (pay := pay) (endNode := endNode) (p := p) (v := v)
        (child := s.nodePtr) (s := s2) (rest := rest') (A := A) (B := B)
        (R := RbPtrStepOwn pay (rbZipperPar endNode (s2 :: rest')) child s ∗ R)
        fun hne => X86.Reaches.mono_pre (by sep_perm) (h hne))

local macro "rm_ok_w64" h:term : tactic =>
  `(tactic| exact RmRegsOk.write64 $h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem post_frame_unlinked {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {rb : X86Regs} {pc' retAddr endNode z : BitVec 64} {zData : α} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} :
    (⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) ∗
      RbUnlinkedNodeOwn pay z zData ⊢
    ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries := by
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜pc' = retAddr⌝ ∗ ((∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) ∗
        RbUnlinkedNodeOwn pay z zData))
    (X86.pure_sepConj_elim_left fun hpc => X86.pure_sepConj_intro_left hpc ?_)
  rw [X86.sepExists_sepConj_left]
  exact X86.sepExists_elim fun rb' =>
    X86.Entails.trans (by dsimp only [RbRemPost]; sep_perm) (X86.sepExists_intro _ rb')

local macro "rm_wf_node" hwf:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)) sep_dup_node_wf)
      (X86.reaches_pure_elim fun $hwf => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_wf_node_at" n:term "," hwf:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)) (sep_dup_node_wf (n := $n)))
      (X86.reaches_pure_elim fun $hwf => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_wf_pay" n:term "," hwf:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)) (sep_dup_pay_wf (n := $n)))
      (X86.reaches_pure_elim fun $hwf => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_pts_ne" a:term "," b:term "," hne:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (reaches_ptsToU64_ne_mid (a := $a) (b := $b) fun $hne => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_zip_ne" p:term "," child:term "," s:term "," rest:term "," hne:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (reaches_zipper_root_ne_aux (p := $p) (child := $child) (s := $s) (rest := $rest) fun $hne => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_zip_wf" hole:term "," s:term "," rest:term "," hwf:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (reaches_zipper_root_wf (hole := $hole) (s := $s) (rest := $rest) fun $hwf => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_nop" o:term "," b:term : tactic =>
  `(tactic| refine k_nop (off := $o) (bs := $b)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "rm_mov_rr" o:term "," b:term "," dst:term "," src:term "," hs:term : tactic =>
  `(tactic| refine k_mov_rr (off := $o) (bs := $b) (dst := $dst) (src := $src)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hs ?_)

local macro "rm_mov_r8i" o:term "," b:term "," dst:term "," imm:term : tactic =>
  `(tactic| refine k_mov_r8_imm (off := $o) (bs := $b) (dst := $dst) (imm := $imm)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "rm_xor_self" o:term "," b:term "," r:term "," rbN:ident "," hagN:ident : tactic =>
  `(tactic| refine k_xor_r32_self (off := $o) (bs := $b) (r := $r)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun $rbN $hagN => ?_)

local macro "rm_mov_rm" o:term "," b:term "," dst:term "," base:term "," disp:term "," hb:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_mov_rm64 (off := $o) (bs := $b) (dst := $dst) (baseR := $base) (disp := $disp)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hb ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_mov_rm0" o:term "," b:term "," dst:term "," base:term "," hb:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_mov_rm64_0 (off := $o) (bs := $b) (dst := $dst) (baseR := $base)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hb ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_mov_mr" o:term "," b:term "," base:term "," disp:term "," src:term "," hb:term "," hs:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_mov_mr64 (off := $o) (bs := $b) (baseR := $base) (disp := $disp) (src := $src)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hb $hs ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_mov_mr0" o:term "," b:term "," base:term "," src:term "," hb:term "," hs:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_mov_mr64_0 (off := $o) (bs := $b) (baseR := $base) (src := $src)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hb $hs ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_mov_m8i" o:term "," b:term "," base:term "," disp:term "," imm:term "," hb:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_mov_m8_imm (off := $o) (bs := $b) (baseR := $base) (disp := $disp) (imm := $imm)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hb ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_mov_m8r" o:term "," b:term "," base:term "," disp:term "," src:term "," hb:term "," hs:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_mov_m8_r8 (off := $o) (bs := $b) (baseR := $base) (disp := $disp) (src := $src)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hb $hs ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_movzx" o:term "," b:term "," dst:term "," base:term "," disp:term "," hb:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_movzx_r32_m8 (off := $o) (bs := $b) (dst := $dst) (baseR := $base) (disp := $disp)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hb ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_test_rr" o:term "," b:term "," r:term "," hr:term "," rbN:ident "," hagN:ident : tactic =>
  `(tactic| refine k_test_rr (off := $o) (bs := $b) (r := $r)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hr fun $rbN $hagN => ?_)

local macro "rm_test_r8" o:term "," b:term "," r8:term "," hr:term "," rbN:ident "," hagN:ident : tactic =>
  `(tactic| refine k_test_r8_r8 (off := $o) (bs := $b) (a := $r8)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hr fun $rbN $hagN => ?_)

local macro "rm_cmp_rr" o:term "," b:term "," ra:term "," rb_:term "," ha:term "," hb:term : tactic =>
  `(tactic| refine k_cmp_rr (off := $o) (bs := $b) (a := $ra) (b := $rb_)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $ha $hb ?_)

local macro "rm_cmp_rm0" o:term "," b:term "," reg:term "," base:term "," hr:term "," hb:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_cmp_rm64_0 (off := $o) (bs := $b) (reg := $reg) (baseR := $base)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hr $hb ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_cmov" o:term "," b:term "," cc:term "," dst:term "," src:term "," c:term "," hc:term "," hs:term : tactic =>
  `(tactic| refine k_cmov_rr (off := $o) (bs := $b) (cc := $cc) (dst := $dst) (src := $src) (c := $c)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc $hs ?_)

local macro "rm_jmp" o:term "," t:term "," b:term "," disp:term : tactic =>
  `(tactic| refine k_jmp (off := $o) (target := $t) (bs := $b) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "rm_jcc_t" o:term "," t:term "," b:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_t (off := $o) (target := $t) (bs := $b) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc (by decide) ?_)

local macro "rm_jcc_f" o:term "," b:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_f (off := $o) (bs := $b) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc ?_)

/-! ## 3. Shared Post-Splice Dispatch (`0x0b6..0x0d1`) -/

/-- Post-splice dispatch at `0x0b6..0x0d1`: `z` is already detached (framed outside);
    remaining tree is `rbPlugZipper ctx x` where `x` has black-height `0` and the deleted node `y`
    had color `yB` (`r9b`). Handles empty tree, red `y`, red `x` (paints black at `0x0cd`),
    and black `y` + empty `x` (jumps to `rm_fixup_loop` at `0x0f0`). -/
private theorem rm_post_splice {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)}
    {ctx : List (RbPtrStep α)} {x : RbPtrTree α} {yB : Bool}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrdi : rbMid.readReg64 .rdi = (rbPlugZipper ctx x).rootPtr)
    (hrcx : rbMid.readReg64 .rcx = x.rootPtr)
    (hr9b : rbMid.readReg8 .r9b = if yB then 1#8 else 0#8)
    (hr8b : rbMid.readReg8 .r8b = isEmptyByte x)
    (hrax : ∀ s rest, ctx = s :: rest → rbMid.readReg64 .rax = s.sib.rootPtr)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some 0)
    (hyRedEmpty : yB = false → x = .empty)
    (hctxCwf : RbZipperColorWf ctx) (hctxBh : RbZipperBh ctx (if yB then 1 else 0))
    (hcompatY : RbZipperCompat ctx yB)
    (hent : (rbPlugZipper ctx x).toEntries = remEntries)
    (hallNe : (rbPlugZipper ctx x).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xb6#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper ctx x).rootPtr ∗
        RbPtrZipperOwn pay endNode x.rootPtr ctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode ctx) x)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  rm_test_rr 0xb6, [0x48#8, 0x85#8, 0xff#8], .rdi, hrdi, rb1, hag1
  have hok1 : RmRegsOk rb rb1 := RmRegsOk.agreeAf (RmRegsOk.mkFlags hok (computeLogicFlags_df _ _ _)) hag1
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
  have hrcx1 : rb1.readReg64 .rcx = x.rootPtr := by rw [readReg64_of_regs_eq hregs1]; exact hrcx
  have hr9b1 : rb1.readReg8 .r9b = if yB then 1#8 else 0#8 := by rw [readReg8_of_regs_eq hregs1]; exact hr9b
  have hr8b1 : rb1.readReg8 .r8b = isEmptyByte x := by
    rw [readReg8_of_regs_eq hregs1]; exact hr8b
  have hrdi1 : rb1.readReg64 .rdi = (rbPlugZipper ctx x).rootPtr := by rw [readReg64_of_regs_eq hregs1]; exact hrdi
  have hrax1 : ∀ s rest, ctx = s :: rest → rb1.readReg64 .rax = s.sib.rootPtr := fun s rest h => by
    rw [readReg64_of_regs_eq hregs1]; exact hrax s rest h
  have hNonNull : (rbPlugZipper ctx x).rootPtr ≠ 0#64 →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xb9#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb1 ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper ctx x).rootPtr ∗
          RbPtrZipperOwn pay endNode x.rootPtr ctx ∗
          RbPtrTreeOwn pay (rbZipperPar endNode ctx) x)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    intro hrtNe
    rm_jcc_f 0xb9, [0x0f#8, 0x84#8, 0x7d#8, 0x02#8, 0x00#8, 0x00#8], .e, 0x27d#64, (by
      have h : evalCond .e rb1.rflags = decide ((rbPlugZipper ctx x).rootPtr = 0#64) := by
        rw [evalCond, hzf1]; exact evalCond_e_logic64 _ _
      rw [h]; simp [hrtNe])
    rm_test_r8 0xbf, [0x45#8, 0x84#8, 0xc9#8], .r9b, hr9b1, rb2, hag2
    have hok2 : RmRegsOk rb rb2 := RmRegsOk.agreeAf (RmRegsOk.mkFlags hok1 (computeLogicFlags_df _ _ _)) hag2
    have ⟨hregs2, _, _, _, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    cases yB with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hzf2
      rm_jcc_t 0xc2, 0x33c, [0x0f#8, 0x84#8, 0x74#8, 0x02#8, 0x00#8, 0x00#8], .e, 0x274#64,
        (by rw [evalCond, hzf2, logic8_zf]; decide)
      have hxE : x = .empty := hyRedEmpty rfl
      subst hxE
      refine X86.Reaches.mono_pre (by sep_perm)
        (k_ret (off := 0x33c) hext hreal (by decide) (by decide) (by decide) hok2.rsp hok2.toSysvPreserved ?_)
      have hfold := rbRemTreePost_of_zipper (pay := pay) (endNode := endNode) (remEntries := remEntries)
        (sub := .empty) (zctx := ctx) (bh := 0) hent trivial rfl
        (by cases ctx <;> simp [RbZipperCompat]) hctxCwf hctxBh hallNe
      exact X86.Entails.trans (by sep_perm) hfold
    | true =>
      simp only [↓reduceIte] at hzf2
      rm_jcc_f 0xc2, [0x0f#8, 0x84#8, 0x74#8, 0x02#8, 0x00#8, 0x00#8], .e, 0x274#64,
        (by rw [evalCond, hzf2, logic8_zf]; decide)
      have hr8b2 : rb2.readReg8 .r8b = isEmptyByte x := by
        rw [readReg8_of_regs_eq hregs2]; exact hr8b1
      have hrcx2 : rb2.readReg64 .rcx = x.rootPtr := by rw [readReg64_of_regs_eq hregs2]; exact hrcx1
      have hrdi2 : rb2.readReg64 .rdi = (rbPlugZipper ctx x).rootPtr := by rw [readReg64_of_regs_eq hregs2]; exact hrdi1
      have hrax2 : ∀ s rest, ctx = s :: rest → rb2.readReg64 .rax = s.sib.rootPtr := fun s rest h => by
        rw [readReg64_of_regs_eq hregs2]; exact hrax1 s rest h
      rm_test_r8 0xc8, [0x45#8, 0x84#8, 0xc0#8], .r8b, hr8b2, rb3, hag3
      have hok3 : RmRegsOk rb rb3 := RmRegsOk.agreeAf (RmRegsOk.mkFlags hok2 (computeLogicFlags_df _ _ _)) hag3
      have ⟨hregs3, _, _, _, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
      cases x with
      | empty =>
        dsimp only [isEmptyByte] at hzf3
        rm_jcc_t 0xcb, 0xf0, [0x75#8, 0x23#8], .ne, 0x23#64, (by rw [evalCond, hzf3, not_logic8_zf]; decide)
        cases ctx with
        | nil => exact absurd rfl hrtNe
        | cons step rest =>
          have hrax3 : rb3.readReg64 .rax = step.sib.rootPtr := by
            rw [readReg64_of_regs_eq hregs3]; exact hrax2 step rest rfl
          have hrdi3 : rb3.readReg64 .rdi = (rbPlugZipper (step :: rest) .empty).rootPtr := by
            rw [readReg64_of_regs_eq hregs3]; exact hrdi2
          exact rm_fixup_loop hext hreal rest step .empty 0 rb3 hrax3 hrdi3 hok3
            trivial rfl hctxCwf hctxBh hent hallNe
      | node xn xb xd xl xr =>
        dsimp only [isEmptyByte] at hzf3
        rm_jcc_f 0xcb, [0x75#8, 0x23#8], .ne, 0x23#64, (by rw [evalCond, hzf3, not_logic8_zf]; decide)
        have ⟨hxb, hxl, hxr⟩ := rbNode_bh_zero_red hxCwf hxBh
        subst hxb hxl hxr
        have hrcx3 : rb3.readReg64 .rcx = xn := by rw [readReg64_of_regs_eq hregs3]; exact hrcx2
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        rm_mov_m8i 0xcd, [0xc6#8, 0x41#8, 0x18#8, 0x01#8], .rcx, 24#64, 1#64, hrcx3
        have hrtEq : (rbPlugZipper ctx (.node xn true xd .empty .empty)).rootPtr =
            (rbPlugZipper ctx (.node xn false xd .empty .empty)).rootPtr := by
          rw [rbPlugZipper_rootPtr, rbPlugZipper_rootPtr]; rfl
        have hent' : (rbPlugZipper ctx (.node xn true xd .empty .empty)).toEntries = remEntries := by
          rw [← hent, rbPlugZipper_toEntries_eq, rbPlugZipper_toEntries_eq]; rfl
        have hallNe' : (rbPlugZipper ctx (.node xn true xd .empty .empty)).AllPtrsNe endNode :=
          RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
        refine X86.Reaches.mono_pre (by sep_perm)
          (k_ret (off := 0xd1) hext hreal (by decide) (by decide) (by decide) hok3.rsp hok3.toSysvPreserved ?_)
        have hfold := rbRemTreePost_of_zipper (pay := pay) (endNode := endNode) (remEntries := remEntries)
          (sub := .node xn true xd .empty .empty) (zctx := ctx) (bh := 1) hent'
          ⟨by simp, trivial, trivial⟩ (by simp [RbPtrTree.blackHeight?])
          (by cases ctx <;> simp [RbZipperCompat]) hctxCwf hctxBh hallNe'
        rw [hrtEq] at hfold
        exact X86.Entails.trans (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) hfold
  cases ctx with
  | nil =>
    cases x with
    | empty =>
      dsimp only [rbPlugZipper, RbPtrTree.rootPtr] at hzf1 hent hallNe ⊢
      rm_jcc_t 0xb9, 0x33c, [0x0f#8, 0x84#8, 0x7d#8, 0x02#8, 0x00#8, 0x00#8], .e, 0x27d#64,
        (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
      refine X86.Reaches.mono_pre (by sep_perm)
        (k_ret (off := 0x33c) hext hreal (by decide) (by decide) (by decide) hok1.rsp hok1.toSysvPreserved ?_)
      exact X86.Entails.trans (by dsimp only [RbPtrZipperOwn, RbPtrTreeOwn]; sep_perm)
        (rbRemTreePost_intro (newTree := .empty) hent RbPtrTree.rbInv_init hallNe)
    | node xn xb xd xl xr =>
      rm_wf_node hwf
      exact X86.Reaches.mono_pre (by sep_perm) (hNonNull hwf.1)
  | cons s rest =>
    rw [rbPlugZipper_rootPtr] at hNonNull ⊢
    rm_zip_wf x.rootPtr, s, rest, hwf
    exact X86.Reaches.mono_pre (by sep_perm) (hNonNull hwf.1)

/-! ## 4. Unlinking `y = z` (`0x034..0x0b6`) -/

/-- Unlinks `y = z` when `x` (`rcx`) is already chosen (`x = zr` or `x = zl`, with `x.parent` updated
    when `x ≠ empty`), entering at `0x04a`, detaching `z` into `RbUnlinkedNodeOwn`, and calling
    `rm_post_splice` at `0x0b6`. -/
private theorem rm_unlink_y_eq_z_04a {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode z : BitVec 64} {cap : Nat}
    {zB : Bool} {zData : α} {zl zr x : RbPtrTree α}
    {zctx : List (RbPtrStep α)} {remEntries : List (BitVec 64 × α)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrdi : rbMid.readReg64 .rdi = rbZipperRootPtr z zctx)
    (hrsi : rbMid.readReg64 .rsi = z) (hrdx : rbMid.readReg64 .rdx = z)
    (hrcx : rbMid.readReg64 .rcx = x.rootPtr)
    (hr9 : rbMid.readReg64 .r9 = rbZipperPar endNode zctx)
    (hr8b : rbMid.readReg8 .r8b = isEmptyByte x)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some 0)
    (hzRedEmpty : zB = false → x = .empty)
    (hzctxCwf : RbZipperColorWf zctx) (hzctxBh : RbZipperBh zctx (if zB then 1 else 0))
    (hzCompat : RbZipperCompat zctx zB)
    (hent : (rbPlugZipper zctx x).toEntries = remEntries)
    (hallNe : (rbPlugZipper zctx x).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x4a#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr z zctx) ∗
        RbPtrZipperOwn pay endNode z zctx ∗
        RbNodeFieldsOwn pay z zl.rootPtr zr.rootPtr (rbZipperPar endNode zctx) zB zData ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) x)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
  have h06b : ∀ (rbJ : X86Regs),
      rbJ.readReg64 .rdi = (rbPlugZipper zctx x).rootPtr →
      rbJ.readReg64 .rsi = z → rbJ.readReg64 .rdx = z →
      rbJ.readReg64 .rcx = x.rootPtr →
      rbJ.readReg8 .r8b = (isEmptyByte x) →
      (∀ s rest, zctx = s :: rest → rbJ.readReg64 .rax = s.sib.rootPtr) →
      RmRegsOk rb rbJ →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x6b#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbJ ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper zctx x).rootPtr ∗
          RbPtrZipperOwn pay endNode x.rootPtr zctx ∗
          RbNodeFieldsOwn pay z zl.rootPtr zr.rootPtr (rbZipperPar endNode zctx) zB zData ∗
          RbPtrTreeOwn pay (rbZipperPar endNode zctx) x)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
    intro rbJ hrdiJ hrsiJ hrdxJ hrcxJ hr8bJ hraxJ hokJ
    dsimp only [RbNodeFieldsOwn]
    rm_movzx 0x6b, [0x44#8, 0x0f#8, 0xb6#8, 0x4a#8, 0x18#8], .r9, .rdx, 24#64, hrdxJ
    rm_cmp_rr 0x70, [0x48#8, 0x39#8, 0xf2#8], .rdx, .rsi,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrdxJ]),
      (by rw [readReg64_writeReg64_ne _ (by decide), hrsiJ])
    rm_jcc_t 0x73, 0xb6, [0x74#8, 0x41#8], .e, 0x41#64, (by simp [evalCond_e_sub64])
    -- Frame out `RbUnlinkedNodeOwn pay z zData` and finish via `rm_post_splice`
    have hPost := rm_post_splice (pay := pay) (retAddr := retAddr) (endNode := endNode) (cap := cap) (remEntries := remEntries)
      (ctx := zctx) (x := x) (yB := zB) hext hreal
      (rbMid := { rbJ.writeReg64 .r9 (BitVec.zeroExtend 64 (if zB then 1#8 else 0#8)) with
        rflags := (computeSub .Q64 z z false (rbJ.writeReg64 .r9 _).rflags.df).2 })
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdiJ])
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcxJ])
      (by exact (readReg8_writeReg64_eq (r8 := .r9b) _ rfl _).trans (colorByte_trunc zB))
      (by rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8bJ])
      (fun s rest h => by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)]; exact hraxJ s rest h)
      (RmRegsOk.mkFlags (RmRegsOk.write64 (r := .r9) hokJ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (computeSub_df _ _ _ _ _))
      hxCwf hxBh hzRedEmpty hzctxCwf hzctxBh hzCompat hent hallNe
    refine X86.Reaches.mono_pre ?_ (X86.Reaches.mono_post (fun _ => post_frame_unlinked)
      (X86.Reaches.frame (R := RbUnlinkedNodeOwn pay z zData) hPost))
    · refine X86.Entails.trans (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbNodeFieldsOwn]; sep_perm :
          _ ⊢ (X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbPlugZipper zctx x).rootPtr ∗
            RbPtrZipperOwn pay endNode x.rootPtr zctx ∗ RbPtrTreeOwn pay (rbZipperPar endNode zctx) x) ∗
            RbNodeFieldsOwn pay z zl.rootPtr zr.rootPtr (rbZipperPar endNode zctx) zB zData))) (by sep_perm))
        (X86.sepConj_mono_right _ (rbUnlinkedNodeOwn_intro pay z zl.rootPtr zr.rootPtr (rbZipperPar endNode zctx) zB zData))
  cases zctx with
  | nil =>
    dsimp only [RbPtrZipperOwn, rbZipperPar, rbZipperRootPtr] at hrdi hr9 ⊢
    rm_mov_rm0 0x4a, [0x49#8, 0x8b#8, 0x01#8], .rax, .r9, hr9
    rm_cmp_rr 0x4d, [0x48#8, 0x39#8, 0xc2#8], .rdx, .rax,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrdx]), (readReg64_writeReg64_eq _ _ _)
    rm_jcc_t 0x50, 0x58, [0x74#8, 0x06#8], .e, 6#64, (by simp [evalCond_e_sub64])
    rm_mov_mr0 0x58, [0x49#8, 0x89#8, 0x09#8], .r9, .rcx,
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr9]),
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx])
    rm_cmp_rr 0x5b, [0x48#8, 0x39#8, 0xfa#8], .rdx, .rdi,
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]),
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi])
    rm_jcc_t 0x5e, 0x66, [0x74#8, 0x06#8], .e, 6#64, (by simp [evalCond_e_sub64])
    rm_xor_self 0x66, [0x31#8, 0xc0#8], .rax, rb1, hag1
    have hok1 : RmRegsOk rb rb1 :=
      RmRegsOk.agreeAf (RmRegsOk.mkFlags
        (RmRegsOk.write64 (r := .rax)
          (RmRegsOk.mkFlags (RmRegsOk.mkFlags (RmRegsOk.write64 (r := .rax) hok _
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (computeSub_df _ _ _ _ _)) (computeSub_df _ _ _ _ _))
          _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (computeLogicFlags_df _ _ _)) hag1
    have ⟨hregs1, _, _, _, _, _, _, _⟩ := agreeExcept_af_all hag1
    have hrsi1 : rb1.readReg64 .rsi = z := by
      rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide),
        readReg64_mk_flags, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsi]
    have hrdx1 : rb1.readReg64 .rdx = z := by
      rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide),
        readReg64_mk_flags, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]
    have hrcx1 : rb1.readReg64 .rcx = x.rootPtr := by
      rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide),
        readReg64_mk_flags, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx]
    have hr8b1 : rb1.readReg8 .r8b = isEmptyByte x := by
      rw [readReg8_of_regs_eq hregs1, readReg8_writeReg64_ne _ _ (by decide),
        readReg8_mk_flags, readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8b]
    rm_mov_rr 0x68, [0x48#8, 0x89#8, 0xcf#8], .rdi, .rcx, hrcx1
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [rbPlugZipper, RbPtrZipperOwn, rbZipperPar]; sep_perm)))
      (h06b _ (readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_writeReg64_ne _ (by decide), hrsi1])
        (by rw [readReg64_writeReg64_ne _ (by decide), hrdx1])
        (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1])
        (by rw [readReg8_writeReg64_ne _ _ (by decide), hr8b1])
        (fun _ _ h => by cases h) (by rm_ok_w64 hok1))
  | cons step rest =>
    have hrtEq : (rbPlugZipper (step :: rest) x).rootPtr = rbZipperRootPtr z (step :: rest) := by
      rw [rbPlugZipper_rootPtr]; exact rbZipperRootPtr_cons_eq x.rootPtr z step rest
    cases step with
    | left p pB pd pSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr] at hr9 ⊢
      rm_mov_rm0 0x4a, [0x49#8, 0x8b#8, 0x01#8], .rax, .r9, hr9
      rm_cmp_rr 0x4d, [0x48#8, 0x39#8, 0xc2#8], .rdx, .rax,
        (by rw [readReg64_writeReg64_ne _ (by decide), hrdx]), (readReg64_writeReg64_eq _ _ _)
      rm_jcc_t 0x50, 0x58, [0x74#8, 0x06#8], .e, 6#64, (by simp [evalCond_e_sub64])
      rm_mov_mr0 0x58, [0x49#8, 0x89#8, 0x09#8], .r9, .rcx,
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr9]),
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx])
      rm_cmp_rr 0x5b, [0x48#8, 0x39#8, 0xfa#8], .rdx, .rdi,
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]),
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi])
      -- `z ≠ rbZipperRootPtr z (.left p pB pd pSib :: rest)` by `ptsToU64` disjointness!
      have hne_go : z ≠ rbZipperRootPtr z (.left p pB pd pSib :: rest) →
          X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x5e#64)
            (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗
              X86.regsOwn { rbMid.writeReg64 .rax z with
                rflags := (computeSub .Q64 z (rbZipperRootPtr z (.left p pB pd pSib :: rest)) false
                  (computeSub .Q64 z z false (rbMid.writeReg64 .rax z).rflags.df).2.df).2 } ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbZipperRootPtr z (.left p pB pd pSib :: rest)) ∗
              RbPtrZipperOwn pay endNode p rest ∗
              X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full pSib.rootPtr ∗
              X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
              X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗
              RbNodePay pay p pd ∗ RbPtrTreeOwn pay p pSib ∗
              RbNodeFieldsOwn pay z zl.rootPtr zr.rootPtr p zB zData ∗
              RbPtrTreeOwn pay p x)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
        intro hne
        rm_jcc_f 0x5e, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond_e_sub64]; simp [hne])
        rm_mov_rm 0x60, [0x49#8, 0x8b#8, 0x41#8, 0x08#8], .rax, .r9, 8#64,
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr9])
        rm_jmp 0x64, 0x6b, [0xeb#8, 0x05#8], 5#64
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by rw [hrtEq]; dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
          (h06b _
            (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi, hrtEq])
            (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsi])
            (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx])
            (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx])
            (by rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8b])
            (fun s r h => by injection h with hs hr; subst hs hr; exact readReg64_writeReg64_eq _ _ _)
            (RmRegsOk.write64 (r := .rax)
              (RmRegsOk.mkFlags (RmRegsOk.mkFlags (RmRegsOk.write64 (r := .rax) hok _
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (computeSub_df _ _ _ _ _)) (computeSub_df _ _ _ _ _))
              _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      cases rest with
      | nil =>
        rm_pts_ne z, p, hne
        exact X86.Reaches.mono_pre (by dsimp only [RbNodeFieldsOwn]; sep_perm) (hne_go hne)
      | cons s2 rest' =>
        rm_zip_ne z, p, s2, rest', hne
        exact X86.Reaches.mono_pre (by dsimp only [RbNodeFieldsOwn]; sep_perm) (hne_go hne)
    | right p pB pd pSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr] at hr9 ⊢
      rm_mov_rm0 0x4a, [0x49#8, 0x8b#8, 0x01#8], .rax, .r9, hr9
      have hne_go : z ≠ pSib.rootPtr →
          X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x4d#64)
            (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn (rbMid.writeReg64 .rax pSib.rootPtr) ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbZipperRootPtr z (.right p pB pd pSib :: rest)) ∗
              RbPtrZipperOwn pay endNode p rest ∗
              X86.ptsToU64 p .full pSib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full z ∗
              X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
              X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗
              RbNodePay pay p pd ∗ RbPtrTreeOwn pay p pSib ∗
              RbNodeFieldsOwn pay z zl.rootPtr zr.rootPtr p zB zData ∗
              RbPtrTreeOwn pay p x)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
        intro hne
        rm_cmp_rr 0x4d, [0x48#8, 0x39#8, 0xc2#8], .rdx, .rax,
          (by rw [readReg64_writeReg64_ne _ (by decide), hrdx]), (readReg64_writeReg64_eq _ _ _)
        rm_jcc_f 0x50, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond_e_sub64]; simp [hne])
        rm_mov_mr 0x52, [0x49#8, 0x89#8, 0x49#8, 0x08#8], .r9, 8#64, .rcx,
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr9]),
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx])
        rm_jmp 0x56, 0x6b, [0xeb#8, 0x13#8], 0x13#64
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by rw [hrtEq]; dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
          (h06b _
            (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi, hrtEq])
            (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsi])
            (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx])
            (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx])
            (by rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8b])
            (fun s r h => by injection h with hs hr; subst hs hr; rw [readReg64_mk_flags]; exact readReg64_writeReg64_eq _ _ _)
            (RmRegsOk.mkFlags (RmRegsOk.write64 (r := .rax) hok _
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (computeSub_df _ _ _ _ _)))
      cases pSib with
      | empty =>
        rm_wf_pay z, hwf
        exact X86.Reaches.mono_pre (by dsimp only [RbNodeFieldsOwn]; sep_perm) (hne_go hwf.1)
      | node sn sb sd sl sr =>
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr] at hne_go ⊢
        rm_pts_ne z, sn, hne
        exact X86.Reaches.mono_pre (by sep_perm) (hne_go hne)

/-! ## 5. Successor Swap `y ≠ z` (`0x06b..0x0b6`) & `__tree_min` Descent (`0x020..0x06b`) -/

/-- Updates the top parent pointer inside a non-empty `RbPtrZipperOwn pay oldPar hole (s :: rest)`
    via `0x0a2: mov %rdx, 0x10(%r10)` where `r10 = rbZipperRootPtr hole (s :: rest)` and `rdx = newPar`. -/
private theorem rm_reparent_zipper_top {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rbMid : X86Regs} {oldPar newPar : BitVec 64} {Q : BitVec 64 → X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true) :
    ∀ {hole : BitVec 64} {R : X86.SepProp} (s : RbPtrStep α) (rest : List (RbPtrStep α)),
      rbMid.readReg64 .r10 = rbZipperRootPtr hole (s :: rest) →
      rbMid.readReg64 .rdx = newPar →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xa6#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
          RbPtrZipperOwn pay newPar hole (s :: rest) ∗ R) Q →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xa2#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
          RbPtrZipperOwn pay oldPar hole (s :: rest) ∗ R) Q
  | hole, R, s, [], hr10, hrdx, hk => by
    cases s with
    | left n b d sib | right n b d sib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, rbZipperRootPtr, RbPtrStep.nodePtr] at hr10 hk ⊢
      rm_mov_mr 0xa2, [0x49#8, 0x89#8, 0x52#8, 0x10#8], .r10, 16#64, .rdx, hr10, hrdx
      exact X86.Reaches.mono_pre (by sep_perm) hk
  | hole, R, s, s2 :: rest', hr10, hrdx, hk => by
    have hrt : rbZipperRootPtr hole (s :: s2 :: rest') = rbZipperRootPtr s.nodePtr (s2 :: rest') := rfl
    rw [hrt] at hr10
    rw [RbPtrZipperOwn] at hk ⊢
    dsimp only [rbZipperPar] at hk ⊢
    exact X86.Reaches.mono_pre (by sep_perm)
      (rm_reparent_zipper_top (pay := pay) (oldPar := oldPar) (newPar := newPar)
        hext hreal (hole := s.nodePtr) (R := RbPtrStepOwn pay s2.nodePtr hole s ∗ R)
        s2 rest' hr10 hrdx (X86.Reaches.mono_pre (by sep_perm) hk))

/-- Successor swap at `0x06b..0x0b6` (`y ≠ z`): replaces `z` with `y` inside `zctx`, sets
    `y.left := zl` (`zl ≠ empty`), `y.right := zrNew` (`ySteps` plugged with `yr`), copies `zB`,
    updates `rdi` if `z` was root, detaches `z` into `RbUnlinkedNodeOwn`, and finishes via `rm_post_splice`. -/
private theorem rm_swap_y_into_z {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode z y : BitVec 64} {cap : Nat}
    {zB yB : Bool} {zData yd : α}
    {zln : BitVec 64} {zlb : Bool} {zld : α} {zll zlr : RbPtrTree α}
    {yr : RbPtrTree α} {ySteps zctx : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hyNeZ : y ≠ z)
    (hrdi : rbMid.readReg64 .rdi = rbZipperRootPtr z zctx)
    (hrsi : rbMid.readReg64 .rsi = z) (hrdx : rbMid.readReg64 .rdx = y)
    (hrcx : rbMid.readReg64 .rcx = yr.rootPtr)
    (hr8b : rbMid.readReg8 .r8b = isEmptyByte yr)
    (hrax : rbMid.readReg64 .rax =
      ySibPtr zln ySteps)
    (hok : RmRegsOk rb rbMid)
    (hyrCwf : yr.ColorWf) (hyrBh : yr.blackHeight? = some 0)
    (hyRedEmpty : yB = false → yr = .empty)
    (hnewCtxCwf : RbZipperColorWf (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx))
    (hnewCtxBh : RbZipperBh (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx) (if yB then 1 else 0))
    (hnewCompat : RbZipperCompat (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx) yB)
    (hent : (rbPlugZipper (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx) yr).toEntries = remEntries)
    (hallNe : (rbPlugZipper (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx) yr).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x6b#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr z zctx) ∗
        RbPtrZipperOwn pay endNode z zctx ∗
        RbNodeFieldsOwn pay z zln (rbZipperRootPtr yr.rootPtr ySteps) (rbZipperPar endNode zctx) zB zData ∗
        RbPtrTreeOwn pay z (.node zln zlb zld zll zlr) ∗
        RbPtrZipperOwn pay z yr.rootPtr ySteps ∗
        RbPtrTreeOwn pay (rbZipperPar z ySteps) yr ∗
        RbNodeFieldsOwn pay y 0#64 yr.rootPtr (rbZipperPar z ySteps) yB yd)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
  let zl : RbPtrTree α := .node zln zlb zld zll zlr
  let newCtx : List (RbPtrStep α) := ySteps ++ .right y zB yd zl :: zctx
  have hrtNew : (rbPlugZipper newCtx yr).rootPtr = rbZipperRootPtr y zctx := by
    rw [rbPlugZipper_rootPtr]; exact rbZipperRootPtr_append_cons yr.rootPtr ySteps (.right y zB yd zl) zctx
  dsimp only [RbNodeFieldsOwn]
  rm_movzx 0x6b, [0x44#8, 0x0f#8, 0xb6#8, 0x4a#8, 0x18#8], .r9, .rdx, 24#64, hrdx
  rm_cmp_rr 0x70, [0x48#8, 0x39#8, 0xf2#8], .rdx, .rsi,
    (by rw [readReg64_writeReg64_ne _ (by decide), hrdx]),
    (by rw [readReg64_writeReg64_ne _ (by decide), hrsi])
  rm_jcc_f 0x73, [0x74#8, 0x41#8], .e, 0x41#64, (by rw [evalCond_e_sub64]; simp [hyNeZ])
  rm_mov_rm 0x75, [0x4c#8, 0x8b#8, 0x56#8, 0x10#8], .r10, .rsi, 16#64,
    (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsi])
  rm_mov_mr 0x79, [0x4c#8, 0x89#8, 0x52#8, 0x10#8], .rdx, 16#64, .r10,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]),
    (readReg64_writeReg64_eq _ _ _)
  let rb1 : X86Regs := ({ rbMid.writeReg64 .r9 (BitVec.zeroExtend 64 (if yB then 1#8 else 0#8)) with
    rflags := (computeSub .Q64 y z false (rbMid.writeReg64 .r9 (BitVec.zeroExtend 64 (if yB then 1#8 else 0#8))).rflags.df).2 }).writeReg64 .r10 (rbZipperPar endNode zctx)
  have hok1 : RmRegsOk rb rb1 :=
    RmRegsOk.write64 (r := .r10) (RmRegsOk.mkFlags
      (RmRegsOk.write64 (r := .r9) hok _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (computeSub_df _ _ _ _ _)) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrsi1 : rb1.readReg64 .rsi = z := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsi]
  have hrdx1 : rb1.readReg64 .rdx = y := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]
  have hrdi1 : rb1.readReg64 .rdi = rbZipperRootPtr z zctx := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi]
  have hrcx1 : rb1.readReg64 .rcx = yr.rootPtr := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx]
  have hrax1 : rb1.readReg64 .rax = ySibPtr zln ySteps := by
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrax]
  have hr9b1 : rb1.readReg8 .r9b = if yB then 1#8 else 0#8 := by
    rw [readReg8_writeReg64_ne _ _ (by decide)]
    exact (readReg8_writeReg64_eq (r8 := .r9b) _ rfl _).trans (colorByte_trunc yB)
  have hr8b1 : rb1.readReg8 .r8b = isEmptyByte yr := by
    rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8b]
  -- Shared continuation at `0x08b..0x0b6` after `y` has been linked into `z`'s parent in `zctx`
  have h08b : ∀ (rbJ : X86Regs),
      rbJ.readReg64 .rsi = z → rbJ.readReg64 .rdx = y →
      rbJ.readReg64 .rdi = rbZipperRootPtr z zctx → rbJ.readReg64 .rcx = yr.rootPtr →
      rbJ.readReg64 .rax = (ySibPtr zln ySteps) →
      rbJ.readReg8 .r9b = (if yB then 1#8 else 0#8) →
      rbJ.readReg8 .r8b = (isEmptyByte yr) →
      RmRegsOk rb rbJ →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x8b#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbJ ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr y zctx) ∗
          RbPtrZipperOwn pay endNode y zctx ∗
          X86.ptsToU64 z .full zln ∗ X86.ptsToU64 (z + 8#64) .full (rbZipperRootPtr yr.rootPtr ySteps) ∗
          X86.ptsToU64 (z + 16#64) .full (rbZipperPar endNode zctx) ∗
          X86.ptsToU8 (z + 24#64) .full (if zB then 1#8 else 0#8) ∗ RbNodePay pay z zData ∗
          RbPtrTreeOwn pay z zl ∗
          RbPtrZipperOwn pay z yr.rootPtr ySteps ∗
          RbPtrTreeOwn pay (rbZipperPar z ySteps) yr ∗
          X86.ptsToU64 y .full 0#64 ∗ X86.ptsToU64 (y + 8#64) .full yr.rootPtr ∗
          X86.ptsToU64 (y + 16#64) .full (rbZipperPar endNode zctx) ∗
          X86.ptsToU8 (y + 24#64) .full (if yB then 1#8 else 0#8) ∗ RbNodePay pay y yd)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
    intro rbJ hrsiJ hrdxJ hrdiJ hrcxJ hraxJ hr9bJ hr8bJ hokJ
    dsimp only [zl, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_mov_rm0 0x8b, [0x4c#8, 0x8b#8, 0x16#8], .r10, .rsi, hrsiJ
    rm_mov_mr0 0x8e, [0x4c#8, 0x89#8, 0x12#8], .rdx, .r10,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrdxJ]), (readReg64_writeReg64_eq _ _ _)
    rm_mov_mr 0x91, [0x49#8, 0x89#8, 0x52#8, 0x10#8], .r10, 16#64, .rdx,
      (readReg64_writeReg64_eq _ _ _), (by rw [readReg64_writeReg64_ne _ (by decide), hrdxJ])
    rm_mov_rm 0x95, [0x4c#8, 0x8b#8, 0x56#8, 0x08#8], .r10, .rsi, 8#64,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrsiJ])
    rm_mov_mr 0x99, [0x4c#8, 0x89#8, 0x52#8, 0x08#8], .rdx, 8#64, .r10,
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdxJ]),
      (readReg64_writeReg64_eq _ _ _)
    rm_test_rr 0x9d, [0x4d#8, 0x85#8, 0xd2#8], .r10, (readReg64_writeReg64_eq _ _ _), rb2, hag2
    have hok2 : RmRegsOk rb rb2 :=
      RmRegsOk.agreeAf (RmRegsOk.mkFlags
        (RmRegsOk.write64 (r := .r10) (RmRegsOk.write64 (r := .r10) hokJ _
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (computeLogicFlags_df _ _ _)) hag2
    have ⟨hregs2, _, _, _, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hrsi2 : rb2.readReg64 .rsi = z := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsiJ]
    have hrdx2 : rb2.readReg64 .rdx = y := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdxJ]
    have hrdi2 : rb2.readReg64 .rdi = rbZipperRootPtr z zctx := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdiJ]
    have hrcx2 : rb2.readReg64 .rcx = yr.rootPtr := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcxJ]
    have hr10_2 : rb2.readReg64 .r10 = rbZipperRootPtr yr.rootPtr ySteps := by
      rw [readReg64_of_regs_eq hregs2]; exact readReg64_writeReg64_eq _ _ _
    have hrax2 : rb2.readReg64 .rax = ySibPtr zln ySteps := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hraxJ]
    have hr9b2 : rb2.readReg8 .r9b = if yB then 1#8 else 0#8 := by
      rw [readReg8_of_regs_eq hregs2, readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide), hr9bJ]
    have hr8b2 : rb2.readReg8 .r8b = isEmptyByte yr := by
      rw [readReg8_of_regs_eq hregs2, readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg64_ne _ _ (by decide), hr8bJ]
    -- Shared continuation at `0x0a6..0x0b6` after `zrNew`'s top parent is updated to `y`
    have h0a6 :
        X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xa6#64)
          (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb2 ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbZipperRootPtr y zctx) ∗
            RbPtrZipperOwn pay endNode y zctx ∗
            X86.ptsToU64 z .full zln ∗ X86.ptsToU64 (z + 8#64) .full (rbZipperRootPtr yr.rootPtr ySteps) ∗
            X86.ptsToU64 (z + 16#64) .full (rbZipperPar endNode zctx) ∗
            X86.ptsToU8 (z + 24#64) .full (if zB then 1#8 else 0#8) ∗ RbNodePay pay z zData ∗
            RbPtrTreeOwn pay y zl ∗
            RbPtrZipperOwn pay y yr.rootPtr ySteps ∗
            RbPtrTreeOwn pay (rbZipperPar y ySteps) yr ∗
            X86.ptsToU64 y .full zln ∗ X86.ptsToU64 (y + 8#64) .full (rbZipperRootPtr yr.rootPtr ySteps) ∗
            X86.ptsToU64 (y + 16#64) .full (rbZipperPar endNode zctx) ∗
            X86.ptsToU8 (y + 24#64) .full (if yB then 1#8 else 0#8) ∗ RbNodePay pay y yd)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
      rm_movzx 0xa6, [0x44#8, 0x0f#8, 0xb6#8, 0x56#8, 0x18#8], .r10, .rsi, 24#64, hrsi2
      rm_mov_m8r 0xab, [0x44#8, 0x88#8, 0x52#8, 0x18#8], .rdx, 24#64, .r10b,
        (by rw [readReg64_writeReg64_ne _ (by decide), hrdx2]),
        ((readReg8_writeReg64_eq (r8 := .r10b) _ rfl _).trans (colorByte_trunc zB))
      rm_cmp_rr 0xaf, [0x48#8, 0x39#8, 0xf7#8], .rdi, .rsi,
        (by rw [readReg64_writeReg64_ne _ (by decide), hrdi2]),
        (by rw [readReg64_writeReg64_ne _ (by decide), hrsi2])
      have hfin : ∀ (rbF : X86Regs),
          rbF.readReg64 .rdi = rbZipperRootPtr y zctx →
          rbF.readReg64 .rcx = yr.rootPtr →
          rbF.readReg8 .r9b = (if yB then 1#8 else 0#8) →
          rbF.readReg8 .r8b = (isEmptyByte yr) →
          rbF.readReg64 .rax = (ySibPtr zln ySteps) →
          RmRegsOk rb rbF →
          X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xb6#64)
            (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbF ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbZipperRootPtr y zctx) ∗
              RbPtrZipperOwn pay endNode y zctx ∗
              X86.ptsToU64 z .full zln ∗ X86.ptsToU64 (z + 8#64) .full (rbZipperRootPtr yr.rootPtr ySteps) ∗
              X86.ptsToU64 (z + 16#64) .full (rbZipperPar endNode zctx) ∗
              X86.ptsToU8 (z + 24#64) .full (if zB then 1#8 else 0#8) ∗ RbNodePay pay z zData ∗
              RbPtrTreeOwn pay y zl ∗
              RbPtrZipperOwn pay y yr.rootPtr ySteps ∗
              RbPtrTreeOwn pay (rbZipperPar y ySteps) yr ∗
              X86.ptsToU64 y .full zln ∗ X86.ptsToU64 (y + 8#64) .full (rbZipperRootPtr yr.rootPtr ySteps) ∗
              X86.ptsToU64 (y + 16#64) .full (rbZipperPar endNode zctx) ∗
              X86.ptsToU8 (y + 24#64) .full (if zB then 1#8 else 0#8) ∗ RbNodePay pay y yd)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
        intro rbF hrdiF hrcxF hr9bF hr8bF hraxF hokF
        have hPost := rm_post_splice (pay := pay) (retAddr := retAddr) (endNode := endNode) (cap := cap) (remEntries := remEntries)
          (ctx := newCtx) (x := yr) (yB := yB) hext hreal (rbMid := rbF)
          (by rw [hrtNew]; exact hrdiF) hrcxF hr9bF hr8bF
          (fun s r h => by cases ySteps with
            | nil => injection h with hs hr; subst hs hr; exact hraxF
            | cons a rest => injection h with hs hr; subst hs hr; exact hraxF)
          hokF hyrCwf hyrBh hyRedEmpty hnewCtxCwf hnewCtxBh hnewCompat hent hallNe
        have hConcat := rbPtrZipperOwn_append_cons (pay := pay) (endNode := endNode)
          (s := .right y zB yd zl) (zctx := zctx) (hole := yr.rootPtr) ySteps
        have hUnl := rbUnlinkedNodeOwn_intro pay z zln (rbZipperRootPtr yr.rootPtr ySteps) (rbZipperPar endNode zctx) zB zData
        refine X86.Reaches.mono_pre ?_ (X86.Reaches.mono_post (fun _ => post_frame_unlinked)
          (X86.Reaches.frame (R := RbUnlinkedNodeOwn pay z zData) hPost))
        · rw [hrtNew, rbZipperPar_append_cons]
          refine X86.Entails.trans (by dsimp only [RbNodeFieldsOwn, RbPtrStepOwn, RbPtrStep.nodePtr, zl, RbPtrTree.rootPtr]; sep_perm :
              _ ⊢ (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbF ∗
                X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                X86.ptsToU64 endNode .full (rbZipperRootPtr y zctx) ∗
                (RbPtrZipperOwn pay y yr.rootPtr ySteps ∗
                  RbPtrStepOwn pay (rbZipperPar endNode zctx) (rbZipperRootPtr yr.rootPtr ySteps) (.right y zB yd zl) ∗
                  RbPtrZipperOwn pay endNode y zctx) ∗
                RbPtrTreeOwn pay (rbZipperPar y ySteps) yr ∗
                RbNodeFieldsOwn pay z zln (rbZipperRootPtr yr.rootPtr ySteps) (rbZipperPar endNode zctx) zB zData)) ?_
          exact X86.Entails.trans
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono hConcat (X86.sepConj_mono_right _ hUnl)))))))
            (by sep_perm)
      cases zctx with
      | nil =>
        rm_cmov 0xb2, [0x48#8, 0x0f#8, 0x44#8, 0xfa#8], .e, .rdi, .rdx, true,
          (by simp [evalCond_e_sub64, rbZipperRootPtr]),
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx2])
        simp only [↓reduceIte]
        exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by sep_perm)))
          (hfin _ (readReg64_writeReg64_eq _ .rdi y)
            (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx2])
            (by rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr9b2])
            (by rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8b2])
            (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrax2])
            (RmRegsOk.write64 (r := .rdi) (RmRegsOk.mkFlags
              (RmRegsOk.write64 (r := .r10) hok2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (computeSub_df _ _ _ _ _)) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      | cons gpS gpRest =>
        rm_zip_ne z, y, gpS, gpRest, hne
        have hne' : rbZipperRootPtr z (gpS :: gpRest) ≠ z := by
          intro heq; exact hne (by simpa [rbZipperRootPtr] using heq.symm)
        rm_cmov 0xb2, [0x48#8, 0x0f#8, 0x44#8, 0xfa#8], .e, .rdi, .rdx, false,
          (by rw [evalCond_e_sub64]; simp [hne']),
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx2])
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by sep_perm)))
          (hfin _
            (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi2]; exact rbZipperRootPtr_cons_eq z y gpS gpRest)
            (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcx2])
            (by rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr9b2])
            (by rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8b2])
            (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrax2])
            (RmRegsOk.mkFlags
              (RmRegsOk.write64 (r := .r10) hok2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              (computeSub_df _ _ _ _ _)))
    -- Update top parent of `zrNew` (`ySteps = []` vs `ySteps = s :: rest`) at `0x0a0..0x0a6`
    cases ySteps with
    | nil =>
      dsimp only [rbZipperRootPtr, rbZipperPar, RbPtrZipperOwn] at hr10_2 hzf2 h0a6 ⊢
      cases yr with
      | empty =>
        rm_jcc_t 0xa0, 0xa6, [0x74#8, 0x04#8], .e, 4#64, (by rw [evalCond, hzf2]; exact evalCond_e_logic64 0#64 _)
        exact X86.Reaches.mono_pre (by dsimp only [zl, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) h0a6
      | node yrn yrb yrd yrl yrr =>
        rm_wf_node_at yrn, hwf
        rm_jcc_f 0xa0, [0x74#8, 0x04#8], .e, 4#64, (by
          have h : evalCond .e rb2.rflags = decide (yrn = 0#64) := by rw [evalCond, hzf2]; exact evalCond_e_logic64 yrn _
          rw [h]; simp [hwf.1])
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        rm_mov_mr 0xa2, [0x49#8, 0x89#8, 0x52#8, 0x10#8], .r10, 16#64, .rdx, hr10_2, hrdx2
        exact X86.Reaches.mono_pre (by dsimp only [zl, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) h0a6
    | cons ys yRest =>
      rm_zip_wf yr.rootPtr, ys, yRest, hwf
      rm_jcc_f 0xa0, [0x74#8, 0x04#8], .e, 4#64, (by
        have h : evalCond .e rb2.rflags = decide (rbZipperRootPtr yr.rootPtr (ys :: yRest) = 0#64) := by
          rw [evalCond, hzf2]; exact evalCond_e_logic64 _ _
        rw [h]; simp [hwf.1])
      exact X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by sep_perm)))
        (rm_reparent_zipper_top (pay := pay) (oldPar := z) (newPar := y) hext hreal ys yRest hr10_2 hrdx2
          (X86.Reaches.mono_pre (by dsimp only [zl, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr, rbZipperPar]; sep_perm) h0a6))
  -- Link `y` into `z`'s parent in `zctx` (`0x07d..0x08b`)
  cases zctx with
  | nil =>
    dsimp only [RbPtrZipperOwn, rbZipperPar, rbZipperRootPtr] at hrdi1 ⊢
    rm_cmp_rm0 0x7d, [0x49#8, 0x3b#8, 0x32#8], .rsi, .r10, hrsi1, (readReg64_writeReg64_eq _ _ _)
    rm_jcc_t 0x80, 0x88, [0x74#8, 0x06#8], .e, 6#64, (by simp [evalCond_e_sub64])
    rm_mov_mr0 0x88, [0x49#8, 0x89#8, 0x12#8], .r10, .rdx,
      (by rw [readReg64_mk_flags, readReg64_writeReg64_eq]), hrdx1
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, rbZipperRootPtr, rbZipperPar]; sep_perm)))
      (h08b _ hrsi1 hrdx1 hrdi1 hrcx1 hrax1 hr9b1 hr8b1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)))
  | cons gpStep gpRest =>
    cases gpStep with
    | left gp gpB gpd gpSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr] at hrdi1 ⊢
      rm_cmp_rm0 0x7d, [0x49#8, 0x3b#8, 0x32#8], .rsi, .r10, hrsi1, (readReg64_writeReg64_eq _ _ _)
      rm_jcc_t 0x80, 0x88, [0x74#8, 0x06#8], .e, 6#64, (by simp [evalCond_e_sub64])
      rm_mov_mr0 0x88, [0x49#8, 0x89#8, 0x12#8], .r10, .rdx,
        (by rw [readReg64_mk_flags, readReg64_writeReg64_eq]), hrdx1
      have hrtEq : rbZipperRootPtr y (.left gp gpB gpd gpSib :: gpRest) =
          rbZipperRootPtr z (.left gp gpB gpd gpSib :: gpRest) := rbZipperRootPtr_cons_eq y z _ gpRest
      rw [← hrtEq]
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
        (h08b _ hrsi1 hrdx1 hrdi1 hrcx1 hrax1 hr9b1 hr8b1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)))
    | right gp gpB gpd gpSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr] at hrdi1 ⊢
      have hne_go : z ≠ gpSib.rootPtr →
          X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x7d#64)
            (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb1 ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbZipperRootPtr z (.right gp gpB gpd gpSib :: gpRest)) ∗
              RbPtrZipperOwn pay endNode gp gpRest ∗
              X86.ptsToU64 gp .full gpSib.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full z ∗
              X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode gpRest) ∗
              X86.ptsToU8 (gp + 24#64) .full (if gpB then 1#8 else 0#8) ∗
              RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp gpSib ∗
              X86.ptsToU64 z .full zln ∗ X86.ptsToU64 (z + 8#64) .full (rbZipperRootPtr yr.rootPtr ySteps) ∗
              X86.ptsToU64 (z + 16#64) .full gp ∗ X86.ptsToU8 (z + 24#64) .full (if zB then 1#8 else 0#8) ∗
              RbNodePay pay z zData ∗ RbPtrTreeOwn pay z zl ∗
              RbPtrZipperOwn pay z yr.rootPtr ySteps ∗ RbPtrTreeOwn pay (rbZipperPar z ySteps) yr ∗
              X86.ptsToU64 y .full 0#64 ∗ X86.ptsToU64 (y + 8#64) .full yr.rootPtr ∗
              X86.ptsToU64 (y + 16#64) .full gp ∗ X86.ptsToU8 (y + 24#64) .full (if yB then 1#8 else 0#8) ∗
              RbNodePay pay y yd)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
        intro hne
        rm_cmp_rm0 0x7d, [0x49#8, 0x3b#8, 0x32#8], .rsi, .r10, hrsi1, (readReg64_writeReg64_eq _ _ _)
        rm_jcc_f 0x80, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond_e_sub64]; simp [hne])
        rm_mov_mr 0x82, [0x49#8, 0x89#8, 0x52#8, 0x08#8], .r10, 8#64, .rdx,
          (by rw [readReg64_mk_flags, readReg64_writeReg64_eq]), hrdx1
        rm_jmp 0x86, 0x8b, [0xeb#8, 0x03#8], 3#64
        have hrtEq : rbZipperRootPtr y (.right gp gpB gpd gpSib :: gpRest) =
            rbZipperRootPtr z (.right gp gpB gpd gpSib :: gpRest) := rbZipperRootPtr_cons_eq y z _ gpRest
        rw [← hrtEq]
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
          (h08b _ hrsi1 hrdx1 hrdi1 hrcx1 hrax1 hr9b1 hr8b1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)))
      cases gpSib with
      | empty =>
        rm_wf_pay z, hwf
        exact X86.Reaches.mono_pre (by sep_perm) (hne_go hwf.1)
      | node sn sb sd sl sr =>
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr] at hne_go ⊢
        rm_pts_ne z, sn, hne
        exact X86.Reaches.mono_pre (by dsimp only [zl, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr, rbZipperPar]; sep_perm) (hne_go hne)

/-- Unlinks `y` (the leftmost node of `zr`, `y ≠ z`) at `0x02b..0x06b`, then calls `rm_swap_y_into_z`. -/
private theorem rm_unlink_succ_02b {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode z y : BitVec 64} {cap : Nat}
    {zB yB : Bool} {zData yd : α}
    {zln : BitVec 64} {zlb : Bool} {zld : α} {zll zlr : RbPtrTree α}
    {yr : RbPtrTree α} {ySteps zctx : List (RbPtrStep α)}
    {remEntries : List (BitVec 64 × α)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrdi : rbMid.readReg64 .rdi = rbZipperRootPtr z zctx)
    (hrsi : rbMid.readReg64 .rsi = z) (hrdx : rbMid.readReg64 .rdx = y)
    (hok : RmRegsOk rb rbMid)
    (hyrCwf : yr.ColorWf) (hyrBh : yr.blackHeight? = some 0)
    (hyRedEmpty : yB = false → yr = .empty)
    (hnewCtxCwf : RbZipperColorWf (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx))
    (hnewCtxBh : RbZipperBh (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx) (if yB then 1 else 0))
    (hnewCompat : RbZipperCompat (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx) yB)
    (hAllLeft : RbZipperAllLeft ySteps)
    (hent : (rbPlugZipper (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx) yr).toEntries = remEntries)
    (hallNe : (rbPlugZipper (ySteps ++ .right y zB yd (.node zln zlb zld zll zlr) :: zctx) yr).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x2b#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr z zctx) ∗
        RbPtrZipperOwn pay endNode z zctx ∗
        RbNodeFieldsOwn pay z zln (rbZipperRootPtr y ySteps) (rbZipperPar endNode zctx) zB zData ∗
        RbPtrTreeOwn pay z (.node zln zlb zld zll zlr) ∗
        RbPtrZipperOwn pay z y ySteps ∗
        RbNodeFieldsOwn pay y 0#64 yr.rootPtr (rbZipperPar z ySteps) yB yd ∗
        RbPtrTreeOwn pay y yr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
  -- First extract `y ≠ z` via `ptsToU64` disjointness
  dsimp only [RbNodeFieldsOwn]
  rm_pts_ne y, z, hyNeZ
  have h04a : ∀ (rbJ : X86Regs),
      rbJ.readReg64 .rdi = rbZipperRootPtr z zctx →
      rbJ.readReg64 .rsi = z → rbJ.readReg64 .rdx = y →
      rbJ.readReg64 .rcx = yr.rootPtr → rbJ.readReg64 .r9 = rbZipperPar z ySteps →
      rbJ.readReg8 .r8b = (isEmptyByte yr) →
      RmRegsOk rb rbJ →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x4a#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbJ ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr z zctx) ∗
          RbPtrZipperOwn pay endNode z zctx ∗
          RbNodeFieldsOwn pay z zln (rbZipperRootPtr y ySteps) (rbZipperPar endNode zctx) zB zData ∗
          RbPtrTreeOwn pay z (.node zln zlb zld zll zlr) ∗
          RbPtrZipperOwn pay z y ySteps ∗
          RbNodeFieldsOwn pay y 0#64 yr.rootPtr (rbZipperPar z ySteps) yB yd ∗
          RbPtrTreeOwn pay (rbZipperPar z ySteps) yr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
    intro rbJ hrdiJ hrsiJ hrdxJ hrcxJ hr9J hr8bJ hokJ
    cases ySteps with
    | nil =>
      dsimp only [RbPtrZipperOwn, rbZipperPar, rbZipperRootPtr, RbNodeFieldsOwn] at hr9J ⊢
      rm_mov_rm0 0x4a, [0x49#8, 0x8b#8, 0x01#8], .rax, .r9, hr9J
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      rm_pts_ne y, zln, hyNeZl
      rm_cmp_rr 0x4d, [0x48#8, 0x39#8, 0xc2#8], .rdx, .rax,
        (by rw [readReg64_writeReg64_ne _ (by decide), hrdxJ]), (readReg64_writeReg64_eq _ _ _)
      rm_jcc_f 0x50, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond_e_sub64]; simp [hyNeZl])
      rm_mov_mr 0x52, [0x49#8, 0x89#8, 0x49#8, 0x08#8], .r9, 8#64, .rcx,
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr9J]),
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcxJ])
      rm_jmp 0x56, 0x6b, [0xeb#8, 0x13#8], 0x13#64
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrZipperOwn, rbZipperPar, rbZipperRootPtr, RbPtrTree.rootPtr]; sep_perm)))
        (rm_swap_y_into_z (ySteps := []) hext hreal hyNeZ
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdiJ])
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsiJ])
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdxJ])
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcxJ])
          (by rw [readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8bJ])
          (by rw [readReg64_mk_flags]; exact readReg64_writeReg64_eq _ _ _)
          (RmRegsOk.mkFlags (RmRegsOk.write64 (r := .rax) hokJ _
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (computeSub_df _ _ _ _ _))
          hyrCwf hyrBh hyRedEmpty hnewCtxCwf hnewCtxBh hnewCompat hent hallNe)
    | cons ys yRest =>
      cases ys with
      | right _ _ _ _ => exact False.elim hAllLeft
      | left yp ypB ypd ySib =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr] at hr9J ⊢
        rm_mov_rm0 0x4a, [0x49#8, 0x8b#8, 0x01#8], .rax, .r9, hr9J
        rm_cmp_rr 0x4d, [0x48#8, 0x39#8, 0xc2#8], .rdx, .rax,
          (by rw [readReg64_writeReg64_ne _ (by decide), hrdxJ]), (readReg64_writeReg64_eq _ _ _)
        rm_jcc_t 0x50, 0x58, [0x74#8, 0x06#8], .e, 6#64, (by simp [evalCond_e_sub64])
        rm_mov_mr0 0x58, [0x49#8, 0x89#8, 0x09#8], .r9, .rcx,
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr9J]),
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcxJ])
        rm_cmp_rr 0x5b, [0x48#8, 0x39#8, 0xfa#8], .rdx, .rdi,
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdxJ]),
          (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdiJ])
        have hyNeRoot_go : y ≠ rbZipperRootPtr z zctx →
            X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x5e#64)
              (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗
                X86.regsOwn { rbJ.writeReg64 .rax y with
                  rflags := (computeSub .Q64 y (rbZipperRootPtr z zctx) false
                    (computeSub .Q64 y y false (rbJ.writeReg64 .rax y).rflags.df).2.df).2 } ∗
                X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                X86.ptsToU64 endNode .full (rbZipperRootPtr z zctx) ∗
                RbPtrZipperOwn pay endNode z zctx ∗
                RbNodeFieldsOwn pay z zln (rbZipperRootPtr y (.left yp ypB ypd ySib :: yRest)) (rbZipperPar endNode zctx) zB zData ∗
                RbPtrTreeOwn pay z (.node zln zlb zld zll zlr) ∗
                X86.ptsToU64 yp .full yr.rootPtr ∗ X86.ptsToU64 (yp + 8#64) .full ySib.rootPtr ∗
                X86.ptsToU64 (yp + 16#64) .full (rbZipperPar z yRest) ∗
                X86.ptsToU8 (yp + 24#64) .full (if ypB then 1#8 else 0#8) ∗
                RbNodePay pay yp ypd ∗ RbPtrTreeOwn pay yp ySib ∗ RbPtrZipperOwn pay z yp yRest ∗
                RbNodeFieldsOwn pay y 0#64 yr.rootPtr yp yB yd ∗
                RbPtrTreeOwn pay yp yr)
              (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
          intro hyNeRt
          rm_jcc_f 0x5e, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond_e_sub64]; simp [hyNeRt])
          rm_mov_rm 0x60, [0x49#8, 0x8b#8, 0x41#8, 0x08#8], .rax, .r9, 8#64,
            (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr9J])
          rm_jmp 0x64, 0x6b, [0xeb#8, 0x05#8], 5#64
          have hrtY : rbZipperRootPtr y (.left yp ypB ypd ySib :: yRest) =
              rbZipperRootPtr yr.rootPtr (.left yp ypB ypd ySib :: yRest) :=
            rbZipperRootPtr_cons_eq y yr.rootPtr _ yRest
          rw [hrtY]
          exact X86.Reaches.mono_pre
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
            (rm_swap_y_into_z (ySteps := .left yp ypB ypd ySib :: yRest) hext hreal hyNeZ
              (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdiJ])
              (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsiJ])
              (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdxJ])
              (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrcxJ])
              (by rw [readReg8_writeReg64_ne _ _ (by decide), readReg8_mk_flags, readReg8_writeReg64_ne _ _ (by decide), hr8bJ])
              (readReg64_writeReg64_eq _ _ _)
              (RmRegsOk.write64 (r := .rax)
                (RmRegsOk.mkFlags (RmRegsOk.mkFlags (RmRegsOk.write64 (r := .rax) hokJ _
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                  (computeSub_df _ _ _ _ _)) (computeSub_df _ _ _ _ _))
                _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              hyrCwf hyrBh hyRedEmpty hnewCtxCwf hnewCtxBh hnewCompat hent hallNe)
        cases zctx with
        | nil =>
          exact X86.Reaches.mono_pre (by dsimp only [RbNodeFieldsOwn]; sep_perm) (hyNeRoot_go hyNeZ)
        | cons gpS gpRest =>
          rm_zip_ne y, z, gpS, gpRest, hyNeRt
          exact X86.Reaches.mono_pre (by dsimp only [RbNodeFieldsOwn]; sep_perm) (hyNeRoot_go hyNeRt)
  -- Execute `0x02b..0x04a` (check `yr == 0`, set `r9 = y.parent`, update `yr.parent`, set `r8b`)
  rm_mov_rm 0x2b, [0x48#8, 0x8b#8, 0x4a#8, 0x08#8], .rcx, .rdx, 8#64, hrdx
  rm_test_rr 0x2f, [0x48#8, 0x85#8, 0xc9#8], .rcx, (readReg64_writeReg64_eq _ _ _), rb1, hag1
  have hok1 : RmRegsOk rb rb1 :=
    RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hok) (computeLogicFlags_df _ _ _)) hag1
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
  have hrdi1 : rb1.readReg64 .rdi = rbZipperRootPtr z zctx := by
    rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), hrdi]
  have hrsi1 : rb1.readReg64 .rsi = z := by
    rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), hrsi]
  have hrdx1 : rb1.readReg64 .rdx = y := by
    rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), hrdx]
  have hrcx1 : rb1.readReg64 .rcx = yr.rootPtr := by
    rw [readReg64_of_regs_eq hregs1]; exact readReg64_writeReg64_eq _ _ _
  cases yr with
  | empty =>
    rm_jcc_t 0x32, 0x41, [0x74#8, 0x0d#8], .e, 0x0d#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    rm_mov_rm 0x41, [0x4c#8, 0x8b#8, 0x4a#8, 0x10#8], .r9, .rdx, 16#64, hrdx1
    rm_mov_r8i 0x45, [0x41#8, 0xb0#8, 0x01#8], .r8b, 1#64
    rm_xor_self 0x48, [0x31#8, 0xc9#8], .rcx, rb2, hag2
    have hok2 : RmRegsOk rb rb2 :=
      RmRegsOk.agreeAf (RmRegsOk.mkFlags
        (RmRegsOk.write64 (r := .rcx) (RmRegsOk.write8 (r8 := .r8b)
          (RmRegsOk.write64 (r := .r9) hok1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (computeLogicFlags_df _ _ _)) hag2
    have ⟨hregs2, _, _, _, _, _, _, _⟩ := agreeExcept_af_all hag2
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbNodeFieldsOwn, RbPtrTreeOwn]; sep_perm)))
      (h04a rb2
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi1])
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi1])
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdx1])
        (by rw [readReg64_of_regs_eq hregs2]; exact readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), readReg64_writeReg64_eq])
        (by rw [readReg8_of_regs_eq hregs2, readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg8_eq]; rfl)
        hok2)
  | node yrn yrb yrd yrl yrr =>
    rm_wf_node_at yrn, hwf
    rm_jcc_f 0x32, [0x74#8, 0x0d#8], .e, 0x0d#64, (by
      have h : evalCond .e rb1.rflags = decide (yrn = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 yrn _
      rw [h]; simp [hwf.1])
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_mov_rm 0x34, [0x4c#8, 0x8b#8, 0x4a#8, 0x10#8], .r9, .rdx, 16#64, hrdx1
    rm_mov_mr 0x38, [0x4c#8, 0x89#8, 0x49#8, 0x10#8], .rcx, 16#64, .r9,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]), (readReg64_writeReg64_eq _ _ _)
    rm_xor_self 0x3c, [0x45#8, 0x31#8, 0xc0#8], .r8, rb2, hag2
    rm_jmp 0x3f, 0x4a, [0xeb#8, 0x09#8], 9#64
    have hok2 : RmRegsOk rb rb2 :=
      RmRegsOk.agreeAf (RmRegsOk.mkFlags
        (RmRegsOk.write64 (r := .r8) (RmRegsOk.write64 (r := .r9) hok1 _
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (computeLogicFlags_df _ _ _)) hag2
    have ⟨hregs2, _, _, _, _, _, _, _⟩ := agreeExcept_af_all hag2
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbNodeFieldsOwn, RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm)))
      (h04a rb2
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi1])
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi1])
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdx1])
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx1])
        (by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (by rw [readReg8_of_regs_eq hregs2]; exact (readReg8_writeReg64_eq (r8 := .r8b) _ rfl _).trans rfl)
        hok2)

/-- `__tree_min` left-spine descent loop (`0x020..0x029`) on a non-empty subtree `cur` of `z.right`,
    accumulating all-left steps `ySteps` until reaching the leftmost node `y`, then calling `rm_unlink_succ_02b`. -/
private theorem rm_tree_min_loop {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr endNode z : BitVec 64} {cap : Nat}
    {zB : Bool} {zData : α}
    {zln : BitVec 64} {zlb : Bool} {zld : α} {zll zlr : RbPtrTree α}
    {zctx : List (RbPtrStep α)} {remEntries : List (BitVec 64 × α)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true) :
    ∀ (curL : RbPtrTree α) (cn : BitVec 64) (cb : Bool) (cd : α) (curR : RbPtrTree α)
      (ySteps : List (RbPtrStep α)) (bhC : Nat) (rbMid : X86Regs),
      rbMid.readReg64 .rax = cn →
      rbMid.readReg64 .rdi = rbZipperRootPtr z zctx →
      rbMid.readReg64 .rsi = z →
      RmRegsOk rb rbMid →
      (RbPtrTree.node cn cb cd curL curR).ColorWf →
      (RbPtrTree.node cn cb cd curL curR).blackHeight? = some bhC →
      RbZipperColorWf (ySteps ++ .right z zB zData (.node zln zlb zld zll zlr) :: zctx) →
      RbZipperBh (ySteps ++ .right z zB zData (.node zln zlb zld zll zlr) :: zctx) bhC →
      RbZipperCompat (ySteps ++ .right z zB zData (.node zln zlb zld zll zlr) :: zctx) cb →
      RbZipperAllLeft ySteps →
      rbPlugEntries zctx ((RbPtrTree.node zln zlb zld zll zlr).toEntries ++
        (rbPlugZipper ySteps (.node cn cb cd curL curR)).toEntries) = remEntries →
      (rbPlugZipper (ySteps ++ .right z zB zData (.node zln zlb zld zll zlr) :: zctx)
        (.node cn cb cd curL curR)).AllPtrsNe endNode →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x20#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr z zctx) ∗
          RbPtrZipperOwn pay endNode z zctx ∗
          RbNodeFieldsOwn pay z zln (rbZipperRootPtr cn ySteps) (rbZipperPar endNode zctx) zB zData ∗
          RbPtrTreeOwn pay z (.node zln zlb zld zll zlr) ∗
          RbPtrZipperOwn pay z cn ySteps ∗
          RbPtrTreeOwn pay (rbZipperPar z ySteps) (.node cn cb cd curL curR))
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemPost pay endNode z zData remEntries) := by
  intro curL
  induction curL with
  | empty =>
    intro cn cb cd curR ySteps bhC rbMid hrax hrdi hrsi hok hcwf hbh hzcwf hzbh hcompat hallL hent hallNe
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_mov_rr 0x20, [0x48#8, 0x89#8, 0xc2#8], .rdx, .rax, hrax
    rm_mov_rm0 0x23, [0x48#8, 0x8b#8, 0x00#8], .rax, .rax,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrax])
    rm_test_rr 0x26, [0x48#8, 0x85#8, 0xc0#8], .rax, (readReg64_writeReg64_eq _ _ _), rb1, hag1
    have hok1 : RmRegsOk rb rb1 :=
      RmRegsOk.agreeAf (RmRegsOk.mkFlags
        (RmRegsOk.write64 (r := .rax) (RmRegsOk.write64 (r := .rdx) hok _
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (computeLogicFlags_df _ _ _)) hag1
    have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
    rm_jcc_f 0x29, [0x75#8, 0xf5#8], .ne, 0xfffffffffffffff5#64, (by
      rw [evalCond, hzf1]; simpa [evalCond] using evalCond_ne_logic64 0#64 _)
    have ⟨hyrCwf, hyrBh, hbhEq, hyRedEmpty⟩ := rbNode_empty_left_bh hcwf hbh
    subst hbhEq
    have hNewCwf := rbZipperColorWf_replace_node ySteps (y := cn) (yd := cd) hzcwf
    have hNewBh := rbZipperBh_replace_node ySteps (y := cn) (yd := cd) hzbh
    have hNewCompat : RbZipperCompat (ySteps ++ .right cn zB cd (.node zln zlb zld zll zlr) :: zctx) cb := by
      cases ySteps <;> exact hcompat
    have hNodeEnt : (RbPtrTree.node cn cb cd .empty curR).toEntries = (cn, cd) :: curR.toEntries := by
      simp [RbPtrTree.toEntries]
    have hNewEnt : (rbPlugZipper (ySteps ++ .right cn zB cd (.node zln zlb zld zll zlr) :: zctx) curR).toEntries = remEntries := by
      rw [← hent, rbPlugZipper_toEntries_eq, rbPlugEntries_append]
      dsimp only [rbPlugEntries]
      rw [rbPlugZipper_toEntries_eq, hNodeEnt, rbPlugEntries_allLeft_cons ySteps hallL (cn, cd) curR.toEntries]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hNewNe : (rbPlugZipper (ySteps ++ .right cn zB cd (.node zln zlb zld zll zlr) :: zctx) curR).AllPtrsNe endNode := by
      refine rbAllPtrsNe_of_mem_subset (t1 := rbPlugZipper (ySteps ++ .right z zB zData (.node zln zlb zld zll zlr) :: zctx) (.node cn cb cd .empty curR)) ?_ hallNe
      intro e he
      rw [rbPlugZipper_toEntries_eq, rbPlugEntries_append] at he ⊢
      dsimp only [rbPlugEntries] at he ⊢
      rw [hNodeEnt, rbPlugEntries_allLeft_cons ySteps hallL (cn, cd) curR.toEntries]
      refine rbPlugEntries_subset zctx (fun a ha => ?_) e he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)))
      (rm_unlink_succ_02b hext hreal
        (by rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi])
        (by rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi])
        (by rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        hok1 hyrCwf hyrBh hyRedEmpty hNewCwf hNewBh hNewCompat hallL hNewEnt hNewNe)
  | node ln lb ld ll lr ih =>
    intro cn cb cd curR ySteps bhC rbMid hrax hrdi hrsi hok hcwf hbh hzcwf hzbh hcompat hallL hent hallNe
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_mov_rr 0x20, [0x48#8, 0x89#8, 0xc2#8], .rdx, .rax, hrax
    rm_mov_rm0 0x23, [0x48#8, 0x8b#8, 0x00#8], .rax, .rax,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrax])
    rm_test_rr 0x26, [0x48#8, 0x85#8, 0xc0#8], .rax, (readReg64_writeReg64_eq _ _ _), rb1, hag1
    have hok1 : RmRegsOk rb rb1 :=
      RmRegsOk.agreeAf (RmRegsOk.mkFlags
        (RmRegsOk.write64 (r := .rax) (RmRegsOk.write64 (r := .rdx) hok _
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (computeLogicFlags_df _ _ _)) hag1
    have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
    rm_wf_pay ln, hwf
    rm_jcc_t 0x29, 0x20, [0x75#8, 0xf5#8], .ne, 0xfffffffffffffff5#64, (by
      have h : evalCond .ne rb1.rflags = decide (ln ≠ 0#64) := by rw [evalCond, hzf1]; exact evalCond_ne_logic64 ln _
      rw [h]; simp [hwf.1])
    have ⟨bhL, hlBh, hrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hbh
    subst hbhEq
    have hCompatL : RbZipperCompat (.left cn cb cd curR :: ySteps ++ .right z zB zData (.node zln zlb zld zll zlr) :: zctx) lb := by
      dsimp only [RbZipperCompat, RbPtrStep.isBlack]
      intro hcb; have := hcwf.1; simp [hcb, RbPtrTree.isBlackRoot] at this; exact this.1
    have hCwfL := rbZipperColorWf_push_left hcwf hcompat hzcwf
    have hBhL : RbZipperBh (.left cn cb cd curR :: ySteps ++ .right z zB zData (.node zln zlb zld zll zlr) :: zctx) bhL :=
      ⟨hrBh, hzbh⟩
    have hrtEq : rbZipperRootPtr cn ySteps = rbZipperRootPtr ln (.left cn cb cd curR :: ySteps) := rfl
    rw [hrtEq]
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm)))
      (ih ln lb ld lr (.left cn cb cd curR :: ySteps) bhL rb1
        (by rw [readReg64_of_regs_eq hregs1]; exact readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi])
        (by rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi])
        hok1 hcwf.2.1 hlBh hCwfL hBhL hCompatL hallL hent hallNe)

/-! ## 6. Entry Point (`0x000..0x034`) & Public `FnSpecAt` Contracts -/

/-- Full machine-code correctness of `treeRemoveCanonAtom` (`0x000..0x33c`). -/
theorem treeRemove_reaches {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr endNode z : BitVec 64} {cap : Nat}
    {zB : Bool} {zData : α} {zl zr : RbPtrTree α} {zctx : List (RbPtrStep α)} {bhZ : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrdi : rb.readReg64 .rdi = (rbPlugZipper zctx (.node z zB zData zl zr)).rootPtr)
    (hrsi : rb.readReg64 .rsi = z)
    (hzCwf : (RbPtrTree.node z zB zData zl zr).ColorWf)
    (hzBh : (RbPtrTree.node z zB zData zl zr).blackHeight? = some bhZ)
    (hzctxCwf : RbZipperColorWf zctx) (hzctxBh : RbZipperBh zctx bhZ)
    (hzCompat : RbZipperCompat zctx zB)
    (hallNe : (rbPlugZipper zctx (.node z zB zData zl zr)).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper zctx (.node z zB zData zl zr)).rootPtr ∗
        RbPtrZipperOwn pay endNode z zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) (.node z zB zData zl zr))
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        RbRemPost pay endNode z zData (rbPlugEntries zctx (zl.toEntries ++ zr.toEntries))) := by
  have hrtZ : (rbPlugZipper zctx (.node z zB zData zl zr)).rootPtr = rbZipperRootPtr z zctx := by
    rw [rbPlugZipper_rootPtr]; rfl
  rw [hrtZ] at hrdi ⊢
  conv => arg 2; rw [← BitVec.add_zero (pl.atomAddr treeRemoveCanonAtom.id)]
  dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
  rm_mov_rm0 0x0, [0x48#8, 0x8b#8, 0x0e#8], .rcx, .rsi, hrsi
  rm_mov_rr 0x3, [0x48#8, 0x89#8, 0xf2#8], .rdx, .rsi, (by rw [readReg64_writeReg64_ne _ (by decide), hrsi])
  rm_test_rr 0x6, [0x48#8, 0x85#8, 0xc9#8], .rcx,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]), rb1, hag1
  have hok1 : RmRegsOk rb rb1 :=
    RmRegsOk.agreeAf (RmRegsOk.mkFlags
      (RmRegsOk.write64 (r := .rdx) (RmRegsOk.write64 (r := .rcx) (RmRegsOk.refl rb) _
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (computeLogicFlags_df _ _ _)) hag1
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
  have hrdi1 : rb1.readReg64 .rdi = rbZipperRootPtr z zctx := by
    rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi]
  have hrsi1 : rb1.readReg64 .rsi = z := by
    rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi]
  have hrdx1 : rb1.readReg64 .rdx = z := by
    rw [readReg64_of_regs_eq hregs1]; exact readReg64_writeReg64_eq _ _ _
  have hrcx1 : rb1.readReg64 .rcx = zl.rootPtr := by
    rw [readReg64_of_regs_eq hregs1, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; rfl
  cases zl with
  | empty =>
    rm_jcc_t 0x9, 0x2b, [0x74#8, 0x20#8], .e, 0x20#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    have ⟨hzrCwf, hzrBh, hbhEq, hzRedEmpty⟩ := rbNode_empty_left_bh hzCwf hzBh
    subst hbhEq
    have hentR : (rbPlugZipper zctx zr).toEntries = rbPlugEntries zctx ((RbPtrTree.empty : RbPtrTree α).toEntries ++ zr.toEntries) := by
      rw [rbPlugZipper_toEntries_eq]; rfl
    have hallNeR : (rbPlugZipper zctx zr).AllPtrsNe endNode := by
      refine rbAllPtrsNe_of_mem_subset (t1 := rbPlugZipper zctx (.node z zB zData .empty zr)) ?_ hallNe
      intro e he
      rw [rbPlugZipper_toEntries_eq] at he ⊢
      exact rbPlugEntries_subset zctx (fun a ha => by simp [RbPtrTree.toEntries_node, ha]) e he
    rm_mov_rm 0x2b, [0x48#8, 0x8b#8, 0x4a#8, 0x08#8], .rcx, .rdx, 8#64, hrdx1
    rm_test_rr 0x2f, [0x48#8, 0x85#8, 0xc9#8], .rcx, (readReg64_writeReg64_eq _ _ _), rb2, hag2
    have hok2 : RmRegsOk rb rb2 := RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hok1) (computeLogicFlags_df _ _ _)) hag2
    have ⟨hregs2, _, _, _, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hrdi2 : rb2.readReg64 .rdi = rbZipperRootPtr z zctx := by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), hrdi1]
    have hrsi2 : rb2.readReg64 .rsi = z := by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), hrsi1]
    have hrdx2 : rb2.readReg64 .rdx = z := by rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), hrdx1]
    have hrcx2 : rb2.readReg64 .rcx = zr.rootPtr := by rw [readReg64_of_regs_eq hregs2]; exact readReg64_writeReg64_eq _ _ _
    cases zr with
    | empty =>
      rm_jcc_t 0x32, 0x41, [0x74#8, 0x0d#8], .e, 0x0d#64, (by rw [evalCond, hzf2]; exact evalCond_e_logic64 0#64 _)
      rm_mov_rm 0x41, [0x4c#8, 0x8b#8, 0x4a#8, 0x10#8], .r9, .rdx, 16#64, hrdx2
      rm_mov_r8i 0x45, [0x41#8, 0xb0#8, 0x01#8], .r8b, 1#64
      rm_xor_self 0x48, [0x31#8, 0xc9#8], .rcx, rb3, hag3
      have hok3 : RmRegsOk rb rb3 :=
        RmRegsOk.agreeAf (RmRegsOk.mkFlags
          (RmRegsOk.write64 (r := .rcx) (RmRegsOk.write8 (r8 := .r8b)
            (RmRegsOk.write64 (r := .r9) hok2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (computeLogicFlags_df _ _ _)) hag3
      have ⟨hregs3, _, _, _, _, _, _, _⟩ := agreeExcept_af_all hag3
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbNodeFieldsOwn, RbPtrTreeOwn]; sep_perm)))
        (rm_unlink_y_eq_z_04a (zl := .empty) (zr := .empty) (x := .empty) hext hreal
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdx2])
          (by rw [readReg64_of_regs_eq hregs3]; exact readReg64_writeReg64_eq _ _ _)
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), readReg64_writeReg64_eq])
          (by rw [readReg8_of_regs_eq hregs3, readReg8_writeReg64_ne _ _ (by decide), readReg8_writeReg8_eq]; rfl)
          hok3 hzrCwf hzrBh hzRedEmpty hzctxCwf hzctxBh hzCompat hentR hallNeR)
    | node zrn zrb zrd zrl zrr =>
      rm_wf_node_at zrn, hwf
      rm_jcc_f 0x32, [0x74#8, 0x0d#8], .e, 0x0d#64, (by
        have h : evalCond .e rb2.rflags = decide (zrn = 0#64) := by rw [evalCond, hzf2]; exact evalCond_e_logic64 zrn _
        rw [h]; simp [hwf.1])
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      rm_mov_rm 0x34, [0x4c#8, 0x8b#8, 0x4a#8, 0x10#8], .r9, .rdx, 16#64, hrdx2
      rm_mov_mr 0x38, [0x4c#8, 0x89#8, 0x49#8, 0x10#8], .rcx, 16#64, .r9,
        (by rw [readReg64_writeReg64_ne _ (by decide), hrcx2]), (readReg64_writeReg64_eq _ _ _)
      rm_xor_self 0x3c, [0x45#8, 0x31#8, 0xc0#8], .r8, rb3, hag3
      rm_jmp 0x3f, 0x4a, [0xeb#8, 0x09#8], 9#64
      have hok3 : RmRegsOk rb rb3 :=
        RmRegsOk.agreeAf (RmRegsOk.mkFlags
          (RmRegsOk.write64 (r := .r8) (RmRegsOk.write64 (r := .r9) hok2 _
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (computeLogicFlags_df _ _ _)) hag3
      have ⟨hregs3, _, _, _, _, _, _, _⟩ := agreeExcept_af_all hag3
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbNodeFieldsOwn, RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm)))
        (rm_unlink_y_eq_z_04a (zl := .empty) (zr := .node zrn zrb zrd zrl zrr) (x := .node zrn zrb zrd zrl zrr) hext hreal
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdx2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
          (by rw [readReg8_of_regs_eq hregs3]; exact (readReg8_writeReg64_eq (r8 := .r8b) _ rfl _).trans rfl)
          hok3 hzrCwf hzrBh hzRedEmpty hzctxCwf hzctxBh hzCompat hentR hallNeR)
  | node zln zlb zld zll zlr =>
    rm_wf_node_at zln, hwfL
    rm_jcc_f 0x9, [0x74#8, 0x20#8], .e, 0x20#64, (by
      have h : evalCond .e rb1.rflags = decide (zln = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 zln _
      rw [h]; simp [hwfL.1])
    rm_mov_rm 0xb, [0x48#8, 0x8b#8, 0x46#8, 0x08#8], .rax, .rsi, 8#64, hrsi1
    rm_mov_rr 0xf, [0x48#8, 0x89#8, 0xf2#8], .rdx, .rsi, (by rw [readReg64_writeReg64_ne _ (by decide), hrsi1])
    rm_test_rr 0x12, [0x48#8, 0x85#8, 0xc0#8], .rax,
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]), rb2, hag2
    have hok2 : RmRegsOk rb rb2 :=
      RmRegsOk.agreeAf (RmRegsOk.mkFlags
        (RmRegsOk.write64 (r := .rdx) (RmRegsOk.write64 (r := .rax) hok1 _
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (computeLogicFlags_df _ _ _)) hag2
    have ⟨hregs2, _, _, _, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hrdi2 : rb2.readReg64 .rdi = rbZipperRootPtr z zctx := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi1]
    have hrsi2 : rb2.readReg64 .rsi = z := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi1]
    have hrdx2 : rb2.readReg64 .rdx = z := by
      rw [readReg64_of_regs_eq hregs2]; exact readReg64_writeReg64_eq _ _ _
    have hrcx2 : rb2.readReg64 .rcx = zln := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx1]; rfl
    have hrax2 : rb2.readReg64 .rax = zr.rootPtr := by
      rw [readReg64_of_regs_eq hregs2, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; rfl
    cases zr with
    | empty =>
      rm_jcc_t 0x15, 0x34, [0x74#8, 0x1d#8], .e, 0x1d#64, (by rw [evalCond, hzf2]; exact evalCond_e_logic64 0#64 _)
      have ⟨hzlCwf, hzlBh, hbhEq, hzRedEmpty⟩ := rbNode_empty_right_bh hzCwf hzBh
      subst hbhEq
      have hentL : (rbPlugZipper zctx (.node zln zlb zld zll zlr)).toEntries =
          rbPlugEntries zctx ((RbPtrTree.node zln zlb zld zll zlr).toEntries ++ (RbPtrTree.empty : RbPtrTree α).toEntries) := by
        rw [rbPlugZipper_toEntries_eq]; simp [RbPtrTree.toEntries_empty]
      have hallNeL : (rbPlugZipper zctx (.node zln zlb zld zll zlr)).AllPtrsNe endNode := by
        refine rbAllPtrsNe_of_mem_subset (t1 := rbPlugZipper zctx (.node z zB zData (.node zln zlb zld zll zlr) .empty)) ?_ hallNe
        intro e he
        rw [rbPlugZipper_toEntries_eq] at he ⊢
        exact rbPlugEntries_subset zctx (fun a ha => by rw [RbPtrTree.toEntries_node]; exact List.mem_append_left _ (List.mem_append_left _ ha)) e he
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      rm_mov_rm 0x34, [0x4c#8, 0x8b#8, 0x4a#8, 0x10#8], .r9, .rdx, 16#64, hrdx2
      rm_mov_mr 0x38, [0x4c#8, 0x89#8, 0x49#8, 0x10#8], .rcx, 16#64, .r9,
        (by rw [readReg64_writeReg64_ne _ (by decide), hrcx2]), (readReg64_writeReg64_eq _ _ _)
      rm_xor_self 0x3c, [0x45#8, 0x31#8, 0xc0#8], .r8, rb3, hag3
      rm_jmp 0x3f, 0x4a, [0xeb#8, 0x09#8], 9#64
      have hok3 : RmRegsOk rb rb3 :=
        RmRegsOk.agreeAf (RmRegsOk.mkFlags
          (RmRegsOk.write64 (r := .r8) (RmRegsOk.write64 (r := .r9) hok2 _
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (computeLogicFlags_df _ _ _)) hag3
      have ⟨hregs3, _, _, _, _, _, _, _⟩ := agreeExcept_af_all hag3
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbNodeFieldsOwn, RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm)))
        (rm_unlink_y_eq_z_04a (zl := .node zln zlb zld zll zlr) (zr := .empty) (x := .node zln zlb zld zll zlr) hext hreal
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdx2])
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx2]; rfl)
          (by rw [readReg64_of_regs_eq hregs3, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
          (by rw [readReg8_of_regs_eq hregs3]; exact (readReg8_writeReg64_eq (r8 := .r8b) _ rfl _).trans rfl)
          hok3 hzlCwf hzlBh hzRedEmpty hzctxCwf hzctxBh hzCompat hentL hallNeL)
    | node zrn zrb zrd zrl zrr =>
      rm_wf_node_at zrn, hwfR
      rm_jcc_f 0x15, [0x74#8, 0x1d#8], .e, 0x1d#64, (by
        have h : evalCond .e rb2.rflags = decide (zrn = 0#64) := by rw [evalCond, hzf2]; exact evalCond_e_logic64 zrn _
        rw [h]; simp [hwfR.1])
      rm_nop 0x17, [0x66#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
      have ⟨bhCh, hlBh, hrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hzBh
      subst hbhEq
      have hCwfR := rbZipperColorWf_push_right hzCwf hzCompat hzctxCwf
      have hBhR : RbZipperBh (.right z zB zData (.node zln zlb zld zll zlr) :: zctx) bhCh := ⟨hlBh, hzctxBh⟩
      have hCompatR : RbZipperCompat (.right z zB zData (.node zln zlb zld zll zlr) :: zctx) zrb := by
        dsimp only [RbZipperCompat, RbPtrStep.isBlack]
        intro hzB'; have := hzCwf.1; simp [hzB', RbPtrTree.isBlackRoot] at this; exact this.2
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbNodeFieldsOwn, RbPtrZipperOwn, rbZipperPar, rbZipperRootPtr]; sep_perm)))
        (rm_tree_min_loop hext hreal zrl zrn zrb zrd zrr [] bhCh rb2 hrax2 hrdi2 hrsi2 hok2
          hzCwf.2.2 hrBh hCwfR hBhR hCompatR trivial rfl hallNe)

/-- Compositional `FnSpec` for `std::__1::__tree_remove(root, z)`. -/
@[expose] def rbTreeRemoveSpec {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zl zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    let zNode := RbPtrTree.node z zB zData zl zr
    let refTree := rbPlugZipper zctx zNode
    let remEntries := rbPlugEntries zctx (zl.toEntries ++ zr.toEntries)
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 refTree.rootPtr, .int .w64 z] ∧
          RbEndNodeWf endNode ∧
          zNode.ColorWf ∧
          zNode.blackHeight? = some bhZ ∧
          RbZipperColorWf zctx ∧
          RbZipperBh zctx bhZ ∧
          RbZipperCompat zctx zB ∧
          refTree.AllPtrsNe endNode⌝ ∗
        X86.ptsToU64 endNode .full refTree.rootPtr ∗
        RbPtrZipperOwn pay endNode z zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) zNode
      post := fun _ _ => RbRemPost pay endNode z zData remEntries }

/-- Machine-code verification (`FnSpecAt`) of any byte-matched `CodeAtom` realizing
    `std::__1::__tree_remove<__tree_node_base<void*>*>` (`829` B, `0` relocs, `stackNeed = 0`). -/
theorem libcxx_tree_remove_fnSpecAt {α : Type} {cfg : RunCfg}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (pay : BitVec 64 → α → X86.SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zl zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hMatch : isTreeRemoveAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx
      (rbTreeRemoveSpec pay endNode z zB zData zl zr zctx bhZ) := by
  have hmatch' : atom.bytes = treeRemoveCanonAtom.bytes ∧ atom.relocs = [] := by
    simpa [isTreeRemoveAtom, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] using hMatch
  have htrans := codeAtomLoaded_of_zeroReloc_match atom treeRemoveCanonAtom pl
    hmatch'.1 hmatch'.2 rfl rfl
  let pl' := remapAtomPl pl atom.id treeRemoveCanonAtom.id
  have haddr : pl.atomAddr atom.id = pl'.atomAddr treeRemoveCanonAtom.id :=
    (remapAtomPl_atomAddr_self pl atom.id treeRemoveCanonAtom.id).symm
  rw [haddr]
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let zNode : RbPtrTree α := .node z zB zData zl zr
  let refTree : RbPtrTree α := rbPlugZipper zctx zNode
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.trans hCode htrans)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).take 2 =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl
  dsimp only [rbTreeRemoveSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi)] =
            [Val.int .w64 refTree.rootPtr, Val.int .w64 z] ∧
            RbEndNodeWf endNode ∧
            zNode.ColorWf ∧
            zNode.blackHeight? = some bhZ ∧
            RbZipperColorWf zctx ∧
            RbZipperBh zctx bhZ ∧
            RbZipperCompat zctx zB ∧
            refTree.AllPtrsNe endNode⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨harg, _, hzCwf, hzBh, hzctxCwf, hzctxBh, hzCompat, hallNe⟩ => ?_
  have hrdi : rb.readReg64 .rdi = refTree.rootPtr := by injection harg with h _; injection h
  have hrsi : rb.readReg64 .rsi = z := by injection harg with _ h; injection h with h _; injection h
  exact X86.Reaches.mono_pre (by sep_perm)
    (treeRemove_reaches hext hreal hrdi hrsi hzCwf hzBh hzctxCwf hzctxBh hzCompat hallNe)

/-- Specialized `FnSpec` for leftmost-node removal (`map::erase(map.begin())`). -/
@[expose] def rbTreeRemoveLeftmostSpec {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    let zNode := RbPtrTree.node z zB zData .empty zr
    let refTree := rbPlugZipper zctx zNode
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 refTree.rootPtr, .int .w64 z] ∧
          RbEndNodeWf endNode ∧
          RbZipperAllLeft zctx ∧
          zNode.ColorWf ∧
          zNode.blackHeight? = some bhZ ∧
          RbZipperColorWf zctx ∧
          RbZipperBh zctx bhZ ∧
          RbZipperCompat zctx zB ∧
          refTree.AllPtrsNe endNode⌝ ∗
        X86.ptsToU64 endNode .full refTree.rootPtr ∗
        RbPtrZipperOwn pay endNode z zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) zNode
      post := fun _ _ => RbRemPost pay endNode z zData refTree.toEntries.tail }

/-- Machine-code verification (`FnSpecAt`) corollary for leftmost-node removal (`map::erase(map.begin())`). -/
theorem libcxx_tree_remove_leftmost_fnSpecAt {α : Type} {cfg : RunCfg}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (pay : BitVec 64 → α → X86.SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hMatch : isTreeRemoveAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx
      (rbTreeRemoveLeftmostSpec pay endNode z zB zData zr zctx bhZ) := by
  have hmatch' : atom.bytes = treeRemoveCanonAtom.bytes ∧ atom.relocs = [] := by
    simpa [isTreeRemoveAtom, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] using hMatch
  have htrans := codeAtomLoaded_of_zeroReloc_match atom treeRemoveCanonAtom pl
    hmatch'.1 hmatch'.2 rfl rfl
  let pl' := remapAtomPl pl atom.id treeRemoveCanonAtom.id
  have haddr : pl.atomAddr atom.id = pl'.atomAddr treeRemoveCanonAtom.id :=
    (remapAtomPl_atomAddr_self pl atom.id treeRemoveCanonAtom.id).symm
  rw [haddr]
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let zNode : RbPtrTree α := .node z zB zData .empty zr
  let refTree : RbPtrTree α := rbPlugZipper zctx zNode
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.trans hCode htrans)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).take 2 =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl
  dsimp only [rbTreeRemoveLeftmostSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi)] =
            [Val.int .w64 refTree.rootPtr, Val.int .w64 z] ∧
            RbEndNodeWf endNode ∧
            RbZipperAllLeft zctx ∧
            zNode.ColorWf ∧
            zNode.blackHeight? = some bhZ ∧
            RbZipperColorWf zctx ∧
            RbZipperBh zctx bhZ ∧
            RbZipperCompat zctx zB ∧
            refTree.AllPtrsNe endNode⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨harg, _, hallLeft, hzCwf, hzBh, hzctxCwf, hzctxBh, hzCompat, hallNe⟩ => ?_
  have hrdi : rb.readReg64 .rdi = refTree.rootPtr := by injection harg with h _; injection h
  have hrsi : rb.readReg64 .rsi = z := by injection harg with _ h; injection h with h _; injection h
  have hrem : rbPlugEntries zctx ((RbPtrTree.empty : RbPtrTree α).toEntries ++ zr.toEntries) =
      (rbPlugZipper zctx (.node z zB zData .empty zr)).toEntries.tail := by
    rw [rbPlugZipper_toEntries_eq]
    simp only [RbPtrTree.toEntries_node, RbPtrTree.toEntries_empty, List.nil_append, List.singleton_append]
    rw [rbPlugEntries_allLeft_cons zctx hallLeft (z, zData) zr.toEntries]; rfl
  rw [← hrem]
  exact X86.Reaches.mono_pre (by sep_perm)
    (treeRemove_reaches hext hreal hrdi hrsi hzCwf hzBh hzctxCwf hzctxBh hzCompat hallNe)

end

end VerifiedLibraries.LibcxxX86
