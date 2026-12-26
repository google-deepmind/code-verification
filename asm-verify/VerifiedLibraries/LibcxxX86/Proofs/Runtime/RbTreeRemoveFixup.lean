/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.RbPtrTreeAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeAtoms
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRemoveRot

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers

/-!
# LLVM `libc++` `std::__tree_remove` Double-Black Fixup Loop (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRemoveFixup`)

Machine-code verification of the double-black rebalancing loop (`0x0e0..0x217`) of
`treeRemoveCanonAtom` (`_ZNSt3__113__tree_removeB9nin220108IPNS_16__tree_node_baseIPvEEEEvT_S5_`):
- `rm_ret_paint_black` (`0x213..0x217`): paint `rax` black and return
- `rm_black_right_sib` (`0x18c..0x217`): BLACK right-sibling Cases 2L/3L/4L
- `rm_black_left_sib` (`0x1db..0x217`): BLACK left-sibling Cases 2R/3R/4R
- `rm_case1_left_rot` (`0x109..0x18c`) & `rm_case1_right_rot` (`0x149..0x1db`): RED-sibling Case 1 rotations
- `rm_fixup_loop` (`0x0f0..0x217`): full double-black fixup loop + ascent (`0x0e0..0x0f0`)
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

/-! ## 1. Local Helpers & Step Macros -/

private theorem evalCond_ne_sub8_0_ite (b df : Bool) :
    evalCond .ne (computeSub .B8 (BitVec.zeroExtend 64 (if b then 1#8 else 0#8))
      (0#64 &&& opSizeMask .B8) false df).2 = b := by
  cases b <;> cases df <;> decide

private theorem evalCond_ne_sub8_1_ite (b df : Bool) :
    evalCond .ne (computeSub .B8 (BitVec.zeroExtend 64 (if b then 1#8 else 0#8))
      (1#64 &&& opSizeMask .B8) false df).2 = !b := by
  cases b <;> cases df <;> decide

private theorem not_logic8_zf (b : BitVec 8) (df : Bool) :
    (!(computeLogicFlags .B8 (b.zeroExtend 64 &&& b.zeroExtend 64) df).1.zf) = !(b == 0#8) :=
  evalCond_ne_logic8_self b df

private theorem rbZipperColorWf_cons_inv {α : Type} {s : RbPtrStep α} {rest : List (RbPtrStep α)}
    (h : RbZipperColorWf (s :: rest)) :
    s.sib.ColorWf ∧ (s.isBlack = false → s.sib.isBlackRoot = true) ∧
      RbZipperCompat rest s.isBlack ∧ RbZipperColorWf rest := by
  cases rest with
  | nil =>
    have ⟨hb, hcwf⟩ := h
    exact ⟨hcwf, fun h' => absurd hb (by rw [h']; decide), hb, trivial⟩
  | cons s2 rest' =>
    have ⟨hcwf, hred, hrest⟩ := h
    refine ⟨hcwf, fun hf => (hred hf).1, ?_, hrest⟩
    intro hs2
    cases hb : s.isBlack with
    | true => rfl
    | false => exact absurd (hred hb).2 (by rw [hs2]; decide)

private theorem rbZipper_sib_nonempty {α : Type} {t : RbPtrTree α} {bh : Nat}
    (hbh : t.blackHeight? = some (bh + 1)) : ∃ n b d l r, t = .node n b d l r := by
  cases t with
  | empty => simp [RbPtrTree.blackHeight?] at hbh
  | node n b d l r => exact ⟨n, b, d, l, r, rfl⟩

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

private theorem reaches_zipper_root_ne_aux {α : Type} {cfg : RunCfg} {pc : BitVec 64}
    {pay : BitVec 64 → α → X86.SepProp} {endNode p v : BitVec 64} :
    ∀ {child : BitVec 64} {s : RbPtrStep α} {rest : List (RbPtrStep α)}
      {R : X86.SepProp} {post : BitVec 64 → X86.SepProp},
      (p ≠ rbZipperRootPtr child (s :: rest) →
        X86.Reaches cfg pc (X86.ptsToU64 p .full v ∗ RbPtrZipperOwn pay endNode child (s :: rest) ∗ R) post) →
      X86.Reaches cfg pc (X86.ptsToU64 p .full v ∗ RbPtrZipperOwn pay endNode child (s :: rest) ∗ R) post
  | child, s, [], _, _, h => by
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
  | child, s, s2 :: rest', _, _, h => by
    have hrt : rbZipperRootPtr child (s :: s2 :: rest') = rbZipperRootPtr s.nodePtr (s2 :: rest') := rfl
    rw [RbPtrZipperOwn] at h ⊢
    rw [hrt] at h
    exact X86.Reaches.mono_pre (by sep_perm)
      (reaches_zipper_root_ne_aux (pay := pay) (endNode := endNode) (p := p) (v := v)
        (child := s.nodePtr) (s := s2) (rest := rest')
        (fun hne => X86.Reaches.mono_pre (by sep_perm) (h hne)))

private theorem reaches_ptsToU64_ne_mid {cfg : RunCfg} {pc a b v1 v2 : BitVec 64}
    {A B R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : a ≠ b → X86.Reaches cfg pc (A ∗ B ∗ X86.ptsToU64 a .full v1 ∗ X86.ptsToU64 b .full v2 ∗ R) post) :
    X86.Reaches cfg pc (A ∗ B ∗ X86.ptsToU64 a .full v1 ∗ X86.ptsToU64 b .full v2 ∗ R) post :=
  X86.Reaches.mono_pre (by sep_perm)
    (reaches_ptsToU64_ne (a := a) (b := b) (v1 := v1) (v2 := v2)
      fun hne => X86.Reaches.mono_pre (by sep_perm) (h hne))

private theorem reaches_zipper_root_ne_mid {α : Type} {cfg : RunCfg} {pc : BitVec 64}
    {pay : BitVec 64 → α → X86.SepProp} {endNode p v child : BitVec 64}
    {s : RbPtrStep α} {rest : List (RbPtrStep α)} {A B R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : p ≠ rbZipperRootPtr child (s :: rest) →
      X86.Reaches cfg pc (A ∗ B ∗ X86.ptsToU64 p .full v ∗ RbPtrZipperOwn pay endNode child (s :: rest) ∗ R) post) :
    X86.Reaches cfg pc (A ∗ B ∗ X86.ptsToU64 p .full v ∗ RbPtrZipperOwn pay endNode child (s :: rest) ∗ R) post :=
  X86.Reaches.mono_pre (by sep_perm)
    (reaches_zipper_root_ne_aux (pay := pay) (endNode := endNode) (p := p) (v := v)
      (child := child) (s := s) (rest := rest)
      fun hne => X86.Reaches.mono_pre (by sep_perm) (h hne))

local macro "rm_pts_ne" a:term "," b:term "," hne:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (reaches_ptsToU64_ne_mid (a := $a) (b := $b) fun $hne => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_zip_ne" p:term "," child:term "," s:term "," rest:term "," hne:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (reaches_zipper_root_ne_mid (p := $p) (child := $child) (s := $s) (rest := $rest) fun $hne => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_ok_w64" h:term : tactic =>
  `(tactic| exact RmRegsOk.write64 $h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

local macro "rm_wf_node" hwf:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)) sep_dup_node_wf)
      (X86.reaches_pure_elim fun $hwf => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_wf_pay" n:term "," hwf:ident : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)) (sep_dup_pay_wf (n := $n)))
      (X86.reaches_pure_elim fun $hwf => ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_mov_rr" o:term "," b:term "," dst:term "," src:term "," hs:term : tactic =>
  `(tactic| refine k_mov_rr (off := $o) (bs := $b) (dst := $dst) (src := $src)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hs ?_)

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

local macro "rm_cmp_m8" o:term "," b:term "," base:term "," disp:term "," imm:term "," hb:term : tactic =>
  `(tactic| (
    refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      (k_cmp_m8_imm (off := $o) (bs := $b) (baseR := $base) (disp := $disp) (imm := $imm)
        (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hb ?_)
    · sep_frame; exact X86.Entails.rfl))

local macro "rm_cmov" o:term "," b:term "," cc:term "," dst:term "," src:term "," c:term "," hc:term "," hs:term : tactic =>
  `(tactic| refine k_cmov_rr (off := $o) (bs := $b) (cc := $cc) (dst := $dst) (src := $src) (c := $c)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc $hs ?_)

local macro "rm_setcc" o:term "," b:term "," cc:term "," dst:term "," c:term "," hc:term : tactic =>
  `(tactic| refine k_setcc_r8 (off := $o) (bs := $b) (cc := $cc) (dst := $dst) (c := $c)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc ?_)

local macro "rm_jmp" o:term "," t:term "," b:term "," disp:term : tactic =>
  `(tactic| refine k_jmp (off := $o) (target := $t) (bs := $b) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "rm_jcc_t" o:term "," t:term "," b:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_t (off := $o) (target := $t) (bs := $b) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc (by decide) ?_)

local macro "rm_jcc_f" o:term "," b:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_f (off := $o) (bs := $b) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc ?_)

/-! ## 2. Paint Black & Return Epilogue (`0x213..0x217`) -/

/-- Terminal epilogue `0x213..0x217`: paints `rax = p` black and returns. -/
theorem rm_ret_paint_black {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {l r : RbPtrTree α} {bhP : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = p) (hok : RmRegsOk rb rbMid)
    (hnewCwf : (RbPtrTree.node p true pd l r).ColorWf)
    (hnewBh : (RbPtrTree.node p true pd l r).blackHeight? = some bhP)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest bhP)
    (hent : (rbPlugZipper rest (.node p true pd l r)).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p true pd l r)).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x213#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full l.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full r.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p l ∗ RbPtrTreeOwn pay p r)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  rm_mov_m8i 0x213, [0xc6#8, 0x40#8, 0x18#8, 0x01#8], .rax, 24#64, 1#64, hrax
  have hrt : (rbPlugZipper rest (.node p true pd l r)).rootPtr = rbZipperRootPtr p rest := by
    rw [rbPlugZipper_rootPtr]; rfl
  refine X86.Reaches.mono_pre (by sep_perm)
    (k_ret (off := 0x217) hext hreal (by decide) (by decide) (by decide) hok.rsp hok.toSysvPreserved ?_)
  have hfold := rbRemTreePost_of_zipper (pay := pay) (endNode := endNode) (remEntries := remEntries)
    (sub := .node p true pd l r) (zctx := rest) (bh := bhP)
    hent hnewCwf hnewBh (by cases rest <;> simp [RbZipperCompat]) hrestCwf hrestBh hallNe
  rw [hrt] at hfold
  exact X86.Entails.trans (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) hfold

/-! ## 3. BLACK Right-Sibling Dispatch (`0x18c..0x217`, Cases 2L/3L/4L) -/

/-- Entry `0x18c..0x217`: `rax = w` (BLACK right child of `p`), `rdi = rbZipperRootPtr p rest`. -/
theorem rm_black_right_sib {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wd : α} {wl wr : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = w) (hrdi : rbMid.readReg64 .rdi = rbZipperRootPtr p rest)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (hwlCwf : wl.ColorWf) (hwlBh : wl.blackHeight? = some bh)
    (hwrCwf : wr.ColorWf) (hwrBh : wr.blackHeight? = some bh)
    (hcompat : RbZipperCompat rest pB)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1 + if pB then 1 else 0))
    (hent : (rbPlugZipper rest (.node p pB pd x (.node w true wd wl wr))).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p pB pd x (.node w true wd wl wr))).AllPtrsNe endNode)
    (h0e0 : ∀ {gpStep : RbPtrStep α} {rest' : List (RbPtrStep α)} {rbUp : X86Regs},
      pB = true → rest = gpStep :: rest' →
      wl.isBlackRoot = true → wr.isBlackRoot = true →
      rbUp.readReg64 .rax = p → rbUp.readReg64 .rdi = rbZipperRootPtr p (gpStep :: rest') →
      RmRegsOk rb rbUp →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xe0#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbUp ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr p (gpStep :: rest')) ∗
          RbPtrZipperOwn pay endNode p (gpStep :: rest') ∗
          RbPtrTreeOwn pay (rbZipperPar endNode (gpStep :: rest'))
            (.node p true pd x (.node w false wd wl wr)))
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries)) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x18c#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  have h19a : ∀ (rbA : X86Regs), wl.isBlackRoot = true →
      rbA.readReg64 .rax = w → rbA.readReg64 .rdi = rbZipperRootPtr p rest → RmRegsOk rb rbA →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x19a#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbA ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
          RbPtrZipperOwn pay endNode p rest ∗
          X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
          RbPtrTreeOwn pay p x ∗
          X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
          X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
          RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    intro rbA hwlB hraxA hrdiA hokA
    have h1a9 : ∀ (rbB : X86Regs), wr.isBlackRoot = true →
        rbB.readReg64 .rax = w → rbB.readReg64 .rdi = rbZipperRootPtr p rest → RmRegsOk rb rbB →
        X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x1a9#64)
          (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbB ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
            RbPtrZipperOwn pay endNode p rest ∗
            X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
            X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
            X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
            RbPtrTreeOwn pay p x ∗
            X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
            X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
            RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
      intro rbB hwrB hraxB hrdiB hokB
      rm_mov_m8i 0x1a9, [0xc6#8, 0x40#8, 0x18#8, 0x00#8], .rax, 24#64, 0#64, hraxB
      rm_mov_rm 0x1ad, [0x48#8, 0x8b#8, 0x40#8, 0x10#8], .rax, .rax, 16#64, hraxB
      have hraxC : (rbB.writeReg64 .rax p).readReg64 .rax = p := readReg64_writeReg64_eq _ _ _
      have hrdiC : (rbB.writeReg64 .rax p).readReg64 .rdi = rbZipperRootPtr p rest := by
        rw [readReg64_writeReg64_ne _ (by decide)]; exact hrdiB
      have hokC : RmRegsOk rb (rbB.writeReg64 .rax p) := by rm_ok_w64 hokB
      rm_cmp_rr 0x1b1, [0x48#8, 0x39#8, 0xf8#8], .rax, .rdi, hraxC, hrdiC
      have hwRedCwf : (RbPtrTree.node w false wd wl wr).ColorWf := ⟨by simp [hwlB, hwrB], hwlCwf, hwrCwf⟩
      have hwRedBh : (RbPtrTree.node w false wd wl wr).blackHeight? = some bh := by
        rw [RbPtrTree.blackHeight?, hwlBh, hwrBh]; simp
      have hpNewCwf : (RbPtrTree.node p true pd x (.node w false wd wl wr)).ColorWf :=
        ⟨by simp, hxCwf, hwRedCwf⟩
      have hpNewBh : (RbPtrTree.node p true pd x (.node w false wd wl wr)).blackHeight? = some (bh + 1) := by
        rw [RbPtrTree.blackHeight?, hxBh, hwRedBh]; simp
      have hent' : (rbPlugZipper rest (.node p true pd x (.node w false wd wl wr))).toEntries = remEntries := by
        rw [← hent]; simp only [rbPlugZipper_toEntries_eq, RbPtrTree.toEntries_node]
      have hallNe' : (rbPlugZipper rest (.node p true pd x (.node w false wd wl wr))).AllPtrsNe endNode :=
        RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
      cases rest with
      | nil =>
        rm_jcc_t 0x1b4, 0x213, [0x74#8, 0x5d#8], .e, 0x5d#64, (by simp [evalCond_e_sub64, rbZipperRootPtr])
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte, show BitVec.truncate 8 0#64 = 0#8 by decide]; sep_perm)))
          (rm_ret_paint_black (rest := []) (pB := pB) (bhP := bh + 1) hext hreal (by exact hraxC)
            (RmRegsOk.mkFlags hokC (computeSub_df _ _ _ _ _)) hpNewCwf hpNewBh trivial trivial hent' hallNe')
      | cons gpStep rest' =>
        rm_zip_ne p, p, gpStep, rest', hne
        rm_jcc_f 0x1b4, [0x74#8, 0x5d#8], .e, 0x5d#64, (by rw [evalCond_e_sub64]; simp [hne])
        rm_cmp_m8 0x1b6, [0x80#8, 0x78#8, 0x18#8, 0x00#8], .rax, 24#64, 0#64, hraxC
        cases pB with
        | false =>
          rm_jcc_f 0x1ba, [0x0f#8, 0x85#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8], .ne, 0xffffffffffffff20#64,
            (by rw [evalCond_ne_sub8_0_ite])
          rm_jmp 0x1c0, 0x213, [0xeb#8, 0x51#8], 0x51#64
          exact X86.Reaches.mono_pre
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte, show BitVec.truncate 8 0#64 = 0#8 by decide]; sep_perm)))
            (rm_ret_paint_black (pB := false) (bhP := bh + 1) hext hreal (by exact hraxC)
              (RmRegsOk.mkFlags (RmRegsOk.mkFlags hokC (computeSub_df _ _ _ _ _)) (computeSub_df _ _ _ _ _))
              hpNewCwf hpNewBh hrestCwf (by simpa using hrestBh) hent' hallNe')
        | true =>
          rm_jcc_t 0x1ba, 0xe0, [0x0f#8, 0x85#8, 0x20#8, 0xff#8, 0xff#8, 0xff#8], .ne, 0xffffffffffffff20#64,
            (by rw [evalCond_ne_sub8_0_ite])
          exact X86.Reaches.mono_pre
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte, show BitVec.truncate 8 0#64 = 0#8 by decide]; sep_perm)))
            (h0e0 rfl rfl hwlB hwrB (by exact hraxC) (by exact hrdiC)
              (RmRegsOk.mkFlags (RmRegsOk.mkFlags hokC (computeSub_df _ _ _ _ _)) (computeSub_df _ _ _ _ _)))
    rm_mov_rm 0x19a, [0x48#8, 0x8b#8, 0x50#8, 0x08#8], .rdx, .rax, 8#64, hraxA
    rm_test_rr 0x19e, [0x48#8, 0x85#8, 0xd2#8], .rdx, (readReg64_writeReg64_eq _ _ _), rb1, hag1
    have hok1 : RmRegsOk rb rb1 := RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hokA) (computeLogicFlags_df _ _ _)) hag1
    have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
    have hrax1 : rb1.readReg64 .rax = w := by
      simp only [X86Regs.readReg64, hregs1]; change (rbA.writeReg64 .rdx wr.rootPtr).readReg64 .rax = w
      rw [readReg64_writeReg64_ne _ (by decide), hraxA]
    have hrdi1 : rb1.readReg64 .rdi = rbZipperRootPtr p rest := by
      simp only [X86Regs.readReg64, hregs1]; change (rbA.writeReg64 .rdx wr.rootPtr).readReg64 .rdi = _
      rw [readReg64_writeReg64_ne _ (by decide), hrdiA]
    cases wr with
    | empty =>
      rm_jcc_t 0x1a1, 0x1a9, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
      exact X86.Reaches.mono_pre (by sep_perm) (h1a9 rb1 rfl hrax1 hrdi1 hok1)
    | node wrn wrb wrd wrl wrr =>
      rm_wf_node hwf
      rm_jcc_f 0x1a1, [0x74#8, 0x06#8], .e, 6#64, (by
        have h : evalCond .e rb1.rflags = decide (wrn = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 wrn _
        rw [h]; simp [hwf.1])
      have hrdx1 : rb1.readReg64 .rdx = wrn := by
        simp only [X86Regs.readReg64, hregs1]; change (rbA.writeReg64 .rdx wrn).readReg64 .rdx = wrn
        exact readReg64_writeReg64_eq _ _ _
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      rm_cmp_m8 0x1a3, [0x80#8, 0x7a#8, 0x18#8, 0x01#8], .rdx, 24#64, 1#64, hrdx1
      cases wrb with
      | true =>
        rm_jcc_f 0x1a7, [0x75#8, 0x78#8], .ne, 0x78#64, (by rw [evalCond_ne_sub8_1]; decide)
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)))
          (h1a9 _ rfl hrax1 hrdi1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)))
      | false =>
        rm_jcc_t 0x1a7, 0x221, [0x75#8, 0x78#8], .ne, 0x78#64, (by rw [evalCond_ne_sub8_1]; decide)
        rm_cmp_m8 0x221, [0x80#8, 0x7a#8, 0x18#8, 0x01#8], .rdx, 24#64, 1#64, hrdx1
        rm_jcc_t 0x225, 0x252, [0x75#8, 0x2b#8], .ne, 0x2b#64, (by rw [evalCond_ne_sub8_1]; decide)
        rm_mov_rr 0x252, [0x48#8, 0x89#8, 0xc1#8], .rcx, .rax, hrax1
        rm_jmp 0x255, 0x2a4, [0xeb#8, 0x4d#8], 0x4d#64
        have ⟨_, hwrlBh, hwrrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwrBh
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
        have hnewCwf : (RbPtrTree.node w pB wd (.node p true pd x wl) (.node wrn true wrd wrl wrr)).ColorWf :=
          ⟨by simp, ⟨by simp, hxCwf, hwlCwf⟩, ⟨by simp, hwrCwf.2.1, hwrCwf.2.2⟩⟩
        have hnewBh : (RbPtrTree.node w pB wd (.node p true pd x wl) (.node wrn true wrd wrl wrr)).blackHeight? =
            some (bh + 1 + if pB then 1 else 0) := by
          have hL : (RbPtrTree.node p true pd x wl).blackHeight? = some (bh + 1) := by
            rw [RbPtrTree.blackHeight?, hxBh, hwlBh]; simp
          have hR : (RbPtrTree.node wrn true wrd wrl wrr).blackHeight? = some (bh + 1) := by
            rw [RbPtrTree.blackHeight?, hwrlBh, hwrrBh]; simp
          rw [RbPtrTree.blackHeight?, hL, hR]; simp
        have hent' : (rbPlugZipper rest (.node w pB wd (.node p true pd x wl) (.node wrn true wrd wrl wrr))).toEntries = remEntries := by
          rw [← hent]; simp only [rbPlugZipper_toEntries_eq, RbPtrTree.toEntries_node, List.append_assoc, List.cons_append]
        have hallNe' : (rbPlugZipper rest (.node w pB wd (.node p true pd x wl) (.node wrn true wrd wrl wrr))).AllPtrsNe endNode :=
          RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
          (rm_left_rot_finish (wB := true) (wrB := false) hext hreal
            (readReg64_writeReg64_eq _ _ _)
            (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrdx1)
            (RmRegsOk.write64 (r := .rcx) (RmRegsOk.mkFlags (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)) (computeSub_df _ _ _ _ _))
              _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            hnewCwf hnewBh hcompat hrestCwf hrestBh hent' hallNe')
  rm_mov_rm0 0x18c, [0x48#8, 0x8b#8, 0x08#8], .rcx, .rax, hrax
  rm_test_rr 0x18f, [0x48#8, 0x85#8, 0xc9#8], .rcx, (readReg64_writeReg64_eq _ _ _), rb1, hag1
  have hok1 : RmRegsOk rb rb1 := RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hok) (computeLogicFlags_df _ _ _)) hag1
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
  have hrax1 : rb1.readReg64 .rax = w := by
    simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rcx wl.rootPtr).readReg64 .rax = w
    rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrdi1 : rb1.readReg64 .rdi = rbZipperRootPtr p rest := by
    simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rcx wl.rootPtr).readReg64 .rdi = _
    rw [readReg64_writeReg64_ne _ (by decide), hrdi]
  cases wl with
  | empty =>
    rm_jcc_t 0x192, 0x19a, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    exact X86.Reaches.mono_pre (by sep_perm) (h19a rb1 rfl hrax1 hrdi1 hok1)
  | node wln wlb wld wll wlr =>
    rm_wf_node hwf
    rm_jcc_f 0x192, [0x74#8, 0x06#8], .e, 6#64, (by
      have h : evalCond .e rb1.rflags = decide (wln = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 wln _
      rw [h]; simp [hwf.1])
    have hrcx1 : rb1.readReg64 .rcx = wln := by
      simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rcx wln).readReg64 .rcx = wln
      exact readReg64_writeReg64_eq _ _ _
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_cmp_m8 0x194, [0x80#8, 0x79#8, 0x18#8, 0x01#8], .rcx, 24#64, 1#64, hrcx1
    cases wlb with
    | true =>
      rm_jcc_f 0x198, [0x75#8, 0x7e#8], .ne, 0x7e#64, (by rw [evalCond_ne_sub8_1]; decide)
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)))
        (h19a _ rfl hrax1 hrdi1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)))
    | false =>
      rm_jcc_t 0x198, 0x218, [0x75#8, 0x7e#8], .ne, 0x7e#64, (by rw [evalCond_ne_sub8_1]; decide)
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
        (rm_case34_right_sib hext hreal hrax1 hrcx1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _))
          hxCwf hxBh hwlCwf hwlBh hwrCwf hwrBh hcompat hrestCwf hrestBh hent hallNe)

/-! ## 4. BLACK Left-Sibling Dispatch (`0x1db..0x217`, Cases 2R/3R/4R) -/

/-- Entry `0x1db..0x217`: `rax = w` (BLACK left child of `p`), `rdi = rbZipperRootPtr p rest`. -/
theorem rm_black_left_sib {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wd : α} {wl wr : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = w) (hrdi : rbMid.readReg64 .rdi = rbZipperRootPtr p rest)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (hwlCwf : wl.ColorWf) (hwlBh : wl.blackHeight? = some bh)
    (hwrCwf : wr.ColorWf) (hwrBh : wr.blackHeight? = some bh)
    (hcompat : RbZipperCompat rest pB)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1 + if pB then 1 else 0))
    (hent : (rbPlugZipper rest (.node p pB pd (.node w true wd wl wr) x)).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p pB pd (.node w true wd wl wr) x)).AllPtrsNe endNode)
    (h0e0 : ∀ {gpStep : RbPtrStep α} {rest' : List (RbPtrStep α)} {rbUp : X86Regs},
      pB = true → rest = gpStep :: rest' →
      wl.isBlackRoot = true → wr.isBlackRoot = true →
      rbUp.readReg64 .rax = p → rbUp.readReg64 .rdi = rbZipperRootPtr p (gpStep :: rest') →
      RmRegsOk rb rbUp →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xe0#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbUp ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr p (gpStep :: rest')) ∗
          RbPtrZipperOwn pay endNode p (gpStep :: rest') ∗
          RbPtrTreeOwn pay (rbZipperPar endNode (gpStep :: rest'))
            (.node p true pd (.node w false wd wl wr) x))
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries)) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x1db#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full w ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  have h1ed : ∀ (rbA : X86Regs), wl.isBlackRoot = true →
      rbA.readReg64 .rax = w → rbA.readReg64 .rdx = wl.rootPtr → rbA.readReg64 .rdi = rbZipperRootPtr p rest →
      RmRegsOk rb rbA →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x1ed#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbA ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
          RbPtrZipperOwn pay endNode p rest ∗
          X86.ptsToU64 p .full w ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
          RbPtrTreeOwn pay p x ∗
          X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
          X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
          RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    intro rbA hwlB hraxA hrdxA hrdiA hokA
    have h1fc : ∀ (rbB : X86Regs), wr.isBlackRoot = true →
        rbB.readReg64 .rax = w → rbB.readReg64 .rdi = rbZipperRootPtr p rest → RmRegsOk rb rbB →
        X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x1fc#64)
          (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbB ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
            RbPtrZipperOwn pay endNode p rest ∗
            X86.ptsToU64 p .full w ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
            X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
            X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
            RbPtrTreeOwn pay p x ∗
            X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
            X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
            RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
      intro rbB hwrB hraxB hrdiB hokB
      rm_mov_m8i 0x1fc, [0xc6#8, 0x40#8, 0x18#8, 0x00#8], .rax, 24#64, 0#64, hraxB
      rm_mov_rm 0x200, [0x48#8, 0x8b#8, 0x40#8, 0x10#8], .rax, .rax, 16#64, hraxB
      have hraxC : (rbB.writeReg64 .rax p).readReg64 .rax = p := readReg64_writeReg64_eq _ _ _
      have hrdiC : (rbB.writeReg64 .rax p).readReg64 .rdi = rbZipperRootPtr p rest := by
        rw [readReg64_writeReg64_ne _ (by decide)]; exact hrdiB
      have hokC : RmRegsOk rb (rbB.writeReg64 .rax p) := by rm_ok_w64 hokB
      rm_cmp_m8 0x204, [0x80#8, 0x78#8, 0x18#8, 0x01#8], .rax, 24#64, 1#64, hraxC
      have hwRedCwf : (RbPtrTree.node w false wd wl wr).ColorWf := ⟨by simp [hwlB, hwrB], hwlCwf, hwrCwf⟩
      have hwRedBh : (RbPtrTree.node w false wd wl wr).blackHeight? = some bh := by
        rw [RbPtrTree.blackHeight?, hwlBh, hwrBh]; simp
      have hpNewCwf : (RbPtrTree.node p true pd (.node w false wd wl wr) x).ColorWf :=
        ⟨by simp, hwRedCwf, hxCwf⟩
      have hpNewBh : (RbPtrTree.node p true pd (.node w false wd wl wr) x).blackHeight? = some (bh + 1) := by
        rw [RbPtrTree.blackHeight?, hwRedBh, hxBh]; simp
      have hent' : (rbPlugZipper rest (.node p true pd (.node w false wd wl wr) x)).toEntries = remEntries := by
        rw [← hent]; simp only [rbPlugZipper_toEntries_eq, RbPtrTree.toEntries_node]
      have hallNe' : (rbPlugZipper rest (.node p true pd (.node w false wd wl wr) x)).AllPtrsNe endNode :=
        RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
      cases pB with
      | false =>
        rm_jcc_t 0x208, 0x213, [0x75#8, 0x09#8], .ne, 9#64, (by rw [evalCond_ne_sub8_1_ite]; rfl)
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte, show BitVec.truncate 8 0#64 = 0#8 by decide]; sep_perm)))
          (rm_ret_paint_black (pB := false) (bhP := bh + 1) hext hreal (by exact hraxC)
            (RmRegsOk.mkFlags hokC (computeSub_df _ _ _ _ _)) hpNewCwf hpNewBh hrestCwf (by simpa using hrestBh) hent' hallNe')
      | true =>
        rm_jcc_f 0x208, [0x75#8, 0x09#8], .ne, 9#64, (by rw [evalCond_ne_sub8_1_ite]; rfl)
        rm_cmp_rr 0x20a, [0x48#8, 0x39#8, 0xf8#8], .rax, .rdi, hraxC, hrdiC
        cases rest with
        | nil =>
          rm_jcc_f 0x20d, [0x0f#8, 0x85#8, 0xcd#8, 0xfe#8, 0xff#8, 0xff#8], .ne, 0xfffffffffffffecd#64,
            (by simp [evalCond_ne_sub64, rbZipperRootPtr])
          exact X86.Reaches.mono_pre
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte, show BitVec.truncate 8 0#64 = 0#8 by decide]; sep_perm)))
            (rm_ret_paint_black (rest := []) (pB := true) (bhP := bh + 1) hext hreal (by exact hraxC)
              (RmRegsOk.mkFlags (RmRegsOk.mkFlags hokC (computeSub_df _ _ _ _ _)) (computeSub_df _ _ _ _ _))
              hpNewCwf hpNewBh trivial trivial hent' hallNe')
        | cons gpStep rest' =>
          rm_zip_ne p, p, gpStep, rest', hne
          rm_jcc_t 0x20d, 0xe0, [0x0f#8, 0x85#8, 0xcd#8, 0xfe#8, 0xff#8, 0xff#8], .ne, 0xfffffffffffffecd#64,
            (by rw [evalCond_ne_sub64]; simp [hne])
          exact X86.Reaches.mono_pre
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte, show BitVec.truncate 8 0#64 = 0#8 by decide]; sep_perm)))
            (h0e0 rfl rfl hwlB hwrB (by exact hraxC) (by exact hrdiC)
              (RmRegsOk.mkFlags (RmRegsOk.mkFlags hokC (computeSub_df _ _ _ _ _)) (computeSub_df _ _ _ _ _)))
    rm_mov_rm 0x1ed, [0x48#8, 0x8b#8, 0x48#8, 0x08#8], .rcx, .rax, 8#64, hraxA
    rm_test_rr 0x1f1, [0x48#8, 0x85#8, 0xc9#8], .rcx, (readReg64_writeReg64_eq _ _ _), rb1, hag1
    have hok1 : RmRegsOk rb rb1 := RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hokA) (computeLogicFlags_df _ _ _)) hag1
    have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
    have hrax1 : rb1.readReg64 .rax = w := by
      simp only [X86Regs.readReg64, hregs1]; change (rbA.writeReg64 .rcx wr.rootPtr).readReg64 .rax = w
      rw [readReg64_writeReg64_ne _ (by decide), hraxA]
    have hrdx1 : rb1.readReg64 .rdx = wl.rootPtr := by
      simp only [X86Regs.readReg64, hregs1]; change (rbA.writeReg64 .rcx wr.rootPtr).readReg64 .rdx = _
      rw [readReg64_writeReg64_ne _ (by decide), hrdxA]
    have hrdi1 : rb1.readReg64 .rdi = rbZipperRootPtr p rest := by
      simp only [X86Regs.readReg64, hregs1]; change (rbA.writeReg64 .rcx wr.rootPtr).readReg64 .rdi = _
      rw [readReg64_writeReg64_ne _ (by decide), hrdiA]
    cases wr with
    | empty =>
      rm_jcc_t 0x1f4, 0x1fc, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
      exact X86.Reaches.mono_pre (by sep_perm) (h1fc rb1 rfl hrax1 hrdi1 hok1)
    | node wrn wrb wrd wrl wrr =>
      rm_wf_node hwf
      rm_jcc_f 0x1f4, [0x74#8, 0x06#8], .e, 6#64, (by
        have h : evalCond .e rb1.rflags = decide (wrn = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 wrn _
        rw [h]; simp [hwf.1])
      have hrcx1 : rb1.readReg64 .rcx = wrn := by
        simp only [X86Regs.readReg64, hregs1]; change (rbA.writeReg64 .rcx wrn).readReg64 .rcx = wrn
        exact readReg64_writeReg64_eq _ _ _
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      rm_cmp_m8 0x1f6, [0x80#8, 0x79#8, 0x18#8, 0x01#8], .rcx, 24#64, 1#64, hrcx1
      cases wrb with
      | true =>
        rm_jcc_f 0x1fa, [0x75#8, 0x5b#8], .ne, 0x5b#64, (by rw [evalCond_ne_sub8_1]; decide)
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)))
          (h1fc _ rfl hrax1 hrdi1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)))
      | false =>
        rm_jcc_t 0x1fa, 0x257, [0x75#8, 0x5b#8], .ne, 0x5b#64, (by rw [evalCond_ne_sub8_1]; decide)
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
          (rm_case34_left_sib hext hreal hrax1 hrcx1 hrdx1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _))
            hxCwf hxBh hwlB hwlCwf hwlBh hwrCwf hwrBh hcompat hrestCwf hrestBh hent hallNe)
  rm_mov_rm0 0x1db, [0x48#8, 0x8b#8, 0x10#8], .rdx, .rax, hrax
  rm_test_rr 0x1de, [0x48#8, 0x85#8, 0xd2#8], .rdx, (readReg64_writeReg64_eq _ _ _), rb1, hag1
  have hok1 : RmRegsOk rb rb1 := RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hok) (computeLogicFlags_df _ _ _)) hag1
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
  have hrax1 : rb1.readReg64 .rax = w := by
    simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wl.rootPtr).readReg64 .rax = w
    rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrdx1 : rb1.readReg64 .rdx = wl.rootPtr := by
    simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wl.rootPtr).readReg64 .rdx = _
    exact readReg64_writeReg64_eq _ _ _
  have hrdi1 : rb1.readReg64 .rdi = rbZipperRootPtr p rest := by
    simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wl.rootPtr).readReg64 .rdi = _
    rw [readReg64_writeReg64_ne _ (by decide), hrdi]
  cases wl with
  | empty =>
    rm_jcc_t 0x1e1, 0x1ed, [0x74#8, 0x0a#8], .e, 0x0a#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    exact X86.Reaches.mono_pre (by sep_perm) (h1ed rb1 rfl hrax1 hrdx1 hrdi1 hok1)
  | node wln wlb wld wll wlr =>
    rm_wf_node hwf
    rm_jcc_f 0x1e1, [0x74#8, 0x0a#8], .e, 0x0a#64, (by
      have h : evalCond .e rb1.rflags = decide (wln = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 wln _
      rw [h]; simp [hwf.1])
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_cmp_m8 0x1e3, [0x80#8, 0x7a#8, 0x18#8, 0x01#8], .rdx, 24#64, 1#64, hrdx1
    cases wlb with
    | true =>
      rm_jcc_f 0x1e7, [0x0f#8, 0x85#8, 0xa4#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0xa4#64, (by rw [evalCond_ne_sub8_1]; decide)
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)))
        (h1ed _ rfl hrax1 hrdx1 hrdi1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)))
    | false =>
      rm_jcc_t 0x1e7, 0x291, [0x0f#8, 0x85#8, 0xa4#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0xa4#64, (by rw [evalCond_ne_sub8_1]; decide)
      rm_mov_rr 0x291, [0x48#8, 0x89#8, 0xc1#8], .rcx, .rax, hrax1
      rm_jmp 0x294, 0x2f7, [0xeb#8, 0x61#8], 0x61#64
      have ⟨_, hwllBh, hwlrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwlBh
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
      have hnewCwf : (RbPtrTree.node w pB wd (.node wln true wld wll wlr) (.node p true pd wr x)).ColorWf :=
        ⟨by simp, ⟨by simp, hwlCwf.2.1, hwlCwf.2.2⟩, ⟨by simp, hwrCwf, hxCwf⟩⟩
      have hnewBh : (RbPtrTree.node w pB wd (.node wln true wld wll wlr) (.node p true pd wr x)).blackHeight? =
          some (bh + 1 + if pB then 1 else 0) := by
        have hL : (RbPtrTree.node wln true wld wll wlr).blackHeight? = some (bh + 1) := by
          rw [RbPtrTree.blackHeight?, hwllBh, hwlrBh]; simp
        have hR : (RbPtrTree.node p true pd wr x).blackHeight? = some (bh + 1) := by
          rw [RbPtrTree.blackHeight?, hwrBh, hxBh]; simp
        rw [RbPtrTree.blackHeight?, hL, hR]; simp
      have hent' : (rbPlugZipper rest (.node w pB wd (.node wln true wld wll wlr) (.node p true pd wr x))).toEntries = remEntries := by
        rw [← hent]; simp only [rbPlugZipper_toEntries_eq, RbPtrTree.toEntries_node, List.append_assoc, List.cons_append]
      have hallNe' : (rbPlugZipper rest (.node w pB wd (.node wln true wld wll wlr) (.node p true pd wr x))).AllPtrsNe endNode :=
        RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
        (rm_right_rot_finish (wB := true) (wlB := false) hext hreal
          (readReg64_writeReg64_eq _ _ _)
          (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrdx1)
          (RmRegsOk.write64 (r := .rcx) (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hnewCwf hnewBh hcompat hrestCwf hrestBh hent' hallNe')

/-! ## 5. Case 1 RED-Sibling Rotations (`0x109..0x18c`, `0x149..0x1db`) -/

/-- Case 1L (`0x109..0x18c`): RED right sibling `w`, BLACK `p`, arbitrary `rest`.
    Left-rotates `p` so `w` becomes BLACK parent of RED `p`, updates `rdi` if `p` was root,
    and hands off to `rm_black_right_sib` with `pB = false` (guaranteed to terminate without `0x0e0`). -/
private theorem rm_case1_left_rot {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wd : α} {wl wr : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = w) (hrcx : rbMid.readReg64 .rcx = p)
    (hrdi : rbMid.readReg64 .rdi = rbZipperRootPtr p rest) (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (hwCwf : (RbPtrTree.node w false wd wl wr).ColorWf)
    (hwBh : (RbPtrTree.node w false wd wl wr).blackHeight? = some (bh + 1))
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 2))
    (hent : (rbPlugZipper rest (.node p true pd x (.node w false wd wl wr))).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p true pd x (.node w false wd wl wr))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x109#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full 1#8 ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 0#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  have ⟨_, hwlBh, hwrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwBh
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
  have ⟨wln, wlb, wld, wll, wlr, hwlEq⟩ := rbZipper_sib_nonempty hwlBh
  subst hwlEq
  have hwlb : wlb = true := by have := hwCwf.1; simp [RbPtrTree.isBlackRoot] at this; exact this.1
  subst hwlb
  have ⟨_, hwllBh, hwlrBh, hwlBhEq⟩ := rbPtrTree_blackHeight?_node_inv hwlBh
  simp only [↓reduceIte] at hwlBhEq; have hwlBhEq' := Nat.add_right_cancel hwlBhEq; subst hwlBhEq'
  rm_mov_m8i 0x109, [0xc6#8, 0x40#8, 0x18#8, 0x01#8], .rax, 24#64, 1#64, hrax
  rm_mov_m8i 0x10d, [0xc6#8, 0x41#8, 0x18#8, 0x00#8], .rcx, 24#64, 0#64, hrcx
  rm_mov_rm 0x111, [0x48#8, 0x8b#8, 0x51#8, 0x08#8], .rdx, .rcx, 8#64, hrcx
  rm_mov_rm0 0x115, [0x48#8, 0x8b#8, 0x32#8], .rsi, .rdx, (readReg64_writeReg64_eq _ _ _)
  rm_mov_mr 0x118, [0x48#8, 0x89#8, 0x71#8, 0x08#8], .rcx, 8#64, .rsi,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx]),
    (readReg64_writeReg64_eq _ _ _)
  rm_test_rr 0x11c, [0x48#8, 0x85#8, 0xf6#8], .rsi, (readReg64_writeReg64_eq _ _ _), rb3, hag3
  have hok3 : RmRegsOk rb rb3 :=
    RmRegsOk.agreeAf (RmRegsOk.mkFlags
      (RmRegsOk.write64 (RmRegsOk.write64 hok _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (computeLogicFlags_df _ _ _)) hag3
  have ⟨hregs3, _, _, _, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
  have hrax3 : rb3.readReg64 .rax = w := by
    simp only [X86Regs.readReg64, hregs3]; change ((rbMid.writeReg64 .rdx w).writeReg64 .rsi wln).readReg64 .rax = w
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrax]
  have hrcx3 : rb3.readReg64 .rcx = p := by
    simp only [X86Regs.readReg64, hregs3]; change ((rbMid.writeReg64 .rdx w).writeReg64 .rsi wln).readReg64 .rcx = p
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx]
  have hrdx3 : rb3.readReg64 .rdx = w := by
    simp only [X86Regs.readReg64, hregs3]; change ((rbMid.writeReg64 .rdx w).writeReg64 .rsi wln).readReg64 .rdx = w
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hrsi3 : rb3.readReg64 .rsi = wln := by
    simp only [X86Regs.readReg64, hregs3]; change ((rbMid.writeReg64 .rdx w).writeReg64 .rsi wln).readReg64 .rsi = wln
    exact readReg64_writeReg64_eq _ _ _
  have hrdi3 : rb3.readReg64 .rdi = rbZipperRootPtr p rest := by
    simp only [X86Regs.readReg64, hregs3]; change ((rbMid.writeReg64 .rdx w).writeReg64 .rsi wln).readReg64 .rdi = _
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi]
  rm_wf_node hwf
  rm_jcc_f 0x11f, [0x74#8, 0x04#8], .e, 4#64, (by
    have h : evalCond .e rb3.rflags = decide (wln = 0#64) := by rw [evalCond, hzf3]; exact evalCond_e_logic64 wln _
    rw [h]; simp [hwf.1])
  dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
  rm_mov_mr 0x121, [0x48#8, 0x89#8, 0x4e#8, 0x10#8], .rsi, 16#64, .rcx, hrsi3, hrcx3
  rm_mov_rm 0x125, [0x48#8, 0x8b#8, 0x71#8, 0x10#8], .rsi, .rcx, 16#64, hrcx3
  rm_mov_mr 0x129, [0x48#8, 0x89#8, 0x72#8, 0x10#8], .rdx, 16#64, .rsi,
    (by rw [readReg64_writeReg64_ne _ (by decide), hrdx3]), (readReg64_writeReg64_eq _ _ _)
  have hok4 : RmRegsOk rb (rb3.writeReg64 .rsi (rbZipperPar endNode rest)) := by rm_ok_w64 hok3
  have hrax4 : (rb3.writeReg64 .rsi (rbZipperPar endNode rest)).readReg64 .rax = w := by
    rw [readReg64_writeReg64_ne _ (by decide), hrax3]
  have hrcx4 : (rb3.writeReg64 .rsi (rbZipperPar endNode rest)).readReg64 .rcx = p := by
    rw [readReg64_writeReg64_ne _ (by decide), hrcx3]
  have hrdx4 : (rb3.writeReg64 .rsi (rbZipperPar endNode rest)).readReg64 .rdx = w := by
    rw [readReg64_writeReg64_ne _ (by decide), hrdx3]
  have hrdi4 : (rb3.writeReg64 .rsi (rbZipperPar endNode rest)).readReg64 .rdi = rbZipperRootPtr p rest := by
    rw [readReg64_writeReg64_ne _ (by decide), hrdi3]
  have hent' : (rbPlugZipper (.left w true wd wr :: rest) (.node p false pd x (.node wln true wld wll wlr))).toEntries = remEntries := by
    rw [← hent, rbPlugZipper_toEntries_eq, rbPlugZipper_toEntries_eq]
    simp only [rbPlugEntries, RbPtrTree.toEntries_node, List.append_assoc, List.cons_append]
  have hallNe' : (rbPlugZipper (.left w true wd wr :: rest) (.node p false pd x (.node wln true wld wll wlr))).AllPtrsNe endNode :=
    RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
  have hnewRestCwf : RbZipperColorWf (.left w true wd wr :: rest) := by
    cases rest with
    | nil => exact ⟨rfl, hwCwf.2.2⟩
    | cons _ _ => exact ⟨hwCwf.2.2, (fun h => by cases h), hrestCwf⟩
  have h177 : ∀ (rbJ : X86Regs),
      rbJ.readReg64 .rax = w → rbJ.readReg64 .rcx = p → rbJ.readReg64 .rdx = w →
      rbJ.readReg64 .rdi = rbZipperRootPtr p rest → RmRegsOk rb rbJ →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x177#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbJ ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr w rest) ∗
          RbPtrZipperOwn pay endNode w rest ∗
          X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full wln ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full 0#8 ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
          X86.ptsToU64 w .full wln ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
          X86.ptsToU64 (w + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (w + 24#64) .full 1#8 ∗ RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wr ∗
          X86.ptsToU64 wln .full wll.rootPtr ∗ X86.ptsToU64 (wln + 8#64) .full wlr.rootPtr ∗
          X86.ptsToU64 (wln + 16#64) .full p ∗ X86.ptsToU8 (wln + 24#64) .full 1#8 ∗
          RbNodePay pay wln wld ∗ RbPtrTreeOwn pay wln wll ∗ RbPtrTreeOwn pay wln wlr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    intro rbJ hraxJ hrcxJ hrdxJ hrdiJ hokJ
    rm_mov_mr0 0x177, [0x48#8, 0x89#8, 0x0a#8], .rdx, .rcx, hrdxJ, hrcxJ
    rm_mov_mr 0x17a, [0x48#8, 0x89#8, 0x51#8, 0x10#8], .rcx, 16#64, .rdx, hrcxJ, hrdxJ
    rm_mov_rm0 0x17e, [0x48#8, 0x8b#8, 0x08#8], .rcx, .rax, hraxJ
    have hrcxK : (rbJ.writeReg64 .rcx p).readReg64 .rcx = p := readReg64_writeReg64_eq _ _ _
    have hraxK : (rbJ.writeReg64 .rcx p).readReg64 .rax = w := by rw [readReg64_writeReg64_ne _ (by decide), hraxJ]
    have hrdiK : (rbJ.writeReg64 .rcx p).readReg64 .rdi = rbZipperRootPtr p rest := by rw [readReg64_writeReg64_ne _ (by decide), hrdiJ]
    have hokK : RmRegsOk rb (rbJ.writeReg64 .rcx p) := by rm_ok_w64 hokJ
    rm_cmp_rr 0x181, [0x48#8, 0x39#8, 0xcf#8], .rdi, .rcx, hrdiK, hrcxK
    cases rest with
    | nil =>
      rm_cmov 0x184, [0x48#8, 0x0f#8, 0x44#8, 0xf8#8], .e, .rdi, .rax, true,
        (by simp [evalCond_e_sub64, rbZipperRootPtr]), hraxK
      simp only [↓reduceIte]
      rm_mov_rm 0x188, [0x48#8, 0x8b#8, 0x41#8, 0x08#8], .rax, .rcx, 8#64,
        ((readReg64_writeReg64_ne (r1 := .rdi) (r2 := .rcx) _ (by decide) _).trans hrcxK)
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
        (rm_black_right_sib (rest := [.left w true wd wr]) hext hreal
          (readReg64_writeReg64_eq _ _ _)
          (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; rfl)
          (RmRegsOk.write64 (r := .rax) (RmRegsOk.write64 (r := .rdi) (RmRegsOk.mkFlags hokK (computeSub_df _ _ _ _ _))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hxCwf hxBh hwCwf.2.1.2.1 hwllBh hwCwf.2.1.2.2 hwlrBh
          (by simp [RbZipperCompat, RbPtrStep.isBlack]) hnewRestCwf
          (by dsimp only [RbZipperBh]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ⟨hwrBh, trivial⟩)
          hent' hallNe' (fun h => by cases h))
    | cons gpStep rest' =>
      rm_zip_ne p, w, gpStep, rest', hne
      have hne' : rbZipperRootPtr p (gpStep :: rest') ≠ p := by
        intro heq; exact hne (by simpa [rbZipperRootPtr] using heq.symm)
      rm_cmov 0x184, [0x48#8, 0x0f#8, 0x44#8, 0xf8#8], .e, .rdi, .rax, false,
        (by rw [evalCond_e_sub64]; simp [hne']), hraxK
      simp only [Bool.false_eq_true, ↓reduceIte]
      rm_mov_rm 0x188, [0x48#8, 0x8b#8, 0x41#8, 0x08#8], .rax, .rcx, 8#64, hrcxK
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
        (rm_black_right_sib (rest := .left w true wd wr :: gpStep :: rest') hext hreal
          (readReg64_writeReg64_eq _ _ _)
          (by rw [readReg64_writeReg64_ne _ (by decide)]; simp only [X86Regs.readReg64, rbZipperRootPtr]; exact hrdiK)
          (RmRegsOk.write64 (r := .rax) (RmRegsOk.mkFlags hokK (computeSub_df _ _ _ _ _))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hxCwf hxBh hwCwf.2.1.2.1 hwllBh hwCwf.2.1.2.2 hwlrBh
          (by simp [RbZipperCompat, RbPtrStep.isBlack]) hnewRestCwf
          (by show wr.blackHeight? = some (bh + 1) ∧ RbZipperBh (gpStep :: rest') (bh + 2); exact ⟨hwrBh, hrestBh⟩)
          hent' hallNe' (fun h => by cases h))
  cases rest with
  | nil =>
    rm_cmp_rm0 0x12d, [0x48#8, 0x3b#8, 0x0e#8], .rcx, .rsi, hrcx4, (readReg64_writeReg64_eq _ _ _)
    rm_jcc_t 0x130, 0x174, [0x74#8, 0x42#8], .e, 0x42#64, (by simp [evalCond_e_sub64, rbZipperRootPtr])
    rm_mov_mr0 0x174, [0x48#8, 0x89#8, 0x16#8], .rsi, .rdx,
      (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrdx4
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, rbZipperRootPtr, rbZipperPar]; sep_perm)))
      (h177 _ hrax4 hrcx4 hrdx4 hrdi4 (RmRegsOk.mkFlags hok4 (computeSub_df _ _ _ _ _)))
  | cons gpStep rest' =>
    cases gpStep with
    | left gp gpB gpd gpSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]
      rm_cmp_rm0 0x12d, [0x48#8, 0x3b#8, 0x0e#8], .rcx, .rsi, hrcx4, (readReg64_writeReg64_eq _ _ _)
      rm_jcc_t 0x130, 0x174, [0x74#8, 0x42#8], .e, 0x42#64, (by simp [evalCond_e_sub64])
      rm_mov_mr0 0x174, [0x48#8, 0x89#8, 0x16#8], .rsi, .rdx,
        (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrdx4
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
        (h177 _ hrax4 hrcx4 hrdx4 hrdi4 (RmRegsOk.mkFlags hok4 (computeSub_df _ _ _ _ _)))
    | right gp gpB gpd gpSib =>
      have hne_go : p ≠ gpSib.rootPtr →
          X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x12d#64)
            (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn (rb3.writeReg64 .rsi gp) ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbZipperRootPtr p (.right gp gpB gpd gpSib :: rest')) ∗
              RbPtrZipperOwn pay endNode gp rest' ∗
              X86.ptsToU64 gp .full gpSib.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
              X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest') ∗
              X86.ptsToU8 (gp + 24#64) .full (if gpB then 1#8 else 0#8) ∗
              RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp gpSib ∗
              X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full wln ∗
              X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
              RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
              X86.ptsToU64 w .full wln ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
              X86.ptsToU64 (w + 16#64) .full gp ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
              RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wr ∗
              X86.ptsToU64 wln .full wll.rootPtr ∗ X86.ptsToU64 (wln + 8#64) .full wlr.rootPtr ∗
              X86.ptsToU64 (wln + 16#64) .full p ∗ X86.ptsToU8 (wln + 24#64) .full 1#8 ∗
              RbNodePay pay wln wld ∗ RbPtrTreeOwn pay wln wll ∗ RbPtrTreeOwn pay wln wlr)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
        intro hne
        rm_cmp_rm0 0x12d, [0x48#8, 0x3b#8, 0x0e#8], .rcx, .rsi, hrcx4, (readReg64_writeReg64_eq _ _ _)
        rm_jcc_f 0x130, [0x74#8, 0x42#8], .e, 0x42#64, (by rw [evalCond_e_sub64]; simp [hne])
        rm_mov_mr 0x132, [0x48#8, 0x89#8, 0x56#8, 0x08#8], .rsi, 8#64, .rdx,
          (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrdx4
        rm_jmp 0x136, 0x177, [0xeb#8, 0x3f#8], 0x3f#64
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
          (h177 _ hrax4 hrcx4 hrdx4 hrdi4 (RmRegsOk.mkFlags hok4 (computeSub_df _ _ _ _ _)))
      cases gpSib with
      | empty =>
        rm_wf_pay p, hwf
        exact X86.Reaches.mono_pre (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm) (hne_go hwf.1)
      | node gn gb gd gl gr =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr] at hne_go ⊢
        rm_pts_ne p, gn, hne
        exact X86.Reaches.mono_pre (by sep_perm) (hne_go hne)

/-- Case 1R (`0x149..0x1db`): RED left sibling `w`, BLACK `p`, arbitrary `rest`.
    Mirror of `rm_case1_left_rot`. -/
private theorem rm_case1_right_rot {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wd : α} {wl wr : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = w) (hrcx : rbMid.readReg64 .rcx = p) (hrdx : rbMid.readReg64 .rdx = w)
    (hrdi : rbMid.readReg64 .rdi = rbZipperRootPtr p rest) (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (hwCwf : (RbPtrTree.node w false wd wl wr).ColorWf)
    (hwBh : (RbPtrTree.node w false wd wl wr).blackHeight? = some (bh + 1))
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 2))
    (hent : (rbPlugZipper rest (.node p true pd (.node w false wd wl wr) x)).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p true pd (.node w false wd wl wr) x)).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x149#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full w ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full 1#8 ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 0#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  have ⟨_, hwlBh, hwrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwBh
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
  have ⟨wrn, wrb, wrd, wrl, wrr, hwrEq⟩ := rbZipper_sib_nonempty hwrBh
  subst hwrEq
  have hwrb : wrb = true := by have := hwCwf.1; simp [RbPtrTree.isBlackRoot] at this; exact this.2
  subst hwrb
  have ⟨_, hwrlBh, hwrrBh, hwrBhEq⟩ := rbPtrTree_blackHeight?_node_inv hwrBh
  simp only [↓reduceIte] at hwrBhEq; have hwrBhEq' := Nat.add_right_cancel hwrBhEq; subst hwrBhEq'
  rm_mov_m8i 0x149, [0xc6#8, 0x40#8, 0x18#8, 0x01#8], .rax, 24#64, 1#64, hrax
  rm_mov_m8i 0x14d, [0xc6#8, 0x41#8, 0x18#8, 0x00#8], .rcx, 24#64, 0#64, hrcx
  rm_mov_rm 0x151, [0x48#8, 0x8b#8, 0x72#8, 0x08#8], .rsi, .rdx, 8#64, hrdx
  rm_mov_mr0 0x155, [0x48#8, 0x89#8, 0x31#8], .rcx, .rsi,
    (by rw [readReg64_writeReg64_ne _ (by decide), hrcx]), (readReg64_writeReg64_eq _ _ _)
  rm_test_rr 0x158, [0x48#8, 0x85#8, 0xf6#8], .rsi, (readReg64_writeReg64_eq _ _ _), rb3, hag3
  have hok3 : RmRegsOk rb rb3 :=
    RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hok) (computeLogicFlags_df _ _ _)) hag3
  have ⟨hregs3, _, _, _, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
  have hrax3 : rb3.readReg64 .rax = w := by
    simp only [X86Regs.readReg64, hregs3]; change (rbMid.writeReg64 .rsi wrn).readReg64 .rax = w
    rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrcx3 : rb3.readReg64 .rcx = p := by
    simp only [X86Regs.readReg64, hregs3]; change (rbMid.writeReg64 .rsi wrn).readReg64 .rcx = p
    rw [readReg64_writeReg64_ne _ (by decide), hrcx]
  have hrdx3 : rb3.readReg64 .rdx = w := by
    simp only [X86Regs.readReg64, hregs3]; change (rbMid.writeReg64 .rsi wrn).readReg64 .rdx = w
    rw [readReg64_writeReg64_ne _ (by decide), hrdx]
  have hrsi3 : rb3.readReg64 .rsi = wrn := by
    simp only [X86Regs.readReg64, hregs3]; change (rbMid.writeReg64 .rsi wrn).readReg64 .rsi = wrn
    exact readReg64_writeReg64_eq _ _ _
  have hrdi3 : rb3.readReg64 .rdi = rbZipperRootPtr p rest := by
    simp only [X86Regs.readReg64, hregs3]; change (rbMid.writeReg64 .rsi wrn).readReg64 .rdi = _
    rw [readReg64_writeReg64_ne _ (by decide), hrdi]
  rm_wf_node hwf
  rm_jcc_f 0x15b, [0x74#8, 0x04#8], .e, 4#64, (by
    have h : evalCond .e rb3.rflags = decide (wrn = 0#64) := by rw [evalCond, hzf3]; exact evalCond_e_logic64 wrn _
    rw [h]; simp [hwf.1])
  dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
  rm_mov_mr 0x15d, [0x48#8, 0x89#8, 0x4e#8, 0x10#8], .rsi, 16#64, .rcx, hrsi3, hrcx3
  rm_mov_rm 0x161, [0x48#8, 0x8b#8, 0x71#8, 0x10#8], .rsi, .rcx, 16#64, hrcx3
  rm_mov_mr 0x165, [0x48#8, 0x89#8, 0x72#8, 0x10#8], .rdx, 16#64, .rsi,
    (by rw [readReg64_writeReg64_ne _ (by decide), hrdx3]), (readReg64_writeReg64_eq _ _ _)
  have hok4 : RmRegsOk rb (rb3.writeReg64 .rsi (rbZipperPar endNode rest)) := by rm_ok_w64 hok3
  have hrax4 : (rb3.writeReg64 .rsi (rbZipperPar endNode rest)).readReg64 .rax = w := by
    rw [readReg64_writeReg64_ne _ (by decide), hrax3]
  have hrcx4 : (rb3.writeReg64 .rsi (rbZipperPar endNode rest)).readReg64 .rcx = p := by
    rw [readReg64_writeReg64_ne _ (by decide), hrcx3]
  have hrdx4 : (rb3.writeReg64 .rsi (rbZipperPar endNode rest)).readReg64 .rdx = w := by
    rw [readReg64_writeReg64_ne _ (by decide), hrdx3]
  have hrdi4 : (rb3.writeReg64 .rsi (rbZipperPar endNode rest)).readReg64 .rdi = rbZipperRootPtr p rest := by
    rw [readReg64_writeReg64_ne _ (by decide), hrdi3]
  have hent' : (rbPlugZipper (.right w true wd wl :: rest) (.node p false pd (.node wrn true wrd wrl wrr) x)).toEntries = remEntries := by
    rw [← hent, rbPlugZipper_toEntries_eq, rbPlugZipper_toEntries_eq]
    simp only [rbPlugEntries, RbPtrTree.toEntries_node, List.append_assoc, List.cons_append]
  have hallNe' : (rbPlugZipper (.right w true wd wl :: rest) (.node p false pd (.node wrn true wrd wrl wrr) x)).AllPtrsNe endNode :=
    RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
  have hnewRestCwf : RbZipperColorWf (.right w true wd wl :: rest) := by
    cases rest with
    | nil => exact ⟨rfl, hwCwf.2.1⟩
    | cons _ _ => exact ⟨hwCwf.2.1, (fun h => by cases h), hrestCwf⟩
  have h1c5 : ∀ (rbJ : X86Regs),
      rbJ.readReg64 .rax = w → rbJ.readReg64 .rcx = p → rbJ.readReg64 .rdx = w →
      rbJ.readReg64 .rdi = rbZipperRootPtr p rest → RmRegsOk rb rbJ →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x1c5#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbJ ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr w rest) ∗
          RbPtrZipperOwn pay endNode w rest ∗
          X86.ptsToU64 p .full wrn ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full 0#8 ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
          X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wrn ∗
          X86.ptsToU64 (w + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (w + 24#64) .full 1#8 ∗ RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗
          X86.ptsToU64 wrn .full wrl.rootPtr ∗ X86.ptsToU64 (wrn + 8#64) .full wrr.rootPtr ∗
          X86.ptsToU64 (wrn + 16#64) .full p ∗ X86.ptsToU8 (wrn + 24#64) .full 1#8 ∗
          RbNodePay pay wrn wrd ∗ RbPtrTreeOwn pay wrn wrl ∗ RbPtrTreeOwn pay wrn wrr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    intro rbJ hraxJ hrcxJ hrdxJ hrdiJ hokJ
    rm_mov_mr 0x1c5, [0x48#8, 0x89#8, 0x4a#8, 0x08#8], .rdx, 8#64, .rcx, hrdxJ, hrcxJ
    rm_mov_mr 0x1c9, [0x48#8, 0x89#8, 0x51#8, 0x10#8], .rcx, 16#64, .rdx, hrcxJ, hrdxJ
    rm_mov_rm 0x1cd, [0x48#8, 0x8b#8, 0x48#8, 0x08#8], .rcx, .rax, 8#64, hraxJ
    have hrcxK : (rbJ.writeReg64 .rcx p).readReg64 .rcx = p := readReg64_writeReg64_eq _ _ _
    have hraxK : (rbJ.writeReg64 .rcx p).readReg64 .rax = w := by rw [readReg64_writeReg64_ne _ (by decide), hraxJ]
    have hrdiK : (rbJ.writeReg64 .rcx p).readReg64 .rdi = rbZipperRootPtr p rest := by rw [readReg64_writeReg64_ne _ (by decide), hrdiJ]
    have hokK : RmRegsOk rb (rbJ.writeReg64 .rcx p) := by rm_ok_w64 hokJ
    rm_cmp_rr 0x1d1, [0x48#8, 0x39#8, 0xcf#8], .rdi, .rcx, hrdiK, hrcxK
    cases rest with
    | nil =>
      rm_cmov 0x1d4, [0x48#8, 0x0f#8, 0x44#8, 0xf8#8], .e, .rdi, .rax, true,
        (by simp [evalCond_e_sub64, rbZipperRootPtr]), hraxK
      simp only [↓reduceIte]
      rm_mov_rm0 0x1d8, [0x48#8, 0x8b#8, 0x01#8], .rax, .rcx,
        ((readReg64_writeReg64_ne (r1 := .rdi) (r2 := .rcx) _ (by decide) _).trans hrcxK)
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; simp only [↓reduceIte]; sep_perm)))
        (rm_black_left_sib (rest := [.right w true wd wl]) hext hreal
          (readReg64_writeReg64_eq _ _ _)
          (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]; rfl)
          (RmRegsOk.write64 (r := .rax) (RmRegsOk.write64 (r := .rdi) (RmRegsOk.mkFlags hokK (computeSub_df _ _ _ _ _))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hxCwf hxBh hwCwf.2.2.2.1 hwrlBh hwCwf.2.2.2.2 hwrrBh
          (by simp [RbZipperCompat, RbPtrStep.isBlack]) hnewRestCwf
          (by dsimp only [RbZipperBh]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ⟨hwlBh, trivial⟩)
          hent' hallNe' (fun h => by cases h))
    | cons gpStep rest' =>
      rm_zip_ne p, w, gpStep, rest', hne
      have hne' : rbZipperRootPtr p (gpStep :: rest') ≠ p := by
        intro heq; exact hne (by simpa [rbZipperRootPtr] using heq.symm)
      rm_cmov 0x1d4, [0x48#8, 0x0f#8, 0x44#8, 0xf8#8], .e, .rdi, .rax, false,
        (by rw [evalCond_e_sub64]; simp [hne']), hraxK
      simp only [Bool.false_eq_true, ↓reduceIte]
      rm_mov_rm0 0x1d8, [0x48#8, 0x8b#8, 0x01#8], .rax, .rcx, hrcxK
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
        (rm_black_left_sib (rest := .right w true wd wl :: gpStep :: rest') hext hreal
          (readReg64_writeReg64_eq _ _ _)
          (by rw [readReg64_writeReg64_ne _ (by decide)]; simp only [X86Regs.readReg64, rbZipperRootPtr]; exact hrdiK)
          (RmRegsOk.write64 (r := .rax) (RmRegsOk.mkFlags hokK (computeSub_df _ _ _ _ _))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hxCwf hxBh hwCwf.2.2.2.1 hwrlBh hwCwf.2.2.2.2 hwrrBh
          (by simp [RbZipperCompat, RbPtrStep.isBlack]) hnewRestCwf
          (by show wl.blackHeight? = some (bh + 1) ∧ RbZipperBh (gpStep :: rest') (bh + 2); exact ⟨hwlBh, hrestBh⟩)
          hent' hallNe' (fun h => by cases h))
  cases rest with
  | nil =>
    rm_cmp_rm0 0x169, [0x48#8, 0x3b#8, 0x0e#8], .rcx, .rsi, hrcx4, (readReg64_writeReg64_eq _ _ _)
    rm_jcc_t 0x16c, 0x1c2, [0x74#8, 0x54#8], .e, 0x54#64, (by simp [evalCond_e_sub64, rbZipperRootPtr])
    rm_mov_mr0 0x1c2, [0x48#8, 0x89#8, 0x16#8], .rsi, .rdx,
      (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrdx4
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, rbZipperRootPtr, rbZipperPar]; sep_perm)))
      (h1c5 _ hrax4 hrcx4 hrdx4 hrdi4 (RmRegsOk.mkFlags hok4 (computeSub_df _ _ _ _ _)))
  | cons gpStep rest' =>
    cases gpStep with
    | left gp gpB gpd gpSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]
      rm_cmp_rm0 0x169, [0x48#8, 0x3b#8, 0x0e#8], .rcx, .rsi, hrcx4, (readReg64_writeReg64_eq _ _ _)
      rm_jcc_t 0x16c, 0x1c2, [0x74#8, 0x54#8], .e, 0x54#64, (by simp [evalCond_e_sub64])
      rm_mov_mr0 0x1c2, [0x48#8, 0x89#8, 0x16#8], .rsi, .rdx,
        (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrdx4
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
        (h1c5 _ hrax4 hrcx4 hrdx4 hrdi4 (RmRegsOk.mkFlags hok4 (computeSub_df _ _ _ _ _)))
    | right gp gpB gpd gpSib =>
      have hne_go : p ≠ gpSib.rootPtr →
          X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x169#64)
            (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn (rb3.writeReg64 .rsi gp) ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbZipperRootPtr p (.right gp gpB gpd gpSib :: rest')) ∗
              RbPtrZipperOwn pay endNode gp rest' ∗
              X86.ptsToU64 gp .full gpSib.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
              X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest') ∗
              X86.ptsToU8 (gp + 24#64) .full (if gpB then 1#8 else 0#8) ∗
              RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp gpSib ∗
              X86.ptsToU64 p .full wrn ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
              X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
              RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
              X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wrn ∗
              X86.ptsToU64 (w + 16#64) .full gp ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
              RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗
              X86.ptsToU64 wrn .full wrl.rootPtr ∗ X86.ptsToU64 (wrn + 8#64) .full wrr.rootPtr ∗
              X86.ptsToU64 (wrn + 16#64) .full p ∗ X86.ptsToU8 (wrn + 24#64) .full 1#8 ∗
              RbNodePay pay wrn wrd ∗ RbPtrTreeOwn pay wrn wrl ∗ RbPtrTreeOwn pay wrn wrr)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
        intro hne
        rm_cmp_rm0 0x169, [0x48#8, 0x3b#8, 0x0e#8], .rcx, .rsi, hrcx4, (readReg64_writeReg64_eq _ _ _)
        rm_jcc_f 0x16c, [0x74#8, 0x54#8], .e, 0x54#64, (by rw [evalCond_e_sub64]; simp [hne])
        rm_mov_mr 0x16e, [0x48#8, 0x89#8, 0x56#8, 0x08#8], .rsi, 8#64, .rdx,
          (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrdx4
        rm_jmp 0x172, 0x1c5, [0xeb#8, 0x51#8], 0x51#64
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperRootPtr, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
          (h1c5 _ hrax4 hrcx4 hrdx4 hrdi4 (RmRegsOk.mkFlags hok4 (computeSub_df _ _ _ _ _)))
      cases gpSib with
      | empty =>
        rm_wf_pay p, hwf
        exact X86.Reaches.mono_pre (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm) (hne_go hwf.1)
      | node gn gb gd gl gr =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr] at hne_go ⊢
        rm_pts_ne p, gn, hne
        exact X86.Reaches.mono_pre (by sep_perm) (hne_go hne)

/-! ## 6. Main Double-Black Fixup Loop (`0x0e0..0x217`) -/

/-- One iteration of the double-black fixup loop at `0x0f0`, parameterized by an abstract
    ascent continuation `h0e0` at `0x0e0`. -/
private theorem rm_fixup_body {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)}
    {rest : List (RbPtrStep α)} {step : RbPtrStep α} {x : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = step.sib.rootPtr)
    (hrdi : rbMid.readReg64 .rdi = (rbPlugZipper (step :: rest) x).rootPtr)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (hzCwf : RbZipperColorWf (step :: rest)) (hzBh : RbZipperBh (step :: rest) (bh + 1))
    (hent : (rbPlugZipper (step :: rest) x).toEntries = remEntries)
    (hallNe : (rbPlugZipper (step :: rest) x).AllPtrsNe endNode)
    (h0e0 : ∀ {gpStep : RbPtrStep α} {rest' : List (RbPtrStep α)} {rbUp : X86Regs}
        {p : BitVec 64} {pd : α} {l r : RbPtrTree α},
      rest = gpStep :: rest' →
      (RbPtrTree.node p true pd l r).ColorWf →
      (RbPtrTree.node p true pd l r).blackHeight? = some (bh + 1) →
      RbZipperColorWf (gpStep :: rest') → RbZipperBh (gpStep :: rest') (bh + 2) →
      (rbPlugZipper (gpStep :: rest') (.node p true pd l r)).toEntries = remEntries →
      (rbPlugZipper (gpStep :: rest') (.node p true pd l r)).AllPtrsNe endNode →
      rbUp.readReg64 .rax = p → rbUp.readReg64 .rdi = rbZipperRootPtr p (gpStep :: rest') →
      RmRegsOk rb rbUp →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xe0#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbUp ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbZipperRootPtr p (gpStep :: rest')) ∗
          RbPtrZipperOwn pay endNode p (gpStep :: rest') ∗
          RbPtrTreeOwn pay (rbZipperPar endNode (gpStep :: rest')) (.node p true pd l r))
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries)) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xf0#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper (step :: rest) x).rootPtr ∗
        RbPtrZipperOwn pay endNode x.rootPtr (step :: rest) ∗
        RbPtrTreeOwn pay (rbZipperPar endNode (step :: rest)) x)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  have ⟨hsibCwf, hpRedOk, hcompat, hrestCwf⟩ := rbZipperColorWf_cons_inv hzCwf
  have ⟨hwBh, hrestBh⟩ := hzBh
  cases step with
  | left p pB pd wTree =>
    dsimp only [RbPtrStep.sib, RbPtrStep.isBlack] at hrax hsibCwf hpRedOk hcompat hwBh hrestBh
    have ⟨w, wB, wd, wl, wr, hwEq⟩ := rbZipper_sib_nonempty hwBh
    subst hwEq
    dsimp only [RbPtrTree.rootPtr] at hrax
    have hrtEq : (rbPlugZipper (.left p pB pd (.node w wB wd wl wr) :: rest) x).rootPtr =
        rbZipperRootPtr p rest := by rw [rbPlugZipper_rootPtr]; rfl
    rw [hrtEq] at hrdi ⊢
    dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]
    rm_mov_rm 0xf0, [0x48#8, 0x8b#8, 0x48#8, 0x10#8], .rcx, .rax, 16#64, hrax
    rm_mov_rm0 0xf4, [0x48#8, 0x8b#8, 0x11#8], .rdx, .rcx, (readReg64_writeReg64_eq _ _ _)
    rm_movzx 0xf7, [0x0f#8, 0xb6#8, 0x70#8, 0x18#8], .rsi, .rax, 24#64,
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrax])
    let vW : BitVec 64 := BitVec.zeroExtend 64 (if wB then 1#8 else 0#8)
    have hrax1 : (((rbMid.writeReg64 .rcx p).writeReg64 .rdx x.rootPtr).writeReg64 .rsi vW).readReg64 .rax = w := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrax]
    have hrdx1 : (((rbMid.writeReg64 .rcx p).writeReg64 .rdx x.rootPtr).writeReg64 .rsi vW).readReg64 .rdx = x.rootPtr := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hrcx1 : (((rbMid.writeReg64 .rcx p).writeReg64 .rdx x.rootPtr).writeReg64 .rsi vW).readReg64 .rcx = p := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hrdi1 : (((rbMid.writeReg64 .rcx p).writeReg64 .rdx x.rootPtr).writeReg64 .rsi vW).readReg64 .rdi = rbZipperRootPtr p rest := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi]
    have hok1 : RmRegsOk rb (((rbMid.writeReg64 .rcx p).writeReg64 .rdx x.rootPtr).writeReg64 .rsi
        (BitVec.zeroExtend 64 (if wB then 1#8 else 0#8))) :=
      RmRegsOk.write64 (RmRegsOk.write64 (RmRegsOk.write64 hok _
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hne_go : w ≠ x.rootPtr →
        X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xfb#64)
          (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗
            X86.regsOwn (((rbMid.writeReg64 .rcx p).writeReg64 .rdx x.rootPtr).writeReg64 .rsi
              (BitVec.zeroExtend 64 (if wB then 1#8 else 0#8))) ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
            RbPtrZipperOwn pay endNode p rest ∗
            X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
            X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
            X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗
            RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
            X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
            X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full (if wB then 1#8 else 0#8) ∗
            RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wr)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
      intro hne
      rm_cmp_rr 0xfb, [0x48#8, 0x39#8, 0xd0#8], .rax, .rdx, hrax1, hrdx1
      rm_jcc_f 0xfe, [0x74#8, 0x40#8], .e, 0x40#64, (by rw [evalCond_e_sub64]; simp [hne])
      have hsil : ({ (((rbMid.writeReg64 .rcx p).writeReg64 .rdx x.rootPtr).writeReg64 .rsi vW) with
          rflags := (computeSub .Q64 w x.rootPtr false (((rbMid.writeReg64 .rcx p).writeReg64 .rdx x.rootPtr).writeReg64 .rsi vW).rflags.df).2 }).readReg8 .sil = (if wB then 1#8 else 0#8) :=
        (readReg8_writeReg64_eq (r8 := .sil) _ rfl _).trans (colorByte_trunc wB)
      rm_test_r8 0x100, [0x40#8, 0x84#8, 0xf6#8], .sil, hsil, rb2, hag2
      have hok2 : RmRegsOk rb rb2 :=
        RmRegsOk.agreeAf (RmRegsOk.mkFlags (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)) (computeLogicFlags_df _ _ _)) hag2
      have ⟨hregs2, _, _, _, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
      have hrax2 : rb2.readReg64 .rax = w := by simp only [X86Regs.readReg64, hregs2]; exact hrax1
      have hrcx2 : rb2.readReg64 .rcx = p := by simp only [X86Regs.readReg64, hregs2]; exact hrcx1
      have hrdi2 : rb2.readReg64 .rdi = rbZipperRootPtr p rest := by simp only [X86Regs.readReg64, hregs2]; exact hrdi1
      cases wB with
      | true =>
        simp only [↓reduceIte] at hzf2
        rm_jcc_t 0x103, 0x18c, [0x0f#8, 0x85#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0x83#64,
          (by rw [evalCond, hzf2, not_logic8_zf]; decide)
        have ⟨_, hwlBh, hwrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwBh
        simp only [↓reduceIte] at hbhEq; have hbhEq' := Nat.add_right_cancel hbhEq; subst hbhEq'
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [↓reduceIte]; sep_perm)))
          (rm_black_right_sib hext hreal hrax2 hrdi2 hok2 hxCwf hxBh hsibCwf.2.1 hwlBh hsibCwf.2.2 hwrBh
            hcompat hrestCwf hrestBh hent hallNe
            (fun {gpS r' rbUp} hpB hEq hwlB hwrB hraxU hrdiU hokU => by
              subst hpB
              have hwRCwf : (RbPtrTree.node w false wd wl wr).ColorWf := ⟨by simp [hwlB, hwrB], hsibCwf.2.1, hsibCwf.2.2⟩
              have hwRBh : (RbPtrTree.node w false wd wl wr).blackHeight? = some bh := by
                rw [RbPtrTree.blackHeight?, hwlBh, hwrBh]; simp
              have hpNCwf : (RbPtrTree.node p true pd x (.node w false wd wl wr)).ColorWf := ⟨by simp, hxCwf, hwRCwf⟩
              have hpNBh : (RbPtrTree.node p true pd x (.node w false wd wl wr)).blackHeight? = some (bh + 1) := by
                rw [RbPtrTree.blackHeight?, hxBh, hwRBh]; simp
              have hEnt' : (rbPlugZipper (gpS :: r') (.node p true pd x (.node w false wd wl wr))).toEntries = remEntries := by
                rw [← hEq, ← hent, rbPlugZipper_toEntries_eq, rbPlugZipper_toEntries_eq]
                simp only [rbPlugEntries, RbPtrTree.toEntries_node]
              have hNe' : (rbPlugZipper (gpS :: r') (.node p true pd x (.node w false wd wl wr))).AllPtrsNe endNode :=
                RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hEnt', ← hent]) hallNe
              exact h0e0 hEq hpNCwf hpNBh (hEq ▸ hrestCwf) (by rw [← hEq]; simpa [Nat.add_assoc] using hrestBh) hEnt' hNe' hraxU hrdiU hokU))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hzf2
        rm_jcc_f 0x103, [0x0f#8, 0x85#8, 0x83#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0x83#64,
          (by rw [evalCond, hzf2, not_logic8_zf]; decide)
        have hpB : pB = true := by cases pB <;> simp_all [RbPtrTree.isBlackRoot]
        subst hpB
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
          (rm_case1_left_rot hext hreal hrax2 hrcx2 hrdi2 hok2 hxCwf hxBh hsibCwf hwBh
            hrestCwf (by simpa [Nat.add_assoc] using hrestBh) hent hallNe)
    cases x with
    | empty =>
      rm_wf_pay w, hwf
      exact X86.Reaches.mono_pre (by sep_perm) (hne_go hwf.1)
    | node xn xb xd xl xr =>
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr] at hne_go ⊢
      rm_pts_ne w, xn, hne
      exact X86.Reaches.mono_pre (by sep_perm) (hne_go hne)
  | right p pB pd wTree =>
    dsimp only [RbPtrStep.sib, RbPtrStep.isBlack] at hrax hsibCwf hpRedOk hcompat hwBh hrestBh
    have ⟨w, wB, wd, wl, wr, hwEq⟩ := rbZipper_sib_nonempty hwBh
    subst hwEq
    dsimp only [RbPtrTree.rootPtr] at hrax
    have hrtEq : (rbPlugZipper (.right p pB pd (.node w wB wd wl wr) :: rest) x).rootPtr =
        rbZipperRootPtr p rest := by rw [rbPlugZipper_rootPtr]; rfl
    rw [hrtEq] at hrdi ⊢
    dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]
    rm_mov_rm 0xf0, [0x48#8, 0x8b#8, 0x48#8, 0x10#8], .rcx, .rax, 16#64, hrax
    rm_mov_rm0 0xf4, [0x48#8, 0x8b#8, 0x11#8], .rdx, .rcx, (readReg64_writeReg64_eq _ _ _)
    rm_movzx 0xf7, [0x0f#8, 0xb6#8, 0x70#8, 0x18#8], .rsi, .rax, 24#64,
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrax])
    let vW : BitVec 64 := BitVec.zeroExtend 64 (if wB then 1#8 else 0#8)
    have hrax1 : (((rbMid.writeReg64 .rcx p).writeReg64 .rdx w).writeReg64 .rsi vW).readReg64 .rax = w := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrax]
    have hrdx1 : (((rbMid.writeReg64 .rcx p).writeReg64 .rdx w).writeReg64 .rsi vW).readReg64 .rdx = w := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hrcx1 : (((rbMid.writeReg64 .rcx p).writeReg64 .rdx w).writeReg64 .rsi vW).readReg64 .rcx = p := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hrdi1 : (((rbMid.writeReg64 .rcx p).writeReg64 .rdx w).writeReg64 .rsi vW).readReg64 .rdi = rbZipperRootPtr p rest := by
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi]
    have hok1 : RmRegsOk rb (((rbMid.writeReg64 .rcx p).writeReg64 .rdx w).writeReg64 .rsi
        (BitVec.zeroExtend 64 (if wB then 1#8 else 0#8))) :=
      RmRegsOk.write64 (RmRegsOk.write64 (RmRegsOk.write64 hok _
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rm_cmp_rr 0xfb, [0x48#8, 0x39#8, 0xd0#8], .rax, .rdx, hrax1, hrdx1
    rm_jcc_t 0xfe, 0x140, [0x74#8, 0x40#8], .e, 0x40#64, (by simp [evalCond_e_sub64])
    have hsil : ({ (((rbMid.writeReg64 .rcx p).writeReg64 .rdx w).writeReg64 .rsi vW) with
        rflags := (computeSub .Q64 w w false (((rbMid.writeReg64 .rcx p).writeReg64 .rdx w).writeReg64 .rsi vW).rflags.df).2 }).readReg8 .sil = (if wB then 1#8 else 0#8) :=
      (readReg8_writeReg64_eq (r8 := .sil) _ rfl _).trans (colorByte_trunc wB)
    rm_test_r8 0x140, [0x40#8, 0x84#8, 0xf6#8], .sil, hsil, rb2, hag2
    have hok2 : RmRegsOk rb rb2 :=
      RmRegsOk.agreeAf (RmRegsOk.mkFlags (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)) (computeLogicFlags_df _ _ _)) hag2
    have ⟨hregs2, _, _, _, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
    have hrax2 : rb2.readReg64 .rax = w := by simp only [X86Regs.readReg64, hregs2]; exact hrax1
    have hrcx2 : rb2.readReg64 .rcx = p := by simp only [X86Regs.readReg64, hregs2]; exact hrcx1
    have hrdx2 : rb2.readReg64 .rdx = w := by simp only [X86Regs.readReg64, hregs2]; exact hrdx1
    have hrdi2 : rb2.readReg64 .rdi = rbZipperRootPtr p rest := by simp only [X86Regs.readReg64, hregs2]; exact hrdi1
    cases wB with
    | true =>
      simp only [↓reduceIte] at hzf2
      rm_jcc_t 0x143, 0x1db, [0x0f#8, 0x85#8, 0x92#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0x92#64,
        (by rw [evalCond, hzf2, not_logic8_zf]; decide)
      have ⟨_, hwlBh, hwrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwBh
      simp only [↓reduceIte] at hbhEq; have hbhEq' := Nat.add_right_cancel hbhEq; subst hbhEq'
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [↓reduceIte]; sep_perm)))
        (rm_black_left_sib hext hreal hrax2 hrdi2 hok2 hxCwf hxBh hsibCwf.2.1 hwlBh hsibCwf.2.2 hwrBh
          hcompat hrestCwf hrestBh hent hallNe
          (fun {gpS r' rbUp} hpB hEq hwlB hwrB hraxU hrdiU hokU => by
            subst hpB
            have hwRCwf : (RbPtrTree.node w false wd wl wr).ColorWf := ⟨by simp [hwlB, hwrB], hsibCwf.2.1, hsibCwf.2.2⟩
            have hwRBh : (RbPtrTree.node w false wd wl wr).blackHeight? = some bh := by
              rw [RbPtrTree.blackHeight?, hwlBh, hwrBh]; simp
            have hpNCwf : (RbPtrTree.node p true pd (.node w false wd wl wr) x).ColorWf := ⟨by simp, hwRCwf, hxCwf⟩
            have hpNBh : (RbPtrTree.node p true pd (.node w false wd wl wr) x).blackHeight? = some (bh + 1) := by
              rw [RbPtrTree.blackHeight?, hwRBh, hxBh]; simp
            have hEnt' : (rbPlugZipper (gpS :: r') (.node p true pd (.node w false wd wl wr) x)).toEntries = remEntries := by
              rw [← hEq, ← hent, rbPlugZipper_toEntries_eq, rbPlugZipper_toEntries_eq]
              simp only [rbPlugEntries, RbPtrTree.toEntries_node]
            have hNe' : (rbPlugZipper (gpS :: r') (.node p true pd (.node w false wd wl wr) x)).AllPtrsNe endNode :=
              RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hEnt', ← hent]) hallNe
            exact h0e0 hEq hpNCwf hpNBh (hEq ▸ hrestCwf) (by rw [← hEq]; simpa [Nat.add_assoc] using hrestBh) hEnt' hNe' hraxU hrdiU hokU))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hzf2
      rm_jcc_f 0x143, [0x0f#8, 0x85#8, 0x92#8, 0x00#8, 0x00#8, 0x00#8], .ne, 0x92#64,
        (by rw [evalCond, hzf2, not_logic8_zf]; decide)
      have hpB : pB = true := by cases pB <;> simp_all [RbPtrTree.isBlackRoot]
      subst hpB
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
        (rm_case1_right_rot hext hreal hrax2 hrcx2 hrdx2 hrdi2 hok2 hxCwf hxBh hsibCwf hwBh
          hrestCwf (by simpa [Nat.add_assoc] using hrestBh) hent hallNe)

/-- Main double-black fixup loop at `0x0f0..0x217`: terminates by structural induction on `rest`. -/
theorem rm_fixup_loop {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true) :
    ∀ (rest : List (RbPtrStep α)) (step : RbPtrStep α) (x : RbPtrTree α) (bh : Nat) (rbMid : X86Regs),
      rbMid.readReg64 .rax = step.sib.rootPtr →
      rbMid.readReg64 .rdi = (rbPlugZipper (step :: rest) x).rootPtr →
      RmRegsOk rb rbMid →
      x.ColorWf → x.blackHeight? = some bh →
      RbZipperColorWf (step :: rest) → RbZipperBh (step :: rest) (bh + 1) →
      (rbPlugZipper (step :: rest) x).toEntries = remEntries →
      (rbPlugZipper (step :: rest) x).AllPtrsNe endNode →
      X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xf0#64)
        (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper (step :: rest) x).rootPtr ∗
          RbPtrZipperOwn pay endNode x.rootPtr (step :: rest) ∗
          RbPtrTreeOwn pay (rbZipperPar endNode (step :: rest)) x)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  intro rest
  induction rest with
  | nil =>
    intro step x bh rbMid hrax hrdi hok hxCwf hxBh hzCwf hzBh hent hallNe
    exact rm_fixup_body hext hreal hrax hrdi hok hxCwf hxBh hzCwf hzBh hent hallNe (fun h => by cases h)
  | cons gpStep rest' ih =>
    intro step x bh rbMid hrax hrdi hok hxCwf hxBh hzCwf hzBh hent hallNe
    refine rm_fixup_body hext hreal hrax hrdi hok hxCwf hxBh hzCwf hzBh hent hallNe ?_
    intro gpS r' rbUp p pd l r hEq hSubCwf hSubBh hGCwf hGBh hGEnt hGNe hraxU hrdiU hokU
    injection hEq with hgpEq hrEq; subst hgpEq hrEq
    have hrtEq : (rbPlugZipper (gpStep :: rest') (.node p true pd l r)).rootPtr = rbZipperRootPtr p (gpStep :: rest') := by
      rw [rbPlugZipper_rootPtr]; rfl
    cases gpStep with
    | left gp gpB gpd gpSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]
      rm_mov_rm 0xe0, [0x48#8, 0x8b#8, 0x48#8, 0x10#8], .rcx, .rax, 16#64, hraxU
      rm_xor_self 0xe4, [0x31#8, 0xd2#8], .rdx, rbA, hagA
      have hokA : RmRegsOk rb rbA :=
        RmRegsOk.agreeAf (RmRegsOk.mkFlags
          (RmRegsOk.write64 (RmRegsOk.write64 hokU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (computeLogicFlags_df _ _ _)) hagA
      have ⟨hregsA, _, _, _, _, _, _, _⟩ := agreeExcept_af_all hagA
      have hraxA : rbA.readReg64 .rax = p := by
        simp only [X86Regs.readReg64, hregsA]; change ((rbUp.writeReg64 .rcx gp).writeReg64 .rdx 0#64).readReg64 .rax = p
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hraxU]
      have hrcxA : rbA.readReg64 .rcx = gp := by
        simp only [X86Regs.readReg64, hregsA]; change ((rbUp.writeReg64 .rcx gp).writeReg64 .rdx 0#64).readReg64 .rcx = gp
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      have hrdxA : rbA.readReg64 .rdx = 0#64 := by
        simp only [X86Regs.readReg64, hregsA]; change ((rbUp.writeReg64 .rcx gp).writeReg64 .rdx 0#64).readReg64 .rdx = 0#64
        exact readReg64_writeReg64_eq _ _ _
      have hrdiA : rbA.readReg64 .rdi = rbZipperRootPtr p (.left gp gpB gpd gpSib :: rest') := by
        simp only [X86Regs.readReg64, hregsA]; change ((rbUp.writeReg64 .rcx gp).writeReg64 .rdx 0#64).readReg64 .rdi = _
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdiU]
      rm_cmp_rm0 0xe6, [0x48#8, 0x3b#8, 0x01#8], .rax, .rcx, hraxA, hrcxA
      rm_setcc 0xe9, [0x0f#8, 0x94#8, 0xc2#8], .e, .dl, true, (by simp [evalCond_e_sub64])
      have hrdx0 : ({ rbA with rflags := (computeSub .Q64 p p false rbA.rflags.df).2 }).readReg64 Reg8.dl.toReg64 = 0#64 := hrdxA
      have hrdxB : ({ rbA with rflags := (computeSub .Q64 p p false rbA.rflags.df).2 }.writeReg8 .dl 1#8).readReg64 .rdx = 1#64 :=
        (readReg64_writeReg8_lo_of_zero (r8 := .dl) _ rfl 1#8 hrdx0).trans rfl
      have hrcxB : ({ rbA with rflags := (computeSub .Q64 p p false rbA.rflags.df).2 }.writeReg8 .dl 1#8).readReg64 .rcx = gp := by
        rw [readReg64_writeReg8_ne _ _ (by decide)]; exact hrcxA
      have hshift : gp + ((1#64 : BitVec 64) <<< 3) = gp + 8#64 := by
        rw [show (1#64 : BitVec 64) <<< 3 = 8#64 by decide]
      refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
        (k_mov_rm64_sib8 (off := 0xec) (bs := [0x48#8, 0x8b#8, 0x04#8, 0xd1#8]) (dst := .rax) (baseR := .rcx) (idxR := .rdx)
          hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrcxB hrdxB ?_)
      · rw [hshift]; sep_frame; exact X86.Entails.rfl
      rw [hshift]
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by rw [hrtEq]; dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm)))
        (ih (.left gp gpB gpd gpSib) (.node p true pd l r) (bh + 1) _
          (readReg64_writeReg64_eq _ _ _)
          (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), hrtEq]; exact hrdiA)
          (RmRegsOk.write64 (r := .rax) (RmRegsOk.write8 (RmRegsOk.mkFlags hokA (computeSub_df _ _ _ _ _)) _
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hSubCwf hSubBh hGCwf hGBh hGEnt hGNe)
    | right gp gpB gpd gpSib =>
      dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]
      rm_mov_rm 0xe0, [0x48#8, 0x8b#8, 0x48#8, 0x10#8], .rcx, .rax, 16#64, hraxU
      rm_xor_self 0xe4, [0x31#8, 0xd2#8], .rdx, rbA, hagA
      have hokA : RmRegsOk rb rbA :=
        RmRegsOk.agreeAf (RmRegsOk.mkFlags
          (RmRegsOk.write64 (RmRegsOk.write64 hokU _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (computeLogicFlags_df _ _ _)) hagA
      have ⟨hregsA, _, _, _, _, _, _, _⟩ := agreeExcept_af_all hagA
      have hraxA : rbA.readReg64 .rax = p := by
        simp only [X86Regs.readReg64, hregsA]; change ((rbUp.writeReg64 .rcx gp).writeReg64 .rdx 0#64).readReg64 .rax = p
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hraxU]
      have hrcxA : rbA.readReg64 .rcx = gp := by
        simp only [X86Regs.readReg64, hregsA]; change ((rbUp.writeReg64 .rcx gp).writeReg64 .rdx 0#64).readReg64 .rcx = gp
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      have hrdxA : rbA.readReg64 .rdx = 0#64 := by
        simp only [X86Regs.readReg64, hregsA]; change ((rbUp.writeReg64 .rcx gp).writeReg64 .rdx 0#64).readReg64 .rdx = 0#64
        exact readReg64_writeReg64_eq _ _ _
      have hrdiA : rbA.readReg64 .rdi = rbZipperRootPtr p (.right gp gpB gpd gpSib :: rest') := by
        simp only [X86Regs.readReg64, hregsA]; change ((rbUp.writeReg64 .rcx gp).writeReg64 .rdx 0#64).readReg64 .rdi = _
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdiU]
      have hne_go : p ≠ gpSib.rootPtr →
          X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0xe6#64)
            (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbA ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbZipperRootPtr p (.right gp gpB gpd gpSib :: rest')) ∗
              RbPtrZipperOwn pay endNode gp rest' ∗
              X86.ptsToU64 gp .full gpSib.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
              X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest') ∗
              X86.ptsToU8 (gp + 24#64) .full (if gpB then 1#8 else 0#8) ∗
              RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp gpSib ∗
              X86.ptsToU64 p .full l.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full r.rootPtr ∗
              X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 1#8 ∗
              RbNodePay pay p pd ∗ RbPtrTreeOwn pay p l ∗ RbPtrTreeOwn pay p r)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
        intro hne
        rm_cmp_rm0 0xe6, [0x48#8, 0x3b#8, 0x01#8], .rax, .rcx, hraxA, hrcxA
        rm_setcc 0xe9, [0x0f#8, 0x94#8, 0xc2#8], .e, .dl, false, (by rw [evalCond_e_sub64]; simp [hne])
        have hrdx0 : ({ rbA with rflags := (computeSub .Q64 p gpSib.rootPtr false rbA.rflags.df).2 }).readReg64 Reg8.dl.toReg64 = 0#64 := hrdxA
        have hrdxB : ({ rbA with rflags := (computeSub .Q64 p gpSib.rootPtr false rbA.rflags.df).2 }.writeReg8 .dl 0#8).readReg64 .rdx = 0#64 :=
          (readReg64_writeReg8_lo_of_zero (r8 := .dl) _ rfl 0#8 hrdx0).trans rfl
        have hrcxB : ({ rbA with rflags := (computeSub .Q64 p gpSib.rootPtr false rbA.rflags.df).2 }.writeReg8 .dl 0#8).readReg64 .rcx = gp := by
          rw [readReg64_writeReg8_ne _ _ (by decide)]; exact hrcxA
        have hshift : gp + ((0#64 : BitVec 64) <<< 3) = gp := by
          rw [show (0#64 : BitVec 64) <<< 3 = 0#64 by decide, BitVec.add_zero]
        refine' X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
          (k_mov_rm64_sib8 (off := 0xec) (bs := [0x48#8, 0x8b#8, 0x04#8, 0xd1#8]) (dst := .rax) (baseR := .rcx) (idxR := .rdx)
            hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrcxB hrdxB ?_)
        · rw [hshift]; sep_frame; exact X86.Entails.rfl
        rw [hshift]
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by rw [hrtEq]; dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrTreeOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm)))
          (ih (.right gp gpB gpd gpSib) (.node p true pd l r) (bh + 1) _
            (readReg64_writeReg64_eq _ _ _)
            (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg8_ne _ _ (by decide), hrtEq]; exact hrdiA)
            (RmRegsOk.write64 (r := .rax) (RmRegsOk.write8 (RmRegsOk.mkFlags hokA (computeSub_df _ _ _ _ _)) _
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            hSubCwf hSubBh hGCwf hGBh hGEnt hGNe)
      cases gpSib with
      | empty =>
        rm_wf_pay p, hwf
        exact X86.Reaches.mono_pre (by sep_perm) (hne_go hwf.1)
      | node sn sb sd sl sr =>
        dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr] at hne_go ⊢
        rm_pts_ne p, sn, hne
        exact X86.Reaches.mono_pre (by sep_perm) (hne_go hne)

end

end VerifiedLibraries.LibcxxX86
