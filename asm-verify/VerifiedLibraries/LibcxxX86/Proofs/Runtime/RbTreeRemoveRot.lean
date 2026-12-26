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

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers

/-!
# LLVM `libc++` `std::__tree_remove` Terminal Rotation Epilogues (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRemoveRot`)

Machine-code verification of the Case 3 / Case 4 terminal rotation paths (`0x218..0x33c`) of
`treeRemoveCanonAtom` (`_ZNSt3__113__tree_removeB9nin220108IPNS_16__tree_node_baseIPvEEEEvT_S5_`):
- `RmRegsOk` callee-saved register preservation bundle and `rbRemTreePost_of_zipper`
- `rm_left_rot_finish` (`0x2a4..0x33c`, Case 4L right-sibling left rotation of `p`)
- `rm_right_rot_finish` (`0x2f7..0x33c`, Case 4R left-sibling right rotation of `p`)
- `rm_case3_right_sib`, `rm_case34_right_sib` (`0x218..0x2a4`, Case 3L/4L dispatch)
- `rm_case3_left_sib`, `rm_case34_left_sib` (`0x257..0x2f7`, Case 3R/4R dispatch)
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

/-! ## 1. Callee-Saved Register Bundle & Postcondition Builders -/

/-- Callee-saved register and stack-pointer agreement with entry state `rb` across `__tree_remove`. -/
structure RmRegsOk (rb rbCur : X86Regs) : Prop where
  rsp : rbCur.readReg64 .rsp = rb.readReg64 .rsp
  df  : rbCur.rflags.df = rb.rflags.df
  rbx : rbCur.readReg64 .rbx = rb.readReg64 .rbx
  rbp : rbCur.readReg64 .rbp = rb.readReg64 .rbp
  r12 : rbCur.readReg64 .r12 = rb.readReg64 .r12
  r13 : rbCur.readReg64 .r13 = rb.readReg64 .r13
  r14 : rbCur.readReg64 .r14 = rb.readReg64 .r14
  r15 : rbCur.readReg64 .r15 = rb.readReg64 .r15

theorem RmRegsOk.refl (rb : X86Regs) : RmRegsOk rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RmRegsOk.write64 {rb rbCur : X86Regs} (h : RmRegsOk rb rbCur) {r : Reg64} (v : BitVec 64)
    (hrsp : r ≠ .rsp) (hrbx : r ≠ .rbx) (hrbp : r ≠ .rbp)
    (hr12 : r ≠ .r12) (hr13 : r ≠ .r13) (hr14 : r ≠ .r14) (hr15 : r ≠ .r15) :
    RmRegsOk rb (rbCur.writeReg64 r v) :=
  ⟨by rw [readReg64_writeReg64_ne _ hrsp, h.rsp], by rw [rflags_writeReg64, h.df],
   by rw [readReg64_writeReg64_ne _ hrbx, h.rbx], by rw [readReg64_writeReg64_ne _ hrbp, h.rbp],
   by rw [readReg64_writeReg64_ne _ hr12, h.r12], by rw [readReg64_writeReg64_ne _ hr13, h.r13],
   by rw [readReg64_writeReg64_ne _ hr14, h.r14], by rw [readReg64_writeReg64_ne _ hr15, h.r15]⟩

theorem RmRegsOk.write8 {rb rbCur : X86Regs} (h : RmRegsOk rb rbCur) {r8 : Reg8} (b : BitVec 8)
    (hrsp : r8.toReg64 ≠ .rsp) (hrbx : r8.toReg64 ≠ .rbx) (hrbp : r8.toReg64 ≠ .rbp)
    (hr12 : r8.toReg64 ≠ .r12) (hr13 : r8.toReg64 ≠ .r13) (hr14 : r8.toReg64 ≠ .r14) (hr15 : r8.toReg64 ≠ .r15) :
    RmRegsOk rb (rbCur.writeReg8 r8 b) :=
  ⟨by rw [readReg64_writeReg8_ne _ _ hrsp, h.rsp], by rw [rflags_writeReg8, h.df],
   by rw [readReg64_writeReg8_ne _ _ hrbx, h.rbx], by rw [readReg64_writeReg8_ne _ _ hrbp, h.rbp],
   by rw [readReg64_writeReg8_ne _ _ hr12, h.r12], by rw [readReg64_writeReg8_ne _ _ hr13, h.r13],
   by rw [readReg64_writeReg8_ne _ _ hr14, h.r14], by rw [readReg64_writeReg8_ne _ _ hr15, h.r15]⟩

theorem RmRegsOk.mkFlags {rb rbCur : X86Regs} (h : RmRegsOk rb rbCur) {fl : RFlags}
    (hdf : fl.df = rbCur.rflags.df) : RmRegsOk rb { rbCur with rflags := fl } :=
  ⟨h.rsp, hdf.trans h.df, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15⟩

theorem RmRegsOk.agreeAf {rb rbCur rb' : X86Regs} (h : RmRegsOk rb rbCur)
    (hag : X86Regs.agreeExcept 0#16 { af := true } rbCur rb') : RmRegsOk rb rb' := by
  have ⟨hregs, _, _, hdf, _, _, _, _⟩ := agreeExcept_af_all hag
  have hr : ∀ r, rb'.readReg64 r = rbCur.readReg64 r := fun r => by simp [X86Regs.readReg64, hregs]
  exact ⟨(hr .rsp).trans h.rsp, hdf.trans h.df, (hr .rbx).trans h.rbx, (hr .rbp).trans h.rbp,
    (hr .r12).trans h.r12, (hr .r13).trans h.r13, (hr .r14).trans h.r14, (hr .r15).trans h.r15⟩

theorem RmRegsOk.toSysvPreserved {rb rbCur : X86Regs} (h : RmRegsOk rb rbCur) :
    SysvPreserved sysv6Cc rb (rbCur.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) :=
  sysvPreserved_ret_r h.df h.rbx h.rbp h.r12 h.r13 h.r14 h.r15

theorem rbRemTreePost_intro {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {endNode : BitVec 64} {remEntries : List (BitVec 64 × α)} {newTree : RbPtrTree α}
    (hent : newTree.toEntries = remEntries) (hinv : newTree.RbInv) (hallNe : newTree.AllPtrsNe endNode) :
    X86.ptsToU64 endNode .full newTree.rootPtr ∗ RbPtrTreeOwn pay endNode newTree ⊢
      RbRemTreePost pay endNode remEntries := by
  unfold RbRemTreePost
  refine X86.Entails.trans ?_
    (X86.sepExists_intro (fun t : RbPtrTree α =>
      ⌜t.toEntries = remEntries ∧ t.RbInv ∧ t.AllPtrsNe endNode⌝ ∗
      X86.ptsToU64 endNode .full t.rootPtr ∗ RbPtrTreeOwn pay endNode t) newTree)
  exact X86.pure_sepConj_intro_left ⟨hent, hinv, hallNe⟩ X86.Entails.rfl

theorem rbRemTreePost_of_zipper {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {endNode : BitVec 64} {remEntries : List (BitVec 64 × α)}
    {sub : RbPtrTree α} {zctx : List (RbPtrStep α)} {bh : Nat}
    (hent : (rbPlugZipper zctx sub).toEntries = remEntries)
    (hcwf : sub.ColorWf) (hbh : sub.blackHeight? = some bh)
    (hcompat : RbZipperCompat zctx sub.isBlackRoot)
    (hzCwf : RbZipperColorWf zctx) (hzBh : RbZipperBh zctx bh)
    (hallNe : (rbPlugZipper zctx sub).AllPtrsNe endNode) :
    X86.ptsToU64 endNode .full (rbPlugZipper zctx sub).rootPtr ∗
      RbPtrZipperOwn pay endNode sub.rootPtr zctx ∗
      RbPtrTreeOwn pay (rbZipperPar endNode zctx) sub ⊢
      RbRemTreePost pay endNode remEntries :=
  X86.Entails.trans (by sep_perm)
    (X86.Entails.trans (X86.sepConj_mono_right _ (rbPtrZipperOwn_plug pay endNode zctx sub))
      (rbRemTreePost_intro hent (rbPlugZipper_rbInv hcwf hbh hzCwf hzBh hcompat) hallNe))

theorem colorByte_trunc (b : Bool) :
    ((if b then (1#8 : BitVec 8) else 0#8).zeroExtend 64).truncate 8 = if b then 1#8 else 0#8 := by
  cases b <;> decide

/-! ## 2. Compact Local Step Macros for `treeRemoveCanonAtom` -/

local macro "rm_ok_w64" h:term : tactic =>
  `(tactic| exact RmRegsOk.write64 $h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

local macro "rm_mov_rr" o:term "," b:term "," dst:term "," src:term "," hs:term : tactic =>
  `(tactic| refine k_mov_rr (off := $o) (bs := $b) (dst := $dst) (src := $src)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hs ?_)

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

local macro "rm_jmp" o:term "," t:term "," b:term "," disp:term : tactic =>
  `(tactic| refine k_jmp (off := $o) (target := $t) (bs := $b) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "rm_jcc_t" o:term "," t:term "," b:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_t (off := $o) (target := $t) (bs := $b) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc (by decide) ?_)

local macro "rm_jcc_f" o:term "," b:term "," cc:term "," disp:term "," hc:term : tactic =>
  `(tactic| refine k_jcc_f (off := $o) (bs := $b) (cc := $cc) (disp := $disp)
    (by assumption) (by assumption) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) $hc ?_)

/-! ## 3. Case 4L Terminal Left Rotation (`0x2a4..0x33c`) -/

/-- Terminal Case 4L (`0x2a4..0x33c`): `rcx = w` (right child of `p`), `rdx = wr` (red right child of `w`).
    Copies `p`'s color to `w`, paints `p` and `wr` black, left-rotates `p`, and returns at `0x33c`. -/
theorem rm_left_rot_finish {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wB : Bool} {wd : α} {wl : RbPtrTree α}
    {wr : BitVec 64} {wrB : Bool} {wrd : α} {wrl wrr : RbPtrTree α} {bhP : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrcx : rbMid.readReg64 .rcx = w) (hrdx : rbMid.readReg64 .rdx = wr)
    (hok : RmRegsOk rb rbMid)
    (hnewCwf : (RbPtrTree.node w pB wd (.node p true pd x wl) (.node wr true wrd wrl wrr)).ColorWf)
    (hnewBh : (RbPtrTree.node w pB wd (.node p true pd x wl) (.node wr true wrd wrl wrr)).blackHeight? = some bhP)
    (hcompat : RbZipperCompat rest pB)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest bhP)
    (hent : (rbPlugZipper rest (.node w pB wd (.node p true pd x wl) (.node wr true wrd wrl wrr))).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node w pB wd (.node p true pd x wl) (.node wr true wrd wrl wrr))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x2a4#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full (if wB then 1#8 else 0#8) ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗
        X86.ptsToU64 wr .full wrl.rootPtr ∗ X86.ptsToU64 (wr + 8#64) .full wrr.rootPtr ∗
        X86.ptsToU64 (wr + 16#64) .full w ∗ X86.ptsToU8 (wr + 24#64) .full (if wrB then 1#8 else 0#8) ∗
        RbNodePay pay wr wrd ∗ RbPtrTreeOwn pay wr wrl ∗ RbPtrTreeOwn pay wr wrr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  let newSub : RbPtrTree α := .node w pB wd (.node p true pd x wl) (.node wr true wrd wrl wrr)
  rm_mov_rm 0x2a4, [0x48#8, 0x8b#8, 0x41#8, 0x10#8], .rax, .rcx, 16#64, hrcx
  rm_movzx 0x2a8, [0x0f#8, 0xb6#8, 0x70#8, 0x18#8], .rsi, .rax, 24#64, (readReg64_writeReg64_eq _ _ _)
  rm_mov_m8r 0x2ac, [0x40#8, 0x88#8, 0x71#8, 0x18#8], .rcx, 24#64, .sil,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx]),
    (by exact (readReg8_writeReg64_eq (r8 := .sil) _ rfl _).trans (colorByte_trunc pB))
  rm_mov_m8i 0x2b0, [0xc6#8, 0x40#8, 0x18#8, 0x01#8], .rax, 24#64, 1#64,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
  rm_mov_m8i 0x2b4, [0xc6#8, 0x42#8, 0x18#8, 0x01#8], .rdx, 24#64, 1#64,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdx])
  rm_mov_rm 0x2b8, [0x48#8, 0x8b#8, 0x48#8, 0x08#8], .rcx, .rax, 8#64,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
  rm_mov_rm0 0x2bc, [0x48#8, 0x8b#8, 0x11#8], .rdx, .rcx, (readReg64_writeReg64_eq _ _ _)
  rm_mov_mr 0x2bf, [0x48#8, 0x89#8, 0x50#8, 0x08#8], .rax, 8#64, .rdx,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]),
    (readReg64_writeReg64_eq _ _ _)
  rm_test_rr 0x2c3, [0x48#8, 0x85#8, 0xd2#8], .rdx, (readReg64_writeReg64_eq _ _ _), rb', hag
  have hok1 : RmRegsOk rb rb' := by
    refine RmRegsOk.agreeAf ?_ hag
    refine RmRegsOk.mkFlags ?_ (computeLogicFlags_df _ _ _)
    rm_ok_w64 (RmRegsOk.write64 (RmRegsOk.write64 (RmRegsOk.write64 hok _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag
  have hrax1 : rb'.readReg64 .rax = p := by
    simp only [X86Regs.readReg64, hregs1]; change ((((rbMid.writeReg64 .rax p).writeReg64 .rsi _).writeReg64 .rcx w).writeReg64 .rdx wl.rootPtr).readReg64 .rax = p
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hrcx1 : rb'.readReg64 .rcx = w := by
    simp only [X86Regs.readReg64, hregs1]; change ((((rbMid.writeReg64 .rax p).writeReg64 .rsi _).writeReg64 .rcx w).writeReg64 .rdx wl.rootPtr).readReg64 .rcx = w
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have h2cc : X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x2cc#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb' ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗ RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full wl.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗ X86.ptsToU8 (p + 24#64) .full 1#8 ∗
        RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗ RbPtrTreeOwn pay p wl ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full (if pB then 1#8 else 0#8) ∗
        RbNodePay pay w wd ∗
        X86.ptsToU64 wr .full wrl.rootPtr ∗ X86.ptsToU64 (wr + 8#64) .full wrr.rootPtr ∗
        X86.ptsToU64 (wr + 16#64) .full w ∗ X86.ptsToU8 (wr + 24#64) .full 1#8 ∗
        RbNodePay pay wr wrd ∗ RbPtrTreeOwn pay wr wrl ∗ RbPtrTreeOwn pay wr wrr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    rm_mov_rm 0x2cc, [0x48#8, 0x8b#8, 0x50#8, 0x10#8], .rdx, .rax, 16#64, hrax1
    rm_mov_mr 0x2d0, [0x48#8, 0x89#8, 0x51#8, 0x10#8], .rcx, 16#64, .rdx,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]), (readReg64_writeReg64_eq _ _ _)
    have hok2 : RmRegsOk rb (rb'.writeReg64 .rdx (rbZipperPar endNode rest)) := by rm_ok_w64 hok1
    have hrax2 : (rb'.writeReg64 .rdx (rbZipperPar endNode rest)).readReg64 .rax = p := by
      rw [readReg64_writeReg64_ne _ (by decide), hrax1]
    have hrcx2 : (rb'.writeReg64 .rdx (rbZipperPar endNode rest)).readReg64 .rcx = w := by
      rw [readReg64_writeReg64_ne _ (by decide), hrcx1]
    have h338 : ∀ (rb3 : X86Regs), rb3.readReg64 .rax = p → rb3.readReg64 .rcx = w → RmRegsOk rb rb3 →
        X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x338#64)
          (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb3 ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbPlugZipper rest newSub).rootPtr ∗
            RbPtrZipperOwn pay endNode w rest ∗
            X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full wl.rootPtr ∗
            X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗ X86.ptsToU8 (p + 24#64) .full 1#8 ∗
            RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗ RbPtrTreeOwn pay p wl ∗
            X86.ptsToU64 w .full p ∗ X86.ptsToU64 (w + 8#64) .full wr ∗
            X86.ptsToU64 (w + 16#64) .full (rbZipperPar endNode rest) ∗
            X86.ptsToU8 (w + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay w wd ∗
            X86.ptsToU64 wr .full wrl.rootPtr ∗ X86.ptsToU64 (wr + 8#64) .full wrr.rootPtr ∗
            X86.ptsToU64 (wr + 16#64) .full w ∗ X86.ptsToU8 (wr + 24#64) .full 1#8 ∗
            RbNodePay pay wr wrd ∗ RbPtrTreeOwn pay wr wrl ∗ RbPtrTreeOwn pay wr wrr)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
      intro rb3 hrax3 hrcx3 hok3
      rm_mov_mr 0x338, [0x48#8, 0x89#8, 0x48#8, 0x10#8], .rax, 16#64, .rcx, hrax3, hrcx3
      refine X86.Reaches.mono_pre (by sep_perm)
        (k_ret (off := 0x33c) hext hreal (by decide) (by decide) (by decide) hok3.rsp hok3.toSysvPreserved ?_)
      have hfold := rbRemTreePost_of_zipper (pay := pay) (endNode := endNode) (remEntries := remEntries)
        (sub := newSub) (zctx := rest) (bh := bhP) hent hnewCwf hnewBh hcompat hrestCwf hrestBh hallNe
      exact X86.Entails.trans (by dsimp only [newSub, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) hfold
    cases rest with
    | nil =>
      rm_cmp_rm0 0x2d4, [0x48#8, 0x3b#8, 0x02#8], .rax, .rdx, hrax2, (readReg64_writeReg64_eq _ _ _)
      rm_jcc_t 0x2d7, 0x2e2, [0x74#8, 0x09#8], .e, 9#64, (by simp [evalCond_e_sub64, rbZipperRootPtr])
      rm_mov_mr0 0x2e2, [0x48#8, 0x89#8, 0x0a#8], .rdx, .rcx,
        (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrcx2
      rm_mov_mr0 0x2e5, [0x48#8, 0x89#8, 0x01#8], .rcx, .rax, hrcx2, hrax2
      rm_jmp 0x2e8, 0x338, [0xeb#8, 0x4e#8], 0x4e#64
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [newSub, rbPlugZipper, rbZipperPar, RbPtrZipperOwn, RbPtrTree.rootPtr]; sep_perm)))
        (h338 _ hrax2 hrcx2 (RmRegsOk.mkFlags hok2 (computeSub_df _ _ _ _ _)))
    | cons gpStep rest' =>
      cases gpStep with
      | left gp gpB gpd gpSib =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]
        rm_cmp_rm0 0x2d4, [0x48#8, 0x3b#8, 0x02#8], .rax, .rdx, hrax2, (readReg64_writeReg64_eq _ _ _)
        rm_jcc_t 0x2d7, 0x2e2, [0x74#8, 0x09#8], .e, 9#64, (by simp [evalCond_e_sub64])
        rm_mov_mr0 0x2e2, [0x48#8, 0x89#8, 0x0a#8], .rdx, .rcx,
          (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrcx2
        rm_mov_mr0 0x2e5, [0x48#8, 0x89#8, 0x01#8], .rcx, .rax, hrcx2, hrax2
        rm_jmp 0x2e8, 0x338, [0xeb#8, 0x4e#8], 0x4e#64
        have hrt : (rbPlugZipper (.left gp gpB gpd gpSib :: rest') newSub).rootPtr =
            rbZipperRootPtr p (.left gp gpB gpd gpSib :: rest') := by rw [rbPlugZipper_rootPtr]; rfl
        rw [← hrt]
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
          (h338 _ hrax2 hrcx2 (RmRegsOk.mkFlags hok2 (computeSub_df _ _ _ _ _)))
      | right gp gpB gpd gpSib =>
        have hne_go : p ≠ gpSib.rootPtr →
            X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x2d4#64)
              (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗
                X86.regsOwn (rb'.writeReg64 .rdx gp) ∗
                X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                X86.ptsToU64 endNode .full (rbZipperRootPtr p (.right gp gpB gpd gpSib :: rest')) ∗
                RbPtrZipperOwn pay endNode gp rest' ∗
                X86.ptsToU64 gp .full gpSib.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
                X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest') ∗
                X86.ptsToU8 (gp + 24#64) .full (if gpB then 1#8 else 0#8) ∗
                RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp gpSib ∗
                X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full wl.rootPtr ∗
                X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 1#8 ∗
                RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗ RbPtrTreeOwn pay p wl ∗
                X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr ∗
                X86.ptsToU64 (w + 16#64) .full gp ∗ X86.ptsToU8 (w + 24#64) .full (if pB then 1#8 else 0#8) ∗
                RbNodePay pay w wd ∗
                X86.ptsToU64 wr .full wrl.rootPtr ∗ X86.ptsToU64 (wr + 8#64) .full wrr.rootPtr ∗
                X86.ptsToU64 (wr + 16#64) .full w ∗ X86.ptsToU8 (wr + 24#64) .full 1#8 ∗
                RbNodePay pay wr wrd ∗ RbPtrTreeOwn pay wr wrl ∗ RbPtrTreeOwn pay wr wrr)
              (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
          intro hne
          rm_cmp_rm0 0x2d4, [0x48#8, 0x3b#8, 0x02#8], .rax, .rdx, hrax2, (readReg64_writeReg64_eq _ _ _)
          rm_jcc_f 0x2d7, [0x74#8, 0x09#8], .e, 9#64, (by rw [evalCond_e_sub64]; simp [hne])
          rm_mov_mr 0x2d9, [0x48#8, 0x89#8, 0x4a#8, 0x08#8], .rdx, 8#64, .rcx,
            (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrcx2
          rm_mov_mr0 0x2dd, [0x48#8, 0x89#8, 0x01#8], .rcx, .rax, hrcx2, hrax2
          rm_jmp 0x2e0, 0x338, [0xeb#8, 0x56#8], 0x56#64
          have hrt : (rbPlugZipper (.right gp gpB gpd gpSib :: rest') newSub).rootPtr =
              rbZipperRootPtr p (.right gp gpB gpd gpSib :: rest') := by rw [rbPlugZipper_rootPtr]; rfl
          rw [← hrt]
          exact X86.Reaches.mono_pre
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
            (h338 _ hrax2 hrcx2 (RmRegsOk.mkFlags hok2 (computeSub_df _ _ _ _ _)))
        cases gpSib with
        | empty =>
          rm_wf_pay p, hwf
          exact X86.Reaches.mono_pre (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)
              (hne_go hwf.1)
        | node sn sb sd sl sr =>
          refine X86.Reaches.mono_pre (P' := X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 sn .full sl.rootPtr ∗ _)
            (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm) ?_
          exact reaches_ptsToU64_ne fun hne =>
            X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
              (hne_go hne)
  cases wl with
  | empty =>
    rm_jcc_t 0x2c6, 0x2cc, [0x74#8, 0x04#8], .e, 4#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    exact X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn]; sep_perm) h2cc
  | node wln wlb wld wll wlr =>
    rm_wf_node hwf
    rm_jcc_f 0x2c6, [0x74#8, 0x04#8], .e, 4#64, (by
      have h : evalCond .e rb'.rflags = decide (wln = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 wln _
      rw [h]; simp [hwf.1])
    have hrdx1 : rb'.readReg64 .rdx = wln := by
      simp only [X86Regs.readReg64, hregs1]; change ((((rbMid.writeReg64 .rax p).writeReg64 .rsi _).writeReg64 .rcx w).writeReg64 .rdx wln).readReg64 .rdx = wln
      exact readReg64_writeReg64_eq _ _ _
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_mov_mr 0x2c8, [0x48#8, 0x89#8, 0x42#8, 0x10#8], .rdx, 16#64, .rax, hrdx1, hrax1
    exact X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) h2cc

/-! ## 4. Case 4R Terminal Right Rotation (`0x2f7..0x33c`) -/

/-- Terminal Case 4R (`0x2f7..0x33c`): `rcx = w` (left child of `p`), `rdx = wl` (red left child of `w`).
    Copies `p`'s color to `w`, paints `p` and `wl` black, right-rotates `p`, and returns at `0x33c`. -/
theorem rm_right_rot_finish {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wB : Bool} {wd : α} {wr : RbPtrTree α}
    {wl : BitVec 64} {wlB : Bool} {wld : α} {wll wlr : RbPtrTree α} {bhP : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrcx : rbMid.readReg64 .rcx = w) (hrdx : rbMid.readReg64 .rdx = wl)
    (hok : RmRegsOk rb rbMid)
    (hnewCwf : (RbPtrTree.node w pB wd (.node wl true wld wll wlr) (.node p true pd wr x)).ColorWf)
    (hnewBh : (RbPtrTree.node w pB wd (.node wl true wld wll wlr) (.node p true pd wr x)).blackHeight? = some bhP)
    (hcompat : RbZipperCompat rest pB)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest bhP)
    (hent : (rbPlugZipper rest (.node w pB wd (.node wl true wld wll wlr) (.node p true pd wr x))).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node w pB wd (.node wl true wld wll wlr) (.node p true pd wr x))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x2f7#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full w ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full (if wB then 1#8 else 0#8) ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wr ∗
        X86.ptsToU64 wl .full wll.rootPtr ∗ X86.ptsToU64 (wl + 8#64) .full wlr.rootPtr ∗
        X86.ptsToU64 (wl + 16#64) .full w ∗ X86.ptsToU8 (wl + 24#64) .full (if wlB then 1#8 else 0#8) ∗
        RbNodePay pay wl wld ∗ RbPtrTreeOwn pay wl wll ∗ RbPtrTreeOwn pay wl wlr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  let newSub : RbPtrTree α := .node w pB wd (.node wl true wld wll wlr) (.node p true pd wr x)
  rm_mov_rm 0x2f7, [0x48#8, 0x8b#8, 0x41#8, 0x10#8], .rax, .rcx, 16#64, hrcx
  rm_movzx 0x2fb, [0x0f#8, 0xb6#8, 0x70#8, 0x18#8], .rsi, .rax, 24#64, (readReg64_writeReg64_eq _ _ _)
  rm_mov_m8r 0x2ff, [0x40#8, 0x88#8, 0x71#8, 0x18#8], .rcx, 24#64, .sil,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx]),
    (by exact (readReg8_writeReg64_eq (r8 := .sil) _ rfl _).trans (colorByte_trunc pB))
  rm_mov_m8i 0x303, [0xc6#8, 0x40#8, 0x18#8, 0x01#8], .rax, 24#64, 1#64,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
  rm_mov_m8i 0x307, [0xc6#8, 0x42#8, 0x18#8, 0x01#8], .rdx, 24#64, 1#64,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdx])
  rm_mov_rm0 0x30b, [0x48#8, 0x8b#8, 0x08#8], .rcx, .rax,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
  rm_mov_rm 0x30e, [0x48#8, 0x8b#8, 0x51#8, 0x08#8], .rdx, .rcx, 8#64, (readReg64_writeReg64_eq _ _ _)
  rm_mov_mr0 0x312, [0x48#8, 0x89#8, 0x10#8], .rax, .rdx,
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]),
    (readReg64_writeReg64_eq _ _ _)
  rm_test_rr 0x315, [0x48#8, 0x85#8, 0xd2#8], .rdx, (readReg64_writeReg64_eq _ _ _), rb', hag
  have hok1 : RmRegsOk rb rb' := by
    refine RmRegsOk.agreeAf ?_ hag
    refine RmRegsOk.mkFlags ?_ (computeLogicFlags_df _ _ _)
    rm_ok_w64 (RmRegsOk.write64 (RmRegsOk.write64 (RmRegsOk.write64 hok _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag
  have hrax1 : rb'.readReg64 .rax = p := by
    simp only [X86Regs.readReg64, hregs1]; change ((((rbMid.writeReg64 .rax p).writeReg64 .rsi _).writeReg64 .rcx w).writeReg64 .rdx wr.rootPtr).readReg64 .rax = p
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hrcx1 : rb'.readReg64 .rcx = w := by
    simp only [X86Regs.readReg64, hregs1]; change ((((rbMid.writeReg64 .rax p).writeReg64 .rsi _).writeReg64 .rcx w).writeReg64 .rdx wr.rootPtr).readReg64 .rcx = w
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have h31e : X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x31e#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb' ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗ RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full wr.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗ X86.ptsToU8 (p + 24#64) .full 1#8 ∗
        RbNodePay pay p pd ∗ RbPtrTreeOwn pay p wr ∗ RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full (if pB then 1#8 else 0#8) ∗
        RbNodePay pay w wd ∗
        X86.ptsToU64 wl .full wll.rootPtr ∗ X86.ptsToU64 (wl + 8#64) .full wlr.rootPtr ∗
        X86.ptsToU64 (wl + 16#64) .full w ∗ X86.ptsToU8 (wl + 24#64) .full 1#8 ∗
        RbNodePay pay wl wld ∗ RbPtrTreeOwn pay wl wll ∗ RbPtrTreeOwn pay wl wlr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    rm_mov_rm 0x31e, [0x48#8, 0x8b#8, 0x50#8, 0x10#8], .rdx, .rax, 16#64, hrax1
    rm_mov_mr 0x322, [0x48#8, 0x89#8, 0x51#8, 0x10#8], .rcx, 16#64, .rdx,
      (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]), (readReg64_writeReg64_eq _ _ _)
    have hok2 : RmRegsOk rb (rb'.writeReg64 .rdx (rbZipperPar endNode rest)) := by rm_ok_w64 hok1
    have hrax2 : (rb'.writeReg64 .rdx (rbZipperPar endNode rest)).readReg64 .rax = p := by
      rw [readReg64_writeReg64_ne _ (by decide), hrax1]
    have hrcx2 : (rb'.writeReg64 .rdx (rbZipperPar endNode rest)).readReg64 .rcx = w := by
      rw [readReg64_writeReg64_ne _ (by decide), hrcx1]
    have h334 : ∀ (rb3 : X86Regs), rb3.readReg64 .rax = p → rb3.readReg64 .rcx = w → RmRegsOk rb rb3 →
        X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x334#64)
          (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb3 ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbPlugZipper rest newSub).rootPtr ∗
            RbPtrZipperOwn pay endNode w rest ∗
            X86.ptsToU64 p .full wr.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
            X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗ X86.ptsToU8 (p + 24#64) .full 1#8 ∗
            RbNodePay pay p pd ∗ RbPtrTreeOwn pay p wr ∗ RbPtrTreeOwn pay p x ∗
            X86.ptsToU64 w .full wl ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
            X86.ptsToU64 (w + 16#64) .full (rbZipperPar endNode rest) ∗
            X86.ptsToU8 (w + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay w wd ∗
            X86.ptsToU64 wl .full wll.rootPtr ∗ X86.ptsToU64 (wl + 8#64) .full wlr.rootPtr ∗
            X86.ptsToU64 (wl + 16#64) .full w ∗ X86.ptsToU8 (wl + 24#64) .full 1#8 ∗
            RbNodePay pay wl wld ∗ RbPtrTreeOwn pay wl wll ∗ RbPtrTreeOwn pay wl wlr)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
      intro rb3 hrax3 hrcx3 hok3
      rm_mov_mr 0x334, [0x48#8, 0x89#8, 0x41#8, 0x08#8], .rcx, 8#64, .rax, hrcx3, hrax3
      rm_mov_mr 0x338, [0x48#8, 0x89#8, 0x48#8, 0x10#8], .rax, 16#64, .rcx, hrax3, hrcx3
      refine X86.Reaches.mono_pre (by sep_perm)
        (k_ret (off := 0x33c) hext hreal (by decide) (by decide) (by decide) hok3.rsp hok3.toSysvPreserved ?_)
      have hfold := rbRemTreePost_of_zipper (pay := pay) (endNode := endNode) (remEntries := remEntries)
        (sub := newSub) (zctx := rest) (bh := bhP) hent hnewCwf hnewBh hcompat hrestCwf hrestBh hallNe
      exact X86.Entails.trans (by dsimp only [newSub, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) hfold
    cases rest with
    | nil =>
      rm_cmp_rm0 0x326, [0x48#8, 0x3b#8, 0x02#8], .rax, .rdx, hrax2, (readReg64_writeReg64_eq _ _ _)
      rm_jcc_t 0x329, 0x331, [0x74#8, 0x06#8], .e, 6#64, (by simp [evalCond_e_sub64, rbZipperRootPtr])
      rm_mov_mr0 0x331, [0x48#8, 0x89#8, 0x0a#8], .rdx, .rcx,
        (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrcx2
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [newSub, rbPlugZipper, rbZipperPar, RbPtrZipperOwn, RbPtrTree.rootPtr]; sep_perm)))
        (h334 _ hrax2 hrcx2 (RmRegsOk.mkFlags hok2 (computeSub_df _ _ _ _ _)))
    | cons gpStep rest' =>
      cases gpStep with
      | left gp gpB gpd gpSib =>
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]
        rm_cmp_rm0 0x326, [0x48#8, 0x3b#8, 0x02#8], .rax, .rdx, hrax2, (readReg64_writeReg64_eq _ _ _)
        rm_jcc_t 0x329, 0x331, [0x74#8, 0x06#8], .e, 6#64, (by simp [evalCond_e_sub64])
        rm_mov_mr0 0x331, [0x48#8, 0x89#8, 0x0a#8], .rdx, .rcx,
          (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrcx2
        have hrt : (rbPlugZipper (.left gp gpB gpd gpSib :: rest') newSub).rootPtr =
            rbZipperRootPtr p (.left gp gpB gpd gpSib :: rest') := by rw [rbPlugZipper_rootPtr]; rfl
        rw [← hrt]
        exact X86.Reaches.mono_pre
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
          (h334 _ hrax2 hrcx2 (RmRegsOk.mkFlags hok2 (computeSub_df _ _ _ _ _)))
      | right gp gpB gpd gpSib =>
        have hne_go : p ≠ gpSib.rootPtr →
            X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x326#64)
              (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗
                X86.regsOwn (rb'.writeReg64 .rdx gp) ∗
                X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                X86.ptsToU64 endNode .full (rbZipperRootPtr p (.right gp gpB gpd gpSib :: rest')) ∗
                RbPtrZipperOwn pay endNode gp rest' ∗
                X86.ptsToU64 gp .full gpSib.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
                X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest') ∗
                X86.ptsToU8 (gp + 24#64) .full (if gpB then 1#8 else 0#8) ∗
                RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp gpSib ∗
                X86.ptsToU64 p .full wr.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
                X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 1#8 ∗
                RbNodePay pay p pd ∗ RbPtrTreeOwn pay p wr ∗ RbPtrTreeOwn pay p x ∗
                X86.ptsToU64 w .full wl ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
                X86.ptsToU64 (w + 16#64) .full gp ∗ X86.ptsToU8 (w + 24#64) .full (if pB then 1#8 else 0#8) ∗
                RbNodePay pay w wd ∗
                X86.ptsToU64 wl .full wll.rootPtr ∗ X86.ptsToU64 (wl + 8#64) .full wlr.rootPtr ∗
                X86.ptsToU64 (wl + 16#64) .full w ∗ X86.ptsToU8 (wl + 24#64) .full 1#8 ∗
                RbNodePay pay wl wld ∗ RbPtrTreeOwn pay wl wll ∗ RbPtrTreeOwn pay wl wlr)
              (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
          intro hne
          rm_cmp_rm0 0x326, [0x48#8, 0x3b#8, 0x02#8], .rax, .rdx, hrax2, (readReg64_writeReg64_eq _ _ _)
          rm_jcc_f 0x329, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond_e_sub64]; simp [hne])
          rm_mov_mr 0x32b, [0x48#8, 0x89#8, 0x4a#8, 0x08#8], .rdx, 8#64, .rcx,
            (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrcx2
          rm_jmp 0x32f, 0x334, [0xeb#8, 0x03#8], 3#64
          have hrt : (rbPlugZipper (.right gp gpB gpd gpSib :: rest') newSub).rootPtr =
              rbZipperRootPtr p (.right gp gpB gpd gpSib :: rest') := by rw [rbPlugZipper_rootPtr]; rfl
          rw [← hrt]
          exact X86.Reaches.mono_pre
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)))
            (h334 _ hrax2 hrcx2 (RmRegsOk.mkFlags hok2 (computeSub_df _ _ _ _ _)))
        cases gpSib with
        | empty =>
          rm_wf_pay p, hwf
          exact X86.Reaches.mono_pre (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)
              (hne_go hwf.1)
        | node sn sb sd sl sr =>
          refine X86.Reaches.mono_pre (P' := X86.ptsToU64 p .full wr.rootPtr ∗ X86.ptsToU64 sn .full sl.rootPtr ∗ _)
            (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm) ?_
          exact reaches_ptsToU64_ne fun hne =>
            X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
              (hne_go hne)
  cases wr with
  | empty =>
    rm_jcc_t 0x318, 0x31e, [0x74#8, 0x04#8], .e, 4#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    exact X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn]; sep_perm) h31e
  | node wrn wrb wrd wrl wrr =>
    rm_wf_node hwf
    rm_jcc_f 0x318, [0x74#8, 0x04#8], .e, 4#64, (by
      have h : evalCond .e rb'.rflags = decide (wrn = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 wrn _
      rw [h]; simp [hwf.1])
    have hrdx1 : rb'.readReg64 .rdx = wrn := by
      simp only [X86Regs.readReg64, hregs1]; change ((((rbMid.writeReg64 .rax p).writeReg64 .rsi _).writeReg64 .rcx w).writeReg64 .rdx wrn).readReg64 .rdx = wrn
      exact readReg64_writeReg64_eq _ _ _
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_mov_mr 0x31a, [0x48#8, 0x89#8, 0x42#8, 0x10#8], .rdx, 16#64, .rax, hrdx1, hrax1
    exact X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) h31e

/-! ## 5. Case 3L/4L Dispatch (`0x218..0x2a4`, Right Sibling `w`) -/

/-- Entry `0x227..0x2a4` (Case 3L): `rax = w` (BLACK right child of `p`), `rcx = wl` (RED left child of `w`),
    `wr` is BLACK/empty; right-rotates `w` and falls into `rm_left_rot_finish`. -/
theorem rm_case3_right_sib {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wd : α} {wr : RbPtrTree α}
    {wl : BitVec 64} {wld : α} {wll wlr : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = w) (hrcx : rbMid.readReg64 .rcx = wl)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (hwlCwf : (RbPtrTree.node wl false wld wll wlr).ColorWf)
    (hwlBh : (RbPtrTree.node wl false wld wll wlr).blackHeight? = some bh)
    (_hwrB : wr.isBlackRoot = true) (hwrCwf : wr.ColorWf) (hwrBh : wr.blackHeight? = some bh)
    (hcompat : RbZipperCompat rest pB)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1 + if pB then 1 else 0))
    (hent : (rbPlugZipper rest (.node p pB pd x (.node w true wd (.node wl false wld wll wlr) wr))).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p pB pd x (.node w true wd (.node wl false wld wll wlr) wr))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x227#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wr ∗
        X86.ptsToU64 wl .full wll.rootPtr ∗ X86.ptsToU64 (wl + 8#64) .full wlr.rootPtr ∗
        X86.ptsToU64 (wl + 16#64) .full w ∗ X86.ptsToU8 (wl + 24#64) .full 0#8 ∗
        RbNodePay pay wl wld ∗ RbPtrTreeOwn pay wl wll ∗ RbPtrTreeOwn pay wl wlr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  have ⟨hwllB, hwlrB⟩ := hwlCwf.1 rfl
  have ⟨h', hwllBh, hwlrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwlBh
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
  rm_mov_m8i 0x227, [0xc6#8, 0x41#8, 0x18#8, 0x01#8], .rcx, 24#64, 1#64, hrcx
  rm_mov_m8i 0x22b, [0xc6#8, 0x40#8, 0x18#8, 0x00#8], .rax, 24#64, 0#64, hrax
  rm_mov_rm 0x22f, [0x48#8, 0x8b#8, 0x51#8, 0x08#8], .rdx, .rcx, 8#64, hrcx
  rm_mov_mr0 0x233, [0x48#8, 0x89#8, 0x10#8], .rax, .rdx, (by rw [readReg64_writeReg64_ne _ (by decide), hrax]), (readReg64_writeReg64_eq _ _ _)
  rm_test_rr 0x236, [0x48#8, 0x85#8, 0xd2#8], .rdx, (readReg64_writeReg64_eq _ _ _), rb', hag
  have hok1 : RmRegsOk rb rb' := RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hok) (computeLogicFlags_df _ _ _)) hag
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag
  have hrax1 : rb'.readReg64 .rax = w := by simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wlr.rootPtr).readReg64 .rax = w; rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrcx1 : rb'.readReg64 .rcx = wl := by simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wlr.rootPtr).readReg64 .rcx = wl; rw [readReg64_writeReg64_ne _ (by decide), hrcx]
  have h23f : X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x23f#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb' ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗ RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wlr.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 0#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wlr ∗ RbPtrTreeOwn pay w wr ∗
        X86.ptsToU64 wl .full wll.rootPtr ∗ X86.ptsToU64 (wl + 8#64) .full wlr.rootPtr ∗
        X86.ptsToU64 (wl + 16#64) .full w ∗ X86.ptsToU8 (wl + 24#64) .full 1#8 ∗
        RbNodePay pay wl wld ∗ RbPtrTreeOwn pay wl wll)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    rm_mov_rm 0x23f, [0x48#8, 0x8b#8, 0x50#8, 0x10#8], .rdx, .rax, 16#64, hrax1
    rm_mov_mr 0x243, [0x48#8, 0x89#8, 0x51#8, 0x10#8], .rcx, 16#64, .rdx, (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]), (readReg64_writeReg64_eq _ _ _)
    have hok2 : RmRegsOk rb (rb'.writeReg64 .rdx p) := by rm_ok_w64 hok1
    have hrax2 : (rb'.writeReg64 .rdx p).readReg64 .rax = w := by rw [readReg64_writeReg64_ne _ (by decide), hrax1]
    have hrcx2 : (rb'.writeReg64 .rdx p).readReg64 .rcx = wl := by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]
    have hne_go : w ≠ x.rootPtr →
        X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x247#64)
          (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn (rb'.writeReg64 .rdx p) ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗ RbPtrZipperOwn pay endNode p rest ∗
            X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
            X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
            X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
            X86.ptsToU64 w .full wlr.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
            X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 0#8 ∗
            RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wlr ∗ RbPtrTreeOwn pay w wr ∗
            X86.ptsToU64 wl .full wll.rootPtr ∗ X86.ptsToU64 (wl + 8#64) .full wlr.rootPtr ∗
            X86.ptsToU64 (wl + 16#64) .full p ∗ X86.ptsToU8 (wl + 24#64) .full 1#8 ∗
            RbNodePay pay wl wld ∗ RbPtrTreeOwn pay wl wll)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
      intro hne
      rm_cmp_rm0 0x247, [0x48#8, 0x3b#8, 0x02#8], .rax, .rdx, hrax2, (readReg64_writeReg64_eq _ _ _)
      rm_jcc_f 0x24a, [0x74#8, 0x4a#8], .e, 0x4a#64, (by rw [evalCond_e_sub64]; simp [hne])
      rm_mov_mr 0x24c, [0x48#8, 0x89#8, 0x4a#8, 0x08#8], .rdx, 8#64, .rcx,
        (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrcx2
      rm_jmp 0x250, 0x299, [0xeb#8, 0x47#8], 0x47#64
      rm_mov_mr 0x299, [0x48#8, 0x89#8, 0x41#8, 0x08#8], .rcx, 8#64, .rax, hrcx2, hrax2
      rm_mov_mr 0x29d, [0x48#8, 0x89#8, 0x48#8, 0x10#8], .rax, 16#64, .rcx, hrax2, hrcx2
      rm_mov_rr 0x2a1, [0x48#8, 0x89#8, 0xc2#8], .rdx, .rax, hrax2
      have hnewCwf : (RbPtrTree.node wl pB wld (.node p true pd x wll) (.node w true wd wlr wr)).ColorWf :=
        ⟨by simp, ⟨by simp, hxCwf, hwlCwf.2.1⟩, ⟨by simp, hwlCwf.2.2, hwrCwf⟩⟩
      have hnewBh : (RbPtrTree.node wl pB wld (.node p true pd x wll) (.node w true wd wlr wr)).blackHeight? =
          some (bh + 1 + if pB then 1 else 0) := by
        simp [RbPtrTree.blackHeight?, hxBh, hwllBh, hwlrBh, hwrBh]
      have hent' : (rbPlugZipper rest (.node wl pB wld (.node p true pd x wll) (.node w true wd wlr wr))).toEntries = remEntries := by
        rw [← hent]; simp only [rbPlugZipper_toEntries_eq, RbPtrTree.toEntries_node, List.append_assoc, List.cons_append]
      have hallNe' : (rbPlugZipper rest (.node wl pB wld (.node p true pd x wll) (.node w true wd wlr wr))).AllPtrsNe endNode :=
        RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
        (rm_left_rot_finish (wB := true) (wrB := false) hext hreal
          (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrcx2)
          (readReg64_writeReg64_eq _ _ _)
          (RmRegsOk.write64 (r := .rdx) (RmRegsOk.mkFlags hok2 (computeSub_df _ _ _ _ _)) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hnewCwf hnewBh hcompat hrestCwf hrestBh hent' hallNe')
    cases x with
    | empty =>
      rm_wf_pay w, hwf
      exact X86.Reaches.mono_pre (by sep_perm) (hne_go hwf.1)
    | node xn xb xd xl xr =>
      refine X86.Reaches.mono_pre (P' := X86.ptsToU64 w .full wlr.rootPtr ∗ X86.ptsToU64 xn .full xl.rootPtr ∗ _)
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
      exact reaches_ptsToU64_ne fun hne =>
        X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) (hne_go hne)
  cases wlr with
  | empty =>
    rm_jcc_t 0x239, 0x23f, [0x74#8, 0x04#8], .e, 4#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    exact X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn]; sep_perm) h23f
  | node rn rb_ rd rl rr =>
    rm_wf_node hwf
    rm_jcc_f 0x239, [0x74#8, 0x04#8], .e, 4#64, (by
      have h : evalCond .e rb'.rflags = decide (rn = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 rn _
      rw [h]; simp [hwf.1])
    have hrdx1 : rb'.readReg64 .rdx = rn := by
      simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx rn).readReg64 .rdx = rn; exact readReg64_writeReg64_eq _ _ _
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_mov_mr 0x23b, [0x48#8, 0x89#8, 0x42#8, 0x10#8], .rdx, 16#64, .rax, hrdx1, hrax1
    exact X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) h23f

/-- Entry `0x218..0x2a4`: `rax = w` (BLACK right child of `p`), `rcx = wl` (RED left child of `w`);
    checks `wr = [w+8]` — if `wr` is RED jumps to `0x252 -> 0x2a4` (Case 4L), else falls into Case 3L (`0x227`). -/
theorem rm_case34_right_sib {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wd : α} {wr : RbPtrTree α}
    {wl : BitVec 64} {wld : α} {wll wlr : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = w) (hrcx : rbMid.readReg64 .rcx = wl)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (hwlCwf : (RbPtrTree.node wl false wld wll wlr).ColorWf)
    (hwlBh : (RbPtrTree.node wl false wld wll wlr).blackHeight? = some bh)
    (hwrCwf : wr.ColorWf) (hwrBh : wr.blackHeight? = some bh)
    (hcompat : RbZipperCompat rest pB)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1 + if pB then 1 else 0))
    (hent : (rbPlugZipper rest (.node p pB pd x (.node w true wd (.node wl false wld wll wlr) wr))).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p pB pd x (.node w true wd (.node wl false wld wll wlr) wr))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x218#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full x.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full w ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl ∗ X86.ptsToU64 (w + 8#64) .full wr.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wr ∗
        X86.ptsToU64 wl .full wll.rootPtr ∗ X86.ptsToU64 (wl + 8#64) .full wlr.rootPtr ∗
        X86.ptsToU64 (wl + 16#64) .full w ∗ X86.ptsToU8 (wl + 24#64) .full 0#8 ∗
        RbNodePay pay wl wld ∗ RbPtrTreeOwn pay wl wll ∗ RbPtrTreeOwn pay wl wlr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  rm_mov_rm 0x218, [0x48#8, 0x8b#8, 0x50#8, 0x08#8], .rdx, .rax, 8#64, hrax
  rm_test_rr 0x21c, [0x48#8, 0x85#8, 0xd2#8], .rdx, (readReg64_writeReg64_eq _ _ _), rb', hag
  have hok1 : RmRegsOk rb rb' := RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hok) (computeLogicFlags_df _ _ _)) hag
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag
  have hrax1 : rb'.readReg64 .rax = w := by simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wr.rootPtr).readReg64 .rax = w; rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrcx1 : rb'.readReg64 .rcx = wl := by simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wr.rootPtr).readReg64 .rcx = wl; rw [readReg64_writeReg64_ne _ (by decide), hrcx]
  cases wr with
  | empty =>
    rm_jcc_t 0x21f, 0x227, [0x74#8, 0x06#8], .e, 6#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    exact X86.Reaches.mono_pre (by sep_perm)
      (rm_case3_right_sib hext hreal hrax1 hrcx1 hok1 hxCwf hxBh hwlCwf hwlBh rfl hwrCwf hwrBh hcompat hrestCwf hrestBh hent hallNe)
  | node wrn wrb wrd wrl wrr =>
    rm_wf_node hwf
    rm_jcc_f 0x21f, [0x74#8, 0x06#8], .e, 6#64, (by
      have h : evalCond .e rb'.rflags = decide (wrn = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 wrn _
      rw [h]; simp [hwf.1])
    have hrdx1 : rb'.readReg64 .rdx = wrn := by
      simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wrn).readReg64 .rdx = wrn; exact readReg64_writeReg64_eq _ _ _
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_cmp_m8 0x221, [0x80#8, 0x7a#8, 0x18#8, 0x01#8], .rdx, 24#64, 1#64, hrdx1
    cases wrb with
    | true =>
      rm_jcc_f 0x225, [0x75#8, 0x2b#8], .ne, 0x2b#64, (by rw [evalCond_ne_sub8_1]; decide)
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)))
        (rm_case3_right_sib hext hreal hrax1 hrcx1 (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _))
          hxCwf hxBh hwlCwf hwlBh rfl hwrCwf hwrBh hcompat hrestCwf hrestBh hent hallNe)
    | false =>
      rm_jcc_t 0x225, 0x252, [0x75#8, 0x2b#8], .ne, 0x2b#64, (by rw [evalCond_ne_sub8_1]; decide)
      rm_mov_rr 0x252, [0x48#8, 0x89#8, 0xc1#8], .rcx, .rax, hrax1
      rm_jmp 0x255, 0x2a4, [0xeb#8, 0x4d#8], 0x4d#64
      have ⟨h', hwrlBh, hwrrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwrBh
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
      have hnewCwf : (RbPtrTree.node w pB wd (.node p true pd x (.node wl false wld wll wlr)) (.node wrn true wrd wrl wrr)).ColorWf :=
        ⟨by simp, ⟨by simp, hxCwf, hwlCwf⟩, ⟨by simp, hwrCwf.2.1, hwrCwf.2.2⟩⟩
      have hnewBh : (RbPtrTree.node w pB wd (.node p true pd x (.node wl false wld wll wlr)) (.node wrn true wrd wrl wrr)).blackHeight? =
          some (bh + 1 + if pB then 1 else 0) := by
        have hL : (RbPtrTree.node p true pd x (.node wl false wld wll wlr)).blackHeight? = some (bh + 1) := by
          rw [RbPtrTree.blackHeight?, hxBh, hwlBh]; simp
        have hR : (RbPtrTree.node wrn true wrd wrl wrr).blackHeight? = some (bh + 1) := by
          rw [RbPtrTree.blackHeight?, hwrlBh, hwrrBh]; simp
        rw [RbPtrTree.blackHeight?, hL, hR]; simp
      have hent' : (rbPlugZipper rest (.node w pB wd (.node p true pd x (.node wl false wld wll wlr)) (.node wrn true wrd wrl wrr))).toEntries = remEntries := by
        rw [← hent]; simp only [rbPlugZipper_toEntries_eq, RbPtrTree.toEntries_node, List.append_assoc, List.cons_append]
      have hallNe' : (rbPlugZipper rest (.node w pB wd (.node p true pd x (.node wl false wld wll wlr)) (.node wrn true wrd wrl wrr))).AllPtrsNe endNode :=
        RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
      exact X86.Reaches.mono_pre
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
        (rm_left_rot_finish (wB := true) (wrB := false) hext hreal
          (readReg64_writeReg64_eq _ _ _)
          (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrdx1)
          (RmRegsOk.write64 (r := .rcx) (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          hnewCwf hnewBh hcompat hrestCwf hrestBh hent' hallNe')

/-! ## 6. Case 3R/4R Dispatch (`0x257..0x2f7`, Left Sibling `w`) -/

/-- Entry `0x266..0x2f7` (Case 3R): `rax = w` (BLACK left child of `p`), `rcx = wr` (RED right child of `w`),
    `wl` is BLACK/empty; left-rotates `w` and falls into `rm_right_rot_finish`. -/
theorem rm_case3_left_sib {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wd : α} {wl : RbPtrTree α}
    {wr : BitVec 64} {wrd : α} {wrl wrr : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = w) (hrcx : rbMid.readReg64 .rcx = wr)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (_hwlB : wl.isBlackRoot = true) (hwlCwf : wl.ColorWf) (hwlBh : wl.blackHeight? = some bh)
    (hwrCwf : (RbPtrTree.node wr false wrd wrl wrr).ColorWf)
    (hwrBh : (RbPtrTree.node wr false wrd wrl wrr).blackHeight? = some bh)
    (hcompat : RbZipperCompat rest pB)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1 + if pB then 1 else 0))
    (hent : (rbPlugZipper rest (.node p pB pd (.node w true wd wl (.node wr false wrd wrl wrr)) x)).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p pB pd (.node w true wd wl (.node wr false wrd wrl wrr)) x)).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x266#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full w ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗
        X86.ptsToU64 wr .full wrl.rootPtr ∗ X86.ptsToU64 (wr + 8#64) .full wrr.rootPtr ∗
        X86.ptsToU64 (wr + 16#64) .full w ∗ X86.ptsToU8 (wr + 24#64) .full 0#8 ∗
        RbNodePay pay wr wrd ∗ RbPtrTreeOwn pay wr wrl ∗ RbPtrTreeOwn pay wr wrr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  have ⟨hwrlB, hwrrB⟩ := hwrCwf.1 rfl
  have ⟨h', hwrlBh, hwrrBh, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv hwrBh
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
  rm_mov_m8i 0x266, [0xc6#8, 0x41#8, 0x18#8, 0x01#8], .rcx, 24#64, 1#64, hrcx
  rm_mov_m8i 0x26a, [0xc6#8, 0x40#8, 0x18#8, 0x00#8], .rax, 24#64, 0#64, hrax
  rm_mov_rm0 0x26e, [0x48#8, 0x8b#8, 0x11#8], .rdx, .rcx, hrcx
  rm_mov_mr 0x271, [0x48#8, 0x89#8, 0x50#8, 0x08#8], .rax, 8#64, .rdx, (by rw [readReg64_writeReg64_ne _ (by decide), hrax]), (readReg64_writeReg64_eq _ _ _)
  rm_test_rr 0x275, [0x48#8, 0x85#8, 0xd2#8], .rdx, (readReg64_writeReg64_eq _ _ _), rb', hag
  have hok1 : RmRegsOk rb rb' := RmRegsOk.agreeAf (RmRegsOk.mkFlags (by rm_ok_w64 hok) (computeLogicFlags_df _ _ _)) hag
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag
  have hrax1 : rb'.readReg64 .rax = w := by simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wrl.rootPtr).readReg64 .rax = w; rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrcx1 : rb'.readReg64 .rcx = wr := by simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx wrl.rootPtr).readReg64 .rcx = wr; rw [readReg64_writeReg64_ne _ (by decide), hrcx]
  have h27e : X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x27e#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rb' ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗ RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full w ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wrl.rootPtr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 0#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗ RbPtrTreeOwn pay w wrl ∗
        X86.ptsToU64 wr .full wrl.rootPtr ∗ X86.ptsToU64 (wr + 8#64) .full wrr.rootPtr ∗
        X86.ptsToU64 (wr + 16#64) .full w ∗ X86.ptsToU8 (wr + 24#64) .full 1#8 ∗
        RbNodePay pay wr wrd ∗ RbPtrTreeOwn pay wr wrr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
    rm_mov_rm 0x27e, [0x48#8, 0x8b#8, 0x50#8, 0x10#8], .rdx, .rax, 16#64, hrax1
    rm_mov_mr 0x282, [0x48#8, 0x89#8, 0x51#8, 0x10#8], .rcx, 16#64, .rdx, (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]), (readReg64_writeReg64_eq _ _ _)
    have hok2 : RmRegsOk rb (rb'.writeReg64 .rdx p) := by rm_ok_w64 hok1
    have hrax2 : (rb'.writeReg64 .rdx p).readReg64 .rax = w := by rw [readReg64_writeReg64_ne _ (by decide), hrax1]
    have hrcx2 : (rb'.writeReg64 .rdx p).readReg64 .rcx = wr := by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]
    rm_cmp_rm0 0x286, [0x48#8, 0x3b#8, 0x02#8], .rax, .rdx, hrax2, (readReg64_writeReg64_eq _ _ _)
    rm_jcc_t 0x289, 0x2ea, [0x74#8, 0x5f#8], .e, 0x5f#64, (by simp [evalCond_e_sub64])
    rm_mov_mr0 0x2ea, [0x48#8, 0x89#8, 0x0a#8], .rdx, .rcx,
      (by simp only [X86Regs.readReg64]; exact readReg64_writeReg64_eq _ _ _), hrcx2
    rm_mov_mr0 0x2ed, [0x48#8, 0x89#8, 0x01#8], .rcx, .rax, hrcx2, hrax2
    rm_mov_mr 0x2f0, [0x48#8, 0x89#8, 0x48#8, 0x10#8], .rax, 16#64, .rcx, hrax2, hrcx2
    rm_mov_rr 0x2f4, [0x48#8, 0x89#8, 0xc2#8], .rdx, .rax, hrax2
    have hnewCwf : (RbPtrTree.node wr pB wrd (.node w true wd wl wrl) (.node p true pd wrr x)).ColorWf :=
      ⟨by simp, ⟨by simp, hwlCwf, hwrCwf.2.1⟩, ⟨by simp, hwrCwf.2.2, hxCwf⟩⟩
    have hnewBh : (RbPtrTree.node wr pB wrd (.node w true wd wl wrl) (.node p true pd wrr x)).blackHeight? =
        some (bh + 1 + if pB then 1 else 0) := by
      simp [RbPtrTree.blackHeight?, hwlBh, hwrlBh, hwrrBh, hxBh]
    have hent' : (rbPlugZipper rest (.node wr pB wrd (.node w true wd wl wrl) (.node p true pd wrr x))).toEntries = remEntries := by
      rw [← hent]; simp only [rbPlugZipper_toEntries_eq, RbPtrTree.toEntries_node, List.append_assoc, List.cons_append]
    have hallNe' : (rbPlugZipper rest (.node wr pB wrd (.node w true wd wl wrl) (.node p true pd wrr x))).AllPtrsNe endNode :=
      RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)))
      (rm_right_rot_finish (wB := true) (wlB := false) hext hreal
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrcx2)
        (readReg64_writeReg64_eq _ _ _)
        (RmRegsOk.write64 (r := .rdx) (RmRegsOk.mkFlags hok2 (computeSub_df _ _ _ _ _)) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hnewCwf hnewBh hcompat hrestCwf hrestBh hent' hallNe')
  cases wrl with
  | empty =>
    rm_jcc_t 0x278, 0x27e, [0x74#8, 0x04#8], .e, 4#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    exact X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn]; sep_perm) h27e
  | node ln lb ld ll lr =>
    rm_wf_node hwf
    rm_jcc_f 0x278, [0x74#8, 0x04#8], .e, 4#64, (by
      have h : evalCond .e rb'.rflags = decide (ln = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 ln _
      rw [h]; simp [hwf.1])
    have hrdx1 : rb'.readReg64 .rdx = ln := by
      simp only [X86Regs.readReg64, hregs1]; change (rbMid.writeReg64 .rdx ln).readReg64 .rdx = ln; exact readReg64_writeReg64_eq _ _ _
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_mov_mr 0x27a, [0x48#8, 0x89#8, 0x42#8, 0x10#8], .rdx, 16#64, .rax, hrdx1, hrax1
    exact X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) h27e

/-- Entry `0x257..0x2f7`: `rax = w` (BLACK left child of `p`), `rdx = wl.rootPtr` (already known BLACK/empty),
    `rcx = wr` (RED right child of `w`); checks `wl` and enters `rm_case3_left_sib`. -/
theorem rm_case34_left_sib {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    {remEntries : List (BitVec 64 × α)} {rest : List (RbPtrStep α)}
    {p : BitVec 64} {pB : Bool} {pd : α} {x : RbPtrTree α}
    {w : BitVec 64} {wd : α} {wl : RbPtrTree α}
    {wr : BitVec 64} {wrd : α} {wrl wrr : RbPtrTree α} {bh : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRemoveCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = w) (hrcx : rbMid.readReg64 .rcx = wr) (hrdx : rbMid.readReg64 .rdx = wl.rootPtr)
    (hok : RmRegsOk rb rbMid)
    (hxCwf : x.ColorWf) (hxBh : x.blackHeight? = some bh)
    (hwlB : wl.isBlackRoot = true) (hwlCwf : wl.ColorWf) (hwlBh : wl.blackHeight? = some bh)
    (hwrCwf : (RbPtrTree.node wr false wrd wrl wrr).ColorWf)
    (hwrBh : (RbPtrTree.node wr false wrd wrl wrr).blackHeight? = some bh)
    (hcompat : RbZipperCompat rest pB)
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1 + if pB then 1 else 0))
    (hent : (rbPlugZipper rest (.node p pB pd (.node w true wd wl (.node wr false wrd wrl wrr)) x)).toEntries = remEntries)
    (hallNe : (rbPlugZipper rest (.node p pB pd (.node w true wd wl (.node wr false wrd wrl wrr)) x)).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeRemoveCanonAtom.id + 0x257#64)
      (X86.codeAt (pl.atomAddr treeRemoveCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbZipperRootPtr p rest) ∗
        RbPtrZipperOwn pay endNode p rest ∗
        X86.ptsToU64 p .full w ∗ X86.ptsToU64 (p + 8#64) .full x.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (p + 24#64) .full (if pB then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p x ∗
        X86.ptsToU64 w .full wl.rootPtr ∗ X86.ptsToU64 (w + 8#64) .full wr ∗
        X86.ptsToU64 (w + 16#64) .full p ∗ X86.ptsToU8 (w + 24#64) .full 1#8 ∗
        RbNodePay pay w wd ∗ RbPtrTreeOwn pay w wl ∗
        X86.ptsToU64 wr .full wrl.rootPtr ∗ X86.ptsToU64 (wr + 8#64) .full wrr.rootPtr ∗
        X86.ptsToU64 (wr + 16#64) .full w ∗ X86.ptsToU8 (wr + 24#64) .full 0#8 ∗
        RbNodePay pay wr wrd ∗ RbPtrTreeOwn pay wr wrl ∗ RbPtrTreeOwn pay wr wrr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbRemTreePost pay endNode remEntries) := by
  rm_test_rr 0x257, [0x48#8, 0x85#8, 0xd2#8], .rdx, hrdx, rb', hag
  have hok1 : RmRegsOk rb rb' := RmRegsOk.agreeAf (RmRegsOk.mkFlags hok (computeLogicFlags_df _ _ _)) hag
  have ⟨hregs1, _, _, _, hzf1, _, _, _⟩ := agreeExcept_af_all hag
  have hrax1 : rb'.readReg64 .rax = w := by simp only [X86Regs.readReg64, hregs1]; exact hrax
  have hrcx1 : rb'.readReg64 .rcx = wr := by simp only [X86Regs.readReg64, hregs1]; exact hrcx
  cases wl with
  | empty =>
    rm_jcc_t 0x25a, 0x266, [0x74#8, 0x0a#8], .e, 0x0a#64, (by rw [evalCond, hzf1]; exact evalCond_e_logic64 0#64 _)
    exact X86.Reaches.mono_pre (by sep_perm)
      (rm_case3_left_sib hext hreal hrax1 hrcx1 hok1 hxCwf hxBh rfl hwlCwf hwlBh hwrCwf hwrBh hcompat hrestCwf hrestBh hent hallNe)
  | node wln wlb wld wll wlr =>
    simp only [RbPtrTree.isBlackRoot] at hwlB; subst hwlB
    rm_wf_node hwf
    rm_jcc_f 0x25a, [0x74#8, 0x0a#8], .e, 0x0a#64, (by
      have h : evalCond .e rb'.rflags = decide (wln = 0#64) := by rw [evalCond, hzf1]; exact evalCond_e_logic64 wln _
      rw [h]; simp [hwf.1])
    have hrdx1 : rb'.readReg64 .rdx = wln := by simp only [X86Regs.readReg64, hregs1]; exact hrdx
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    rm_cmp_m8 0x25c, [0x80#8, 0x7a#8, 0x18#8, 0x01#8], .rdx, 24#64, 1#64, hrdx1
    rm_jcc_f 0x260, [0x75#8, 0x2f#8], .ne, 0x2f#64, (by rw [evalCond_ne_sub8_1]; decide)
    rm_mov_rm 0x262, [0x48#8, 0x8b#8, 0x48#8, 0x08#8], .rcx, .rax, 8#64, hrax1
    exact X86.Reaches.mono_pre
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)))
      (rm_case3_left_sib hext hreal
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrax1)
        (readReg64_writeReg64_eq _ _ _)
        (RmRegsOk.write64 (r := .rcx) (RmRegsOk.mkFlags hok1 (computeSub_df _ _ _ _ _)) _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hxCwf hxBh rfl hwlCwf hwlBh hwrCwf hwrBh hcompat hrestCwf hrestBh hent hallNe)

end

end VerifiedLibraries.LibcxxX86
