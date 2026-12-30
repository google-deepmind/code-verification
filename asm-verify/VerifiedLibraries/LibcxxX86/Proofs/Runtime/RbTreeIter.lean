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
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__tree` Iterator Step Proofs (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeIter`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proofs for the two zero-relocation x86-64
`<__tree>` iterator primitives matched against `RbTreeAtoms`:
1. `__tree_next_iter` (`treeNextIterCanonAtom`, `45` B, `13` insns, `0` stack)
2. `__tree_prev_iter` (`treePrevIterCanonAtom`, `61` B, `15` insns, `0` stack)
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

private theorem finish_ret_drop_it {cfg : RunCfg} {pc retAddr : BitVec 64} {cap : Nat}
    {C Pre PostRes Drop : X86.SepProp} {postFun : X86Regs → X86.SepProp} {rb rbPre : X86Regs}
    [X86.SepPersistent C]
    (hext : cfg.prog.externAt? pc = none) (hcRet : C ⊢ X86.codeAt pc [0xc3#8])
    (hrsp : rbPre.readReg64 .rsp = rb.readReg64 .rsp)
    (hpres : SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    (hpre : Pre ⊢ ((C ∗ X86.regsOwn rbPre ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) ∗ Drop))
    (hpost : PostRes ⊢ postFun (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))) :
    X86.Reaches cfg pc Pre
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ postFun rb') :=
  finish_ret_step hext hcRet hrsp hpres (X86.Entails.trans hpre (X86.sepConj_elim_left _ _)) hpost

private theorem sysvPreserved_ret_it {rb rbPre : X86Regs}
    (hdf : rbPre.rflags.df = rb.rflags.df)
    (hrbx : rbPre.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbPre.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbPre.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbPre.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbPre.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbPre.readReg64 .r15 = rb.readReg64 .r15) :
    SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) :=
  sysvPreserved_of_same_calleeSaved (readReg64_writeReg64_eq _ _ _) hdf
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbx)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hrbp)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr12)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr13)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr14)
    (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hr15)

private theorem readRets_writeRsp_it {rbPre : X86Regs} {newRsp v : BitVec 64}
    (hrax : rbPre.readReg64 .rax = v) :
    readCallConvRets sysv6Cc (rbPre.writeReg64 .rsp newRsp) = [.int .w64 v] := by
  change [Val.int .w64 ((rbPre.writeReg64 .rsp newRsp).readReg64 .rax)] = [Val.int .w64 v]
  rw [readReg64_writeReg64_ne _ (by decide), hrax]

private theorem step_cmp_reg64_mem64_clean {cfg : RunCfg} {pc disp v : BitVec 64}
    {bs : List (BitVec 8)} {reg base : Reg64} {rb : X86Regs} {q : Dfrac} {vr vb : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg reg) (.mem { base := some base, disp := disp }), bs.length))
    (hr : rb.readReg64 reg = vr) (hb : rb.readReg64 base = vb) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (vb + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with rflags := (computeSub .Q64 vr v false rb.rflags.df).2 } ∗
        X86.ptsToU64 (vb + disp) q v) := by
  have h := step_cmp_reg64_mem64 (cfg := cfg) (pc := pc) (disp := disp) (v := v)
    (bs := bs) (reg := reg) (base := base) (rb := rb) (q := q) hext hpos hle15 hdec
  rw [hr, hb] at h
  exact h

private theorem rbNodePay_wf_dup {α : Type} {pay : BitVec 64 → α → X86.SepProp} {n : BitVec 64} {d : α} :
    RbNodePay pay n d ⊢ ⌜RbNodeAddrWf n⌝ ∗ RbNodePay pay n d := by
  dsimp only [RbNodePay]
  refine X86.pure_sepConj_elim_left fun hwf =>
    X86.pure_sepConj_intro_left hwf (X86.pure_sepConj_intro_left hwf X86.Entails.rfl)

private theorem rbPtrTreeOwn_node_wf_dup {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {par n : BitVec 64} {b : Bool} {d : α} {l r : RbPtrTree α} :
    RbPtrTreeOwn pay par (.node n b d l r) ⊢
      ⌜RbNodeAddrWf n⌝ ∗ RbPtrTreeOwn pay par (.node n b d l r) := by
  dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay n d ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup) ?_
  sep_perm

/-- Pure leftmost pointer along a non-empty `RbPtrTree`. -/
@[expose] def rbPtrLeftmost {α : Type} : RbPtrTree α → BitVec 64
  | .empty => 0#64
  | .node p _ _ .empty _ => p
  | .node _ _ _ l _ => rbPtrLeftmost l

/-- Pure rightmost pointer along a non-empty `RbPtrTree`. -/
@[expose] def rbPtrRightmost {α : Type} : RbPtrTree α → BitVec 64
  | .empty => 0#64
  | .node p _ _ _ .empty => p
  | .node _ _ _ _ r => rbPtrRightmost r

/-- Pure successor ancestor along a zipper `zctx`: first `.left` parent, or `endNode` if
    `zctx` contains only `.right` steps. -/
@[expose] def rbPtrZipperNext {α : Type} (endNode : BitVec 64) : List (RbPtrStep α) → BitVec 64
  | [] => endNode
  | .left p _ _ _ :: _ => p
  | .right _ _ _ _ :: rest => rbPtrZipperNext endNode rest

/-- Pure predecessor ancestor along a zipper `zctx`: first `.right` parent, or `0` if none. -/
@[expose] def rbPtrZipperPrev {α : Type} : List (RbPtrStep α) → BitVec 64
  | [] => 0#64
  | .right p _ _ _ :: _ => p
  | .left _ _ _ _ :: rest => rbPtrZipperPrev rest

/-- True iff `zctx` contains at least one `.right` step (so `--it` has an in-tree predecessor). -/
@[expose] def rbPtrZipperHasRight {α : Type} : List (RbPtrStep α) → Bool
  | [] => false
  | .right _ _ _ _ :: _ => true
  | .left _ _ _ _ :: rest => rbPtrZipperHasRight rest

/-! ## 1. `__tree_next_iter` -/

/-- Spec for `__tree_next_iter(x)` focused at node `x` inside a full `RbPtrTreeOwn` +
    `RbPtrZipperOwn` + `[endNode] = rootPtr`: returns `rbPtrLeftmost xr` when `xr ≠ .empty`,
    else `rbPtrZipperNext endNode zctx`, preserving all ownership untouched. -/
@[expose] def treeNextIterSpec {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode x : BitVec 64) (xB : Bool) (xData : α) (xl xr : RbPtrTree α)
    (zctx : List (RbPtrStep α)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 x)⌝ ∗
        X86.ptsToU64 endNode .full (rbPlugZipper zctx (.node x xB xData xl xr)).rootPtr ∗
        RbPtrZipperOwn pay endNode x zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) (.node x xB xData xl xr)
      post := fun _ rets =>
        ⌜rets = [.int .w64 (match xr with | .empty => rbPtrZipperNext endNode zctx | .node _ _ _ _ _ => rbPtrLeftmost xr)]⌝ ∗
        X86.ptsToU64 endNode .full (rbPlugZipper zctx (.node x xB xData xl xr)).rootPtr ∗
        RbPtrZipperOwn pay endNode x zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) (.node x xB xData xl xr) }

/-- Inner left-descent loop (`0x10..0x1b`) of `__tree_next_iter`: finds `rbPtrLeftmost t`. -/
private theorem tree_next_leftmost_loop {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {F : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeNextIterCanonAtom pl slice = true) :
    ∀ (t : RbPtrTree α) (parent : BitVec 64) (rbCur : X86Regs),
      t ≠ .empty →
      rbCur.readReg64 .rcx = t.rootPtr →
      rbCur.readReg64 .rsp = rb.readReg64 .rsp →
      rbCur.rflags.df = rb.rflags.df →
      rbCur.readReg64 .rbx = rb.readReg64 .rbx →
      rbCur.readReg64 .rbp = rb.readReg64 .rbp →
      rbCur.readReg64 .r12 = rb.readReg64 .r12 →
      rbCur.readReg64 .r13 = rb.readReg64 .r13 →
      rbCur.readReg64 .r14 = rb.readReg64 .r14 →
      rbCur.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (pl.atomAddr treeNextIterCanonAtom.id + 16#64)
        (X86.codeAt (pl.atomAddr treeNextIterCanonAtom.id) slice ∗ X86.regsOwn rbCur ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          RbPtrTreeOwn pay parent t ∗ F)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (rbPtrLeftmost t)]⌝ ∗
          RbPtrTreeOwn pay parent t ∗ F)
  | .empty, _, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | .node p b d l r, parent, rbCur, _, hrcx, hrsp, hdf, hrbx, hrbp, hr12, hr13, hr14, hr15 => by
    let base := pl.atomAddr treeNextIterCanonAtom.id
    have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x48#8, 0x89#8, 0xc8#8] :=
      codeAt_atom_noReloc_eq (off := 16) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x48#8, 0x8b#8, 0x09#8] :=
      codeAt_atom_noReloc_eq (off := 19) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 22#64) [0x48#8, 0x85#8, 0xc9#8] :=
      codeAt_atom_noReloc_eq (off := 22) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 25#64) [0x75#8, 0xf5#8] :=
      codeAt_atom_noReloc_eq (off := 25) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0xeb#8, 0x0f#8] :=
      codeAt_atom_noReloc_eq (off := 27) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 44) (len := 1) hreal (by decide) (by decide) (by decide)
    -- 0x10: mov rax, rcx (= p)
    have hs16 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 16#64)
      (bs := [0x48#8, 0x89#8, 0xc8#8]) (dst := .rax) (src := .rcx) (rb := rbCur)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrcx] at hs16
    dsimp only [RbPtrTree.rootPtr] at hs16
    refine step_seq hc16 hs16 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb1 := rbCur.writeReg64 .rax p
    -- 0x13: mov rcx, [rcx] (= l.rootPtr)
    have hs19 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 19#64) (disp := 0#64) (v := l.rootPtr)
      (bs := [0x48#8, 0x8b#8, 0x09#8]) (dst := .rcx) (base := .rcx) (rb := rb1) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    have hrcx1 : rb1.readReg64 .rcx = p := by rw [readReg64_writeReg64_ne _ (by decide), hrcx]; rfl
    rw [hrcx1, BitVec.add_zero] at hs19
    refine X86.Reaches.mono_pre
      (P' := X86.codeAt base slice ∗ (X86.regsOwn rb1 ∗ X86.ptsToU64 p .full l.rootPtr ∗
        X86.ptsToU64 (p + 8#64) .full r.rootPtr ∗ X86.ptsToU64 (p + 16#64) .full parent ∗
        X86.ptsToU8 (p + 24#64) .full (if b then 1#8 else 0#8) ∗ RbNodePay pay p d ∗
        RbPtrTreeOwn pay p l ∗ RbPtrTreeOwn pay p r ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ F))
      (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) ?_
    refine step_seq hc19 hs19 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := rb1.writeReg64 .rcx l.rootPtr
    -- 0x16: test rcx, rcx
    refine step_seq_af hc22 (step_test_reg64_self (cfg := cfg) (pc := base + 22#64) (r := .rcx)
      (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide))
      (by sep_perm) fun rb3 hag3 => ?_
    rw [bv64_add_ofNat]
    obtain ⟨hregs3, _, _, hdf3, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
    have hreg3 : ∀ r', rb3.readReg64 r' = rb2.readReg64 r' :=
      fun r' => congrArg (fun f => f.get r') hregs3
    have hreg3_cur : ∀ r', r' ≠ .rcx → r' ≠ .rax → rb3.readReg64 r' = rbCur.readReg64 r' := by
      intro r' h1 h2; rw [hreg3 r']; dsimp only [rb2, rb1]
      rw [readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
    have hdf3' : rb3.rflags.df = rb.rflags.df := by
      rw [hdf3, computeLogicFlags_df]; dsimp only [rb2, rb1]
      rw [rflags_writeReg64, rflags_writeReg64, hdf]
    have hne3 : evalCond .ne rb3.rflags = decide (l.rootPtr ≠ 0#64) := by
      change (!rb3.rflags.zf) = decide (l.rootPtr ≠ 0#64)
      rw [hzf3, show rb2.readReg64 .rcx = l.rootPtr from readReg64_writeReg64_eq _ _ _]
      exact evalCond_ne_logic64 l.rootPtr rb2.rflags.df
    -- 0x19: jne -11 (to 0x10)
    have hs25 := step_jcc_rel (cfg := cfg) (pc := base + 25#64) (disp := 0xfffffffffffffff5#64)
      (bs := [0x75#8, 0xf5#8]) (cc := .ne) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [hne3] at hs25
    refine step_seq hc25 hs25 (by sep_perm) ?_
    cases l with
    | empty =>
      simp only [RbPtrTree.rootPtr, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        rbPtrLeftmost]
      rw [bv64_add_ofNat]
      refine step_seq hc27 (step_jmp_rel (cfg := cfg) (pc := base + 27#64) (disp := 15#64)
        (bs := [0xeb#8, 0x0f#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
      rw [bv64_add_ofNat, bv64_add_ofNat]
      have h44 : (27 + ([0xeb#8, 0x0f#8].length + 15)) = 44 := rfl
      rw [h44]
      have hrax3 : rb3.readReg64 .rax = p := by
        rw [hreg3 .rax]; dsimp only [rb2, rb1]
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      refine finish_ret_drop_it (rbPre := rb3)
        (PostRes := RbPtrTreeOwn pay parent (.node p b d .empty r) ∗ F)
        (hext _) hc44 (by rw [hreg3_cur .rsp (by decide) (by decide), hrsp]) ?_
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) ?_
      · exact sysvPreserved_ret_it hdf3'
          (by rw [hreg3_cur .rbx (by decide) (by decide), hrbx])
          (by rw [hreg3_cur .rbp (by decide) (by decide), hrbp])
          (by rw [hreg3_cur .r12 (by decide) (by decide), hr12])
          (by rw [hreg3_cur .r13 (by decide) (by decide), hr13])
          (by rw [hreg3_cur .r14 (by decide) (by decide), hr14])
          (by rw [hreg3_cur .r15 (by decide) (by decide), hr15])
      · exact X86.pure_sepConj_intro_left (readRets_writeRsp_it hrax3) X86.Entails.rfl
    | node lp lb ld ll lr =>
      refine X86.Reaches.mono_pre
        (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay p (.node lp lb ld ll lr) ∗ _))
          (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup) (by sep_perm : _ ⊢ (⌜RbNodeAddrWf lp⌝ ∗ _)))) ?_
      refine X86.reaches_pure_elim fun hlpWf => ?_
      have hlpNe : lp ≠ 0#64 := hlpWf.1
      simp only [RbPtrTree.rootPtr, hlpNe, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, rbPtrLeftmost]
      have hpc16 : base + 25#64 + BitVec.ofNat 64 [0x75#8, 0xf5#8].length + 0xfffffffffffffff5#64 = base + 16#64 := by
        change base + 25#64 + 2#64 + 0xfffffffffffffff5#64 = base + 16#64; bv_omega
      rw [hpc16]
      have hrec := tree_next_leftmost_loop (α := α) (pay := pay) (retAddr := retAddr) (cap := cap)
        (F := X86.ptsToU64 p .full lp ∗ X86.ptsToU64 (p + 8#64) .full r.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full parent ∗ X86.ptsToU8 (p + 24#64) .full (if b then 1#8 else 0#8) ∗
          RbNodePay pay p d ∗ RbPtrTreeOwn pay p r ∗ F)
        hext hreal (.node lp lb ld ll lr) p rb3 (by simp)
        (by rw [hreg3 .rcx]; exact readReg64_writeReg64_eq _ _ _)
        (by rw [hreg3_cur .rsp (by decide) (by decide), hrsp]) hdf3'
        (by rw [hreg3_cur .rbx (by decide) (by decide), hrbx])
        (by rw [hreg3_cur .rbp (by decide) (by decide), hrbp])
        (by rw [hreg3_cur .r12 (by decide) (by decide), hr12])
        (by rw [hreg3_cur .r13 (by decide) (by decide), hr13])
        (by rw [hreg3_cur .r14 (by decide) (by decide), hr14])
        (by rw [hreg3_cur .r15 (by decide) (by decide), hr15])
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hrec
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      sep_perm

/-- Inner parent-ascent loop (`0x20..0x2c`) of `__tree_next_iter`: ascends `.right` steps until
    reaching a `.left` parent or `endNode`. -/
private theorem tree_next_ascend_loop {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeNextIterCanonAtom pl slice = true) :
    ∀ (zctx : List (RbPtrStep α)) (cur : RbPtrTree α) (rbCur : X86Regs),
      cur ≠ .empty →
      rbCur.readReg64 .rax = cur.rootPtr →
      rbCur.readReg64 .rsp = rb.readReg64 .rsp →
      rbCur.rflags.df = rb.rflags.df →
      rbCur.readReg64 .rbx = rb.readReg64 .rbx →
      rbCur.readReg64 .rbp = rb.readReg64 .rbp →
      rbCur.readReg64 .r12 = rb.readReg64 .r12 →
      rbCur.readReg64 .r13 = rb.readReg64 .r13 →
      rbCur.readReg64 .r14 = rb.readReg64 .r14 →
      rbCur.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (pl.atomAddr treeNextIterCanonAtom.id + 32#64)
        (X86.codeAt (pl.atomAddr treeNextIterCanonAtom.id) slice ∗ X86.regsOwn rbCur ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper zctx cur).rootPtr ∗
          RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
          RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (rbPtrZipperNext endNode zctx)]⌝ ∗
          X86.ptsToU64 endNode .full (rbPlugZipper zctx cur).rootPtr ∗
          RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
          RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur)
  | [], .empty, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [], .node c cb cd cl cr, rbCur, _, hrax, hrsp, hdf, hrbx, hrbp, hr12, hr13, hr14, hr15 => by
    let base := pl.atomAddr treeNextIterCanonAtom.id
    have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0x48#8, 0x89#8, 0xc1#8] :=
      codeAt_atom_noReloc_eq (off := 32) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc35 : X86.codeAt base slice ⊢ X86.codeAt (base + 35#64) [0x48#8, 0x8b#8, 0x40#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 35) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc39 : X86.codeAt base slice ⊢ X86.codeAt (base + 39#64) [0x48#8, 0x3b#8, 0x08#8] :=
      codeAt_atom_noReloc_eq (off := 39) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc42 : X86.codeAt base slice ⊢ X86.codeAt (base + 42#64) [0x75#8, 0xf4#8] :=
      codeAt_atom_noReloc_eq (off := 42) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 44) (len := 1) hreal (by decide) (by decide) (by decide)
    have hs32 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 32#64)
      (bs := [0x48#8, 0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rbCur)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrax] at hs32; dsimp only [RbPtrTree.rootPtr] at hs32
    refine step_seq hc32 hs32 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb1 := rbCur.writeReg64 .rcx c
    have hrax1 : rb1.readReg64 .rax = c := by rw [readReg64_writeReg64_ne _ (by decide), hrax]; rfl
    have hrcx1 : rb1.readReg64 .rcx = c := readReg64_writeReg64_eq _ _ _
    have hs35 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 35#64) (disp := 16#64) (v := endNode)
      (bs := [0x48#8, 0x8b#8, 0x40#8, 0x10#8]) (dst := .rax) (base := .rax) (rb := rb1) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrax1] at hs35
    refine X86.Reaches.mono_pre
      (P' := X86.codeAt base slice ∗ (X86.regsOwn rb1 ∗ X86.ptsToU64 (c + 16#64) .full endNode ∗
        X86.ptsToU64 endNode .full c ∗ X86.ptsToU64 c .full cl.rootPtr ∗
        X86.ptsToU64 (c + 8#64) .full cr.rootPtr ∗ X86.ptsToU8 (c + 24#64) .full (if cb then 1#8 else 0#8) ∗
        RbNodePay pay c cd ∗ RbPtrTreeOwn pay c cl ∗ RbPtrTreeOwn pay c cr ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap))
      (by dsimp only [RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn, rbZipperPar, rbPlugZipper, RbPtrTree.rootPtr]; sep_perm) ?_
    refine step_seq hc35 hs35 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := rb1.writeReg64 .rax endNode
    have hs39 := step_cmp_reg64_mem64_clean (cfg := cfg) (pc := base + 39#64) (disp := 0#64) (v := c)
      (bs := [0x48#8, 0x3b#8, 0x08#8]) (reg := .rcx) (base := .rax) (rb := rb2) (q := .full)
      (vr := c) (vb := endNode) (hext _) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]) (readReg64_writeReg64_eq _ _ _)
    rw [BitVec.add_zero] at hs39
    refine step_seq hc39 hs39 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb3 := { rb2 with rflags := (computeSub .Q64 c c false rb2.rflags.df).2 }
    have hs42 := step_jcc_rel (cfg := cfg) (pc := base + 42#64) (disp := 0xfffffffffffffff4#64)
      (bs := [0x75#8, 0xf4#8]) (cc := .ne) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .ne rb3.rflags = false from by rw [evalCond_ne_sub64 c c rb2.rflags.df]; simp] at hs42
    refine step_seq hc42 hs42 (by sep_perm) ?_
    simp only [Bool.false_eq_true, ↓reduceIte, rbPtrZipperNext]
    rw [bv64_add_ofNat]
    have hreg3 : ∀ r', r' ≠ .rax → r' ≠ .rcx → rb3.readReg64 r' = rbCur.readReg64 r' := by
      intro r' h1 h2; dsimp only [rb3, rb2, rb1]
      rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
    refine finish_ret_drop_it (rbPre := rb3)
      (PostRes := X86.ptsToU64 endNode .full (rbPlugZipper ([] : List (RbPtrStep α)) (.node c cb cd cl cr)).rootPtr ∗
        RbPtrZipperOwn pay endNode c ([] : List (RbPtrStep α)) ∗
        RbPtrTreeOwn pay (rbZipperPar endNode ([] : List (RbPtrStep α))) (.node c cb cd cl cr))
      (hext _) hc44 (by rw [hreg3 .rsp (by decide) (by decide), hrsp]) ?_
      (by dsimp only [RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn, rbZipperPar, rbPlugZipper, RbPtrTree.rootPtr]; sep_perm) ?_
    · exact sysvPreserved_ret_it
        (by dsimp only [rb3, rb2, rb1]; rw [computeSub_df, rflags_writeReg64, rflags_writeReg64, hdf])
        (by rw [hreg3 .rbx (by decide) (by decide), hrbx])
        (by rw [hreg3 .rbp (by decide) (by decide), hrbp])
        (by rw [hreg3 .r12 (by decide) (by decide), hr12])
        (by rw [hreg3 .r13 (by decide) (by decide), hr13])
        (by rw [hreg3 .r14 (by decide) (by decide), hr14])
        (by rw [hreg3 .r15 (by decide) (by decide), hr15])
    · exact X86.pure_sepConj_intro_left
        (readRets_writeRsp_it (by dsimp only [rb3]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]))
        X86.Entails.rfl
  | step :: rest, .empty, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | step :: rest, .node c cb cd cl cr, rbCur, _, hrax, hrsp, hdf, hrbx, hrbp, hr12, hr13, hr14, hr15 => by
    let base := pl.atomAddr treeNextIterCanonAtom.id
    have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0x48#8, 0x89#8, 0xc1#8] :=
      codeAt_atom_noReloc_eq (off := 32) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc35 : X86.codeAt base slice ⊢ X86.codeAt (base + 35#64) [0x48#8, 0x8b#8, 0x40#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 35) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc39 : X86.codeAt base slice ⊢ X86.codeAt (base + 39#64) [0x48#8, 0x3b#8, 0x08#8] :=
      codeAt_atom_noReloc_eq (off := 39) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc42 : X86.codeAt base slice ⊢ X86.codeAt (base + 42#64) [0x75#8, 0xf4#8] :=
      codeAt_atom_noReloc_eq (off := 42) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 44) (len := 1) hreal (by decide) (by decide) (by decide)
    have hs32 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 32#64)
      (bs := [0x48#8, 0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rbCur)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrax] at hs32; dsimp only [RbPtrTree.rootPtr] at hs32
    refine step_seq hc32 hs32 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb1 := rbCur.writeReg64 .rcx c
    have hrax1 : rb1.readReg64 .rax = c := by rw [readReg64_writeReg64_ne _ (by decide), hrax]; rfl
    have hrcx1 : rb1.readReg64 .rcx = c := readReg64_writeReg64_eq _ _ _
    cases step with
    | left p pb pd sib =>
      have hs35 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 35#64) (disp := 16#64) (v := p)
        (bs := [0x48#8, 0x8b#8, 0x40#8, 0x10#8]) (dst := .rax) (base := .rax) (rb := rb1) (q := .full)
        (hext _) (by decide) (by decide) (by decide)
      rw [hrax1] at hs35
      refine X86.Reaches.mono_pre
        (P' := X86.codeAt base slice ∗ (X86.regsOwn rb1 ∗ X86.ptsToU64 (c + 16#64) .full p ∗
          X86.ptsToU64 p .full c ∗ X86.ptsToU64 (p + 8#64) .full sib.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full (if pb then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
          RbPtrTreeOwn pay p sib ∗ RbPtrZipperOwn pay endNode p rest ∗
          X86.ptsToU64 endNode .full (rbPlugZipper (.left p pb pd sib :: rest) (.node c cb cd cl cr)).rootPtr ∗
          X86.ptsToU64 c .full cl.rootPtr ∗ X86.ptsToU64 (c + 8#64) .full cr.rootPtr ∗
          X86.ptsToU8 (c + 24#64) .full (if cb then 1#8 else 0#8) ∗ RbNodePay pay c cd ∗
          RbPtrTreeOwn pay c cl ∗ RbPtrTreeOwn pay c cr ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap))
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
              rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm) ?_
      refine step_seq hc35 hs35 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      let rb2 := rb1.writeReg64 .rax p
      have hs39 := step_cmp_reg64_mem64_clean (cfg := cfg) (pc := base + 39#64) (disp := 0#64) (v := c)
        (bs := [0x48#8, 0x3b#8, 0x08#8]) (reg := .rcx) (base := .rax) (rb := rb2) (q := .full)
        (vr := c) (vb := p) (hext _) (by decide) (by decide) (by decide)
        (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]) (readReg64_writeReg64_eq _ _ _)
      rw [BitVec.add_zero] at hs39
      refine step_seq hc39 hs39 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      let rb3 := { rb2 with rflags := (computeSub .Q64 c c false rb2.rflags.df).2 }
      have hs42 := step_jcc_rel (cfg := cfg) (pc := base + 42#64) (disp := 0xfffffffffffffff4#64)
        (bs := [0x75#8, 0xf4#8]) (cc := .ne) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      rw [show evalCond .ne rb3.rflags = false from by rw [evalCond_ne_sub64 c c rb2.rflags.df]; simp] at hs42
      refine step_seq hc42 hs42 (by sep_perm) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, rbPtrZipperNext]
      rw [bv64_add_ofNat]
      have hreg3 : ∀ r', r' ≠ .rax → r' ≠ .rcx → rb3.readReg64 r' = rbCur.readReg64 r' := by
        intro r' h1 h2; dsimp only [rb3, rb2, rb1]
        rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
      refine finish_ret_drop_it (rbPre := rb3)
        (PostRes := X86.ptsToU64 endNode .full (rbPlugZipper (.left p pb pd sib :: rest) (.node c cb cd cl cr)).rootPtr ∗
          RbPtrZipperOwn pay endNode c (.left p pb pd sib :: rest) ∗
          RbPtrTreeOwn pay (rbZipperPar endNode (.left p pb pd sib :: rest)) (.node c cb cd cl cr))
        (hext _) hc44 (by rw [hreg3 .rsp (by decide) (by decide), hrsp]) ?_
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
              rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm) ?_
      · exact sysvPreserved_ret_it
          (by dsimp only [rb3, rb2, rb1]; rw [computeSub_df, rflags_writeReg64, rflags_writeReg64, hdf])
          (by rw [hreg3 .rbx (by decide) (by decide), hrbx])
          (by rw [hreg3 .rbp (by decide) (by decide), hrbp])
          (by rw [hreg3 .r12 (by decide) (by decide), hr12])
          (by rw [hreg3 .r13 (by decide) (by decide), hr13])
          (by rw [hreg3 .r14 (by decide) (by decide), hr14])
          (by rw [hreg3 .r15 (by decide) (by decide), hr15])
      · exact X86.pure_sepConj_intro_left
          (readRets_writeRsp_it (by dsimp only [rb3]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]))
          X86.Entails.rfl
    | right p pb pd sib =>
      have hs35 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 35#64) (disp := 16#64) (v := p)
        (bs := [0x48#8, 0x8b#8, 0x40#8, 0x10#8]) (dst := .rax) (base := .rax) (rb := rb1) (q := .full)
        (hext _) (by decide) (by decide) (by decide)
      rw [hrax1] at hs35
      have hsub : c ≠ sib.rootPtr →
          X86.Reaches cfg (base + 35#64)
            (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (c + 16#64) .full p ∗
              X86.ptsToU64 p .full sib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full c ∗
              X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
              X86.ptsToU8 (p + 24#64) .full (if pb then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
              RbPtrTreeOwn pay p sib ∗ RbPtrZipperOwn pay endNode p rest ∗
              X86.ptsToU64 endNode .full (rbPlugZipper (.right p pb pd sib :: rest) (.node c cb cd cl cr)).rootPtr ∗
              X86.ptsToU64 c .full cl.rootPtr ∗ X86.ptsToU64 (c + 8#64) .full cr.rootPtr ∗
              X86.ptsToU8 (c + 24#64) .full (if cb then 1#8 else 0#8) ∗ RbNodePay pay c cd ∗
              RbPtrTreeOwn pay c cl ∗ RbPtrTreeOwn pay c cr ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗
              ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (rbPtrZipperNext endNode (.right p pb pd sib :: rest))]⌝ ∗
              X86.ptsToU64 endNode .full (rbPlugZipper (.right p pb pd sib :: rest) (.node c cb cd cl cr)).rootPtr ∗
              RbPtrZipperOwn pay endNode c (.right p pb pd sib :: rest) ∗
              RbPtrTreeOwn pay (rbZipperPar endNode (.right p pb pd sib :: rest)) (.node c cb cd cl cr)) := by
        intro hneSib
        refine step_seq hc35 hs35 (by sep_perm) ?_
        rw [bv64_add_ofNat]
        let rb2 := rb1.writeReg64 .rax p
        have hs39 := step_cmp_reg64_mem64_clean (cfg := cfg) (pc := base + 39#64) (disp := 0#64) (v := sib.rootPtr)
          (bs := [0x48#8, 0x3b#8, 0x08#8]) (reg := .rcx) (base := .rax) (rb := rb2) (q := .full)
          (vr := c) (vb := p) (hext _) (by decide) (by decide) (by decide)
          (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]) (readReg64_writeReg64_eq _ _ _)
        rw [BitVec.add_zero] at hs39
        refine step_seq hc39 hs39 (by sep_perm) ?_
        rw [bv64_add_ofNat]
        let rb3 := { rb2 with rflags := (computeSub .Q64 c sib.rootPtr false rb2.rflags.df).2 }
        have hs42 := step_jcc_rel (cfg := cfg) (pc := base + 42#64) (disp := 0xfffffffffffffff4#64)
          (bs := [0x75#8, 0xf4#8]) (cc := .ne) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
        rw [show evalCond .ne rb3.rflags = true from by rw [evalCond_ne_sub64 c sib.rootPtr rb2.rflags.df]; simp [hneSib]] at hs42
        refine step_seq hc42 hs42 (by sep_perm) ?_
        simp only [↓reduceIte, rbPtrZipperNext]
        have hpc32 : base + 42#64 + BitVec.ofNat 64 [0x75#8, 0xf4#8].length + 0xfffffffffffffff4#64 = base + 32#64 := by
          change base + 42#64 + 2#64 + 0xfffffffffffffff4#64 = base + 32#64; bv_omega
        rw [hpc32]
        have hreg3 : ∀ r', r' ≠ .rax → r' ≠ .rcx → rb3.readReg64 r' = rbCur.readReg64 r' := by
          intro r' h1 h2; dsimp only [rb3, rb2, rb1]
          rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
        have hrec := tree_next_ascend_loop (α := α) (pay := pay) (rb := rb) (endNode := endNode)
          (retAddr := retAddr) (cap := cap)
          hext hreal rest (.node p pb pd sib (.node c cb cd cl cr)) rb3 (by simp)
          (by dsimp only [rb3]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]; rfl)
          (by rw [hreg3 .rsp (by decide) (by decide), hrsp])
          (by dsimp only [rb3, rb2, rb1]; rw [computeSub_df, rflags_writeReg64]; exact hdf)
          (by rw [hreg3 .rbx (by decide) (by decide), hrbx])
          (by rw [hreg3 .rbp (by decide) (by decide), hrbp])
          (by rw [hreg3 .r12 (by decide) (by decide), hr12])
          (by rw [hreg3 .r13 (by decide) (by decide), hr13])
          (by rw [hreg3 .r14 (by decide) (by decide), hr14])
          (by rw [hreg3 .r15 (by decide) (by decide), hr15])
        refine X86.Reaches.conseq
          (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, rbPlugZipper, RbPtrStep.plug, RbPtrTree.rootPtr]; sep_perm)
          (fun pc' => by
            refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
            dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
              rbZipperPar, rbPlugZipper, RbPtrStep.plug, RbPtrStep.nodePtr, RbPtrTree.rootPtr]
            sep_perm)
          hrec
      refine X86.Reaches.mono_pre
        (P' := X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (c + 16#64) .full p ∗
          X86.ptsToU64 p .full sib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full c ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full (if pb then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
          RbPtrTreeOwn pay p sib ∗ RbPtrZipperOwn pay endNode p rest ∗
          X86.ptsToU64 endNode .full (rbPlugZipper (.right p pb pd sib :: rest) (.node c cb cd cl cr)).rootPtr ∗
          X86.ptsToU64 c .full cl.rootPtr ∗ X86.ptsToU64 (c + 8#64) .full cr.rootPtr ∗
          X86.ptsToU8 (c + 24#64) .full (if cb then 1#8 else 0#8) ∗ RbNodePay pay c cd ∗
          RbPtrTreeOwn pay c cl ∗ RbPtrTreeOwn pay c cr ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap)
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
              rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm) ?_
      cases sib with
      | empty =>
        refine X86.Reaches.mono_pre
          (X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay c cd ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup) (by sep_perm : _ ⊢ (⌜RbNodeAddrWf c⌝ ∗ _)))) ?_
        refine X86.reaches_pure_elim fun hcWf =>
          X86.Reaches.mono_pre (by sep_perm) (hsub hcWf.1)
      | node sp sb sd sl sr =>
        refine X86.Reaches.mono_pre
          (P' := X86.ptsToU64 c .full cl.rootPtr ∗ X86.ptsToU64 sp .full sl.rootPtr ∗ _)
          (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
        refine reaches_ptsToU64_ne fun hne => ?_
        refine X86.Reaches.mono_pre
          (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
          (hsub hne)

theorem libcxx_tree_next_iter_fnSpecAt {α : Type} {cfg : RunCfg} {atom : CodeAtom}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (pay : BitVec 64 → α → X86.SepProp) (endNode x : BitVec 64) (xB : Bool) (xData : α)
    (xl xr : RbPtrTree α) (zctx : List (RbPtrStep α))
    (hprog : cfg.prog = X86.Program.pureMem)
    (hMatch : isTreeNextIterAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (treeNextIterSpec pay endNode x xB xData xl xr zctx) := by
  have hmatch' : atom.bytes = treeNextIterCanonAtom.bytes ∧ atom.relocs = [] := by
    simpa [isTreeNextIterAtom, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] using hMatch
  have htrans := codeAtomLoaded_of_zeroReloc_match atom treeNextIterCanonAtom pl
    hmatch'.1 hmatch'.2 rfl rfl
  let pl' := remapAtomPl pl atom.id treeNextIterCanonAtom.id
  have haddr : pl.atomAddr atom.id = pl'.atomAddr treeNextIterCanonAtom.id :=
    (remapAtomPl_atomAddr_self pl atom.id treeNextIterCanonAtom.id).symm
  rw [haddr]
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl'.atomAddr treeNextIterCanonAtom.id
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.trans hCode htrans)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [treeNextIterSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 x)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = x := by injection harg with h; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x48#8, 0x8b#8, 0x4f#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x85#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq (off := 4) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x74#8, 0x14#8] :=
    codeAt_atom_noReloc_eq (off := 7) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (X86.regsOwn rb ∗ X86.ptsToU64 (x + 8#64) .full xr.rootPtr ∗
      X86.ptsToU64 x .full xl.rootPtr ∗
      X86.ptsToU64 (x + 16#64) .full (rbZipperPar endNode zctx) ∗
      X86.ptsToU8 (x + 24#64) .full (if xB then 1#8 else 0#8) ∗ RbNodePay pay x xData ∗
      RbPtrTreeOwn pay x xl ∗ RbPtrTreeOwn pay x xr ∗
      X86.ptsToU64 endNode .full (rbPlugZipper zctx (.node x xB xData xl xr)).rootPtr ∗
      RbPtrZipperOwn pay endNode x zctx ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap))
    (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) ?_
  -- 0x00: mov rcx, [rdi + 8] (= xr.rootPtr)
  have hs0 := step_mov_reg64_mem64 (cfg := cfg) (pc := base) (disp := 8#64) (v := xr.rootPtr)
    (bs := [0x48#8, 0x8b#8, 0x4f#8, 0x08#8]) (dst := .rcx) (base := .rdi) (rb := rb) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi] at hs0
  refine step_seq hc0 hs0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rcx xr.rootPtr
  -- 0x04: test rcx, rcx
  refine step_seq_af hc4 (step_test_reg64_self (cfg := cfg) (pc := base + 4#64) (r := .rcx)
    (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb1) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb2 hag2 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
  have hreg2 : ∀ r', rb2.readReg64 r' = rb1.readReg64 r' :=
    fun r' => congrArg (fun f => f.get r') hregs2
  have hreg2_rb : ∀ r', r' ≠ .rcx → rb2.readReg64 r' = rb.readReg64 r' := by
    intro r' h1; rw [hreg2 r', readReg64_writeReg64_ne _ h1.symm]
  have hdf2' : rb2.rflags.df = rb.rflags.df := by
    rw [hdf2, computeLogicFlags_df, rflags_writeReg64]
  have hzf2' : evalCond .e rb2.rflags = decide (xr.rootPtr = 0#64) := by
    change rb2.rflags.zf = decide (xr.rootPtr = 0#64)
    rw [hzf2, show rb1.readReg64 .rcx = xr.rootPtr from readReg64_writeReg64_eq _ _ _]
    exact evalCond_e_logic64 xr.rootPtr rb1.rflags.df
  -- 0x07: je +0x14 (to 0x1d)
  have hs7 := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 20#64)
    (bs := [0x74#8, 0x14#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [hzf2'] at hs7
  refine step_seq hc7 hs7 (by sep_perm) ?_
  cases xr with
  | empty =>
    simp only [RbPtrTree.rootPtr, decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h29 : (7 + ([0x74#8, 0x14#8].length + 20)) = 29 := rfl
    rw [h29]
    have hc29 : X86.codeAt base slice ⊢ X86.codeAt (base + 29#64) [0x48#8, 0x89#8, 0xf8#8] :=
      codeAt_atom_noReloc_eq (off := 29) (len := 3) hreal (by decide) (by decide) (by decide)
    have hs29 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 29#64)
      (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rdi = x from by rw [hreg2_rb .rdi (by decide), hrdi]] at hs29
    refine step_seq hc29 hs29 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rax x
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
      (tree_next_ascend_loop (α := α) (pay := pay) (endNode := endNode)
        hext hreal zctx (.node x xB xData xl .empty) rb3 (by simp)
        (readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .rsp (by decide))
        (by rw [rflags_writeReg64]; exact hdf2')
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .rbx (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .rbp (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .r12 (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .r13 (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .r14 (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .r15 (by decide)))
  | node rp rb_ rd rl rr =>
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay x (.node rp rb_ rd rl rr) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup)
          (by sep_perm : _ ⊢ (⌜RbNodeAddrWf rp⌝ ∗ (X86.codeAt base slice ∗ _))))) ?_
    refine X86.reaches_pure_elim fun hrpWf => ?_
    have hrpNe : rp ≠ 0#64 := hrpWf.1
    simp only [RbPtrTree.rootPtr, hrpNe, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x0f#8, 0x1f#8, 0x80#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
      codeAt_atom_noReloc_eq (off := 9) (len := 7) hreal (by decide) (by decide) (by decide)
    refine step_seq hc9 (step_nop (cfg := cfg) (pc := base + 9#64)
      (bs := [0x0f#8, 0x1f#8, 0x80#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hrec := tree_next_leftmost_loop (α := α) (pay := pay) (rb := rb) (retAddr := retAddr) (cap := cap)
      (F := X86.ptsToU64 (x + 8#64) .full rp ∗ X86.ptsToU64 x .full xl.rootPtr ∗
        X86.ptsToU64 (x + 16#64) .full (rbZipperPar endNode zctx) ∗
        X86.ptsToU8 (x + 24#64) .full (if xB then 1#8 else 0#8) ∗ RbNodePay pay x xData ∗
        RbPtrTreeOwn pay x xl ∗
        X86.ptsToU64 endNode .full (rbPlugZipper zctx (.node x xB xData xl (.node rp rb_ rd rl rr))).rootPtr ∗
        RbPtrZipperOwn pay endNode x zctx)
      hext hreal (.node rp rb_ rd rl rr) x rb2 (by simp)
      (by rw [hreg2 .rcx]; exact readReg64_writeReg64_eq _ _ _)
      (hreg2_rb .rsp (by decide)) hdf2'
      (hreg2_rb .rbx (by decide)) (hreg2_rb .rbp (by decide))
      (hreg2_rb .r12 (by decide)) (hreg2_rb .r13 (by decide))
      (hreg2_rb .r14 (by decide)) (hreg2_rb .r15 (by decide))
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hrec
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    sep_perm

/-! ## 2. `__tree_prev_iter` -/

/-- Spec for `__tree_prev_iter(x)` focused at node `x` inside `RbPtrTreeOwn` + `RbPtrZipperOwn`:
    when `xl ≠ .empty`, returns `rbPtrRightmost xl`; when `xl = .empty` and `rbPtrZipperHasRight zctx`,
    returns `rbPtrZipperPrev zctx`, preserving all ownership untouched. -/
@[expose] def treePrevIterSpec {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode x : BitVec 64) (xB : Bool) (xData : α) (xl xr : RbPtrTree α)
    (zctx : List (RbPtrStep α)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 x) ∧
          (xl = .empty → rbPtrZipperHasRight zctx = true)⌝ ∗
        RbPtrZipperOwn pay endNode x zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) (.node x xB xData xl xr)
      post := fun _ rets =>
        ⌜rets = [.int .w64 (match xl with | .empty => rbPtrZipperPrev zctx | .node _ _ _ _ _ => rbPtrRightmost xl)]⌝ ∗
        RbPtrZipperOwn pay endNode x zctx ∗
        RbPtrTreeOwn pay (rbZipperPar endNode zctx) (.node x xB xData xl xr) }

/-- Inner right-descent loop (`0x10..0x1c`) of `__tree_prev_iter`: finds `rbPtrRightmost t`. -/
private theorem tree_prev_rightmost_loop {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {F : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treePrevIterCanonAtom pl slice = true) :
    ∀ (t : RbPtrTree α) (parent : BitVec 64) (rbCur : X86Regs),
      t ≠ .empty →
      rbCur.readReg64 .rcx = t.rootPtr →
      rbCur.readReg64 .rsp = rb.readReg64 .rsp →
      rbCur.rflags.df = rb.rflags.df →
      rbCur.readReg64 .rbx = rb.readReg64 .rbx →
      rbCur.readReg64 .rbp = rb.readReg64 .rbp →
      rbCur.readReg64 .r12 = rb.readReg64 .r12 →
      rbCur.readReg64 .r13 = rb.readReg64 .r13 →
      rbCur.readReg64 .r14 = rb.readReg64 .r14 →
      rbCur.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (pl.atomAddr treePrevIterCanonAtom.id + 16#64)
        (X86.codeAt (pl.atomAddr treePrevIterCanonAtom.id) slice ∗ X86.regsOwn rbCur ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          RbPtrTreeOwn pay parent t ∗ F)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (rbPtrRightmost t)]⌝ ∗
          RbPtrTreeOwn pay parent t ∗ F)
  | .empty, _, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | .node p b d l r, parent, rbCur, _, hrcx, hrsp, hdf, hrbx, hrbp, hr12, hr13, hr14, hr15 => by
    let base := pl.atomAddr treePrevIterCanonAtom.id
    have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x48#8, 0x89#8, 0xc8#8] :=
      codeAt_atom_noReloc_eq (off := 16) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x48#8, 0x8b#8, 0x49#8, 0x08#8] :=
      codeAt_atom_noReloc_eq (off := 19) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x48#8, 0x85#8, 0xc9#8] :=
      codeAt_atom_noReloc_eq (off := 23) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0x75#8, 0xf4#8] :=
      codeAt_atom_noReloc_eq (off := 26) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0xeb#8, 0x1e#8] :=
      codeAt_atom_noReloc_eq (off := 28) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc60 : X86.codeAt base slice ⊢ X86.codeAt (base + 60#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 60) (len := 1) hreal (by decide) (by decide) (by decide)
    have hs16 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 16#64)
      (bs := [0x48#8, 0x89#8, 0xc8#8]) (dst := .rax) (src := .rcx) (rb := rbCur)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrcx] at hs16; dsimp only [RbPtrTree.rootPtr] at hs16
    refine step_seq hc16 hs16 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb1 := rbCur.writeReg64 .rax p
    have hs19 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 19#64) (disp := 8#64) (v := r.rootPtr)
      (bs := [0x48#8, 0x8b#8, 0x49#8, 0x08#8]) (dst := .rcx) (base := .rcx) (rb := rb1) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    have hrcx1 : rb1.readReg64 .rcx = p := by rw [readReg64_writeReg64_ne _ (by decide), hrcx]; rfl
    rw [hrcx1] at hs19
    refine X86.Reaches.mono_pre
      (P' := X86.codeAt base slice ∗ (X86.regsOwn rb1 ∗ X86.ptsToU64 (p + 8#64) .full r.rootPtr ∗
        X86.ptsToU64 p .full l.rootPtr ∗ X86.ptsToU64 (p + 16#64) .full parent ∗
        X86.ptsToU8 (p + 24#64) .full (if b then 1#8 else 0#8) ∗ RbNodePay pay p d ∗
        RbPtrTreeOwn pay p l ∗ RbPtrTreeOwn pay p r ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ F))
      (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) ?_
    refine step_seq hc19 hs19 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := rb1.writeReg64 .rcx r.rootPtr
    refine step_seq_af hc23 (step_test_reg64_self (cfg := cfg) (pc := base + 23#64) (r := .rcx)
      (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide))
      (by sep_perm) fun rb3 hag3 => ?_
    rw [bv64_add_ofNat]
    obtain ⟨hregs3, _, _, hdf3, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
    have hreg3 : ∀ r', rb3.readReg64 r' = rb2.readReg64 r' :=
      fun r' => congrArg (fun f => f.get r') hregs3
    have hreg3_cur : ∀ r', r' ≠ .rcx → r' ≠ .rax → rb3.readReg64 r' = rbCur.readReg64 r' := by
      intro r' h1 h2; rw [hreg3 r']; dsimp only [rb2, rb1]
      rw [readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
    have hdf3' : rb3.rflags.df = rb.rflags.df := by
      rw [hdf3, computeLogicFlags_df]; dsimp only [rb2, rb1]
      rw [rflags_writeReg64, rflags_writeReg64, hdf]
    have hne3 : evalCond .ne rb3.rflags = decide (r.rootPtr ≠ 0#64) := by
      change (!rb3.rflags.zf) = decide (r.rootPtr ≠ 0#64)
      rw [hzf3, show rb2.readReg64 .rcx = r.rootPtr from readReg64_writeReg64_eq _ _ _]
      exact evalCond_ne_logic64 r.rootPtr rb2.rflags.df
    have hs26 := step_jcc_rel (cfg := cfg) (pc := base + 26#64) (disp := 0xfffffffffffffff4#64)
      (bs := [0x75#8, 0xf4#8]) (cc := .ne) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [hne3] at hs26
    refine step_seq hc26 hs26 (by sep_perm) ?_
    cases r with
    | empty =>
      simp only [RbPtrTree.rootPtr, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        rbPtrRightmost]
      rw [bv64_add_ofNat]
      refine step_seq hc28 (step_jmp_rel (cfg := cfg) (pc := base + 28#64) (disp := 30#64)
        (bs := [0xeb#8, 0x1e#8]) (rb := rb3) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
      rw [bv64_add_ofNat, bv64_add_ofNat]
      have h60 : (28 + ([0xeb#8, 0x1e#8].length + 30)) = 60 := rfl
      rw [h60]
      have hrax3 : rb3.readReg64 .rax = p := by
        rw [hreg3 .rax]; dsimp only [rb2, rb1]
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
      refine finish_ret_drop_it (rbPre := rb3)
        (PostRes := RbPtrTreeOwn pay parent (.node p b d l .empty) ∗ F)
        (hext _) hc60 (by rw [hreg3_cur .rsp (by decide) (by decide), hrsp]) ?_
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) ?_
      · exact sysvPreserved_ret_it hdf3'
          (by rw [hreg3_cur .rbx (by decide) (by decide), hrbx])
          (by rw [hreg3_cur .rbp (by decide) (by decide), hrbp])
          (by rw [hreg3_cur .r12 (by decide) (by decide), hr12])
          (by rw [hreg3_cur .r13 (by decide) (by decide), hr13])
          (by rw [hreg3_cur .r14 (by decide) (by decide), hr14])
          (by rw [hreg3_cur .r15 (by decide) (by decide), hr15])
      · exact X86.pure_sepConj_intro_left (readRets_writeRsp_it hrax3) X86.Entails.rfl
    | node rp rb_ rd rl rr =>
      refine X86.Reaches.mono_pre
        (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay p (.node rp rb_ rd rl rr) ∗ _))
          (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup) (by sep_perm : _ ⊢ (⌜RbNodeAddrWf rp⌝ ∗ _)))) ?_
      refine X86.reaches_pure_elim fun hrpWf => ?_
      have hrpNe : rp ≠ 0#64 := hrpWf.1
      simp only [RbPtrTree.rootPtr, hrpNe, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, rbPtrRightmost]
      have hpc16 : base + 26#64 + BitVec.ofNat 64 [0x75#8, 0xf4#8].length + 0xfffffffffffffff4#64 = base + 16#64 := by
        change base + 26#64 + 2#64 + 0xfffffffffffffff4#64 = base + 16#64; bv_omega
      rw [hpc16]
      have hrec := tree_prev_rightmost_loop (α := α) (pay := pay) (retAddr := retAddr) (cap := cap)
        (F := X86.ptsToU64 (p + 8#64) .full rp ∗ X86.ptsToU64 p .full l.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full parent ∗ X86.ptsToU8 (p + 24#64) .full (if b then 1#8 else 0#8) ∗
          RbNodePay pay p d ∗ RbPtrTreeOwn pay p l ∗ F)
        hext hreal (.node rp rb_ rd rl rr) p rb3 (by simp)
        (by rw [hreg3 .rcx]; exact readReg64_writeReg64_eq _ _ _)
        (by rw [hreg3_cur .rsp (by decide) (by decide), hrsp]) hdf3'
        (by rw [hreg3_cur .rbx (by decide) (by decide), hrbx])
        (by rw [hreg3_cur .rbp (by decide) (by decide), hrbp])
        (by rw [hreg3_cur .r12 (by decide) (by decide), hr12])
        (by rw [hreg3_cur .r13 (by decide) (by decide), hr13])
        (by rw [hreg3_cur .r14 (by decide) (by decide), hr14])
        (by rw [hreg3_cur .r15 (by decide) (by decide), hr15])
      refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hrec
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
      dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
      sep_perm

/-- Inner parent-ascent loop (`0x30..0x3c`) of `__tree_prev_iter`: ascends `.left` steps until
    reaching a `.right` parent (`[p] ≠ cur`). -/
private theorem tree_prev_ascend_loop {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treePrevIterCanonAtom pl slice = true) :
    ∀ (zctx : List (RbPtrStep α)) (cur : RbPtrTree α) (rbCur : X86Regs),
      cur ≠ .empty → rbPtrZipperHasRight zctx = true →
      rbCur.readReg64 .rax = cur.rootPtr →
      rbCur.readReg64 .rsp = rb.readReg64 .rsp →
      rbCur.rflags.df = rb.rflags.df →
      rbCur.readReg64 .rbx = rb.readReg64 .rbx →
      rbCur.readReg64 .rbp = rb.readReg64 .rbp →
      rbCur.readReg64 .r12 = rb.readReg64 .r12 →
      rbCur.readReg64 .r13 = rb.readReg64 .r13 →
      rbCur.readReg64 .r14 = rb.readReg64 .r14 →
      rbCur.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (pl.atomAddr treePrevIterCanonAtom.id + 48#64)
        (X86.codeAt (pl.atomAddr treePrevIterCanonAtom.id) slice ∗ X86.regsOwn rbCur ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
          RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (rbPtrZipperPrev zctx)]⌝ ∗
          RbPtrZipperOwn pay endNode cur.rootPtr zctx ∗
          RbPtrTreeOwn pay (rbZipperPar endNode zctx) cur)
  | [], _, _, _, hhr, _, _, _, _, _, _, _, _, _ => by simp [rbPtrZipperHasRight] at hhr
  | _ :: _, .empty, _, hne, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | step :: rest, .node c cb cd cl cr, rbCur, _, hhr, hrax, hrsp, hdf, hrbx, hrbp, hr12, hr13, hr14, hr15 => by
    let base := pl.atomAddr treePrevIterCanonAtom.id
    have hc48 : X86.codeAt base slice ⊢ X86.codeAt (base + 48#64) [0x48#8, 0x89#8, 0xc1#8] :=
      codeAt_atom_noReloc_eq (off := 48) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc51 : X86.codeAt base slice ⊢ X86.codeAt (base + 51#64) [0x48#8, 0x8b#8, 0x40#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 51) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc55 : X86.codeAt base slice ⊢ X86.codeAt (base + 55#64) [0x48#8, 0x3b#8, 0x08#8] :=
      codeAt_atom_noReloc_eq (off := 55) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc58 : X86.codeAt base slice ⊢ X86.codeAt (base + 58#64) [0x74#8, 0xf4#8] :=
      codeAt_atom_noReloc_eq (off := 58) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc60 : X86.codeAt base slice ⊢ X86.codeAt (base + 60#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 60) (len := 1) hreal (by decide) (by decide) (by decide)
    have hs48 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 48#64)
      (bs := [0x48#8, 0x89#8, 0xc1#8]) (dst := .rcx) (src := .rax) (rb := rbCur)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrax] at hs48; dsimp only [RbPtrTree.rootPtr] at hs48
    refine step_seq hc48 hs48 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb1 := rbCur.writeReg64 .rcx c
    have hrax1 : rb1.readReg64 .rax = c := by rw [readReg64_writeReg64_ne _ (by decide), hrax]; rfl
    have hrcx1 : rb1.readReg64 .rcx = c := readReg64_writeReg64_eq _ _ _
    cases step with
    | left p pb pd sib =>
      have hs51 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 51#64) (disp := 16#64) (v := p)
        (bs := [0x48#8, 0x8b#8, 0x40#8, 0x10#8]) (dst := .rax) (base := .rax) (rb := rb1) (q := .full)
        (hext _) (by decide) (by decide) (by decide)
      rw [hrax1] at hs51
      refine X86.Reaches.mono_pre
        (P' := X86.codeAt base slice ∗ (X86.regsOwn rb1 ∗ X86.ptsToU64 (c + 16#64) .full p ∗
          X86.ptsToU64 p .full c ∗ X86.ptsToU64 (p + 8#64) .full sib.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full (if pb then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
          RbPtrTreeOwn pay p sib ∗ RbPtrZipperOwn pay endNode p rest ∗
          X86.ptsToU64 c .full cl.rootPtr ∗ X86.ptsToU64 (c + 8#64) .full cr.rootPtr ∗
          X86.ptsToU8 (c + 24#64) .full (if cb then 1#8 else 0#8) ∗ RbNodePay pay c cd ∗
          RbPtrTreeOwn pay c cl ∗ RbPtrTreeOwn pay c cr ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap))
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
              rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm) ?_
      refine step_seq hc51 hs51 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      let rb2 := rb1.writeReg64 .rax p
      have hs55 := step_cmp_reg64_mem64_clean (cfg := cfg) (pc := base + 55#64) (disp := 0#64) (v := c)
        (bs := [0x48#8, 0x3b#8, 0x08#8]) (reg := .rcx) (base := .rax) (rb := rb2) (q := .full)
        (vr := c) (vb := p) (hext _) (by decide) (by decide) (by decide)
        (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]) (readReg64_writeReg64_eq _ _ _)
      rw [BitVec.add_zero] at hs55
      refine step_seq hc55 hs55 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      let rb3 := { rb2 with rflags := (computeSub .Q64 c c false rb2.rflags.df).2 }
      have hs58 := step_jcc_rel (cfg := cfg) (pc := base + 58#64) (disp := 0xfffffffffffffff4#64)
        (bs := [0x74#8, 0xf4#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
      rw [show evalCond .e rb3.rflags = true from by rw [evalCond_e_sub64 c c rb2.rflags.df]; simp] at hs58
      refine step_seq hc58 hs58 (by sep_perm) ?_
      simp only [↓reduceIte, rbPtrZipperPrev]
      have hpc48 : base + 58#64 + BitVec.ofNat 64 [0x74#8, 0xf4#8].length + 0xfffffffffffffff4#64 = base + 48#64 := by
        change base + 58#64 + 2#64 + 0xfffffffffffffff4#64 = base + 48#64; bv_omega
      rw [hpc48]
      have hreg3 : ∀ r', r' ≠ .rax → r' ≠ .rcx → rb3.readReg64 r' = rbCur.readReg64 r' := by
        intro r' h1 h2; dsimp only [rb3, rb2, rb1]
        rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
      have hrec := tree_prev_ascend_loop (α := α) (pay := pay) (rb := rb) (endNode := endNode)
        (retAddr := retAddr) (cap := cap)
        hext hreal rest (.node p pb pd (.node c cb cd cl cr) sib) rb3 (by simp) hhr
        (by dsimp only [rb3]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]; rfl)
        (by rw [hreg3 .rsp (by decide) (by decide), hrsp])
        (by dsimp only [rb3, rb2, rb1]; rw [computeSub_df, rflags_writeReg64]; exact hdf)
        (by rw [hreg3 .rbx (by decide) (by decide), hrbx])
        (by rw [hreg3 .rbp (by decide) (by decide), hrbp])
        (by rw [hreg3 .r12 (by decide) (by decide), hr12])
        (by rw [hreg3 .r13 (by decide) (by decide), hr13])
        (by rw [hreg3 .r14 (by decide) (by decide), hr14])
        (by rw [hreg3 .r15 (by decide) (by decide), hr15])
      refine X86.Reaches.conseq
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
        (fun pc' => by
          refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
          dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
            rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]
          sep_perm)
        hrec
    | right p pb pd sib =>
      have hs51 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 51#64) (disp := 16#64) (v := p)
        (bs := [0x48#8, 0x8b#8, 0x40#8, 0x10#8]) (dst := .rax) (base := .rax) (rb := rb1) (q := .full)
        (hext _) (by decide) (by decide) (by decide)
      rw [hrax1] at hs51
      have hsub : c ≠ sib.rootPtr →
          X86.Reaches cfg (base + 51#64)
            (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (c + 16#64) .full p ∗
              X86.ptsToU64 p .full sib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full c ∗
              X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
              X86.ptsToU8 (p + 24#64) .full (if pb then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
              RbPtrTreeOwn pay p sib ∗ RbPtrZipperOwn pay endNode p rest ∗
              X86.ptsToU64 c .full cl.rootPtr ∗ X86.ptsToU64 (c + 8#64) .full cr.rootPtr ∗
              X86.ptsToU8 (c + 24#64) .full (if cb then 1#8 else 0#8) ∗ RbNodePay pay c cd ∗
              RbPtrTreeOwn pay c cl ∗ RbPtrTreeOwn pay c cr ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗
              ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (rbPtrZipperPrev (.right p pb pd sib :: rest))]⌝ ∗
              RbPtrZipperOwn pay endNode c (.right p pb pd sib :: rest) ∗
              RbPtrTreeOwn pay (rbZipperPar endNode (.right p pb pd sib :: rest)) (.node c cb cd cl cr)) := by
        intro hneSib
        refine step_seq hc51 hs51 (by sep_perm) ?_
        rw [bv64_add_ofNat]
        let rb2 := rb1.writeReg64 .rax p
        have hs55 := step_cmp_reg64_mem64_clean (cfg := cfg) (pc := base + 55#64) (disp := 0#64) (v := sib.rootPtr)
          (bs := [0x48#8, 0x3b#8, 0x08#8]) (reg := .rcx) (base := .rax) (rb := rb2) (q := .full)
          (vr := c) (vb := p) (hext _) (by decide) (by decide) (by decide)
          (by rw [readReg64_writeReg64_ne _ (by decide), hrcx1]) (readReg64_writeReg64_eq _ _ _)
        rw [BitVec.add_zero] at hs55
        refine step_seq hc55 hs55 (by sep_perm) ?_
        rw [bv64_add_ofNat]
        let rb3 := { rb2 with rflags := (computeSub .Q64 c sib.rootPtr false rb2.rflags.df).2 }
        have hs58 := step_jcc_rel (cfg := cfg) (pc := base + 58#64) (disp := 0xfffffffffffffff4#64)
          (bs := [0x74#8, 0xf4#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
        rw [show evalCond .e rb3.rflags = false from by rw [evalCond_e_sub64 c sib.rootPtr rb2.rflags.df]; simp [hneSib]] at hs58
        refine step_seq hc58 hs58 (by sep_perm) ?_
        simp only [Bool.false_eq_true, ↓reduceIte, rbPtrZipperPrev]
        rw [bv64_add_ofNat]
        have hreg3 : ∀ r', r' ≠ .rax → r' ≠ .rcx → rb3.readReg64 r' = rbCur.readReg64 r' := by
          intro r' h1 h2; dsimp only [rb3, rb2, rb1]
          rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
        refine finish_ret_drop_it (rbPre := rb3)
          (PostRes := RbPtrZipperOwn pay endNode c (.right p pb pd sib :: rest) ∗
            RbPtrTreeOwn pay (rbZipperPar endNode (.right p pb pd sib :: rest)) (.node c cb cd cl cr))
          (hext _) hc60 (by rw [hreg3 .rsp (by decide) (by decide), hrsp]) ?_
          (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
                rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm) ?_
        · exact sysvPreserved_ret_it
            (by dsimp only [rb3, rb2, rb1]; rw [computeSub_df, rflags_writeReg64, rflags_writeReg64, hdf])
            (by rw [hreg3 .rbx (by decide) (by decide), hrbx])
            (by rw [hreg3 .rbp (by decide) (by decide), hrbp])
            (by rw [hreg3 .r12 (by decide) (by decide), hr12])
            (by rw [hreg3 .r13 (by decide) (by decide), hr13])
            (by rw [hreg3 .r14 (by decide) (by decide), hr14])
            (by rw [hreg3 .r15 (by decide) (by decide), hr15])
        · exact X86.pure_sepConj_intro_left
            (readRets_writeRsp_it (by dsimp only [rb3]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]))
            X86.Entails.rfl
      refine X86.Reaches.mono_pre
        (P' := X86.codeAt base slice ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (c + 16#64) .full p ∗
          X86.ptsToU64 p .full sib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full c ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full (if pb then 1#8 else 0#8) ∗ RbNodePay pay p pd ∗
          RbPtrTreeOwn pay p sib ∗ RbPtrZipperOwn pay endNode p rest ∗
          X86.ptsToU64 c .full cl.rootPtr ∗ X86.ptsToU64 (c + 8#64) .full cr.rootPtr ∗
          X86.ptsToU8 (c + 24#64) .full (if cb then 1#8 else 0#8) ∗ RbNodePay pay c cd ∗
          RbPtrTreeOwn pay c cl ∗ RbPtrTreeOwn pay c cr ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap)
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
              rbZipperPar, RbPtrStep.nodePtr, RbPtrTree.rootPtr]; sep_perm) ?_
      cases sib with
      | empty =>
        refine X86.Reaches.mono_pre
          (X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay c cd ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup) (by sep_perm : _ ⊢ (⌜RbNodeAddrWf c⌝ ∗ _)))) ?_
        refine X86.reaches_pure_elim fun hcWf =>
          X86.Reaches.mono_pre (by sep_perm) (hsub hcWf.1)
      | node sp sb sd sl sr =>
        refine X86.Reaches.mono_pre
          (P' := X86.ptsToU64 c .full cl.rootPtr ∗ X86.ptsToU64 sp .full sl.rootPtr ∗ _)
          (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
        refine reaches_ptsToU64_ne fun hne => ?_
        refine X86.Reaches.mono_pre
          (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
          (hsub hne)

theorem libcxx_tree_prev_iter_fnSpecAt {α : Type} {cfg : RunCfg} {atom : CodeAtom}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (pay : BitVec 64 → α → X86.SepProp) (endNode x : BitVec 64) (xB : Bool) (xData : α)
    (xl xr : RbPtrTree α) (zctx : List (RbPtrStep α))
    (hprog : cfg.prog = X86.Program.pureMem)
    (hMatch : isTreePrevIterAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (treePrevIterSpec pay endNode x xB xData xl xr zctx) := by
  have hmatch' : atom.bytes = treePrevIterCanonAtom.bytes ∧ atom.relocs = [] := by
    simpa [isTreePrevIterAtom, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] using hMatch
  have htrans := codeAtomLoaded_of_zeroReloc_match atom treePrevIterCanonAtom pl
    hmatch'.1 hmatch'.2 rfl rfl
  let pl' := remapAtomPl pl atom.id treePrevIterCanonAtom.id
  have haddr : pl.atomAddr atom.id = pl'.atomAddr treePrevIterCanonAtom.id :=
    (remapAtomPl_atomAddr_self pl atom.id treePrevIterCanonAtom.id).symm
  rw [haddr]
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl'.atomAddr treePrevIterCanonAtom.id
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.trans hCode htrans)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [treePrevIterSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 x) ∧
        (xl = .empty → rbPtrZipperHasRight zctx = true)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨harg, hhasR⟩ => ?_
  have hrdi : rb.readReg64 .rdi = x := by injection harg with h; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x48#8, 0x8b#8, 0x0f#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x85#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq (off := 3) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x74#8, 0x16#8] :=
    codeAt_atom_noReloc_eq (off := 6) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (X86.regsOwn rb ∗ X86.ptsToU64 x .full xl.rootPtr ∗
      X86.ptsToU64 (x + 8#64) .full xr.rootPtr ∗
      X86.ptsToU64 (x + 16#64) .full (rbZipperPar endNode zctx) ∗
      X86.ptsToU8 (x + 24#64) .full (if xB then 1#8 else 0#8) ∗ RbNodePay pay x xData ∗
      RbPtrTreeOwn pay x xl ∗ RbPtrTreeOwn pay x xr ∗
      RbPtrZipperOwn pay endNode x zctx ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap))
    (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) ?_
  -- 0x00: mov rcx, [rdi] (= xl.rootPtr)
  have hs0 := step_mov_reg64_mem64 (cfg := cfg) (pc := base) (disp := 0#64) (v := xl.rootPtr)
    (bs := [0x48#8, 0x8b#8, 0x0f#8]) (dst := .rcx) (base := .rdi) (rb := rb) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi, BitVec.add_zero] at hs0
  refine step_seq hc0 hs0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rcx xl.rootPtr
  -- 0x03: test rcx, rcx
  refine step_seq_af hc3 (step_test_reg64_self (cfg := cfg) (pc := base + 3#64) (r := .rcx)
    (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb1) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb2 hag2 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
  have hreg2 : ∀ r', rb2.readReg64 r' = rb1.readReg64 r' :=
    fun r' => congrArg (fun f => f.get r') hregs2
  have hreg2_rb : ∀ r', r' ≠ .rcx → rb2.readReg64 r' = rb.readReg64 r' := by
    intro r' h1; rw [hreg2 r', readReg64_writeReg64_ne _ h1.symm]
  have hdf2' : rb2.rflags.df = rb.rflags.df := by
    rw [hdf2, computeLogicFlags_df, rflags_writeReg64]
  have hzf2' : evalCond .e rb2.rflags = decide (xl.rootPtr = 0#64) := by
    change rb2.rflags.zf = decide (xl.rootPtr = 0#64)
    rw [hzf2, show rb1.readReg64 .rcx = xl.rootPtr from readReg64_writeReg64_eq _ _ _]
    exact evalCond_e_logic64 xl.rootPtr rb1.rflags.df
  -- 0x06: je +0x16 (to 0x1e)
  have hs6 := step_jcc_rel (cfg := cfg) (pc := base + 6#64) (disp := 22#64)
    (bs := [0x74#8, 0x16#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [hzf2'] at hs6
  refine step_seq hc6 hs6 (by sep_perm) ?_
  cases xl with
  | empty =>
    simp only [RbPtrTree.rootPtr, decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h30 : (6 + ([0x74#8, 0x16#8].length + 22)) = 30 := rfl
    rw [h30]
    have hc30 : X86.codeAt base slice ⊢ X86.codeAt (base + 30#64) [0x48#8, 0x89#8, 0xf8#8] :=
      codeAt_atom_noReloc_eq (off := 30) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc33 : X86.codeAt base slice ⊢ X86.codeAt (base + 33#64)
        [0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
      codeAt_atom_noReloc_eq (off := 33) (len := 10) hreal (by decide) (by decide) (by decide)
    have hc43 : X86.codeAt base slice ⊢ X86.codeAt (base + 43#64) [0x0f#8, 0x1f#8, 0x44#8, 0x00#8, 0x00#8] :=
      codeAt_atom_noReloc_eq (off := 43) (len := 5) hreal (by decide) (by decide) (by decide)
    have hs30 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 30#64)
      (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rdi = x from by rw [hreg2_rb .rdi (by decide), hrdi]] at hs30
    refine step_seq hc30 hs30 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rax x
    refine step_seq hc33 (step_nop (cfg := cfg) (pc := base + 33#64)
      (bs := [0x66#8, 0x2e#8, 0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine step_seq hc43 (step_nop (cfg := cfg) (pc := base + 43#64)
      (bs := [0x0f#8, 0x1f#8, 0x44#8, 0x00#8, 0x00#8]) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
      (tree_prev_ascend_loop (α := α) (pay := pay) (endNode := endNode)
        hext hreal zctx (.node x xB xData .empty xr) rb3 (by simp) (hhasR rfl)
        (readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .rsp (by decide))
        (by rw [rflags_writeReg64]; exact hdf2')
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .rbx (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .rbp (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .r12 (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .r13 (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .r14 (by decide))
        (by rw [readReg64_writeReg64_ne _ (by decide)]; exact hreg2_rb .r15 (by decide)))
  | node lp lb ld ll lr =>
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay x (.node lp lb ld ll lr) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup)
          (by sep_perm : _ ⊢ (⌜RbNodeAddrWf lp⌝ ∗ (X86.codeAt base slice ∗ _))))) ?_
    refine X86.reaches_pure_elim fun hlpWf => ?_
    have hlpNe : lp ≠ 0#64 := hlpWf.1
    simp only [RbPtrTree.rootPtr, hlpNe, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64)
        [0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
      codeAt_atom_noReloc_eq (off := 8) (len := 8) hreal (by decide) (by decide) (by decide)
    refine step_seq hc8 (step_nop (cfg := cfg) (pc := base + 8#64)
      (bs := [0x0f#8, 0x1f#8, 0x84#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hrec := tree_prev_rightmost_loop (α := α) (pay := pay) (rb := rb) (retAddr := retAddr) (cap := cap)
      (F := X86.ptsToU64 x .full lp ∗ X86.ptsToU64 (x + 8#64) .full xr.rootPtr ∗
        X86.ptsToU64 (x + 16#64) .full (rbZipperPar endNode zctx) ∗
        X86.ptsToU8 (x + 24#64) .full (if xB then 1#8 else 0#8) ∗ RbNodePay pay x xData ∗
        RbPtrTreeOwn pay x xr ∗ RbPtrZipperOwn pay endNode x zctx)
      hext hreal (.node lp lb ld ll lr) x rb2 (by simp)
      (by rw [hreg2 .rcx]; exact readReg64_writeReg64_eq _ _ _)
      (hreg2_rb .rsp (by decide)) hdf2'
      (hreg2_rb .rbx (by decide)) (hreg2_rb .rbp (by decide))
      (hreg2_rb .r12 (by decide)) (hreg2_rb .r13 (by decide))
      (hreg2_rb .r14 (by decide)) (hreg2_rb .r15 (by decide))
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hrec
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
    dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    sep_perm

end VerifiedLibraries.LibcxxX86

end
