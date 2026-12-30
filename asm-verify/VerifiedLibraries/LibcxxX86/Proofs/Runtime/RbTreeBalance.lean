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
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.AtomSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeBalanceRot
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false
set_option maxRecDepth 2048

/-!
# LLVM `libc++` `std::__1::__tree_balance_after_insert` Proof (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeBalance`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proof for any zero-relocation x86-64 `CodeAtom`
matching `treeBalanceAfterInsertCanonAtom` (`363` B, `0` relocs, `stackNeed = 0`), matching the
exact `RbPtrZipperOwn` → `RbBalPost` contract of `VerifiedLibraries.Libcxx.Proofs.Runtime.RbTreeOps`.
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

/-- Calling-convention-abstract `FnSpec` for
    `std::__1::__tree_balance_after_insert(_NodePtr __root, _NodePtr __x)` (`stackNeed = 0`),
    accepting an uninitialized color byte `[xPtr + 24]` as produced by `__emplace_unique`. -/
@[expose] def rbTreeBalanceSpec {α : Type} (pay : BitVec 64 → α → X86.SepProp)
    (endNode xPtr : BitVec 64) (xData : α) (xl xr : RbPtrTree α)
    (zctx : List (RbPtrStep α)) (bh : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    let curSub := RbPtrTree.node xPtr false xData xl xr
    let refTree := rbPlugZipper zctx curSub
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 refTree.rootPtr, .int .w64 xPtr] ∧
          RbEndNodeWf endNode ∧
          xl.isBlackRoot = true ∧ xr.isBlackRoot = true ∧
          xl.ColorWf ∧ xr.ColorWf ∧
          xl.blackHeight? = some bh ∧ xr.blackHeight? = some bh ∧
          RbZipperColorWf zctx ∧ RbZipperBh zctx bh ∧
          refTree.AllPtrsNe endNode⌝ ∗
        X86.ptsToU64 endNode .full refTree.rootPtr ∗
        RbPtrZipperOwn pay endNode xPtr zctx ∗
        X86.ptsToU64 xPtr .full xl.rootPtr ∗
        X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗
        X86.ptsToU64 (xPtr + 16#64) .full (rbZipperPar endNode zctx) ∗
        X86.ptsToUninit (xPtr + 24#64) 1 ∗
        RbNodePay pay xPtr xData ∗
        RbPtrTreeOwn pay xPtr xl ∗
        RbPtrTreeOwn pay xPtr xr
      post := fun _ _ => RbBalPost pay endNode refTree }

/-! ## 1. Pure Rebalance Invariant Helpers -/

private theorem rb_rot_entries_ll {α : Type} (gp p : BitVec 64) (gpd pd : α)
    (plT prT u : RbPtrTree α) (rest : List (RbPtrStep α)) :
    (rbPlugZipper rest (.node p true pd plT (.node gp false gpd prT u))).toEntries =
      (rbPlugZipper rest (.node gp true gpd (.node p false pd plT prT) u)).toEntries := by
  apply rbPlugZipper_toEntries_congr
  simp [RbPtrTree.toEntries, List.append_assoc]

private theorem rb_rot_entries_lr {α : Type} (gp p x : BitVec 64) (gpd pd xd : α)
    (psib xl xr u : RbPtrTree α) (rest : List (RbPtrStep α)) :
    (rbPlugZipper rest (.node x true xd (.node p false pd psib xl) (.node gp false gpd xr u))).toEntries =
      (rbPlugZipper rest (.node gp true gpd (.node p false pd psib (.node x false xd xl xr)) u)).toEntries := by
  apply rbPlugZipper_toEntries_congr
  simp [RbPtrTree.toEntries, List.append_assoc]

private theorem rb_rot_entries_rr {α : Type} (gp p : BitVec 64) (gpd pd : α)
    (u plT prT : RbPtrTree α) (rest : List (RbPtrStep α)) :
    (rbPlugZipper rest (.node p true pd (.node gp false gpd u plT) prT)).toEntries =
      (rbPlugZipper rest (.node gp true gpd u (.node p false pd plT prT))).toEntries := by
  apply rbPlugZipper_toEntries_congr
  simp [RbPtrTree.toEntries, List.append_assoc]

private theorem rb_rot_entries_rl {α : Type} (gp p x : BitVec 64) (gpd pd xd : α)
    (u xl xr psib : RbPtrTree α) (rest : List (RbPtrStep α)) :
    (rbPlugZipper rest (.node x true xd (.node gp false gpd u xl) (.node p false pd xr psib))).toEntries =
      (rbPlugZipper rest (.node gp true gpd u (.node p false pd (.node x false xd xl xr) psib))).toEntries := by
  apply rbPlugZipper_toEntries_congr
  simp [RbPtrTree.toEntries, List.append_assoc]

private theorem rb_recolor_entries_left {α : Type} (gp p un : BitVec 64) (gpB : Bool)
    (gpd pd ud : α) (plT prT ul ur : RbPtrTree α) (rest : List (RbPtrStep α)) :
    (rbPlugZipper rest (.node gp gpB gpd (.node p true pd plT prT) (.node un true ud ul ur))).toEntries =
      (rbPlugZipper rest (.node gp true gpd (.node p false pd plT prT) (.node un false ud ul ur))).toEntries := by
  apply rbPlugZipper_toEntries_congr
  simp [RbPtrTree.toEntries]

private theorem rb_recolor_entries_right {α : Type} (gp un p : BitVec 64) (gpB : Bool)
    (gpd ud pd : α) (ul ur plT prT : RbPtrTree α) (rest : List (RbPtrStep α)) :
    (rbPlugZipper rest (.node gp gpB gpd (.node un true ud ul ur) (.node p true pd plT prT))).toEntries =
      (rbPlugZipper rest (.node gp true gpd (.node un false ud ul ur) (.node p false pd plT prT))).toEntries := by
  apply rbPlugZipper_toEntries_congr
  simp [RbPtrTree.toEntries]

/-! ## 2. Main Rebalance Loop (`0x18`, by Strong Recursion on `zctx.length`) -/

private theorem bal_loop {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb : X86Regs} {retAddr endNode : BitVec 64} {cap : Nat} {refTree : RbPtrTree α}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeBalanceAfterInsertCanonAtom pl slice = true) :
    ∀ (zctx : List (RbPtrStep α)) (xPtr : BitVec 64) (xData : α) (xl xr : RbPtrTree α)
      (bh : Nat) (rbCur : X86Regs),
      zctx ≠ [] →
      rbCur.readReg64 .rdi = (rbPlugZipper zctx (.node xPtr false xData xl xr)).rootPtr →
      rbCur.readReg64 .rsi = xPtr →
      rbCur.readReg64 .rsp = rb.readReg64 .rsp →
      rbCur.rflags.df = rb.rflags.df →
      rbCur.readReg64 .rbx = rb.readReg64 .rbx →
      rbCur.readReg64 .rbp = rb.readReg64 .rbp →
      rbCur.readReg64 .r12 = rb.readReg64 .r12 →
      rbCur.readReg64 .r13 = rb.readReg64 .r13 →
      rbCur.readReg64 .r14 = rb.readReg64 .r14 →
      rbCur.readReg64 .r15 = rb.readReg64 .r15 →
      xl.isBlackRoot = true → xr.isBlackRoot = true →
      xl.ColorWf → xr.ColorWf →
      xl.blackHeight? = some bh → xr.blackHeight? = some bh →
      RbZipperColorWf zctx → RbZipperBh zctx bh →
      (rbPlugZipper zctx (.node xPtr false xData xl xr)).toEntries = refTree.toEntries →
      (rbPlugZipper zctx (.node xPtr false xData xl xr)).AllPtrsNe endNode →
      X86.Reaches cfg (pl.atomAddr treeBalanceAfterInsertCanonAtom.id + 24#64)
        (X86.codeAt (pl.atomAddr treeBalanceAfterInsertCanonAtom.id) slice ∗ X86.regsOwn rbCur ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper zctx (.node xPtr false xData xl xr)).rootPtr ∗
          RbPtrZipperOwn pay endNode xPtr zctx ∗
          RbPtrTreeOwn pay (rbZipperPar endNode zctx) (.node xPtr false xData xl xr))
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree)
  | [], _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      absurd rfl hne
  | s :: rest1, xPtr, xData, xl, xr, bh, rbCur, _, hrdi, hrsi, hrsp, hdf,
      hrbx, hrbp, hr12, hr13, hr14, hr15, hxlB, hxrB, hxlCwf, hxrCwf, hxlBh, hxrBh,
      hzCwf, hzBh, hent, hallNe => by
    let base := pl.atomAddr treeBalanceAfterInsertCanonAtom.id
    let xNode : RbPtrTree α := .node xPtr false xData xl xr
    let rootPtr := (rbPlugZipper (s :: rest1) xNode).rootPtr
    have hxCwf : xNode.ColorWf := ⟨by simp [hxlB, hxrB], hxlCwf, hxrCwf⟩
    have hxBh : xNode.blackHeight? = some bh := by simp [xNode, RbPtrTree.blackHeight?, hxlBh, hxrBh]
    have hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 9) (len := 1) hreal (by decide) (by decide) (by decide)
    have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 24#64) [0x48#8, 0x8b#8, 0x4e#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 24) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x80#8, 0x79#8, 0x18#8, 0x00#8] :=
      codeAt_atom_noReloc_eq (off := 28) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0x75#8, 0xe7#8] :=
      codeAt_atom_noReloc_eq (off := 32) (len := 2) hreal (by decide) (by decide) (by decide)
    -- 0x18: mov rcx, [rsi+16] (= s.nodePtr)
    have hs24 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 24#64) (disp := 16#64) (v := s.nodePtr)
      (bs := [0x48#8, 0x8b#8, 0x4e#8, 0x10#8]) (dst := .rcx) (base := .rsi) (rb := rbCur) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrsi] at hs24
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, rbZipperPar]; sep_perm) ?_
    refine step_seq hc24 hs24 (by sep_perm) ?_; rw [bv64_add_ofNat]
    let rb1 := rbCur.writeReg64 .rcx s.nodePtr
    -- Case split on `s.isBlack`: if `p` is black, return immediately at `0x09`!
    by_cases hpB : s.isBlack = true
    · -- `p` is black: `cmpb $0, [rcx+24]` != 0 -> `jne 0x09 -> ret`
      let pRest : X86.SepProp := match s with
        | .left p _ pd sib => X86.ptsToU64 p .full xPtr ∗ X86.ptsToU64 (p + 8#64) .full sib.rootPtr ∗
            X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest1) ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p sib
        | .right p _ pd sib => X86.ptsToU64 p .full sib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full xPtr ∗
            X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest1) ∗ RbNodePay pay p pd ∗ RbPtrTreeOwn pay p sib
      have hpe : RbPtrStepOwn pay (rbZipperPar endNode rest1) xPtr s ⊢
          X86.ptsToU8 (s.nodePtr + 24#64) .full 1#8 ∗ pRest := by
        cases s with
        | left p pb pd sib => simp only [RbPtrStep.isBlack] at hpB; subst hpB; dsimp only [pRest, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]; sep_perm
        | right p pb pd sib => simp only [RbPtrStep.isBlack] at hpB; subst hpB; dsimp only [pRest, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]; sep_perm
      have hs28 := step_cmp_m8_0_clean (cfg := cfg) (pc := base + 28#64) (disp := 24#64)
        (bs := [0x80#8, 0x79#8, 0x18#8, 0x00#8]) (base := .rcx) (rb := rb1) (q := .full)
        (vb := s.nodePtr) (b := 1#8) (hext _) (by decide) (by decide) (by decide) (readReg64_writeReg64_eq _ _ _)
      refine X86.Reaches.mono_pre
        (X86.Entails.trans (by dsimp only [RbPtrZipperOwn]; sep_perm :
          _ ⊢ (RbPtrStepOwn pay (rbZipperPar endNode rest1) xPtr s ∗ _))
          (X86.Entails.trans (X86.sepConj_mono_left _ hpe) (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)))) ?_
      refine step_seq hc28 hs28 (by sep_perm) ?_; rw [bv64_add_ofNat]
      let rb2 := { rb1 with rflags := (computeSub .B8 ((1#8 : BitVec 8).zeroExtend 64) 0#64 false rb1.rflags.df).2 }
      have hs32 := step_jcc_rel (cfg := cfg) (pc := base + 32#64) (disp := 0xffffffffffffffe7#64)
        (bs := [0x75#8, 0xe7#8]) (cc := .ne) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      rw [show evalCond .ne rb2.rflags = true from evalCond_ne_colorByte true rb1.rflags.df] at hs32
      refine step_seq hc32 hs32 (by sep_perm) ?_
      simp only [↓reduceIte]
      have hpc9 : base + 32#64 + BitVec.ofNat 64 [0x75#8, 0xe7#8].length + 0xffffffffffffffe7#64 = base + 9#64 := by
        change base + 32#64 + 2#64 + 0xffffffffffffffe7#64 = base + 9#64; bv_omega
      rw [hpc9]
      have hreg2 : ∀ r, r ≠ .rcx → rb2.readReg64 r = rbCur.readReg64 r := fun r h1 => by
        dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm]
      have hcompat : RbZipperCompat (s :: rest1) xNode.isBlackRoot := by
        cases s <;> simp [RbZipperCompat, RbPtrStep.isBlack] at hpB ⊢ <;> exact fun h => absurd h (by simp [hpB])
      have hfold := rbBalPost_of_zipper (pay := pay) (endNode := endNode) (refTree := refTree)
        (sub := xNode) (zctx := s :: rest1) (bh := bh) hent hxCwf hxBh hcompat hzCwf hzBh hallNe
      refine finish_ret_drop_r (rbPre := rb2) (PostRes := RbBalPost pay endNode refTree) (Drop := X86.emp)
        (hext _) hc9 (by rw [hreg2 .rsp (by decide), hrsp])
        (sysvPreserved_ret_r
          (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
          (by rw [hreg2 .rbx (by decide), hrbx]) (by rw [hreg2 .rbp (by decide), hrbp])
          (by rw [hreg2 .r12 (by decide), hr12]) (by rw [hreg2 .r13 (by decide), hr13])
          (by rw [hreg2 .r14 (by decide), hr14]) (by rw [hreg2 .r15 (by decide), hr15]))
        ?_ X86.Entails.rfl
      have hpack : X86.ptsToU8 (s.nodePtr + 24#64) .full 1#8 ∗ pRest ⊢
          RbPtrStepOwn pay (rbZipperPar endNode rest1) xPtr s := by
        cases s with
        | left p pb pd sib => simp only [RbPtrStep.isBlack] at hpB; subst hpB; dsimp only [pRest, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]; sep_perm
        | right p pb pd sib => simp only [RbPtrStep.isBlack] at hpB; subst hpB; dsimp only [pRest, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]; sep_perm
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToU8 (s.nodePtr + 24#64) .full 1#8 ∗ pRest) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hpack) ?_
      refine X86.Entails.trans (by
          dsimp only [RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn, rbZipperPar, xNode, RbPtrTree.rootPtr]
          sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb2 ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            (X86.ptsToU64 endNode .full (rbPlugZipper (s :: rest1) xNode).rootPtr ∗
              RbPtrZipperOwn pay endNode xNode.rootPtr (s :: rest1) ∗
              RbPtrTreeOwn pay (rbZipperPar endNode (s :: rest1)) xNode)) ∗ X86.emp)) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hfold))))
    · -- `p` is RED! By `RbZipperColorWf`, `rest1` cannot be `[]`, and its head `gp` is BLACK!
      have hpFalse : s.isBlack = false := by cases h : s.isBlack <;> simp_all
      cases rest1 with
      | nil =>
        have hrootB := rbZipperColorWf_head_root_black hzCwf
        rw [hpFalse] at hrootB; exact absurd hrootB (by decide)
      | cons gpStep rest =>
        have ⟨hpsibB, hgpB⟩ := rbZipperColorWf_head_red_parent_black hzCwf hpFalse
        have hpsibCwf : s.sib.ColorWf := rbZipperColorWf_head_sib hzCwf
        have hzCwf1 : RbZipperColorWf (gpStep :: rest) := rbZipperColorWf_tail hzCwf
        have hgpSibCwf : gpStep.sib.ColorWf := rbZipperColorWf_head_sib hzCwf1
        have hrestCwf : RbZipperColorWf rest := rbZipperColorWf_tail hzCwf1
        have hpsibBh : s.sib.blackHeight? = some bh := by
          cases s <;> simp [RbZipperBh] at hzBh <;> exact hzBh.1
        have hgpBh1 : RbZipperBh (gpStep :: rest) bh := by
          cases s with
          | left p pb pd sib =>
            simp only [RbPtrStep.isBlack] at hpFalse
            simp only [RbZipperBh, hpFalse] at hzBh
            exact hzBh.2
          | right p pb pd sib =>
            simp only [RbPtrStep.isBlack] at hpFalse
            simp only [RbZipperBh, hpFalse] at hzBh
            exact hzBh.2
        have huBh : gpStep.sib.blackHeight? = some bh := by
          cases gpStep <;> simp [RbZipperBh] at hgpBh1 <;> exact hgpBh1.1
        have hrestBh : RbZipperBh rest (bh + 1) := by
          cases gpStep <;> simp [RbZipperBh, RbPtrStep.isBlack] at hgpB hgpBh1 <;> simpa [hgpB] using hgpBh1.2
        -- Common code slices for `0x22..0x2c` and `0x10..0x16`
        have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x48#8, 0x89#8, 0xc6#8] :=
          codeAt_atom_noReloc_eq (off := 16) (len := 3) hreal (by decide) (by decide) (by decide)
        have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x48#8, 0x39#8, 0xf8#8] :=
          codeAt_atom_noReloc_eq (off := 19) (len := 3) hreal (by decide) (by decide) (by decide)
        have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 22#64) [0x74#8, 0xf1#8] :=
          codeAt_atom_noReloc_eq (off := 22) (len := 2) hreal (by decide) (by decide) (by decide)
        have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 34#64) [0x48#8, 0x8b#8, 0x41#8, 0x10#8] :=
          codeAt_atom_noReloc_eq (off := 34) (len := 4) hreal (by decide) (by decide) (by decide)
        have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 38#64) [0x48#8, 0x8b#8, 0x10#8] :=
          codeAt_atom_noReloc_eq (off := 38) (len := 3) hreal (by decide) (by decide) (by decide)
        have hc41 : X86.codeAt base slice ⊢ X86.codeAt (base + 41#64) [0x48#8, 0x39#8, 0xd1#8] :=
          codeAt_atom_noReloc_eq (off := 41) (len := 3) hreal (by decide) (by decide) (by decide)
        have hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0x74#8, 0x22#8] :=
          codeAt_atom_noReloc_eq (off := 44) (len := 2) hreal (by decide) (by decide) (by decide)
        -- Shared step-back helper for uncle-red recolor landing at `0x10` (`mov rsi, rax; cmp rax, rdi; je 0x09; -> 0x18`)
        have hrecolorJump : ∀ (gp : BitVec 64) (gpd : α) (gpL gpR : RbPtrTree α) (rbR : X86Regs),
            rbR.readReg64 .rdi = rootPtr → rbR.readReg64 .rax = gp →
            rbR.readReg64 .rsp = rb.readReg64 .rsp → rbR.rflags.df = rb.rflags.df →
            rbR.readReg64 .rbx = rb.readReg64 .rbx → rbR.readReg64 .rbp = rb.readReg64 .rbp →
            rbR.readReg64 .r12 = rb.readReg64 .r12 → rbR.readReg64 .r13 = rb.readReg64 .r13 →
            rbR.readReg64 .r14 = rb.readReg64 .r14 → rbR.readReg64 .r15 = rb.readReg64 .r15 →
            gpL.isBlackRoot = true → gpR.isBlackRoot = true →
            gpL.ColorWf → gpR.ColorWf →
            gpL.blackHeight? = some (bh + 1) → gpR.blackHeight? = some (bh + 1) →
            (∀ b, (rbPlugZipper rest (.node gp b gpd gpL gpR)).rootPtr = rootPtr) →
            (∀ b, (rbPlugZipper rest (.node gp b gpd gpL gpR)).toEntries = refTree.toEntries) →
            (∀ b, (rbPlugZipper rest (.node gp b gpd gpL gpR)).AllPtrsNe endNode) →
            X86.Reaches cfg (base + 16#64)
              (X86.codeAt base slice ∗ X86.regsOwn rbR ∗
                X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                X86.ptsToU64 endNode .full rootPtr ∗
                RbPtrZipperOwn pay endNode gp rest ∗
                X86.ptsToU64 gp .full gpL.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full gpR.rootPtr ∗
                X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
                X86.ptsToU8 (gp + 24#64) .full (if decide (gp = rootPtr) then 1#8 else 0#8) ∗
                RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp gpL ∗ RbPtrTreeOwn pay gp gpR)
              (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
          intro gp gpd gpL gpR rbR hrdiR hraxR hrspR hdfR hrbxR hrbpR hr12R hr13R hr14R hr15R
            hgpLB hgpRB hgpLCwf hgpRCwf hgpLBh hgpRBh hrootB hentB hallNeB
          have hs16 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 16#64)
            (bs := [0x48#8, 0x89#8, 0xc6#8]) (dst := .rsi) (src := .rax) (rb := rbR)
            (hext _) (by decide) (by decide) (by decide)
          rw [hraxR] at hs16
          refine step_seq hc16 hs16 (by sep_perm) ?_; rw [bv64_add_ofNat]
          let rbR1 := rbR.writeReg64 .rsi gp
          have hraxR1 : rbR1.readReg64 .rax = gp := by dsimp only [rbR1]; rw [readReg64_writeReg64_ne _ (by decide), hraxR]
          have hrdiR1 : rbR1.readReg64 .rdi = rootPtr := by dsimp only [rbR1]; rw [readReg64_writeReg64_ne _ (by decide), hrdiR]
          have hs19 := step_cmp_rr_clean (cfg := cfg) (pc := base + 19#64)
            (bs := [0x48#8, 0x39#8, 0xf8#8]) (a := .rax) (b := .rdi) (rb := rbR1)
            (va := gp) (vb := rootPtr) (hext _) (by decide) (by decide) (by decide) hraxR1 hrdiR1
          refine step_seq hc19 hs19 (by sep_perm) ?_; rw [bv64_add_ofNat]
          let rbR2 := { rbR1 with rflags := (computeSub .Q64 gp rootPtr false rbR1.rflags.df).2 }
          have hs22 := step_jcc_rel (cfg := cfg) (pc := base + 22#64) (disp := 0xfffffffffffffff1#64)
            (bs := [0x74#8, 0xf1#8]) (cc := .e) (rb := rbR2) (hext _) (by decide) (by decide) (by decide)
          rw [show evalCond .e rbR2.rflags = decide (gp = rootPtr) from evalCond_e_sub64 gp rootPtr rbR1.rflags.df] at hs22
          refine step_seq hc22 hs22 (by sep_perm) ?_
          have hregR2 : ∀ r, r ≠ .rsi → rbR2.readReg64 r = rbR.readReg64 r := fun r h1 => by
            dsimp only [rbR2, rbR1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm]
          have hdfR2 : rbR2.rflags.df = rb.rflags.df := by
            dsimp only [rbR2, rbR1]; rw [computeSub_df, rflags_writeReg64, hdfR]
          cases rest with
          | nil =>
            have hgpEqRoot : gp = rootPtr := by simpa [rbPlugZipper, RbPtrTree.rootPtr] using (hrootB true)
            simp only [hgpEqRoot, decide_true, ↓reduceIte]
            have hpc9 : base + 22#64 + BitVec.ofNat 64 [0x74#8, 0xf1#8].length + 0xfffffffffffffff1#64 = base + 9#64 := by
              change base + 22#64 + 2#64 + 0xfffffffffffffff1#64 = base + 9#64; bv_omega
            rw [hpc9]
            let newTree : RbPtrTree α := .node gp true gpd gpL gpR
            have hnewCwf : newTree.ColorWf := ⟨by simp, hgpLCwf, hgpRCwf⟩
            have hnewBh : newTree.blackHeight? = some (bh + 2) := by
              simp [newTree, RbPtrTree.blackHeight?, hgpLBh, hgpRBh]
            have hinv : newTree.RbInv :=
              rbPlugZipper_rbInv (zctx := []) (t := newTree) (bh := bh + 2) hnewCwf hnewBh trivial trivial
                (by simp [RbZipperCompat, newTree, RbPtrTree.isBlackRoot])
            have hfold := rbBalPost_intro (pay := pay) (endNode := endNode) (refTree := refTree)
              (newTree := newTree) (by simpa [newTree, rbPlugZipper, RbPtrTree.toEntries] using hentB true) hinv
              (by simpa [newTree, rbPlugZipper] using hallNeB true)
            refine finish_ret_drop_r (rbPre := rbR2) (PostRes := RbBalPost pay endNode refTree) (Drop := X86.emp)
              (hext _) hc9 (by rw [hregR2 .rsp (by decide), hrspR])
              (sysvPreserved_ret_r hdfR2
                (by rw [hregR2 .rbx (by decide), hrbxR]) (by rw [hregR2 .rbp (by decide), hrbpR])
                (by rw [hregR2 .r12 (by decide), hr12R]) (by rw [hregR2 .r13 (by decide), hr13R])
                (by rw [hregR2 .r14 (by decide), hr14R]) (by rw [hregR2 .r15 (by decide), hr15R]))
              ?_ X86.Entails.rfl
            refine X86.Entails.trans (by
                dsimp only [newTree, RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrTree.rootPtr]
                rw [← hgpEqRoot]
                sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rbR2 ∗
                  X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                  (X86.ptsToU64 endNode .full newTree.rootPtr ∗ RbPtrTreeOwn pay endNode newTree)) ∗ X86.emp)) ?_
            exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hfold))))
          | cons sNext restNext =>
            refine X86.Reaches.mono_pre
              (by sep_perm : _ ⊢ (X86.ptsToU64 gp .full gpL.rootPtr ∗
                RbPtrZipperOwn pay endNode gp (sNext :: restNext) ∗ _)) ?_
            refine reaches_zipper_ne_root restNext sNext gp (.node gp false gpd gpL gpR) fun hgpNe => ?_
            rw [hrootB false] at hgpNe
            simp only [hgpNe, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [bv64_add_ofNat]
            have hrec := bal_loop (pay := pay) (retAddr := retAddr) (cap := cap) hext hreal (sNext :: restNext) gp gpd gpL gpR (bh + 1) rbR2 (by simp)
              (by rw [hregR2 .rdi (by decide), hrdiR, hrootB false])
              (by dsimp only [rbR2]; rw [readReg64_mk_flags, readReg64_writeReg64_eq])
              (by rw [hregR2 .rsp (by decide), hrspR]) hdfR2
              (by rw [hregR2 .rbx (by decide), hrbxR]) (by rw [hregR2 .rbp (by decide), hrbpR])
              (by rw [hregR2 .r12 (by decide), hr12R]) (by rw [hregR2 .r13 (by decide), hr13R])
              (by rw [hregR2 .r14 (by decide), hr14R]) (by rw [hregR2 .r15 (by decide), hr15R])
              hgpLB hgpRB hgpLCwf hgpRCwf hgpLBh hgpRBh hrestCwf hrestBh (hentB false) (hallNeB false)
            refine X86.Reaches.mono_pre
              (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; rw [hrootB false]; sep_perm) hrec
        -- Now split on `gpStep` (`.left` = p is left child of gp vs `.right` = p is right child of gp) and `s`!
        cases gpStep with
        | left gp gpb gpd u =>
          simp only [RbPtrStep.isBlack] at hgpB; subst hgpB
          -- `p = s.nodePtr` is LEFT child of `gp`, so `[gp] = p`!
          -- First step `0x1c: cmpb $0, [rcx+24]` (= 0), `0x20: jne 0x09` (not taken),
          -- `0x22: mov rax, [rcx+16]` (= gp), `0x26: mov rdx, [rax]` (= p), `0x29: cmp rcx, rdx` (eq!), `0x2c: je 0x50` (taken!)
          have hstepP : ∀ (p : BitVec 64) (pd : α) (psib : RbPtrTree α) (xIsLeft : Bool),
              s = (if xIsLeft then .left p false pd psib else .right p false pd psib) →
              X86.Reaches cfg (base + 28#64)
                (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
                  X86.ptsToU64 (xPtr + 16#64) .full p ∗ X86.ptsToU64 xPtr .full xl.rootPtr ∗
                  X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗ X86.ptsToU8 (xPtr + 24#64) .full 0#8 ∗
                  RbNodePay pay xPtr xData ∗ RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr ∗
                  X86.ptsToU64 endNode .full rootPtr ∗
                  RbPtrZipperOwn pay endNode xPtr (s :: .left gp true gpd u :: rest) ∗
                  X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap)
                (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                  X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                  X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
            intro p pd psib xIsLeft hsEq
            have hsNode : s.nodePtr = p := by cases xIsLeft <;> simp [hsEq, RbPtrStep.nodePtr]
            have hrcx1 : rb1.readReg64 .rcx = p := by dsimp only [rb1]; rw [readReg64_writeReg64_eq, hsNode]
            have hreg1 : ∀ r, r ≠ .rcx → rb1.readReg64 r = rbCur.readReg64 r := fun r h1 => by
              dsimp only [rb1]; rw [readReg64_writeReg64_ne _ h1.symm]
            have hpsibB' : psib.isBlackRoot = true := by cases xIsLeft <;> simpa [hsEq, RbPtrStep.sib] using hpsibB
            have hpsibCwf' : psib.ColorWf := by cases xIsLeft <;> simpa [hsEq, RbPtrStep.sib] using hpsibCwf
            have hpsibBh' : psib.blackHeight? = some bh := by cases xIsLeft <;> simpa [hsEq, RbPtrStep.sib] using hpsibBh
            let pL : BitVec 64 := if xIsLeft then xPtr else psib.rootPtr
            let pR : BitVec 64 := if xIsLeft then psib.rootPtr else xPtr
            have hpeP : RbPtrStepOwn pay gp xPtr s ⊢
                X86.ptsToU64 p .full pL ∗ X86.ptsToU64 (p + 8#64) .full pR ∗
                X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
                RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib := by
              cases xIsLeft <;> simp only [hsEq, pL, pR, ↓reduceIte, Bool.false_eq_true, RbPtrStepOwn, RbNodeFieldsOwn] <;> sep_perm
            refine X86.Reaches.mono_pre
              (X86.Entails.trans (by
                dsimp only [RbPtrZipperOwn, rbZipperPar]
                rw [hsNode]
                dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
                sep_perm : _ ⊢ (RbPtrStepOwn pay gp xPtr s ∗ _))
                (X86.Entails.trans (X86.sepConj_mono_left _ hpeP) (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)))) ?_
            -- 0x1c: cmpb $0, [rcx+24] (= 0)
            have hs28 := step_cmp_m8_0_clean (cfg := cfg) (pc := base + 28#64) (disp := 24#64)
              (bs := [0x80#8, 0x79#8, 0x18#8, 0x00#8]) (base := .rcx) (rb := rb1) (q := .full)
              (vb := p) (b := 0#8) (hext _) (by decide) (by decide) (by decide) hrcx1
            refine step_seq hc28 hs28 (by sep_perm) ?_; rw [bv64_add_ofNat]
            let rb2 := { rb1 with rflags := (computeSub .B8 ((0#8 : BitVec 8).zeroExtend 64) 0#64 false rb1.rflags.df).2 }
            -- 0x20: jne 0x09 (not taken)
            have hs32 := step_jcc_rel (cfg := cfg) (pc := base + 32#64) (disp := 0xffffffffffffffe7#64)
              (bs := [0x75#8, 0xe7#8]) (cc := .ne) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
            rw [show evalCond .ne rb2.rflags = false from evalCond_ne_colorByte false rb1.rflags.df] at hs32
            refine step_seq hc32 hs32 (by sep_perm) ?_
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
            -- 0x22: mov rax, [rcx+16] (= gp)
            have hs34 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 34#64) (disp := 16#64) (v := gp)
              (bs := [0x48#8, 0x8b#8, 0x41#8, 0x10#8]) (dst := .rax) (base := .rcx) (rb := rb2) (q := .full)
              (hext _) (by decide) (by decide) (by decide)
            rw [show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1]] at hs34
            refine step_seq hc34 hs34 (by sep_perm) ?_; rw [bv64_add_ofNat]
            let rb3 := rb2.writeReg64 .rax gp
            -- 0x26: mov rdx, [rax] (= p)
            have hs38 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 38#64) (disp := 0#64) (v := p)
              (bs := [0x48#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rb3) (q := .full)
              (hext _) (by decide) (by decide) (by decide)
            rw [show rb3.readReg64 .rax = gp from readReg64_writeReg64_eq _ _ _, BitVec.add_zero] at hs38
            refine step_seq hc38 hs38 (by sep_perm) ?_; rw [bv64_add_ofNat]
            let rb4 := rb3.writeReg64 .rdx p
            have hrcx4 : rb4.readReg64 .rcx = p := by
              dsimp only [rb4, rb3, rb2]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, hrcx1]
            have hrdx4 : rb4.readReg64 .rdx = p := readReg64_writeReg64_eq _ _ _
            have hrax4 : rb4.readReg64 .rax = gp := by
              dsimp only [rb4, rb3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
            -- 0x29: cmp rcx, rdx (p == p!)
            have hs41 := step_cmp_rr_clean (cfg := cfg) (pc := base + 41#64)
              (bs := [0x48#8, 0x39#8, 0xd1#8]) (a := .rcx) (b := .rdx) (rb := rb4)
              (va := p) (vb := p) (hext _) (by decide) (by decide) (by decide) hrcx4 hrdx4
            refine step_seq hc41 hs41 (by sep_perm) ?_; rw [bv64_add_ofNat]
            let rb5 := { rb4 with rflags := (computeSub .Q64 p p false rb4.rflags.df).2 }
            -- 0x2c: je +34 (to 0x50 = base + 80)
            have hs44 := step_jcc_rel (cfg := cfg) (pc := base + 44#64) (disp := 34#64)
              (bs := [0x74#8, 0x22#8]) (cc := .e) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
            rw [show evalCond .e rb5.rflags = true from by rw [evalCond_e_sub64 p p rb4.rflags.df]; simp] at hs44
            refine step_seq hc44 hs44 (by sep_perm) ?_
            simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
            have h80 : (44 + ([0x74#8, 0x22#8].length + 34)) = 80 := rfl
            rw [h80]
            have hreg5_c : ∀ r, r ≠ .rcx → r ≠ .rax → r ≠ .rdx → rb5.readReg64 r = rbCur.readReg64 r := fun r h1 h2 h3 => by
              dsimp only [rb5, rb4, rb3, rb2]
              rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h3.symm, readReg64_writeReg64_ne _ h2.symm,
                  readReg64_mk_flags, hreg1 r h1]
            have hdf5 : rb5.rflags.df = rb.rflags.df := by
              dsimp only [rb5, rb4, rb3, rb2, rb1]
              rw [computeSub_df, rflags_writeReg64, rflags_writeReg64, computeSub_df, rflags_writeReg64, hdf]
            -- 0x50: mov r8, [rax+8] (= u.rootPtr); 0x54: test r8, r8; 0x57: je 0x82
            have hc80 : X86.codeAt base slice ⊢ X86.codeAt (base + 80#64) [0x4c#8, 0x8b#8, 0x40#8, 0x08#8] :=
              codeAt_atom_noReloc_eq (off := 80) (len := 4) hreal (by decide) (by decide) (by decide)
            have hc84 : X86.codeAt base slice ⊢ X86.codeAt (base + 84#64) [0x4d#8, 0x85#8, 0xc0#8] :=
              codeAt_atom_noReloc_eq (off := 84) (len := 3) hreal (by decide) (by decide) (by decide)
            have hc87 : X86.codeAt base slice ⊢ X86.codeAt (base + 87#64) [0x74#8, 0x29#8] :=
              codeAt_atom_noReloc_eq (off := 87) (len := 2) hreal (by decide) (by decide) (by decide)
            have hs80 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 80#64) (disp := 8#64) (v := u.rootPtr)
              (bs := [0x4c#8, 0x8b#8, 0x40#8, 0x08#8]) (dst := .r8) (base := .rax) (rb := rb5) (q := .full)
              (hext _) (by decide) (by decide) (by decide)
            rw [show rb5.readReg64 .rax = gp from by dsimp only [rb5]; rw [readReg64_mk_flags, hrax4]] at hs80
            refine step_seq hc80 hs80 (by sep_perm) ?_; rw [bv64_add_ofNat]
            let rb6 := rb5.writeReg64 .r8 u.rootPtr
            refine step_seq_af hc84 (step_test_reg64_self (cfg := cfg) (pc := base + 84#64) (r := .r8)
              (bs := [0x4d#8, 0x85#8, 0xc0#8]) (rb := rb6) (hext _) (by decide) (by decide) (by decide))
              (by sep_perm) fun rb7 hag7 => ?_
            rw [bv64_add_ofNat]
            obtain ⟨hregs7, _, _, hdf7, hzf7, _, _, _⟩ := agreeExcept_af_all hag7
            have hreg7 : ∀ r, rb7.readReg64 r = rb6.readReg64 r := fun r => congrArg (fun f => f.get r) hregs7
            have hreg7_c : ∀ r, r ≠ .r8 → r ≠ .rcx → r ≠ .rax → r ≠ .rdx → rb7.readReg64 r = rbCur.readReg64 r :=
              fun r h0 h1 h2 h3 => by rw [hreg7 r]; dsimp only [rb6]; rw [readReg64_writeReg64_ne _ h0.symm, hreg5_c r h1 h2 h3]
            have hrax7 : rb7.readReg64 .rax = gp := by
              rw [hreg7 .rax]; dsimp only [rb6, rb5]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, hrax4]
            have hrcx7 : rb7.readReg64 .rcx = p := by
              rw [hreg7 .rcx]; dsimp only [rb6, rb5]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, hrcx4]
            have hrdx7 : rb7.readReg64 .rdx = p := by
              rw [hreg7 .rdx]; dsimp only [rb6, rb5]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, hrdx4]
            have hdf7' : rb7.rflags.df = rb.rflags.df := by rw [hdf7, computeLogicFlags_df, rflags_writeReg64, hdf5]
            have hzf7' : evalCond .e rb7.rflags = decide (u.rootPtr = 0#64) := by
              change rb7.rflags.zf = decide (u.rootPtr = 0#64)
              rw [hzf7, show rb6.readReg64 .r8 = u.rootPtr from readReg64_writeReg64_eq _ _ _]
              exact evalCond_e_logic64 u.rootPtr rb6.rflags.df
            have hs87 := step_jcc_rel (cfg := cfg) (pc := base + 87#64) (disp := 41#64)
              (bs := [0x74#8, 0x29#8]) (cc := .e) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
            rw [hzf7'] at hs87
            refine step_seq hc87 hs87 (by sep_perm) ?_
            -- Shared uncle-black handler at `0x82 = base + 130` (both `u = .empty` and `u = .node _ true ...`)
            have hUBlack : ∀ (rbU : X86Regs),
                u.isBlackRoot = true →
                rbU.readReg64 .rax = gp → rbU.readReg64 .rcx = p → rbU.readReg64 .rdx = p →
                rbU.readReg64 .rsi = xPtr → rbU.readReg64 .rsp = rb.readReg64 .rsp →
                rbU.rflags.df = rb.rflags.df →
                rbU.readReg64 .rbx = rb.readReg64 .rbx → rbU.readReg64 .rbp = rb.readReg64 .rbp →
                rbU.readReg64 .r12 = rb.readReg64 .r12 → rbU.readReg64 .r13 = rb.readReg64 .r13 →
                rbU.readReg64 .r14 = rb.readReg64 .r14 → rbU.readReg64 .r15 = rb.readReg64 .r15 →
                X86.Reaches cfg (base + 130#64)
                  (X86.codeAt base slice ∗ X86.regsOwn rbU ∗
                    X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                    X86.ptsToU64 endNode .full rootPtr ∗ RbPtrZipperOwn pay endNode gp rest ∗
                    X86.ptsToU64 gp .full p ∗ X86.ptsToU64 (gp + 8#64) .full u.rootPtr ∗
                    X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
                    X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
                    X86.ptsToU64 p .full pL ∗ X86.ptsToU64 (p + 8#64) .full pR ∗
                    X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
                    RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗
                    X86.ptsToU64 xPtr .full xl.rootPtr ∗ X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗
                    X86.ptsToU64 (xPtr + 16#64) .full p ∗ X86.ptsToU8 (xPtr + 24#64) .full 0#8 ∗
                    RbNodePay pay xPtr xData ∗ RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)
                  (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                    X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                    X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
              intro rbU huB hraxU hrcxU hrdxU hrsiU hrspU hdfU hrbxU hrbpU hr12U hr13U hr14U hr15U
              have hc130 : X86.codeAt base slice ⊢ X86.codeAt (base + 130#64) [0x48#8, 0x3b#8, 0x31#8] :=
                codeAt_atom_noReloc_eq (off := 130) (len := 3) hreal (by decide) (by decide) (by decide)
              have hc133 : X86.codeAt base slice ⊢ X86.codeAt (base + 133#64) [0x74#8, 0x4a#8] :=
                codeAt_atom_noReloc_eq (off := 133) (len := 2) hreal (by decide) (by decide) (by decide)
              have hc209 : X86.codeAt base slice ⊢ X86.codeAt (base + 209#64) [0x48#8, 0x89#8, 0xce#8] :=
                codeAt_atom_noReloc_eq (off := 209) (len := 3) hreal (by decide) (by decide) (by decide)
              have hc212 : X86.codeAt base slice ⊢ X86.codeAt (base + 212#64) [0xeb#8, 0x15#8] :=
                codeAt_atom_noReloc_eq (off := 212) (len := 2) hreal (by decide) (by decide) (by decide)
              cases xIsLeft with
              | true =>
                -- LL case: `pL = xPtr`, so `cmp rsi, [rcx]` is equal -> `je 0xd1 -> mov rsi, rcx; jmp 0xeb`!
                dsimp only [pL, pR] at *
                have hs130 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 130#64) (disp := 0#64) (v := xPtr)
                  (bs := [0x48#8, 0x3b#8, 0x31#8]) (reg := .rsi) (base := .rcx) (rb := rbU) (q := .full)
                  (vr := xPtr) (vb := p) (hext _) (by decide) (by decide) (by decide) hrsiU hrcxU
                rw [BitVec.add_zero] at hs130
                refine step_seq hc130 hs130 (by sep_perm) ?_; rw [bv64_add_ofNat]
                let rbU1 := { rbU with rflags := (computeSub .Q64 xPtr xPtr false rbU.rflags.df).2 }
                have hs133 := step_jcc_rel (cfg := cfg) (pc := base + 133#64) (disp := 74#64)
                  (bs := [0x74#8, 0x4a#8]) (cc := .e) (rb := rbU1) (hext _) (by decide) (by decide) (by decide)
                rw [show evalCond .e rbU1.rflags = true from by rw [evalCond_e_sub64 xPtr xPtr rbU.rflags.df]; simp] at hs133
                refine step_seq hc133 hs133 (by sep_perm) ?_
                simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
                have h209 : (133 + ([0x74#8, 0x4a#8].length + 74)) = 209 := rfl
                rw [h209]
                have hs209 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 209#64)
                  (bs := [0x48#8, 0x89#8, 0xce#8]) (dst := .rsi) (src := .rcx) (rb := rbU1)
                  (hext _) (by decide) (by decide) (by decide)
                rw [show rbU1.readReg64 .rcx = p from by dsimp only [rbU1]; rw [readReg64_mk_flags, hrcxU]] at hs209
                refine step_seq hc209 hs209 (by sep_perm) ?_; rw [bv64_add_ofNat]
                let rbU2 := rbU1.writeReg64 .rsi p
                refine step_seq hc212 (step_jmp_rel (cfg := cfg) (pc := base + 212#64) (disp := 21#64)
                  (bs := [0xeb#8, 0x15#8]) (rb := rbU2) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
                rw [bv64_add_ofNat, bv64_add_ofNat]
                have h235 : (212 + ([0xeb#8, 0x15#8].length + 21)) = 235 := rfl
                rw [h235]
                have hregU2 : ∀ r, r ≠ .rsi → rbU2.readReg64 r = rbU.readReg64 r := fun r h1 => by
                  dsimp only [rbU2, rbU1]; rw [readReg64_writeReg64_ne _ h1.symm, readReg64_mk_flags]
                have hent' : (rbPlugZipper rest (.node p true pd xNode (.node gp false gpd psib u))).toEntries = refTree.toEntries := by
                  rw [rb_rot_entries_ll]; simpa [hsEq, rbPlugZipper, RbPtrStep.plug, xNode] using hent
                have hallNe' : (rbPlugZipper rest (.node p true pd xNode (.node gp false gpd psib u))).AllPtrsNe endNode :=
                  RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
                have hnewCwf : (RbPtrTree.node p true pd xNode (.node gp false gpd psib u)).ColorWf :=
                  ⟨by simp, hxCwf, ⟨by simp [hpsibB', huB], hpsibCwf', hgpSibCwf⟩⟩
                have hnewBh : (RbPtrTree.node p true pd xNode (.node gp false gpd psib u)).blackHeight? = some (bh + 1) := by
                  simp [RbPtrTree.blackHeight?, hxBh, hpsibBh', show u.blackHeight? = some bh from huBh]
                refine X86.Reaches.mono_pre
                  (by dsimp only [rootPtr, xNode, RbPtrTreeOwn, RbNodeFieldsOwn, rbPlugZipper, RbPtrStep.plug, RbPtrTree.rootPtr]
                      simp only [hsEq]; sep_perm)
                  (bal_right_rot_finish (rb := rb) (rbMid := rbU2) (plT := xNode) (prT := psib) (refTree := refTree)
                    hext hreal (readReg64_writeReg64_eq _ _ _)
                    (by rw [hregU2 .rax (by decide), hraxU]) (by rw [hregU2 .rdx (by decide), hrdxU])
                    (by rw [hregU2 .rsp (by decide), hrspU])
                    (by dsimp only [rbU2, rbU1]; rw [rflags_writeReg64, computeSub_df, hdfU])
                    (by rw [hregU2 .rbx (by decide), hrbxU]) (by rw [hregU2 .rbp (by decide), hrbpU])
                    (by rw [hregU2 .r12 (by decide), hr12U]) (by rw [hregU2 .r13 (by decide), hr13U])
                    (by rw [hregU2 .r14 (by decide), hr14U]) (by rw [hregU2 .r15 (by decide), hr15U])
                    hnewCwf hnewBh hrestCwf hrestBh hent' hallNe')
              | false =>
                -- LR case: `pL = psib.rootPtr ≠ xPtr`, so `cmp rsi, [rcx]` != 0 -> fallthrough to `0x87` (`bal_lr_rot`)!
                dsimp only [pL, pR] at *
                have hlrSub : xPtr ≠ psib.rootPtr →
                    X86.Reaches cfg (base + 130#64)
                      (X86.codeAt base slice ∗ X86.regsOwn rbU ∗
                        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                        X86.ptsToU64 endNode .full rootPtr ∗ RbPtrZipperOwn pay endNode gp rest ∗
                        X86.ptsToU64 gp .full p ∗ X86.ptsToU64 (gp + 8#64) .full u.rootPtr ∗
                        X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
                        X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
                        X86.ptsToU64 p .full psib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full xPtr ∗
                        X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
                        RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗
                        X86.ptsToU64 xPtr .full xl.rootPtr ∗ X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗
                        X86.ptsToU64 (xPtr + 16#64) .full p ∗ X86.ptsToU8 (xPtr + 24#64) .full 0#8 ∗
                        RbNodePay pay xPtr xData ∗ RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)
                      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
                  intro hneSib
                  have hs130 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 130#64) (disp := 0#64) (v := psib.rootPtr)
                    (bs := [0x48#8, 0x3b#8, 0x31#8]) (reg := .rsi) (base := .rcx) (rb := rbU) (q := .full)
                    (vr := xPtr) (vb := p) (hext _) (by decide) (by decide) (by decide) hrsiU hrcxU
                  rw [BitVec.add_zero] at hs130
                  refine step_seq hc130 hs130 (by sep_perm) ?_; rw [bv64_add_ofNat]
                  let rbU1 := { rbU with rflags := (computeSub .Q64 xPtr psib.rootPtr false rbU.rflags.df).2 }
                  have hs133 := step_jcc_rel (cfg := cfg) (pc := base + 133#64) (disp := 74#64)
                    (bs := [0x74#8, 0x4a#8]) (cc := .e) (rb := rbU1) (hext _) (by decide) (by decide) (by decide)
                  rw [show evalCond .e rbU1.rflags = false from by
                    rw [evalCond_e_sub64 xPtr psib.rootPtr rbU.rflags.df]; simp [hneSib]] at hs133
                  refine step_seq hc133 hs133 (by sep_perm) ?_
                  simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
                  have hent' : (rbPlugZipper rest (.node xPtr true xData (.node p false pd psib xl) (.node gp false gpd xr u))).toEntries = refTree.toEntries := by
                    rw [rb_rot_entries_lr]; simpa [hsEq, rbPlugZipper, RbPtrStep.plug, xNode] using hent
                  have hallNe' : (rbPlugZipper rest (.node xPtr true xData (.node p false pd psib xl) (.node gp false gpd xr u))).AllPtrsNe endNode :=
                    RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
                  have hnewCwf : (RbPtrTree.node xPtr true xData (.node p false pd psib xl) (.node gp false gpd xr u)).ColorWf :=
                    ⟨by simp, ⟨by simp [hpsibB', hxlB], hpsibCwf', hxlCwf⟩, ⟨by simp [hxrB, huB], hxrCwf, hgpSibCwf⟩⟩
                  have hnewBh : (RbPtrTree.node xPtr true xData (.node p false pd psib xl) (.node gp false gpd xr u)).blackHeight? = some (bh + 1) := by
                    simp [RbPtrTree.blackHeight?, hpsibBh', hxlBh, hxrBh, show u.blackHeight? = some bh from huBh]
                  refine X86.Reaches.mono_pre
                    (by dsimp only [rootPtr, xNode, rbPlugZipper, RbPtrStep.plug]; simp only [hsEq]; sep_perm)
                    (bal_lr_rot (rb := rb) (rbMid := rbU1) (refTree := refTree) hext hreal
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hraxU])
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hrcxU])
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hrspU])
                      (by dsimp only [rbU1]; rw [computeSub_df, hdfU])
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hrbxU])
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hrbpU])
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hr12U])
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hr13U])
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hr14U])
                      (by dsimp only [rbU1]; rw [readReg64_mk_flags, hr15U])
                      hnewCwf hnewBh hrestCwf hrestBh hent' hallNe')
                cases psib with
                | empty =>
                  refine X86.Reaches.mono_pre
                    (X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay xPtr xData ∗ _))
                      (X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup)
                        (by sep_perm : _ ⊢ (⌜RbNodeAddrWf xPtr⌝ ∗ _)))) ?_
                  refine X86.reaches_pure_elim fun hwf => X86.Reaches.mono_pre (by sep_perm) (hlrSub hwf.1)
                | node sp sb sd sl sr =>
                  refine X86.Reaches.mono_pre
                    (P' := X86.ptsToU64 xPtr .full xl.rootPtr ∗ X86.ptsToU64 sp .full sl.rootPtr ∗ _)
                    (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
                  refine reaches_ptsToU64_ne fun hne =>
                    X86.Reaches.mono_pre
                      (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
                      (hlrSub hne)
            -- Now case split on uncle `u`: empty -> `je 0x82`; node -> check `u.isBlack`!
            cases u with
            | empty =>
              simp only [RbPtrTree.rootPtr, decide_true, ↓reduceIte]
              rw [bv64_add_ofNat, bv64_add_ofNat]
              have h130 : (87 + ([0x74#8, 0x29#8].length + 41)) = 130 := rfl
              rw [h130]
              refine X86.Reaches.mono_pre (by dsimp only [RbPtrTree.rootPtr]; sep_perm)
                (hUBlack rb7 rfl hrax7 hrcx7 hrdx7
                  (by rw [hreg7_c .rsi (by decide) (by decide) (by decide) (by decide), hrsi])
                  (by rw [hreg7_c .rsp (by decide) (by decide) (by decide) (by decide), hrsp]) hdf7'
                  (by rw [hreg7_c .rbx (by decide) (by decide) (by decide) (by decide), hrbx])
                  (by rw [hreg7_c .rbp (by decide) (by decide) (by decide) (by decide), hrbp])
                  (by rw [hreg7_c .r12 (by decide) (by decide) (by decide) (by decide), hr12])
                  (by rw [hreg7_c .r13 (by decide) (by decide) (by decide) (by decide), hr13])
                  (by rw [hreg7_c .r14 (by decide) (by decide) (by decide) (by decide), hr14])
                  (by rw [hreg7_c .r15 (by decide) (by decide) (by decide) (by decide), hr15]))
            | node un ub ud ul ur =>
              refine X86.Reaches.mono_pre
                (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay gp (.node un ub ud ul ur) ∗ _))
                  (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup)
                    (by sep_perm : _ ⊢ (⌜RbNodeAddrWf un⌝ ∗ (X86.codeAt base slice ∗ _))))) ?_
              refine X86.reaches_pure_elim fun hunWf => ?_
              have hunNe : un ≠ 0#64 := hunWf.1
              simp only [RbPtrTree.rootPtr, hunNe, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [bv64_add_ofNat]
              have hc89 : X86.codeAt base slice ⊢ X86.codeAt (base + 89#64) [0x41#8, 0x80#8, 0x78#8, 0x18#8, 0x00#8] :=
                codeAt_atom_noReloc_eq (off := 89) (len := 5) hreal (by decide) (by decide) (by decide)
              have hc94 : X86.codeAt base slice ⊢ X86.codeAt (base + 94#64) [0x75#8, 0x22#8] :=
                codeAt_atom_noReloc_eq (off := 94) (len := 2) hreal (by decide) (by decide) (by decide)
              have hr8_7 : rb7.readReg64 .r8 = un := by rw [hreg7 .r8]; exact readReg64_writeReg64_eq _ _ _
              have hs89 := step_cmp_m8_0_clean (cfg := cfg) (pc := base + 89#64) (disp := 24#64)
                (bs := [0x41#8, 0x80#8, 0x78#8, 0x18#8, 0x00#8]) (base := .r8) (rb := rb7) (q := .full)
                (vb := un) (b := if ub then 1#8 else 0#8) (hext _) (by decide) (by decide) (by decide) hr8_7
              refine X86.Reaches.mono_pre
                (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) ?_
              refine step_seq hc89 hs89 (by sep_perm) ?_; rw [bv64_add_ofNat]
              let rb8 := { rb7 with rflags := (computeSub .B8 ((if ub then 1#8 else 0#8).zeroExtend 64) 0#64 false rb7.rflags.df).2 }
              have hs94 := step_jcc_rel (cfg := cfg) (pc := base + 94#64) (disp := 34#64)
                (bs := [0x75#8, 0x22#8]) (cc := .ne) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
              rw [show evalCond .ne rb8.rflags = ub from evalCond_ne_colorByte ub rb7.rflags.df] at hs94
              refine step_seq hc94 hs94 (by sep_perm) ?_
              cases ub with
              | true =>
                simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
                have h130 : (94 + ([0x75#8, 0x22#8].length + 34)) = 130 := rfl
                rw [h130]
                refine X86.Reaches.mono_pre
                  (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
                  (hUBlack rb8 rfl
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hrax7])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hrcx7])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hrdx7])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .rsi (by decide) (by decide) (by decide) (by decide), hrsi])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .rsp (by decide) (by decide) (by decide) (by decide), hrsp])
                    (by dsimp only [rb8]; rw [computeSub_df, hdf7'])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .rbx (by decide) (by decide) (by decide) (by decide), hrbx])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .rbp (by decide) (by decide) (by decide) (by decide), hrbp])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .r12 (by decide) (by decide) (by decide) (by decide), hr12])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .r13 (by decide) (by decide) (by decide) (by decide), hr13])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .r14 (by decide) (by decide) (by decide) (by decide), hr14])
                    (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .r15 (by decide) (by decide) (by decide) (by decide), hr15]))
              | false =>
                -- Uncle RED! `0x60: movb $1, [rcx+24]; 0x64: cmp rdi, rax; 0x67: sete [rax+24]; 0x6b: movb $1, [r8+24]; 0x70: jmp 0x10`
                simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
                have hc96 : X86.codeAt base slice ⊢ X86.codeAt (base + 96#64) [0xc6#8, 0x41#8, 0x18#8, 0x01#8] :=
                  codeAt_atom_noReloc_eq (off := 96) (len := 4) hreal (by decide) (by decide) (by decide)
                have hc100 : X86.codeAt base slice ⊢ X86.codeAt (base + 100#64) [0x48#8, 0x39#8, 0xf8#8] :=
                  codeAt_atom_noReloc_eq (off := 100) (len := 3) hreal (by decide) (by decide) (by decide)
                have hc103 : X86.codeAt base slice ⊢ X86.codeAt (base + 103#64) [0x0f#8, 0x94#8, 0x40#8, 0x18#8] :=
                  codeAt_atom_noReloc_eq (off := 103) (len := 4) hreal (by decide) (by decide) (by decide)
                have hc107 : X86.codeAt base slice ⊢ X86.codeAt (base + 107#64) [0x41#8, 0xc6#8, 0x40#8, 0x18#8, 0x01#8] :=
                  codeAt_atom_noReloc_eq (off := 107) (len := 5) hreal (by decide) (by decide) (by decide)
                have hc112 : X86.codeAt base slice ⊢ X86.codeAt (base + 112#64) [0xeb#8, 0x9e#8] :=
                  codeAt_atom_noReloc_eq (off := 112) (len := 2) hreal (by decide) (by decide) (by decide)
                have hs96 := step_mov_mem8_imm (cfg := cfg) (pc := base + 96#64) (disp := 24#64) (imm := 1#64)
                  (bs := [0xc6#8, 0x41#8, 0x18#8, 0x01#8]) (base := .rcx) (rb := rb8) (bOld := 0#8)
                  (hext _) (by decide) (by decide) (by decide)
                rw [show rb8.readReg64 .rcx = p from by dsimp only [rb8]; rw [readReg64_mk_flags, hrcx7],
                    show (1#64 : BitVec 64).truncate 8 = 1#8 from rfl] at hs96
                refine step_seq hc96 hs96 (by sep_perm) ?_; rw [bv64_add_ofNat]
                have hs100 := step_cmp_rr_clean (cfg := cfg) (pc := base + 100#64)
                  (bs := [0x48#8, 0x39#8, 0xf8#8]) (a := .rax) (b := .rdi) (rb := rb8)
                  (va := gp) (vb := rootPtr) (hext _) (by decide) (by decide) (by decide)
                  (by dsimp only [rb8]; rw [readReg64_mk_flags, hrax7])
                  (by dsimp only [rb8]; rw [readReg64_mk_flags, hreg7_c .rdi (by decide) (by decide) (by decide) (by decide), hrdi])
                refine step_seq hc100 hs100 (by sep_perm) ?_; rw [bv64_add_ofNat]
                let rb9 := { rb8 with rflags := (computeSub .Q64 gp rootPtr false rb8.rflags.df).2 }
                have hs103 := step_setcc_m8_clean (cfg := cfg) (pc := base + 103#64) (disp := 24#64)
                  (bs := [0x0f#8, 0x94#8, 0x40#8, 0x18#8]) (cc := .e) (base := .rax) (rb := rb9)
                  (vb := gp) (bOld := 1#8) (hext _) (by decide) (by decide) (by decide)
                  (by dsimp only [rb9, rb8]; rw [readReg64_mk_flags, readReg64_mk_flags, hrax7])
                rw [show evalCond .e rb9.rflags = decide (gp = rootPtr) from evalCond_e_sub64 gp rootPtr rb8.rflags.df] at hs103
                refine step_seq hc103 hs103 (by sep_perm) ?_; rw [bv64_add_ofNat]
                have hs107 := step_mov_mem8_imm (cfg := cfg) (pc := base + 107#64) (disp := 24#64) (imm := 1#64)
                  (bs := [0x41#8, 0xc6#8, 0x40#8, 0x18#8, 0x01#8]) (base := .r8) (rb := rb9) (bOld := 0#8)
                  (hext _) (by decide) (by decide) (by decide)
                rw [show rb9.readReg64 .r8 = un from by dsimp only [rb9, rb8]; rw [readReg64_mk_flags, readReg64_mk_flags, hr8_7],
                    show (1#64 : BitVec 64).truncate 8 = 1#8 from rfl] at hs107
                refine step_seq hc107 hs107 (by sep_perm) ?_; rw [bv64_add_ofNat]
                refine step_seq hc112 (step_jmp_rel (cfg := cfg) (pc := base + 112#64) (disp := 0xffffffffffffff9e#64)
                  (bs := [0xeb#8, 0x9e#8]) (rb := rb9) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
                have hpc16 : base + 112#64 + BitVec.ofNat 64 [0xeb#8, 0x9e#8].length + 0xffffffffffffff9e#64 = base + 16#64 := by
                  change base + 112#64 + 2#64 + 0xffffffffffffff9e#64 = base + 16#64; bv_omega
                rw [hpc16]
                let pSub : RbPtrTree α := .node p true pd (if xIsLeft then xNode else psib) (if xIsLeft then psib else xNode)
                let uSub : RbPtrTree α := .node un true ud ul ur
                have hpSubCwf : pSub.ColorWf := by
                  cases xIsLeft <;> exact ⟨by simp, by assumption, by assumption⟩
                have hpSubBh : pSub.blackHeight? = some (bh + 1) := by
                  cases xIsLeft <;> simp [pSub, RbPtrTree.blackHeight?, hxBh, hpsibBh']
                have huSubCwf : uSub.ColorWf := ⟨by simp, hgpSibCwf.2.1, hgpSibCwf.2.2⟩
                have huSubBh : uSub.blackHeight? = some (bh + 1) := by
                  have huBh' : (RbPtrTree.node un false ud ul ur).blackHeight? = some bh := huBh
                  have ⟨h', hul, hur, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv huBh'
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
                  simp [uSub, RbPtrTree.blackHeight?, hul, hur]
                have hrootB : ∀ b, (rbPlugZipper rest (.node gp b gpd pSub uSub)).rootPtr = rootPtr := fun b => by
                  simp [rootPtr, rbPlugZipper_rootPtr, rbZipperRootPtr, RbPtrStep.nodePtr]
                have hentB : ∀ b, (rbPlugZipper rest (.node gp b gpd pSub uSub)).toEntries = refTree.toEntries := fun b => by
                  rw [rb_recolor_entries_left]
                  cases xIsLeft <;> simpa [hsEq, pSub, uSub, xNode, rbPlugZipper, RbPtrStep.plug] using hent
                have hallNeB : ∀ b, (rbPlugZipper rest (.node gp b gpd pSub uSub)).AllPtrsNe endNode := fun b =>
                  RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hentB b, ← hent]) hallNe
                have hreg9_c : ∀ r, r ≠ .r8 → r ≠ .rcx → r ≠ .rax → r ≠ .rdx → rb9.readReg64 r = rbCur.readReg64 r :=
                  fun r h0 h1 h2 h3 => by dsimp only [rb9, rb8]; rw [readReg64_mk_flags, readReg64_mk_flags, hreg7_c r h0 h1 h2 h3]
                refine X86.Reaches.mono_pre
                  (by cases xIsLeft <;>
                        (dsimp only [pSub, uSub, pL, pR, xNode, RbPtrTreeOwn, RbNodeFieldsOwn,
                           RbPtrTree.rootPtr, rbZipperPar, RbPtrStep.nodePtr];
                         simp only [↓reduceIte, Bool.false_eq_true];
                         dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr];
                         exact X86.Entails.trans (by sep_perm : _ ⊢ (_ ∗ ⌜RbNodeAddrWf un⌝))
                           (X86.sepConj_elim_left _ _)))
                  (hrecolorJump gp gpd pSub uSub rb9
                    (by rw [hreg9_c .rdi (by decide) (by decide) (by decide) (by decide), hrdi])
                    (by dsimp only [rb9, rb8]; rw [readReg64_mk_flags, readReg64_mk_flags, hrax7])
                    (by rw [hreg9_c .rsp (by decide) (by decide) (by decide) (by decide), hrsp])
                    (by dsimp only [rb9, rb8]; rw [computeSub_df, computeSub_df, hdf7'])
                    (by rw [hreg9_c .rbx (by decide) (by decide) (by decide) (by decide), hrbx])
                    (by rw [hreg9_c .rbp (by decide) (by decide) (by decide) (by decide), hrbp])
                    (by rw [hreg9_c .r12 (by decide) (by decide) (by decide) (by decide), hr12])
                    (by rw [hreg9_c .r13 (by decide) (by decide) (by decide) (by decide), hr13])
                    (by rw [hreg9_c .r14 (by decide) (by decide) (by decide) (by decide), hr14])
                    (by rw [hreg9_c .r15 (by decide) (by decide) (by decide) (by decide), hr15])
                    rfl rfl hpSubCwf huSubCwf hpSubBh huSubBh hrootB hentB hallNeB)
          cases s with
          | left p pb pd psib =>
            simp only [RbPtrStep.isBlack] at hpFalse; subst hpFalse
            exact X86.Reaches.mono_pre (by dsimp only [RbPtrStep.nodePtr]; sep_perm) (hstepP p pd psib true rfl)
          | right p pb pd psib =>
            simp only [RbPtrStep.isBlack] at hpFalse; subst hpFalse
            exact X86.Reaches.mono_pre (by dsimp only [RbPtrStep.nodePtr]; sep_perm) (hstepP p pd psib false rfl)
        | right gp gpb gpd u =>
          simp only [RbPtrStep.isBlack] at hgpB; subst hgpB
          -- `p = s.nodePtr` is RIGHT child of `gp`, so `[gp] = u.rootPtr ≠ p`!
          have hstepP : ∀ (p : BitVec 64) (pd : α) (psib : RbPtrTree α) (xIsLeft : Bool),
              s = (if xIsLeft then .left p false pd psib else .right p false pd psib) →
              X86.Reaches cfg (base + 28#64)
                (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
                  X86.ptsToU64 (xPtr + 16#64) .full p ∗ X86.ptsToU64 xPtr .full xl.rootPtr ∗
                  X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗ X86.ptsToU8 (xPtr + 24#64) .full 0#8 ∗
                  RbNodePay pay xPtr xData ∗ RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr ∗
                  X86.ptsToU64 endNode .full rootPtr ∗
                  RbPtrZipperOwn pay endNode xPtr (s :: .right gp true gpd u :: rest) ∗
                  X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap)
                (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                  X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                  X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
            intro p pd psib xIsLeft hsEq
            have hsNode : s.nodePtr = p := by cases xIsLeft <;> simp [hsEq, RbPtrStep.nodePtr]
            have hrcx1 : rb1.readReg64 .rcx = p := by dsimp only [rb1]; rw [readReg64_writeReg64_eq, hsNode]
            have hreg1 : ∀ r, r ≠ .rcx → rb1.readReg64 r = rbCur.readReg64 r := fun r h1 => by
              dsimp only [rb1]; rw [readReg64_writeReg64_ne _ h1.symm]
            have hpsibB' : psib.isBlackRoot = true := by cases xIsLeft <;> simpa [hsEq, RbPtrStep.sib] using hpsibB
            have hpsibCwf' : psib.ColorWf := by cases xIsLeft <;> simpa [hsEq, RbPtrStep.sib] using hpsibCwf
            have hpsibBh' : psib.blackHeight? = some bh := by cases xIsLeft <;> simpa [hsEq, RbPtrStep.sib] using hpsibBh
            let pL : BitVec 64 := if xIsLeft then xPtr else psib.rootPtr
            let pR : BitVec 64 := if xIsLeft then psib.rootPtr else xPtr
            have hpeP : RbPtrStepOwn pay gp xPtr s ⊢
                X86.ptsToU64 p .full pL ∗ X86.ptsToU64 (p + 8#64) .full pR ∗
                X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
                RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib := by
              cases xIsLeft <;> simp only [hsEq, pL, pR, ↓reduceIte, Bool.false_eq_true, RbPtrStepOwn, RbNodeFieldsOwn] <;> sep_perm
            refine X86.Reaches.mono_pre
              (X86.Entails.trans (by
                dsimp only [RbPtrZipperOwn, rbZipperPar]
                rw [hsNode]
                dsimp only [RbPtrStepOwn, RbNodeFieldsOwn]
                sep_perm : _ ⊢ (RbPtrStepOwn pay gp xPtr s ∗ _))
                (X86.Entails.trans (X86.sepConj_mono_left _ hpeP) (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)))) ?_
            have hneU : p ≠ u.rootPtr →
                X86.Reaches cfg (base + 28#64)
                  (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
                    X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                    X86.ptsToU64 endNode .full rootPtr ∗ RbPtrZipperOwn pay endNode gp rest ∗
                    X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
                    X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
                    X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
                    X86.ptsToU64 p .full pL ∗ X86.ptsToU64 (p + 8#64) .full pR ∗
                    X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
                    RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗
                    X86.ptsToU64 xPtr .full xl.rootPtr ∗ X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗
                    X86.ptsToU64 (xPtr + 16#64) .full p ∗ X86.ptsToU8 (xPtr + 24#64) .full 0#8 ∗
                    RbNodePay pay xPtr xData ∗ RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)
                  (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                    X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                    X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
              intro hne
              have hs28 := step_cmp_m8_0_clean (cfg := cfg) (pc := base + 28#64) (disp := 24#64)
                (bs := [0x80#8, 0x79#8, 0x18#8, 0x00#8]) (base := .rcx) (rb := rb1) (q := .full)
                (vb := p) (b := 0#8) (hext _) (by decide) (by decide) (by decide) hrcx1
              refine step_seq hc28 hs28 (by sep_perm) ?_; rw [bv64_add_ofNat]
              let rb2 := { rb1 with rflags := (computeSub .B8 ((0#8 : BitVec 8).zeroExtend 64) 0#64 false rb1.rflags.df).2 }
              have hs32 := step_jcc_rel (cfg := cfg) (pc := base + 32#64) (disp := 0xffffffffffffffe7#64)
                (bs := [0x75#8, 0xe7#8]) (cc := .ne) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
              rw [show evalCond .ne rb2.rflags = false from evalCond_ne_colorByte false rb1.rflags.df] at hs32
              refine step_seq hc32 hs32 (by sep_perm) ?_
              simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
              have hs34 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 34#64) (disp := 16#64) (v := gp)
                (bs := [0x48#8, 0x8b#8, 0x41#8, 0x10#8]) (dst := .rax) (base := .rcx) (rb := rb2) (q := .full)
                (hext _) (by decide) (by decide) (by decide)
              rw [show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1]] at hs34
              refine step_seq hc34 hs34 (by sep_perm) ?_; rw [bv64_add_ofNat]
              let rb3 := rb2.writeReg64 .rax gp
              have hs38 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 38#64) (disp := 0#64) (v := u.rootPtr)
                (bs := [0x48#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rb3) (q := .full)
                (hext _) (by decide) (by decide) (by decide)
              rw [show rb3.readReg64 .rax = gp from readReg64_writeReg64_eq _ _ _, BitVec.add_zero] at hs38
              refine step_seq hc38 hs38 (by sep_perm) ?_; rw [bv64_add_ofNat]
              let rb4 := rb3.writeReg64 .rdx u.rootPtr
              have hrcx4 : rb4.readReg64 .rcx = p := by
                dsimp only [rb4, rb3, rb2]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, hrcx1]
              have hrdx4 : rb4.readReg64 .rdx = u.rootPtr := readReg64_writeReg64_eq _ _ _
              have hrax4 : rb4.readReg64 .rax = gp := by
                dsimp only [rb4, rb3]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
              have hs41 := step_cmp_rr_clean (cfg := cfg) (pc := base + 41#64)
                (bs := [0x48#8, 0x39#8, 0xd1#8]) (a := .rcx) (b := .rdx) (rb := rb4)
                (va := p) (vb := u.rootPtr) (hext _) (by decide) (by decide) (by decide) hrcx4 hrdx4
              refine step_seq hc41 hs41 (by sep_perm) ?_; rw [bv64_add_ofNat]
              let rb5 := { rb4 with rflags := (computeSub .Q64 p u.rootPtr false rb4.rflags.df).2 }
              have hs44 := step_jcc_rel (cfg := cfg) (pc := base + 44#64) (disp := 34#64)
                (bs := [0x74#8, 0x22#8]) (cc := .e) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
              rw [show evalCond .e rb5.rflags = false from by rw [evalCond_e_sub64 p u.rootPtr rb4.rflags.df]; simp [hne]] at hs44
              refine step_seq hc44 hs44 (by sep_perm) ?_
              simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
              have hreg5_c : ∀ r, r ≠ .rcx → r ≠ .rax → r ≠ .rdx → rb5.readReg64 r = rbCur.readReg64 r := fun r h1 h2 h3 => by
                dsimp only [rb5, rb4, rb3, rb2]
                rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h3.symm, readReg64_writeReg64_ne _ h2.symm,
                    readReg64_mk_flags, hreg1 r h1]
              have hdf5 : rb5.rflags.df = rb.rflags.df := by
                dsimp only [rb5, rb4, rb3, rb2, rb1]
                rw [computeSub_df, rflags_writeReg64, rflags_writeReg64, computeSub_df, rflags_writeReg64, hdf]
              -- 0x2e: test rdx, rdx; 0x31: je 0x72
              have hc46 : X86.codeAt base slice ⊢ X86.codeAt (base + 46#64) [0x48#8, 0x85#8, 0xd2#8] :=
                codeAt_atom_noReloc_eq (off := 46) (len := 3) hreal (by decide) (by decide) (by decide)
              have hc49 : X86.codeAt base slice ⊢ X86.codeAt (base + 49#64) [0x74#8, 0x3f#8] :=
                codeAt_atom_noReloc_eq (off := 49) (len := 2) hreal (by decide) (by decide) (by decide)
              refine step_seq_af hc46 (step_test_reg64_self (cfg := cfg) (pc := base + 46#64) (r := .rdx)
                (bs := [0x48#8, 0x85#8, 0xd2#8]) (rb := rb5) (hext _) (by decide) (by decide) (by decide))
                (by sep_perm) fun rb6 hag6 => ?_
              rw [bv64_add_ofNat]
              obtain ⟨hregs6, _, _, hdf6, hzf6, _, _, _⟩ := agreeExcept_af_all hag6
              have hreg6 : ∀ r, rb6.readReg64 r = rb5.readReg64 r := fun r => congrArg (fun f => f.get r) hregs6
              have hreg6_c : ∀ r, r ≠ .rcx → r ≠ .rax → r ≠ .rdx → rb6.readReg64 r = rbCur.readReg64 r :=
                fun r h1 h2 h3 => by rw [hreg6 r]; exact hreg5_c r h1 h2 h3
              have hrax6 : rb6.readReg64 .rax = gp := by rw [hreg6 .rax]; dsimp only [rb5]; rw [readReg64_mk_flags, hrax4]
              have hrcx6 : rb6.readReg64 .rcx = p := by rw [hreg6 .rcx]; dsimp only [rb5]; rw [readReg64_mk_flags, hrcx4]
              have hrdx6 : rb6.readReg64 .rdx = u.rootPtr := by rw [hreg6 .rdx]; dsimp only [rb5]; rw [readReg64_mk_flags, hrdx4]
              have hdf6' : rb6.rflags.df = rb.rflags.df := by rw [hdf6, computeLogicFlags_df, hdf5]
              have hzf6' : evalCond .e rb6.rflags = decide (u.rootPtr = 0#64) := by
                change rb6.rflags.zf = decide (u.rootPtr = 0#64)
                rw [hzf6, show rb5.readReg64 .rdx = u.rootPtr from by dsimp only [rb5]; rw [readReg64_mk_flags, hrdx4]]
                exact evalCond_e_logic64 u.rootPtr rb5.rflags.df
              have hs49 := step_jcc_rel (cfg := cfg) (pc := base + 49#64) (disp := 63#64)
                (bs := [0x74#8, 0x3f#8]) (cc := .e) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
              rw [hzf6'] at hs49
              refine step_seq hc49 hs49 (by sep_perm) ?_
              -- Shared right-side uncle-black handler at `0x72 = base + 114`
              have hUBlackR : ∀ (rbU : X86Regs),
                  u.isBlackRoot = true →
                  rbU.readReg64 .rax = gp → rbU.readReg64 .rcx = p →
                  rbU.readReg64 .rsi = xPtr → rbU.readReg64 .rsp = rb.readReg64 .rsp →
                  rbU.rflags.df = rb.rflags.df →
                  rbU.readReg64 .rbx = rb.readReg64 .rbx → rbU.readReg64 .rbp = rb.readReg64 .rbp →
                  rbU.readReg64 .r12 = rb.readReg64 .r12 → rbU.readReg64 .r13 = rb.readReg64 .r13 →
                  rbU.readReg64 .r14 = rb.readReg64 .r14 → rbU.readReg64 .r15 = rb.readReg64 .r15 →
                  X86.Reaches cfg (base + 114#64)
                    (X86.codeAt base slice ∗ X86.regsOwn rbU ∗
                      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                      X86.ptsToU64 endNode .full rootPtr ∗ RbPtrZipperOwn pay endNode gp rest ∗
                      X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
                      X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
                      X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
                      X86.ptsToU64 p .full pL ∗ X86.ptsToU64 (p + 8#64) .full pR ∗
                      X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
                      RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗
                      X86.ptsToU64 xPtr .full xl.rootPtr ∗ X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗
                      X86.ptsToU64 (xPtr + 16#64) .full p ∗ X86.ptsToU8 (xPtr + 24#64) .full 0#8 ∗
                      RbNodePay pay xPtr xData ∗ RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)
                    (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                      X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                      X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
                intro rbU huB hraxU hrcxU hrsiU hrspU hdfU hrbxU hrbpU hr12U hr13U hr14U hr15U
                have hc114 : X86.codeAt base slice ⊢ X86.codeAt (base + 114#64) [0x48#8, 0x8b#8, 0x11#8] :=
                  codeAt_atom_noReloc_eq (off := 114) (len := 3) hreal (by decide) (by decide) (by decide)
                have hc117 : X86.codeAt base slice ⊢ X86.codeAt (base + 117#64) [0x48#8, 0x39#8, 0xd6#8] :=
                  codeAt_atom_noReloc_eq (off := 117) (len := 3) hreal (by decide) (by decide) (by decide)
                have hc120 : X86.codeAt base slice ⊢ X86.codeAt (base + 120#64) [0x74#8, 0x34#8] :=
                  codeAt_atom_noReloc_eq (off := 120) (len := 2) hreal (by decide) (by decide) (by decide)
                have hc122 : X86.codeAt base slice ⊢ X86.codeAt (base + 122#64) [0x48#8, 0x89#8, 0xca#8] :=
                  codeAt_atom_noReloc_eq (off := 122) (len := 3) hreal (by decide) (by decide) (by decide)
                have hc125 : X86.codeAt base slice ⊢ X86.codeAt (base + 125#64) [0xe9#8, 0xaf#8, 0x00#8, 0x00#8, 0x00#8] :=
                  codeAt_atom_noReloc_eq (off := 125) (len := 5) hreal (by decide) (by decide) (by decide)
                have hs114 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 114#64) (disp := 0#64) (v := pL)
                  (bs := [0x48#8, 0x8b#8, 0x11#8]) (dst := .rdx) (base := .rcx) (rb := rbU) (q := .full)
                  (hext _) (by decide) (by decide) (by decide)
                rw [hrcxU, BitVec.add_zero] at hs114
                refine step_seq hc114 hs114 (by sep_perm) ?_; rw [bv64_add_ofNat]
                let rbU1 := rbU.writeReg64 .rdx pL
                have hregU1 : ∀ r, r ≠ .rdx → rbU1.readReg64 r = rbU.readReg64 r := fun r h1 => by
                  dsimp only [rbU1]; rw [readReg64_writeReg64_ne _ h1.symm]
                cases xIsLeft with
                | true =>
                  -- RL case: `pL = xPtr`, `cmp rsi, rdx` is equal -> `je 0xae` (`bal_rl_rot`)!
                  dsimp only [pL, pR] at *
                  have hs117 := step_cmp_rr_clean (cfg := cfg) (pc := base + 117#64)
                    (bs := [0x48#8, 0x39#8, 0xd6#8]) (a := .rsi) (b := .rdx) (rb := rbU1)
                    (va := xPtr) (vb := xPtr) (hext _) (by decide) (by decide) (by decide)
                    (by rw [hregU1 .rsi (by decide), hrsiU]) (readReg64_writeReg64_eq _ _ _)
                  refine step_seq hc117 hs117 (by sep_perm) ?_; rw [bv64_add_ofNat]
                  let rbU2 := { rbU1 with rflags := (computeSub .Q64 xPtr xPtr false rbU1.rflags.df).2 }
                  have hs120 := step_jcc_rel (cfg := cfg) (pc := base + 120#64) (disp := 52#64)
                    (bs := [0x74#8, 0x34#8]) (cc := .e) (rb := rbU2) (hext _) (by decide) (by decide) (by decide)
                  rw [show evalCond .e rbU2.rflags = true from by rw [evalCond_e_sub64 xPtr xPtr rbU1.rflags.df]; simp] at hs120
                  refine step_seq hc120 hs120 (by sep_perm) ?_
                  simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
                  have h174 : (120 + ([0x74#8, 0x34#8].length + 52)) = 174 := rfl
                  rw [h174]
                  have hent' : (rbPlugZipper rest (.node xPtr true xData (.node gp false gpd u xl) (.node p false pd xr psib))).toEntries = refTree.toEntries := by
                    rw [rb_rot_entries_rl]; simpa [hsEq, rbPlugZipper, RbPtrStep.plug, xNode] using hent
                  have hallNe' : (rbPlugZipper rest (.node xPtr true xData (.node gp false gpd u xl) (.node p false pd xr psib))).AllPtrsNe endNode :=
                    RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
                  have hnewCwf : (RbPtrTree.node xPtr true xData (.node gp false gpd u xl) (.node p false pd xr psib)).ColorWf :=
                    ⟨by simp, ⟨by simp [huB, hxlB], hgpSibCwf, hxlCwf⟩, ⟨by simp [hxrB, hpsibB'], hxrCwf, hpsibCwf'⟩⟩
                  have hnewBh : (RbPtrTree.node xPtr true xData (.node gp false gpd u xl) (.node p false pd xr psib)).blackHeight? = some (bh + 1) := by
                    simp [RbPtrTree.blackHeight?, show u.blackHeight? = some bh from huBh, hxlBh, hxrBh, hpsibBh']
                  refine X86.Reaches.mono_pre
                    (by dsimp only [rootPtr, xNode, rbPlugZipper, RbPtrStep.plug]; simp only [hsEq]; sep_perm)
                    (bal_rl_rot (rb := rb) (rbMid := rbU2) (refTree := refTree) hext hreal
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .rax (by decide), hraxU])
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .rcx (by decide), hrcxU])
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]; rfl)
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .rsp (by decide), hrspU])
                      (by dsimp only [rbU2, rbU1]; rw [computeSub_df, rflags_writeReg64, hdfU])
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .rbx (by decide), hrbxU])
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .rbp (by decide), hrbpU])
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .r12 (by decide), hr12U])
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .r13 (by decide), hr13U])
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .r14 (by decide), hr14U])
                      (by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .r15 (by decide), hr15U])
                      hnewCwf hnewBh hrestCwf hrestBh hent' hallNe')
                | false =>
                  -- RR case: `pL = psib.rootPtr ≠ xPtr` -> `0x7a: mov rdx, rcx; 0x7d: jmp 0x131` (`bal_left_rot_finish`)!
                  dsimp only [pL, pR] at *
                  have hrrSub : xPtr ≠ psib.rootPtr →
                      X86.Reaches cfg (base + 117#64)
                        (X86.codeAt base slice ∗ X86.regsOwn rbU1 ∗
                          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                          X86.ptsToU64 endNode .full rootPtr ∗ RbPtrZipperOwn pay endNode gp rest ∗
                          X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
                          X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
                          X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
                          X86.ptsToU64 p .full psib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full xPtr ∗
                          X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
                          RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗
                          X86.ptsToU64 xPtr .full xl.rootPtr ∗ X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗
                          X86.ptsToU64 (xPtr + 16#64) .full p ∗ X86.ptsToU8 (xPtr + 24#64) .full 0#8 ∗
                          RbNodePay pay xPtr xData ∗ RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr)
                        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
                    intro hneSib
                    have hs117 := step_cmp_rr_clean (cfg := cfg) (pc := base + 117#64)
                      (bs := [0x48#8, 0x39#8, 0xd6#8]) (a := .rsi) (b := .rdx) (rb := rbU1)
                      (va := xPtr) (vb := psib.rootPtr) (hext _) (by decide) (by decide) (by decide)
                      (by rw [hregU1 .rsi (by decide), hrsiU]) (readReg64_writeReg64_eq _ _ _)
                    refine step_seq hc117 hs117 (by sep_perm) ?_; rw [bv64_add_ofNat]
                    let rbU2 := { rbU1 with rflags := (computeSub .Q64 xPtr psib.rootPtr false rbU1.rflags.df).2 }
                    have hs120 := step_jcc_rel (cfg := cfg) (pc := base + 120#64) (disp := 52#64)
                      (bs := [0x74#8, 0x34#8]) (cc := .e) (rb := rbU2) (hext _) (by decide) (by decide) (by decide)
                    rw [show evalCond .e rbU2.rflags = false from by
                      rw [evalCond_e_sub64 xPtr psib.rootPtr rbU1.rflags.df]; simp [hneSib]] at hs120
                    refine step_seq hc120 hs120 (by sep_perm) ?_
                    simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
                    have hs122 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 122#64)
                      (bs := [0x48#8, 0x89#8, 0xca#8]) (dst := .rdx) (src := .rcx) (rb := rbU2)
                      (hext _) (by decide) (by decide) (by decide)
                    rw [show rbU2.readReg64 .rcx = p from by dsimp only [rbU2]; rw [readReg64_mk_flags, hregU1 .rcx (by decide), hrcxU]] at hs122
                    refine step_seq hc122 hs122 (by sep_perm) ?_; rw [bv64_add_ofNat]
                    let rbU3 := rbU2.writeReg64 .rdx p
                    refine step_seq hc125 (step_jmp_rel (cfg := cfg) (pc := base + 125#64) (disp := 175#64)
                      (bs := [0xe9#8, 0xaf#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbU3) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
                    rw [bv64_add_ofNat, bv64_add_ofNat]
                    have h305 : (125 + ([0xe9#8, 0xaf#8, 0x00#8, 0x00#8, 0x00#8].length + 175)) = 305 := rfl
                    rw [h305]
                    have hregU3 : ∀ r, r ≠ .rdx → rbU3.readReg64 r = rbU.readReg64 r := fun r h1 => by
                      dsimp only [rbU3, rbU2]; rw [readReg64_writeReg64_ne _ h1.symm, readReg64_mk_flags, hregU1 r h1]
                    have hent' : (rbPlugZipper rest (.node p true pd (.node gp false gpd u psib) xNode)).toEntries = refTree.toEntries := by
                      rw [rb_rot_entries_rr]; simpa [hsEq, rbPlugZipper, RbPtrStep.plug, xNode] using hent
                    have hallNe' : (rbPlugZipper rest (.node p true pd (.node gp false gpd u psib) xNode)).AllPtrsNe endNode :=
                      RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hent', ← hent]) hallNe
                    have hnewCwf : (RbPtrTree.node p true pd (.node gp false gpd u psib) xNode).ColorWf :=
                      ⟨by simp, ⟨by simp [huB, hpsibB'], hgpSibCwf, hpsibCwf'⟩, hxCwf⟩
                    have hnewBh : (RbPtrTree.node p true pd (.node gp false gpd u psib) xNode).blackHeight? = some (bh + 1) := by
                      simp [RbPtrTree.blackHeight?, show u.blackHeight? = some bh from huBh, hpsibBh', hxBh]
                    refine X86.Reaches.mono_pre
                      (by dsimp only [rootPtr, xNode, RbPtrTreeOwn, RbNodeFieldsOwn, rbPlugZipper, RbPtrStep.plug, RbPtrTree.rootPtr]
                          simp only [hsEq]; sep_perm)
                      (bal_left_rot_finish (rb := rb) (rbMid := rbU3) (plT := psib) (prT := xNode) (refTree := refTree)
                        hext hreal (readReg64_writeReg64_eq _ _ _)
                        (by rw [hregU3 .rax (by decide), hraxU])
                        (by rw [hregU3 .rsp (by decide), hrspU])
                        (by dsimp only [rbU3, rbU2, rbU1]; rw [rflags_writeReg64, computeSub_df, rflags_writeReg64, hdfU])
                        (by rw [hregU3 .rbx (by decide), hrbxU]) (by rw [hregU3 .rbp (by decide), hrbpU])
                        (by rw [hregU3 .r12 (by decide), hr12U]) (by rw [hregU3 .r13 (by decide), hr13U])
                        (by rw [hregU3 .r14 (by decide), hr14U]) (by rw [hregU3 .r15 (by decide), hr15U])
                        hnewCwf hnewBh hrestCwf hrestBh hent' hallNe')
                  cases psib with
                  | empty =>
                    refine X86.Reaches.mono_pre
                      (X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay xPtr xData ∗ _))
                        (X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup)
                          (by sep_perm : _ ⊢ (⌜RbNodeAddrWf xPtr⌝ ∗ _)))) ?_
                    refine X86.reaches_pure_elim fun hwf => X86.Reaches.mono_pre (by sep_perm) (hrrSub hwf.1)
                  | node sp sb sd sl sr =>
                    refine X86.Reaches.mono_pre
                      (P' := X86.ptsToU64 xPtr .full xl.rootPtr ∗ X86.ptsToU64 sp .full sl.rootPtr ∗ _)
                      (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
                    refine reaches_ptsToU64_ne fun hne =>
                      X86.Reaches.mono_pre
                        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
                        (hrrSub hne)
              -- Case split on right-side uncle `u`
              cases u with
              | empty =>
                simp only [RbPtrTree.rootPtr, decide_true, ↓reduceIte]
                rw [bv64_add_ofNat, bv64_add_ofNat]
                have h114 : (49 + ([0x74#8, 0x3f#8].length + 63)) = 114 := rfl
                rw [h114]
                refine X86.Reaches.mono_pre (by dsimp only [RbPtrTree.rootPtr]; sep_perm)
                  (hUBlackR rb6 rfl hrax6 hrcx6
                    (by rw [hreg6_c .rsi (by decide) (by decide) (by decide), hrsi])
                    (by rw [hreg6_c .rsp (by decide) (by decide) (by decide), hrsp]) hdf6'
                    (by rw [hreg6_c .rbx (by decide) (by decide) (by decide), hrbx])
                    (by rw [hreg6_c .rbp (by decide) (by decide) (by decide), hrbp])
                    (by rw [hreg6_c .r12 (by decide) (by decide) (by decide), hr12])
                    (by rw [hreg6_c .r13 (by decide) (by decide) (by decide), hr13])
                    (by rw [hreg6_c .r14 (by decide) (by decide) (by decide), hr14])
                    (by rw [hreg6_c .r15 (by decide) (by decide) (by decide), hr15]))
              | node un ub ud ul ur =>
                refine X86.Reaches.mono_pre
                  (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay gp (.node un ub ud ul ur) ∗ _))
                    (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup)
                      (by sep_perm : _ ⊢ (⌜RbNodeAddrWf un⌝ ∗ (X86.codeAt base slice ∗ _))))) ?_
                refine X86.reaches_pure_elim fun hunWf => ?_
                have hunNe : un ≠ 0#64 := hunWf.1
                simp only [RbPtrTree.rootPtr, hunNe, decide_false, Bool.false_eq_true, ↓reduceIte]
                rw [bv64_add_ofNat]
                have hc51 : X86.codeAt base slice ⊢ X86.codeAt (base + 51#64) [0x80#8, 0x7a#8, 0x18#8, 0x00#8] :=
                  codeAt_atom_noReloc_eq (off := 51) (len := 4) hreal (by decide) (by decide) (by decide)
                have hc55 : X86.codeAt base slice ⊢ X86.codeAt (base + 55#64) [0x75#8, 0x39#8] :=
                  codeAt_atom_noReloc_eq (off := 55) (len := 2) hreal (by decide) (by decide) (by decide)
                have hs51 := step_cmp_m8_0_clean (cfg := cfg) (pc := base + 51#64) (disp := 24#64)
                  (bs := [0x80#8, 0x7a#8, 0x18#8, 0x00#8]) (base := .rdx) (rb := rb6) (q := .full)
                  (vb := un) (b := if ub then 1#8 else 0#8) (hext _) (by decide) (by decide) (by decide) hrdx6
                refine X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) ?_
                refine step_seq hc51 hs51 (by sep_perm) ?_; rw [bv64_add_ofNat]
                let rb7 := { rb6 with rflags := (computeSub .B8 ((if ub then 1#8 else 0#8).zeroExtend 64) 0#64 false rb6.rflags.df).2 }
                have hs55 := step_jcc_rel (cfg := cfg) (pc := base + 55#64) (disp := 57#64)
                  (bs := [0x75#8, 0x39#8]) (cc := .ne) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
                rw [show evalCond .ne rb7.rflags = ub from evalCond_ne_colorByte ub rb6.rflags.df] at hs55
                refine step_seq hc55 hs55 (by sep_perm) ?_
                cases ub with
                | true =>
                  simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
                  have h114 : (55 + ([0x75#8, 0x39#8].length + 57)) = 114 := rfl
                  rw [h114]
                  refine X86.Reaches.mono_pre
                    (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
                    (hUBlackR rb7 rfl
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hrax6])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hrcx6])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .rsi (by decide) (by decide) (by decide), hrsi])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .rsp (by decide) (by decide) (by decide), hrsp])
                      (by dsimp only [rb7]; rw [computeSub_df, hdf6'])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .rbx (by decide) (by decide) (by decide), hrbx])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .rbp (by decide) (by decide) (by decide), hrbp])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .r12 (by decide) (by decide) (by decide), hr12])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .r13 (by decide) (by decide) (by decide), hr13])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .r14 (by decide) (by decide) (by decide), hr14])
                      (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .r15 (by decide) (by decide) (by decide), hr15]))
                | false =>
                  -- Uncle RED! `0x39: movb $1, [rcx+24]; 0x3d: cmp rdi, rax; 0x40: sete [rax+24]; 0x44: movb $1, [rdx+24]; 0x48: jmp 0x10`
                  simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
                  have hc57 : X86.codeAt base slice ⊢ X86.codeAt (base + 57#64) [0xc6#8, 0x41#8, 0x18#8, 0x01#8] :=
                    codeAt_atom_noReloc_eq (off := 57) (len := 4) hreal (by decide) (by decide) (by decide)
                  have hc61 : X86.codeAt base slice ⊢ X86.codeAt (base + 61#64) [0x48#8, 0x39#8, 0xf8#8] :=
                    codeAt_atom_noReloc_eq (off := 61) (len := 3) hreal (by decide) (by decide) (by decide)
                  have hc64 : X86.codeAt base slice ⊢ X86.codeAt (base + 64#64) [0x0f#8, 0x94#8, 0x40#8, 0x18#8] :=
                    codeAt_atom_noReloc_eq (off := 64) (len := 4) hreal (by decide) (by decide) (by decide)
                  have hc68 : X86.codeAt base slice ⊢ X86.codeAt (base + 68#64) [0xc6#8, 0x42#8, 0x18#8, 0x01#8] :=
                    codeAt_atom_noReloc_eq (off := 68) (len := 4) hreal (by decide) (by decide) (by decide)
                  have hc72 : X86.codeAt base slice ⊢ X86.codeAt (base + 72#64) [0xeb#8, 0xc6#8] :=
                    codeAt_atom_noReloc_eq (off := 72) (len := 2) hreal (by decide) (by decide) (by decide)
                  have hs57 := step_mov_mem8_imm (cfg := cfg) (pc := base + 57#64) (disp := 24#64) (imm := 1#64)
                    (bs := [0xc6#8, 0x41#8, 0x18#8, 0x01#8]) (base := .rcx) (rb := rb7) (bOld := 0#8)
                    (hext _) (by decide) (by decide) (by decide)
                  rw [show rb7.readReg64 .rcx = p from by dsimp only [rb7]; rw [readReg64_mk_flags, hrcx6],
                      show (1#64 : BitVec 64).truncate 8 = 1#8 from rfl] at hs57
                  refine step_seq hc57 hs57 (by sep_perm) ?_; rw [bv64_add_ofNat]
                  have hs61 := step_cmp_rr_clean (cfg := cfg) (pc := base + 61#64)
                    (bs := [0x48#8, 0x39#8, 0xf8#8]) (a := .rax) (b := .rdi) (rb := rb7)
                    (va := gp) (vb := rootPtr) (hext _) (by decide) (by decide) (by decide)
                    (by dsimp only [rb7]; rw [readReg64_mk_flags, hrax6])
                    (by dsimp only [rb7]; rw [readReg64_mk_flags, hreg6_c .rdi (by decide) (by decide) (by decide), hrdi])
                  refine step_seq hc61 hs61 (by sep_perm) ?_; rw [bv64_add_ofNat]
                  let rb8 := { rb7 with rflags := (computeSub .Q64 gp rootPtr false rb7.rflags.df).2 }
                  have hs64 := step_setcc_m8_clean (cfg := cfg) (pc := base + 64#64) (disp := 24#64)
                    (bs := [0x0f#8, 0x94#8, 0x40#8, 0x18#8]) (cc := .e) (base := .rax) (rb := rb8)
                    (vb := gp) (bOld := 1#8) (hext _) (by decide) (by decide) (by decide)
                    (by dsimp only [rb8, rb7]; rw [readReg64_mk_flags, readReg64_mk_flags, hrax6])
                  rw [show evalCond .e rb8.rflags = decide (gp = rootPtr) from evalCond_e_sub64 gp rootPtr rb7.rflags.df] at hs64
                  refine step_seq hc64 hs64 (by sep_perm) ?_; rw [bv64_add_ofNat]
                  have hs68 := step_mov_mem8_imm (cfg := cfg) (pc := base + 68#64) (disp := 24#64) (imm := 1#64)
                    (bs := [0xc6#8, 0x42#8, 0x18#8, 0x01#8]) (base := .rdx) (rb := rb8) (bOld := 0#8)
                    (hext _) (by decide) (by decide) (by decide)
                  rw [show rb8.readReg64 .rdx = un from by dsimp only [rb8, rb7]; rw [readReg64_mk_flags, readReg64_mk_flags, hrdx6]; rfl,
                      show (1#64 : BitVec 64).truncate 8 = 1#8 from rfl] at hs68
                  refine step_seq hc68 hs68 (by sep_perm) ?_; rw [bv64_add_ofNat]
                  refine step_seq hc72 (step_jmp_rel (cfg := cfg) (pc := base + 72#64) (disp := 0xffffffffffffffc6#64)
                    (bs := [0xeb#8, 0xc6#8]) (rb := rb8) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
                  have hpc16 : base + 72#64 + BitVec.ofNat 64 [0xeb#8, 0xc6#8].length + 0xffffffffffffffc6#64 = base + 16#64 := by
                    change base + 72#64 + 2#64 + 0xffffffffffffffc6#64 = base + 16#64; bv_omega
                  rw [hpc16]
                  let uSub : RbPtrTree α := .node un true ud ul ur
                  let pSub : RbPtrTree α := .node p true pd (if xIsLeft then xNode else psib) (if xIsLeft then psib else xNode)
                  have hpSubCwf : pSub.ColorWf := by
                    cases xIsLeft <;> exact ⟨by simp, by assumption, by assumption⟩
                  have hpSubBh : pSub.blackHeight? = some (bh + 1) := by
                    cases xIsLeft <;> simp [pSub, RbPtrTree.blackHeight?, hxBh, hpsibBh']
                  have huSubCwf : uSub.ColorWf := ⟨by simp, hgpSibCwf.2.1, hgpSibCwf.2.2⟩
                  have huSubBh : uSub.blackHeight? = some (bh + 1) := by
                    have huBh' : (RbPtrTree.node un false ud ul ur).blackHeight? = some bh := huBh
                    have ⟨h', hul, hur, hbhEq⟩ := rbPtrTree_blackHeight?_node_inv huBh'
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbhEq; subst hbhEq
                    simp [uSub, RbPtrTree.blackHeight?, hul, hur]
                  have hrootB : ∀ b, (rbPlugZipper rest (.node gp b gpd uSub pSub)).rootPtr = rootPtr := fun b => by
                    simp [rootPtr, rbPlugZipper_rootPtr, rbZipperRootPtr, RbPtrStep.nodePtr]
                  have hentB : ∀ b, (rbPlugZipper rest (.node gp b gpd uSub pSub)).toEntries = refTree.toEntries := fun b => by
                    rw [rb_recolor_entries_right]
                    cases xIsLeft <;> simpa [hsEq, pSub, uSub, xNode, rbPlugZipper, RbPtrStep.plug] using hent
                  have hallNeB : ∀ b, (rbPlugZipper rest (.node gp b gpd uSub pSub)).AllPtrsNe endNode := fun b =>
                    RbPtrTree.allPtrsNe_of_toEntries_eq (by rw [hentB b, ← hent]) hallNe
                  have hreg8_c : ∀ r, r ≠ .rcx → r ≠ .rax → r ≠ .rdx → rb8.readReg64 r = rbCur.readReg64 r :=
                    fun r h1 h2 h3 => by dsimp only [rb8, rb7]; rw [readReg64_mk_flags, readReg64_mk_flags, hreg6_c r h1 h2 h3]
                  refine X86.Reaches.mono_pre
                    (by cases xIsLeft <;>
                          (dsimp only [pSub, uSub, pL, pR, xNode, RbPtrTreeOwn, RbNodeFieldsOwn,
                             RbPtrTree.rootPtr, rbZipperPar, RbPtrStep.nodePtr];
                           simp only [↓reduceIte, Bool.false_eq_true];
                           dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr];
                           exact X86.Entails.trans (by sep_perm : _ ⊢ (_ ∗ ⌜RbNodeAddrWf un⌝))
                             (X86.sepConj_elim_left _ _)))
                    (hrecolorJump gp gpd uSub pSub rb8
                      (by rw [hreg8_c .rdi (by decide) (by decide) (by decide), hrdi])
                      (by dsimp only [rb8, rb7]; rw [readReg64_mk_flags, readReg64_mk_flags, hrax6])
                      (by rw [hreg8_c .rsp (by decide) (by decide) (by decide), hrsp])
                      (by dsimp only [rb8, rb7]; rw [computeSub_df, computeSub_df, hdf6'])
                      (by rw [hreg8_c .rbx (by decide) (by decide) (by decide), hrbx])
                      (by rw [hreg8_c .rbp (by decide) (by decide) (by decide), hrbp])
                      (by rw [hreg8_c .r12 (by decide) (by decide) (by decide), hr12])
                      (by rw [hreg8_c .r13 (by decide) (by decide) (by decide), hr13])
                      (by rw [hreg8_c .r14 (by decide) (by decide) (by decide), hr14])
                      (by rw [hreg8_c .r15 (by decide) (by decide) (by decide), hr15])
                      rfl rfl huSubCwf hpSubCwf huSubBh hpSubBh hrootB hentB hallNeB)
            cases u with
            | empty =>
              refine X86.Reaches.mono_pre
                (X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay p pd ∗ _))
                  (X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup)
                    (by sep_perm : _ ⊢ (⌜RbNodeAddrWf p⌝ ∗ _)))) ?_
              refine X86.reaches_pure_elim fun hwf => X86.Reaches.mono_pre (by sep_perm) (hneU hwf.1)
            | node un ub ud ul ur =>
              refine X86.Reaches.mono_pre
                (P' := X86.ptsToU64 p .full pL ∗ X86.ptsToU64 un .full ul.rootPtr ∗ _)
                (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
              refine reaches_ptsToU64_ne fun hne =>
                X86.Reaches.mono_pre
                  (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
                  (hneU hne)
          cases s with
          | left p pb pd psib =>
            simp only [RbPtrStep.isBlack] at hpFalse; subst hpFalse
            exact X86.Reaches.mono_pre (by dsimp only [RbPtrStep.nodePtr]; sep_perm) (hstepP p pd psib true rfl)
          | right p pb pd psib =>
            simp only [RbPtrStep.isBlack] at hpFalse; subst hpFalse
            exact X86.Reaches.mono_pre (by dsimp only [RbPtrStep.nodePtr]; sep_perm) (hstepP p pd psib false rfl)
termination_by zctx => zctx.length

/-! ## 3. Top-Level Entry (`0x00..0x18`) & `FnSpecAt` Theorem -/

theorem libcxx_tree_balance_after_insert_fnSpecAt {α : Type} {cfg : RunCfg} {atom : CodeAtom}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (pay : BitVec 64 → α → X86.SepProp)
    (endNode xPtr : BitVec 64) (xData : α) (xl xr : RbPtrTree α)
    (zctx : List (RbPtrStep α)) (bh : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hMatch : isTreeBalanceAfterInsertAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx
      (rbTreeBalanceSpec pay endNode xPtr xData xl xr zctx bh) := by
  have hmatch' : atom.bytes = treeBalanceAfterInsertCanonAtom.bytes ∧ atom.relocs = [] := by
    simpa [isTreeBalanceAfterInsertAtom, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] using hMatch
  have htrans := codeAtomLoaded_of_zeroReloc_match atom treeBalanceAfterInsertCanonAtom pl
    hmatch'.1 hmatch'.2 rfl rfl
  let pl' := remapAtomPl pl atom.id treeBalanceAfterInsertCanonAtom.id
  have haddr : pl.atomAddr atom.id = pl'.atomAddr treeBalanceAfterInsertCanonAtom.id :=
    (remapAtomPl_atomAddr_self pl atom.id treeBalanceAfterInsertCanonAtom.id).symm
  rw [haddr]
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl'.atomAddr treeBalanceAfterInsertCanonAtom.id
  let curSub : RbPtrTree α := .node xPtr false xData xl xr
  let refTree : RbPtrTree α := rbPlugZipper zctx curSub
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.trans hCode htrans)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).take 2 =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi)] := rfl
  dsimp only [rbTreeBalanceSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi)] =
            [Val.int .w64 refTree.rootPtr, Val.int .w64 xPtr] ∧
            RbEndNodeWf endNode ∧
            xl.isBlackRoot = true ∧ xr.isBlackRoot = true ∧
            xl.ColorWf ∧ xr.ColorWf ∧
            xl.blackHeight? = some bh ∧ xr.blackHeight? = some bh ∧
            RbZipperColorWf zctx ∧ RbZipperBh zctx bh ∧
            refTree.AllPtrsNe endNode⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨harg, _, hxlB, hxrB, hxlCwf, hxrCwf, hxlBh, hxrBh, hzCwf, hzBh, hallNe⟩ => ?_
  have hrdi : rb.readReg64 .rdi = refTree.rootPtr := by injection harg with h _; injection h
  have hrsi : rb.readReg64 .rsi = xPtr := by injection harg with _ h; injection h with h _; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x48#8, 0x39#8, 0xfe#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x0f#8, 0x94#8, 0x46#8, 0x18#8] :=
    codeAt_atom_noReloc_eq (off := 3) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x75#8, 0x0f#8] :=
    codeAt_atom_noReloc_eq (off := 7) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 9) (len := 1) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      X86.ptsToU64 endNode .full refTree.rootPtr ∗ RbPtrZipperOwn pay endNode xPtr zctx ∗
      X86.ptsToU64 xPtr .full xl.rootPtr ∗ X86.ptsToU64 (xPtr + 8#64) .full xr.rootPtr ∗
      X86.ptsToU64 (xPtr + 16#64) .full (rbZipperPar endNode zctx) ∗
      X86.ptsToUninit (xPtr + 24#64) 1 ∗ RbNodePay pay xPtr xData ∗
      RbPtrTreeOwn pay xPtr xl ∗ RbPtrTreeOwn pay xPtr xr))
    (by sep_perm) ?_
  -- 0x00: cmp rsi, rdi (xPtr vs refTree.rootPtr)
  have hs0 := step_cmp_rr_clean (cfg := cfg) (pc := base)
    (bs := [0x48#8, 0x39#8, 0xfe#8]) (a := .rsi) (b := .rdi) (rb := rb)
    (va := xPtr) (vb := refTree.rootPtr) (hext _) (by decide) (by decide) (by decide) hrsi hrdi
  refine step_seq hc0 hs0 (by sep_perm) ?_
  let rb1 := { rb with rflags := (computeSub .Q64 xPtr refTree.rootPtr false rb.rflags.df).2 }
  -- 0x03: sete [rsi+24] (initializes uninit color byte!)
  have hs3 := step_setcc_mem8_uninit (cfg := cfg) (pc := base + 3#64) (disp := 24#64)
    (bs := [0x0f#8, 0x94#8, 0x46#8, 0x18#8]) (cc := .e) (base := .rsi) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  rw [show rb1.readReg64 .rsi = xPtr from by dsimp only [rb1]; rw [readReg64_mk_flags, hrsi],
      show evalCond .e rb1.rflags = decide (xPtr = refTree.rootPtr) from
        evalCond_e_sub64 xPtr refTree.rootPtr rb.rflags.df] at hs3
  refine step_seq hc3 hs3 (by sep_perm) ?_; rw [bv64_add_ofNat]
  -- 0x07: jne +15 (to 0x18 = base + 24)
  have hs7 := step_jcc_rel (cfg := cfg) (pc := base + 7#64) (disp := 15#64)
    (bs := [0x75#8, 0x0f#8]) (cc := .ne) (rb := rb1) (hext _) (by decide) (by decide) (by decide)
  rw [show evalCond .ne rb1.rflags = decide (xPtr ≠ refTree.rootPtr) from
    evalCond_ne_sub64 xPtr refTree.rootPtr rb.rflags.df] at hs7
  refine step_seq hc7 hs7 (by sep_perm) ?_
  cases zctx with
  | nil =>
    have hxEq : xPtr = refTree.rootPtr := by simp [refTree, curSub, rbPlugZipper, RbPtrTree.rootPtr]
    simp only [hxEq, ne_eq, not_true_eq_false, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    let newTree : RbPtrTree α := .node xPtr true xData xl xr
    have hnewCwf : newTree.ColorWf := ⟨by simp, hxlCwf, hxrCwf⟩
    have hnewBh : newTree.blackHeight? = some (bh + 1) := by
      simp [newTree, RbPtrTree.blackHeight?, hxlBh, hxrBh]
    have hent' : newTree.toEntries = refTree.toEntries := by simp [newTree, refTree, curSub, rbPlugZipper, RbPtrTree.toEntries]
    have hinv : newTree.RbInv :=
      rbPlugZipper_rbInv (zctx := []) (t := newTree) (bh := bh + 1) hnewCwf hnewBh trivial trivial
        (by simp [RbZipperCompat, newTree, RbPtrTree.isBlackRoot])
    have hallNe' : newTree.AllPtrsNe endNode := RbPtrTree.allPtrsNe_of_toEntries_eq hent' hallNe
    have hfold := rbBalPost_intro (pay := pay) (endNode := endNode) (refTree := refTree)
      (newTree := newTree) hent' hinv hallNe'
    refine finish_ret_drop_r (rbPre := rb1) (PostRes := RbBalPost pay endNode refTree) (Drop := X86.emp)
      (hext _) hc9 (by dsimp only [rb1]; rw [readReg64_mk_flags])
      (sysvPreserved_ret_r
        (by dsimp only [rb1]; rw [computeSub_df])
        (by dsimp only [rb1]; rw [readReg64_mk_flags]) (by dsimp only [rb1]; rw [readReg64_mk_flags])
        (by dsimp only [rb1]; rw [readReg64_mk_flags]) (by dsimp only [rb1]; rw [readReg64_mk_flags])
        (by dsimp only [rb1]; rw [readReg64_mk_flags]) (by dsimp only [rb1]; rw [readReg64_mk_flags]))
      ?_ X86.Entails.rfl
    refine X86.Entails.trans (by
        dsimp only [newTree, refTree, curSub, RbPtrZipperOwn, RbPtrTreeOwn, RbNodeFieldsOwn,
          rbPlugZipper, rbZipperPar, RbPtrTree.rootPtr]
        sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.ptsToU64 endNode .full newTree.rootPtr ∗ RbPtrTreeOwn pay endNode newTree)) ∗ X86.emp)) ?_
    exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hfold))))
  | cons s rest1 =>
    refine X86.Reaches.mono_pre
      (by sep_perm : _ ⊢ (X86.ptsToU64 xPtr .full xl.rootPtr ∗
        RbPtrZipperOwn pay endNode xPtr (s :: rest1) ∗ _)) ?_
    refine reaches_zipper_ne_root rest1 s xPtr curSub fun hxNe => ?_
    have hxNe' : xPtr ≠ refTree.rootPtr := hxNe
    simp only [hxNe', ne_eq, not_false_eq_true, decide_true, decide_false, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h24 : (7 + ([0x75#8, 0x0f#8].length + 15)) = 24 := rfl
    rw [h24]
    have hloop := bal_loop (pl := pl') (pay := pay) (rb := rb) (retAddr := retAddr)
      (endNode := endNode) (cap := cap) (refTree := refTree) hext hreal
      (s :: rest1) xPtr xData xl xr bh rb1 (by simp)
      (by dsimp only [rb1]; rw [readReg64_mk_flags, hrdi])
      (by dsimp only [rb1]; rw [readReg64_mk_flags, hrsi])
      (by dsimp only [rb1]; rw [readReg64_mk_flags])
      (by dsimp only [rb1]; rw [computeSub_df])
      (by dsimp only [rb1]; rw [readReg64_mk_flags]) (by dsimp only [rb1]; rw [readReg64_mk_flags])
      (by dsimp only [rb1]; rw [readReg64_mk_flags]) (by dsimp only [rb1]; rw [readReg64_mk_flags])
      (by dsimp only [rb1]; rw [readReg64_mk_flags]) (by dsimp only [rb1]; rw [readReg64_mk_flags])
      hxlB hxrB hxlCwf hxrCwf hxlBh hxrBh hzCwf hzBh rfl hallNe
    refine X86.Reaches.mono_pre
      (by dsimp only [refTree, curSub, RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm) hloop

end VerifiedLibraries.LibcxxX86

end
