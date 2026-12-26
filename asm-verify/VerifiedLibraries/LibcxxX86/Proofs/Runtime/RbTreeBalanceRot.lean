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
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false
set_option maxRecDepth 2048

/-!
# LLVM `libc++` `std::__1::__tree_balance_after_insert` Proof (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeBalanceRot`)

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

/-! ## 1. Pure Non-Aliasing & Postcondition Helpers -/

/-- For any non-empty zipper `s :: rest`, a node `x` whose left-pointer slot is owned disjointly
    from `RbPtrZipperOwn pay endNode holePtr (s :: rest)` cannot equal the plugged root pointer. -/
theorem reaches_zipper_ne_root {α : Type} {cfg : RunCfg} {pc endNode x v : BitVec 64}
    {pay : BitVec 64 → α → X86.SepProp} {R : X86.SepProp} {post : BitVec 64 → X86.SepProp} :
    ∀ (rest : List (RbPtrStep α)) (s : RbPtrStep α) (holePtr : BitVec 64) (t : RbPtrTree α),
      (x ≠ (rbPlugZipper (s :: rest) t).rootPtr →
        X86.Reaches cfg pc (X86.ptsToU64 x .full v ∗ RbPtrZipperOwn pay endNode holePtr (s :: rest) ∗ R) post) →
      X86.Reaches cfg pc (X86.ptsToU64 x .full v ∗ RbPtrZipperOwn pay endNode holePtr (s :: rest) ∗ R) post
  | [], .left p pb pd sib, holePtr, t, h => by
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn]; sep_perm :
        _ ⊢ (X86.ptsToU64 x .full v ∗ X86.ptsToU64 p .full holePtr ∗ _)) ?_
    refine reaches_ptsToU64_ne fun hne => ?_
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn]; sep_perm)
      (h (by simpa [rbPlugZipper, RbPtrStep.plug, RbPtrTree.rootPtr] using hne))
  | [], .right p pb pd sib, holePtr, t, h => by
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn]; sep_perm :
        _ ⊢ (X86.ptsToU64 x .full v ∗ X86.ptsToU64 p .full sib.rootPtr ∗ _)) ?_
    refine reaches_ptsToU64_ne fun hne => ?_
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn]; sep_perm)
      (h (by simpa [rbPlugZipper, RbPtrStep.plug, RbPtrTree.rootPtr] using hne))
  | s2 :: rest', s, holePtr, t, h => by
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrZipperOwn]; sep_perm :
        _ ⊢ (X86.ptsToU64 x .full v ∗ RbPtrZipperOwn pay endNode s.nodePtr (s2 :: rest') ∗
          (RbPtrStepOwn pay (rbZipperPar endNode (s2 :: rest')) holePtr s ∗ R))) ?_
    refine reaches_zipper_ne_root rest' s2 s.nodePtr (s.plug t) fun hne => ?_
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrZipperOwn]; sep_perm)
      (h (by simpa [rbPlugZipper] using hne))

private theorem rbNode_reparent_parent {α : Type} {pay : BitVec 64 → α → X86.SepProp}
    {oldPar n : BitVec 64} {b : Bool} {d : α} {l r : RbPtrTree α} :
    RbPtrTreeOwn pay oldPar (.node n b d l r) ⊢
      X86.ptsToU64 (n + 16#64) .full oldPar ∗
      (X86.ptsToU64 n .full l.rootPtr ∗ X86.ptsToU64 (n + 8#64) .full r.rootPtr ∗
        X86.ptsToU8 (n + 24#64) .full (if b then 1#8 else 0#8) ∗ RbNodePay pay n d ∗
        RbPtrTreeOwn pay n l ∗ RbPtrTreeOwn pay n r) := by
  dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn]; sep_perm

/-! ## 2. Terminal Right Rotation (`0xeb..0x121`) & Left Rotation (`0x131..0x16a`) -/

/-- Shared tail of `bal_right_rot_finish` (`0x103..0x121`): links `p` into `gpPar` (`rest` =
    `[]`, `.left`, or `.right`), sets `p.right = gp`, `gp.parent = p`, and returns. -/
private theorem bal_right_rot_link {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode gp p : BitVec 64} {cap bh : Nat}
    {gpd pd : α} {plT prT u : RbPtrTree α} {rest : List (RbPtrStep α)} {refTree : RbPtrTree α}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeBalanceAfterInsertCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = gp)
    (hrdx : rbMid.readReg64 .rdx = p)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15)
    (hnewCwf : (RbPtrTree.node p true pd plT (.node gp false gpd prT u)).ColorWf)
    (hnewBh : (RbPtrTree.node p true pd plT (.node gp false gpd prT u)).blackHeight? = some (bh + 1))
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1))
    (hent : (rbPlugZipper rest (.node p true pd plT (.node gp false gpd prT u))).toEntries = refTree.toEntries)
    (hallNe : (rbPlugZipper rest (.node p true pd plT (.node gp false gpd prT u))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeBalanceAfterInsertCanonAtom.id + 259#64)
      (X86.codeAt (pl.atomAddr treeBalanceAfterInsertCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd (.node p false pd plT prT) u)).rootPtr ∗
        RbPtrZipperOwn pay endNode gp rest ∗
        X86.ptsToU64 gp .full prT.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full u.rootPtr ∗
        X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (gp + 24#64) .full 0#8 ∗ RbNodePay pay gp gpd ∗
        RbPtrTreeOwn pay gp prT ∗ RbPtrTreeOwn pay gp u ∗
        X86.ptsToU64 p .full plT.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full prT.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full gp ∗
        X86.ptsToU8 (p + 24#64) .full 1#8 ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p plT)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
  let base := pl.atomAddr treeBalanceAfterInsertCanonAtom.id
  let newSub : RbPtrTree α := .node p true pd plT (.node gp false gpd prT u)
  have hc259 : X86.codeAt base slice ⊢ X86.codeAt (base + 259#64) [0x48#8, 0x8b#8, 0x48#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 259) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc263 : X86.codeAt base slice ⊢ X86.codeAt (base + 263#64) [0x48#8, 0x89#8, 0x4a#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 263) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc267 : X86.codeAt base slice ⊢ X86.codeAt (base + 267#64) [0x48#8, 0x3b#8, 0x01#8] :=
    codeAt_atom_noReloc_eq (off := 267) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc270 : X86.codeAt base slice ⊢ X86.codeAt (base + 270#64) [0x74#8, 0x06#8] :=
    codeAt_atom_noReloc_eq (off := 270) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc272 : X86.codeAt base slice ⊢ X86.codeAt (base + 272#64) [0x48#8, 0x89#8, 0x51#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 272) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc276 : X86.codeAt base slice ⊢ X86.codeAt (base + 276#64) [0xeb#8, 0x03#8] :=
    codeAt_atom_noReloc_eq (off := 276) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc278 : X86.codeAt base slice ⊢ X86.codeAt (base + 278#64) [0x48#8, 0x89#8, 0x11#8] :=
    codeAt_atom_noReloc_eq (off := 278) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc281 : X86.codeAt base slice ⊢ X86.codeAt (base + 281#64) [0x48#8, 0x89#8, 0x42#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 281) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc285 : X86.codeAt base slice ⊢ X86.codeAt (base + 285#64) [0x48#8, 0x89#8, 0x50#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 285) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc289 : X86.codeAt base slice ⊢ X86.codeAt (base + 289#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 289) (len := 1) hreal (by decide) (by decide) (by decide)
  -- 0x103: mov rcx, [rax + 16] (= rbZipperPar endNode rest)
  have hs259 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 259#64) (disp := 16#64)
    (v := rbZipperPar endNode rest) (bs := [0x48#8, 0x8b#8, 0x48#8, 0x10#8]) (dst := .rcx)
    (base := .rax) (rb := rbMid) (q := .full) (hext _) (by decide) (by decide) (by decide)
  rw [hrax] at hs259
  refine step_seq hc259 hs259 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rcx (rbZipperPar endNode rest)
  -- 0x107: mov [rdx + 16], rcx (`p.parent = gpPar`)
  have hs263 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 263#64) (disp := 16#64) (vOld := gp)
    (bs := [0x48#8, 0x89#8, 0x4a#8, 0x10#8]) (base := .rdx) (src := .rcx) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  have hrdx1 : rb1.readReg64 .rdx = p := by dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide), hrdx]
  have hrax1 : rb1.readReg64 .rax = gp := by dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrcx1 : rb1.readReg64 .rcx = rbZipperPar endNode rest := readReg64_writeReg64_eq _ _ _
  rw [hrdx1, hrcx1] at hs263
  refine step_seq hc263 hs263 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- Helper for 0x119..0x121 (`mov [rdx+8], rax; mov [rax+16], rdx; ret`)
  have hfin : ∀ (rb2 : X86Regs),
      rb2.readReg64 .rax = gp → rb2.readReg64 .rdx = p →
      rb2.readReg64 .rsp = rb.readReg64 .rsp → rb2.rflags.df = rb.rflags.df →
      rb2.readReg64 .rbx = rb.readReg64 .rbx → rb2.readReg64 .rbp = rb.readReg64 .rbp →
      rb2.readReg64 .r12 = rb.readReg64 .r12 → rb2.readReg64 .r13 = rb.readReg64 .r13 →
      rb2.readReg64 .r14 = rb.readReg64 .r14 → rb2.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 281#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb2 ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper rest newSub).rootPtr ∗
          RbPtrZipperOwn pay endNode p rest ∗
          X86.ptsToU64 gp .full prT.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full u.rootPtr ∗
          X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (gp + 24#64) .full 0#8 ∗ RbNodePay pay gp gpd ∗
          RbPtrTreeOwn pay gp prT ∗ RbPtrTreeOwn pay gp u ∗
          X86.ptsToU64 p .full plT.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full prT.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full 1#8 ∗ RbNodePay pay p pd ∗
          RbPtrTreeOwn pay p plT)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
    intro rb2 hrax2 hrdx2 hrsp2 hdf2 hrbx2 hrbp2 hr12_2 hr13_2 hr14_2 hr15_2
    have hs281 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 281#64) (disp := 8#64) (vOld := prT.rootPtr)
      (bs := [0x48#8, 0x89#8, 0x42#8, 0x08#8]) (base := .rdx) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdx2, hrax2] at hs281
    refine step_seq hc281 hs281 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hs285 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 285#64) (disp := 16#64)
      (vOld := rbZipperPar endNode rest) (bs := [0x48#8, 0x89#8, 0x50#8, 0x10#8])
      (base := .rax) (src := .rdx) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [hrax2, hrdx2] at hs285
    refine step_seq hc285 hs285 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hcompat : RbZipperCompat rest newSub.isBlackRoot := by
      cases rest with
      | nil => trivial
      | cons s _ => cases s <;> simp [RbZipperCompat, newSub, RbPtrTree.isBlackRoot]
    refine finish_ret_drop_r (rbPre := rb2) (PostRes := RbBalPost pay endNode refTree) (Drop := X86.emp)
      (hext _) hc289 hrsp2 (sysvPreserved_ret_r hdf2 hrbx2 hrbp2 hr12_2 hr13_2 hr14_2 hr15_2) ?_ X86.Entails.rfl
    have hfold := rbBalPost_of_zipper (pay := pay) (endNode := endNode) (refTree := refTree)
      (sub := newSub) (zctx := rest) (bh := bh + 1) hent hnewCwf hnewBh hcompat hrestCwf hrestBh hallNe
    refine X86.Entails.trans (by
        dsimp only [newSub, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb2 ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.ptsToU64 endNode .full (rbPlugZipper rest newSub).rootPtr ∗
            RbPtrZipperOwn pay endNode newSub.rootPtr rest ∗
            RbPtrTreeOwn pay (rbZipperPar endNode rest) newSub)) ∗ X86.emp)) ?_
    exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hfold))))
  have hreg1 : ∀ r, r ≠ .rcx → rb1.readReg64 r = rbMid.readReg64 r := fun r hne => by
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ hne.symm]
  cases rest with
  | nil =>
    dsimp only [rbZipperPar, rbPlugZipper, RbPtrTree.rootPtr] at hrcx1 ⊢
    have hs267 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 267#64) (disp := 0#64) (v := gp)
      (bs := [0x48#8, 0x3b#8, 0x01#8]) (reg := .rax) (base := .rcx) (rb := rb1) (q := .full)
      (vr := gp) (vb := endNode) (hext _) (by decide) (by decide) (by decide) hrax1 hrcx1
    rw [BitVec.add_zero] at hs267
    refine step_seq hc267 hs267 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := { rb1 with rflags := (computeSub .Q64 gp gp false rb1.rflags.df).2 }
    have hs270 := step_jcc_rel (cfg := cfg) (pc := base + 270#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .e rb2.rflags = true from by rw [evalCond_e_sub64 gp gp rb1.rflags.df]; simp] at hs270
    refine step_seq hc270 hs270 (by sep_perm) ?_
    simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
    have h278 : (270 + ([0x74#8, 0x06#8].length + 6)) = 278 := rfl
    rw [h278]
    have hs278 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 278#64) (disp := 0#64) (vOld := gp)
      (bs := [0x48#8, 0x89#8, 0x11#8]) (base := .rcx) (src := .rdx) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rcx = endNode from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
        show rb2.readReg64 .rdx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1],
        BitVec.add_zero] at hs278
    refine step_seq hc278 hs278 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre (by dsimp only [newSub, RbPtrZipperOwn, rbPlugZipper, rbZipperPar, RbPtrTree.rootPtr]; sep_perm)
      (hfin rb2
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rsp (by decide), hrsp])
        (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbx (by decide), hrbx])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbp (by decide), hrbp])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r12 (by decide), hr12])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r13 (by decide), hr13])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r14 (by decide), hr14])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r15 (by decide), hr15]))
  | cons s rest' =>
    cases s with
    | left gpp gppb gppd gppsib =>
      dsimp only [rbZipperPar, RbPtrStep.nodePtr] at hrcx1
      have hrootEq : (rbPlugZipper (.left gpp gppb gppd gppsib :: rest')
          (.node gp true gpd (.node p false pd plT prT) u)).rootPtr =
          (rbPlugZipper (.left gpp gppb gppd gppsib :: rest') newSub).rootPtr := by
        simp [rbPlugZipper, RbPtrStep.plug, rbPlugZipper_rootPtr]
      rw [hrootEq]
      have hs267 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 267#64) (disp := 0#64) (v := gp)
        (bs := [0x48#8, 0x3b#8, 0x01#8]) (reg := .rax) (base := .rcx) (rb := rb1) (q := .full)
        (vr := gp) (vb := gpp) (hext _) (by decide) (by decide) (by decide) hrax1 hrcx1
      rw [BitVec.add_zero] at hs267
      refine X86.Reaches.mono_pre
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn]; sep_perm) ?_
      refine step_seq hc267 hs267 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      let rb2 := { rb1 with rflags := (computeSub .Q64 gp gp false rb1.rflags.df).2 }
      have hs270 := step_jcc_rel (cfg := cfg) (pc := base + 270#64) (disp := 6#64)
        (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      rw [show evalCond .e rb2.rflags = true from by rw [evalCond_e_sub64 gp gp rb1.rflags.df]; simp] at hs270
      refine step_seq hc270 hs270 (by sep_perm) ?_
      simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
      have h278 : (270 + ([0x74#8, 0x06#8].length + 6)) = 278 := rfl
      rw [h278]
      have hs278 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 278#64) (disp := 0#64) (vOld := gp)
        (bs := [0x48#8, 0x89#8, 0x11#8]) (base := .rcx) (src := .rdx) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      rw [show rb2.readReg64 .rcx = gpp from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
          show rb2.readReg64 .rdx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1],
          BitVec.add_zero] at hs278
      refine step_seq hc278 hs278 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine X86.Reaches.mono_pre
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)
        (hfin rb2
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rsp (by decide), hrsp])
          (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbx (by decide), hrbx])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbp (by decide), hrbp])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r12 (by decide), hr12])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r13 (by decide), hr13])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r14 (by decide), hr14])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r15 (by decide), hr15]))
    | right gpp gppb gppd gppsib =>
      dsimp only [rbZipperPar, RbPtrStep.nodePtr] at hrcx1
      have hrootEq : (rbPlugZipper (.right gpp gppb gppd gppsib :: rest')
          (.node gp true gpd (.node p false pd plT prT) u)).rootPtr =
          (rbPlugZipper (.right gpp gppb gppd gppsib :: rest') newSub).rootPtr := by
        simp [rbPlugZipper, RbPtrStep.plug, rbPlugZipper_rootPtr]
      rw [hrootEq]
      have hneSub : gp ≠ gppsib.rootPtr →
          X86.Reaches cfg (base + 267#64)
            (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbPlugZipper (.right gpp gppb gppd gppsib :: rest') newSub).rootPtr ∗
              X86.ptsToU64 gpp .full gppsib.rootPtr ∗ X86.ptsToU64 (gpp + 8#64) .full gp ∗
              X86.ptsToU64 (gpp + 16#64) .full (rbZipperPar endNode rest') ∗
              X86.ptsToU8 (gpp + 24#64) .full (if gppb then 1#8 else 0#8) ∗ RbNodePay pay gpp gppd ∗
              RbPtrTreeOwn pay gpp gppsib ∗ RbPtrZipperOwn pay endNode gpp rest' ∗
              X86.ptsToU64 gp .full prT.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full u.rootPtr ∗
              X86.ptsToU64 (gp + 16#64) .full gpp ∗
              X86.ptsToU8 (gp + 24#64) .full 0#8 ∗ RbNodePay pay gp gpd ∗
              RbPtrTreeOwn pay gp prT ∗ RbPtrTreeOwn pay gp u ∗
              X86.ptsToU64 p .full plT.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full prT.rootPtr ∗
              X86.ptsToU64 (p + 16#64) .full gpp ∗
              X86.ptsToU8 (p + 24#64) .full 1#8 ∗ RbNodePay pay p pd ∗
              RbPtrTreeOwn pay p plT)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
        intro hneSib
        have hs267 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 267#64) (disp := 0#64) (v := gppsib.rootPtr)
          (bs := [0x48#8, 0x3b#8, 0x01#8]) (reg := .rax) (base := .rcx) (rb := rb1) (q := .full)
          (vr := gp) (vb := gpp) (hext _) (by decide) (by decide) (by decide) hrax1 hrcx1
        rw [BitVec.add_zero] at hs267
        refine step_seq hc267 hs267 (by sep_perm) ?_
        rw [bv64_add_ofNat]
        let rb2 := { rb1 with rflags := (computeSub .Q64 gp gppsib.rootPtr false rb1.rflags.df).2 }
        have hs270 := step_jcc_rel (cfg := cfg) (pc := base + 270#64) (disp := 6#64)
          (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
        rw [show evalCond .e rb2.rflags = false from by
          rw [evalCond_e_sub64 gp gppsib.rootPtr rb1.rflags.df]; simp [hneSib]] at hs270
        refine step_seq hc270 hs270 (by sep_perm) ?_
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
        have hs272 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 272#64) (disp := 8#64) (vOld := gp)
          (bs := [0x48#8, 0x89#8, 0x51#8, 0x08#8]) (base := .rcx) (src := .rdx) (rb := rb2)
          (hext _) (by decide) (by decide) (by decide)
        rw [show rb2.readReg64 .rcx = gpp from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
            show rb2.readReg64 .rdx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1]] at hs272
        refine step_seq hc272 hs272 (by sep_perm) ?_
        rw [bv64_add_ofNat]
        refine step_seq hc276 (step_jmp_rel (cfg := cfg) (pc := base + 276#64) (disp := 3#64)
          (bs := [0xeb#8, 0x03#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
        rw [bv64_add_ofNat, bv64_add_ofNat]
        have h281 : (276 + ([0xeb#8, 0x03#8].length + 3)) = 281 := rfl
        rw [h281]
        refine X86.Reaches.mono_pre
          (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)
          (hfin rb2
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rsp (by decide), hrsp])
            (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbx (by decide), hrbx])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbp (by decide), hrbp])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r12 (by decide), hr12])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r13 (by decide), hr13])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r14 (by decide), hr14])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r15 (by decide), hr15]))
      refine X86.Reaches.mono_pre
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm) ?_
      cases gppsib with
      | empty =>
        refine X86.Reaches.mono_pre
          (X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay gp gpd ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup)
              (by sep_perm : _ ⊢ (⌜RbNodeAddrWf gp⌝ ∗ _)))) ?_
        refine X86.reaches_pure_elim fun hwf =>
          X86.Reaches.mono_pre (by sep_perm) (hneSub hwf.1)
      | node sp sb sd sl sr =>
        refine X86.Reaches.mono_pre
          (P' := X86.ptsToU64 gp .full prT.rootPtr ∗ X86.ptsToU64 sp .full sl.rootPtr ∗ _)
          (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
        refine reaches_ptsToU64_ne fun hne =>
          X86.Reaches.mono_pre
            (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
            (hneSub hne)

/-- Terminal LL/LR recolor + right-rotate on `gp` (`0xeb..0x121`). -/
theorem bal_right_rot_finish {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode gp p : BitVec 64} {cap bh : Nat}
    {gpd pd : α} {plT prT u : RbPtrTree α} {rest : List (RbPtrStep α)} {refTree : RbPtrTree α}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeBalanceAfterInsertCanonAtom pl slice = true)
    (hrsi : rbMid.readReg64 .rsi = p)
    (hrax : rbMid.readReg64 .rax = gp)
    (hrdx : rbMid.readReg64 .rdx = p)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15)
    (hnewCwf : (RbPtrTree.node p true pd plT (.node gp false gpd prT u)).ColorWf)
    (hnewBh : (RbPtrTree.node p true pd plT (.node gp false gpd prT u)).blackHeight? = some (bh + 1))
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1))
    (hent : (rbPlugZipper rest (.node p true pd plT (.node gp false gpd prT u))).toEntries = refTree.toEntries)
    (hallNe : (rbPlugZipper rest (.node p true pd plT (.node gp false gpd prT u))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeBalanceAfterInsertCanonAtom.id + 235#64)
      (X86.codeAt (pl.atomAddr treeBalanceAfterInsertCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd (.node p false pd plT prT) u)).rootPtr ∗
        RbPtrZipperOwn pay endNode gp rest ∗
        X86.ptsToU64 gp .full p ∗ X86.ptsToU64 (gp + 8#64) .full u.rootPtr ∗
        X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗
        RbPtrTreeOwn pay gp u ∗
        X86.ptsToU64 p .full plT.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full prT.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full gp ∗
        X86.ptsToU8 (p + 24#64) .full 0#8 ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p plT ∗ RbPtrTreeOwn pay p prT)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
  let base := pl.atomAddr treeBalanceAfterInsertCanonAtom.id
  have hc235 : X86.codeAt base slice ⊢ X86.codeAt (base + 235#64) [0xc6#8, 0x46#8, 0x18#8, 0x01#8] :=
    codeAt_atom_noReloc_eq (off := 235) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc239 : X86.codeAt base slice ⊢ X86.codeAt (base + 239#64) [0xc6#8, 0x40#8, 0x18#8, 0x00#8] :=
    codeAt_atom_noReloc_eq (off := 239) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc243 : X86.codeAt base slice ⊢ X86.codeAt (base + 243#64) [0x48#8, 0x8b#8, 0x4a#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 243) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc247 : X86.codeAt base slice ⊢ X86.codeAt (base + 247#64) [0x48#8, 0x89#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 247) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc250 : X86.codeAt base slice ⊢ X86.codeAt (base + 250#64) [0x48#8, 0x85#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq (off := 250) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc253 : X86.codeAt base slice ⊢ X86.codeAt (base + 253#64) [0x74#8, 0x04#8] :=
    codeAt_atom_noReloc_eq (off := 253) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc255 : X86.codeAt base slice ⊢ X86.codeAt (base + 255#64) [0x48#8, 0x89#8, 0x41#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 255) (len := 4) hreal (by decide) (by decide) (by decide)
  -- 0xeb: movb $1, [rsi+24] (`p.is_black = true`)
  have hs235 := step_mov_mem8_imm (cfg := cfg) (pc := base + 235#64) (disp := 24#64) (imm := 1#64)
    (bs := [0xc6#8, 0x46#8, 0x18#8, 0x01#8]) (base := .rsi) (rb := rbMid) (bOld := 0#8)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrsi, show (1#64 : BitVec 64).truncate 8 = 1#8 from rfl] at hs235
  refine step_seq hc235 hs235 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0xef: movb $0, [rax+24] (`gp.is_black = false`)
  have hs239 := step_mov_mem8_imm (cfg := cfg) (pc := base + 239#64) (disp := 24#64) (imm := 0#64)
    (bs := [0xc6#8, 0x40#8, 0x18#8, 0x00#8]) (base := .rax) (rb := rbMid) (bOld := 1#8)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrax, show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl] at hs239
  refine step_seq hc239 hs239 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0xf3: mov rcx, [rdx+8] (= prT.rootPtr)
  have hs243 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 243#64) (disp := 8#64) (v := prT.rootPtr)
    (bs := [0x48#8, 0x8b#8, 0x4a#8, 0x08#8]) (dst := .rcx) (base := .rdx) (rb := rbMid) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdx] at hs243
  refine step_seq hc243 hs243 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rcx prT.rootPtr
  have hrax1 : rb1.readReg64 .rax = gp := by dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrdx1 : rb1.readReg64 .rdx = p := by dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide), hrdx]
  have hrcx1 : rb1.readReg64 .rcx = prT.rootPtr := readReg64_writeReg64_eq _ _ _
  -- 0xf7: mov [rax], rcx (`gp.left = prT.rootPtr`)
  have hs247 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 247#64) (disp := 0#64) (vOld := p)
    (bs := [0x48#8, 0x89#8, 0x08#8]) (base := .rax) (src := .rcx) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrax1, hrcx1, BitVec.add_zero] at hs247
  refine step_seq hc247 hs247 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0xfa: test rcx, rcx
  refine step_seq_af hc250 (step_test_reg64_self (cfg := cfg) (pc := base + 250#64) (r := .rcx)
    (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb1) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb2 hag2 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => congrArg (fun f => f.get r) hregs2
  have hreg2_m : ∀ r, r ≠ .rcx → rb2.readReg64 r = rbMid.readReg64 r := fun r hne => by
    rw [hreg2 r]; dsimp only [rb1]; rw [readReg64_writeReg64_ne _ hne.symm]
  have hdf2' : rb2.rflags.df = rb.rflags.df := by rw [hdf2, computeLogicFlags_df, rflags_writeReg64, hdf]
  have hzf2' : evalCond .e rb2.rflags = decide (prT.rootPtr = 0#64) := by
    change rb2.rflags.zf = decide (prT.rootPtr = 0#64)
    rw [hzf2, hrcx1]; exact evalCond_e_logic64 prT.rootPtr rb1.rflags.df
  -- 0xfd: je +4 (to 0x103)
  have hs253 := step_jcc_rel (cfg := cfg) (pc := base + 253#64) (disp := 4#64)
    (bs := [0x74#8, 0x04#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [hzf2'] at hs253
  refine step_seq hc253 hs253 (by sep_perm) ?_
  cases prT with
  | empty =>
    simp only [RbPtrTree.rootPtr, decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h259 : (253 + ([0x74#8, 0x04#8].length + 4)) = 259 := rfl
    rw [h259]
    refine X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm)
      (bal_right_rot_link (rb := rb) (rbMid := rb2) (prT := .empty) (refTree := refTree)
        hext hreal (by rw [hreg2_m .rax (by decide), hrax]) (by rw [hreg2_m .rdx (by decide), hrdx])
        (by rw [hreg2_m .rsp (by decide), hrsp]) hdf2'
        (by rw [hreg2_m .rbx (by decide), hrbx]) (by rw [hreg2_m .rbp (by decide), hrbp])
        (by rw [hreg2_m .r12 (by decide), hr12]) (by rw [hreg2_m .r13 (by decide), hr13])
        (by rw [hreg2_m .r14 (by decide), hr14]) (by rw [hreg2_m .r15 (by decide), hr15])
        hnewCwf hnewBh hrestCwf hrestBh hent hallNe)
  | node bn bb bd bl br =>
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay p (.node bn bb bd bl br) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup)
          (by sep_perm : _ ⊢ (⌜RbNodeAddrWf bn⌝ ∗ (X86.codeAt base slice ∗ _))))) ?_
    refine X86.reaches_pure_elim fun hbnWf => ?_
    have hbnNe : bn ≠ 0#64 := hbnWf.1
    simp only [RbPtrTree.rootPtr, hbnNe, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    -- 0xff: mov [rcx+16], rax (`bn.parent = gp`)
    have hs255 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 255#64) (disp := 16#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x41#8, 0x10#8]) (base := .rcx) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rcx = bn from by rw [hreg2 .rcx, hrcx1]; rfl,
        show rb2.readReg64 .rax = gp from by rw [hreg2_m .rax (by decide), hrax]] at hs255
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay p (.node bn bb bd bl br) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbNode_reparent_parent) (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)))) ?_
    refine step_seq hc255 hs255 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre
      (X86.Entails.trans
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm :
          _ ⊢ (_ ∗ (X86.codeAt base slice ∗ X86.codeAt base slice ∗ ⌜RbNodeAddrWf bn⌝)))
        (X86.sepConj_elim_left _ _))
      (bal_right_rot_link (rb := rb) (rbMid := rb2) (prT := .node bn bb bd bl br) (refTree := refTree)
        hext hreal (by rw [hreg2_m .rax (by decide), hrax]) (by rw [hreg2_m .rdx (by decide), hrdx])
        (by rw [hreg2_m .rsp (by decide), hrsp]) hdf2'
        (by rw [hreg2_m .rbx (by decide), hrbx]) (by rw [hreg2_m .rbp (by decide), hrbp])
        (by rw [hreg2_m .r12 (by decide), hr12]) (by rw [hreg2_m .r13 (by decide), hr13])
        (by rw [hreg2_m .r14 (by decide), hr14]) (by rw [hreg2_m .r15 (by decide), hr15])
        hnewCwf hnewBh hrestCwf hrestBh hent hallNe)

/-- Shared tail of `bal_left_rot_finish` (`0x14d..0x16a`): links `p` into `gpPar`, sets
    `p.left = gp`, `gp.parent = p`, and returns. -/
private theorem bal_left_rot_link {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode gp p : BitVec 64} {cap bh : Nat}
    {gpd pd : α} {plT prT u : RbPtrTree α} {rest : List (RbPtrStep α)} {refTree : RbPtrTree α}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeBalanceAfterInsertCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = gp)
    (hrcx : rbMid.readReg64 .rcx = p)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15)
    (hnewCwf : (RbPtrTree.node p true pd (.node gp false gpd u plT) prT).ColorWf)
    (hnewBh : (RbPtrTree.node p true pd (.node gp false gpd u plT) prT).blackHeight? = some (bh + 1))
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1))
    (hent : (rbPlugZipper rest (.node p true pd (.node gp false gpd u plT) prT)).toEntries = refTree.toEntries)
    (hallNe : (rbPlugZipper rest (.node p true pd (.node gp false gpd u plT) prT)).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeBalanceAfterInsertCanonAtom.id + 333#64)
      (X86.codeAt (pl.atomAddr treeBalanceAfterInsertCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd u (.node p false pd plT prT))).rootPtr ∗
        RbPtrZipperOwn pay endNode gp rest ∗
        X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full plT.rootPtr ∗
        X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (gp + 24#64) .full 0#8 ∗ RbNodePay pay gp gpd ∗
        RbPtrTreeOwn pay gp u ∗ RbPtrTreeOwn pay gp plT ∗
        X86.ptsToU64 p .full plT.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full prT.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full gp ∗
        X86.ptsToU8 (p + 24#64) .full 1#8 ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p prT)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
  let base := pl.atomAddr treeBalanceAfterInsertCanonAtom.id
  let newSub : RbPtrTree α := .node p true pd (.node gp false gpd u plT) prT
  have hc333 : X86.codeAt base slice ⊢ X86.codeAt (base + 333#64) [0x48#8, 0x8b#8, 0x50#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 333) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc337 : X86.codeAt base slice ⊢ X86.codeAt (base + 337#64) [0x48#8, 0x89#8, 0x51#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 337) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc341 : X86.codeAt base slice ⊢ X86.codeAt (base + 341#64) [0x48#8, 0x3b#8, 0x02#8] :=
    codeAt_atom_noReloc_eq (off := 341) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc344 : X86.codeAt base slice ⊢ X86.codeAt (base + 344#64) [0x74#8, 0x06#8] :=
    codeAt_atom_noReloc_eq (off := 344) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc346 : X86.codeAt base slice ⊢ X86.codeAt (base + 346#64) [0x48#8, 0x89#8, 0x4a#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 346) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc350 : X86.codeAt base slice ⊢ X86.codeAt (base + 350#64) [0xeb#8, 0x03#8] :=
    codeAt_atom_noReloc_eq (off := 350) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc352 : X86.codeAt base slice ⊢ X86.codeAt (base + 352#64) [0x48#8, 0x89#8, 0x0a#8] :=
    codeAt_atom_noReloc_eq (off := 352) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc355 : X86.codeAt base slice ⊢ X86.codeAt (base + 355#64) [0x48#8, 0x89#8, 0x01#8] :=
    codeAt_atom_noReloc_eq (off := 355) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc358 : X86.codeAt base slice ⊢ X86.codeAt (base + 358#64) [0x48#8, 0x89#8, 0x48#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 358) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc362 : X86.codeAt base slice ⊢ X86.codeAt (base + 362#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 362) (len := 1) hreal (by decide) (by decide) (by decide)
  -- 0x14d: mov rdx, [rax+16] (= gpPar)
  have hs333 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 333#64) (disp := 16#64)
    (v := rbZipperPar endNode rest) (bs := [0x48#8, 0x8b#8, 0x50#8, 0x10#8]) (dst := .rdx)
    (base := .rax) (rb := rbMid) (q := .full) (hext _) (by decide) (by decide) (by decide)
  rw [hrax] at hs333
  refine step_seq hc333 hs333 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rdx (rbZipperPar endNode rest)
  have hrcx1 : rb1.readReg64 .rcx = p := by dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide), hrcx]
  have hrax1 : rb1.readReg64 .rax = gp := by dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrdx1 : rb1.readReg64 .rdx = rbZipperPar endNode rest := readReg64_writeReg64_eq _ _ _
  -- 0x151: mov [rcx+16], rdx (`p.parent = gpPar`)
  have hs337 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 337#64) (disp := 16#64) (vOld := gp)
    (bs := [0x48#8, 0x89#8, 0x51#8, 0x10#8]) (base := .rcx) (src := .rdx) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrcx1, hrdx1] at hs337
  refine step_seq hc337 hs337 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  have hfin : ∀ (rb2 : X86Regs),
      rb2.readReg64 .rax = gp → rb2.readReg64 .rcx = p →
      rb2.readReg64 .rsp = rb.readReg64 .rsp → rb2.rflags.df = rb.rflags.df →
      rb2.readReg64 .rbx = rb.readReg64 .rbx → rb2.readReg64 .rbp = rb.readReg64 .rbp →
      rb2.readReg64 .r12 = rb.readReg64 .r12 → rb2.readReg64 .r13 = rb.readReg64 .r13 →
      rb2.readReg64 .r14 = rb.readReg64 .r14 → rb2.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 355#64)
        (X86.codeAt base slice ∗ X86.regsOwn rb2 ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper rest newSub).rootPtr ∗
          RbPtrZipperOwn pay endNode p rest ∗
          X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full plT.rootPtr ∗
          X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (gp + 24#64) .full 0#8 ∗ RbNodePay pay gp gpd ∗
          RbPtrTreeOwn pay gp u ∗ RbPtrTreeOwn pay gp plT ∗
          X86.ptsToU64 p .full plT.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full prT.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (p + 24#64) .full 1#8 ∗ RbNodePay pay p pd ∗
          RbPtrTreeOwn pay p prT)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
    intro rb2 hrax2 hrcx2 hrsp2 hdf2 hrbx2 hrbp2 hr12_2 hr13_2 hr14_2 hr15_2
    have hs355 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 355#64) (disp := 0#64) (vOld := plT.rootPtr)
      (bs := [0x48#8, 0x89#8, 0x01#8]) (base := .rcx) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrcx2, hrax2, BitVec.add_zero] at hs355
    refine step_seq hc355 hs355 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hs358 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 358#64) (disp := 16#64)
      (vOld := rbZipperPar endNode rest) (bs := [0x48#8, 0x89#8, 0x48#8, 0x10#8])
      (base := .rax) (src := .rcx) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [hrax2, hrcx2] at hs358
    refine step_seq hc358 hs358 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hcompat : RbZipperCompat rest newSub.isBlackRoot := by
      cases rest with
      | nil => trivial
      | cons s _ => cases s <;> simp [RbZipperCompat, newSub, RbPtrTree.isBlackRoot]
    refine finish_ret_drop_r (rbPre := rb2) (PostRes := RbBalPost pay endNode refTree) (Drop := X86.emp)
      (hext _) hc362 hrsp2 (sysvPreserved_ret_r hdf2 hrbx2 hrbp2 hr12_2 hr13_2 hr14_2 hr15_2) ?_ X86.Entails.rfl
    have hfold := rbBalPost_of_zipper (pay := pay) (endNode := endNode) (refTree := refTree)
      (sub := newSub) (zctx := rest) (bh := bh + 1) hent hnewCwf hnewBh hcompat hrestCwf hrestBh hallNe
    refine X86.Entails.trans (by
        dsimp only [newSub, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
        sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb2 ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.ptsToU64 endNode .full (rbPlugZipper rest newSub).rootPtr ∗
            RbPtrZipperOwn pay endNode newSub.rootPtr rest ∗
            RbPtrTreeOwn pay (rbZipperPar endNode rest) newSub)) ∗ X86.emp)) ?_
    exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hfold))))
  have hreg1 : ∀ r, r ≠ .rdx → rb1.readReg64 r = rbMid.readReg64 r := fun r hne => by
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ hne.symm]
  cases rest with
  | nil =>
    dsimp only [rbZipperPar, rbPlugZipper, RbPtrTree.rootPtr] at hrdx1 ⊢
    have hs341 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 341#64) (disp := 0#64) (v := gp)
      (bs := [0x48#8, 0x3b#8, 0x02#8]) (reg := .rax) (base := .rdx) (rb := rb1) (q := .full)
      (vr := gp) (vb := endNode) (hext _) (by decide) (by decide) (by decide) hrax1 hrdx1
    rw [BitVec.add_zero] at hs341
    refine step_seq hc341 hs341 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := { rb1 with rflags := (computeSub .Q64 gp gp false rb1.rflags.df).2 }
    have hs344 := step_jcc_rel (cfg := cfg) (pc := base + 344#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .e rb2.rflags = true from by rw [evalCond_e_sub64 gp gp rb1.rflags.df]; simp] at hs344
    refine step_seq hc344 hs344 (by sep_perm) ?_
    simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
    have h352 : (344 + ([0x74#8, 0x06#8].length + 6)) = 352 := rfl
    rw [h352]
    have hs352 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 352#64) (disp := 0#64) (vOld := gp)
      (bs := [0x48#8, 0x89#8, 0x0a#8]) (base := .rdx) (src := .rcx) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rdx = endNode from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1],
        show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
        BitVec.add_zero] at hs352
    refine step_seq hc352 hs352 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre (by dsimp only [newSub, RbPtrZipperOwn, rbPlugZipper, rbZipperPar, RbPtrTree.rootPtr]; sep_perm)
      (hfin rb2
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rsp (by decide), hrsp])
        (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbx (by decide), hrbx])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbp (by decide), hrbp])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r12 (by decide), hr12])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r13 (by decide), hr13])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r14 (by decide), hr14])
        (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r15 (by decide), hr15]))
  | cons s rest' =>
    cases s with
    | left gpp gppb gppd gppsib =>
      dsimp only [rbZipperPar, RbPtrStep.nodePtr] at hrdx1
      have hrootEq : (rbPlugZipper (.left gpp gppb gppd gppsib :: rest')
          (.node gp true gpd u (.node p false pd plT prT))).rootPtr =
          (rbPlugZipper (.left gpp gppb gppd gppsib :: rest') newSub).rootPtr := by
        simp [rbPlugZipper, RbPtrStep.plug, rbPlugZipper_rootPtr]
      rw [hrootEq]
      have hs341 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 341#64) (disp := 0#64) (v := gp)
        (bs := [0x48#8, 0x3b#8, 0x02#8]) (reg := .rax) (base := .rdx) (rb := rb1) (q := .full)
        (vr := gp) (vb := gpp) (hext _) (by decide) (by decide) (by decide) hrax1 hrdx1
      rw [BitVec.add_zero] at hs341
      refine X86.Reaches.mono_pre
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn]; sep_perm) ?_
      refine step_seq hc341 hs341 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      let rb2 := { rb1 with rflags := (computeSub .Q64 gp gp false rb1.rflags.df).2 }
      have hs344 := step_jcc_rel (cfg := cfg) (pc := base + 344#64) (disp := 6#64)
        (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
      rw [show evalCond .e rb2.rflags = true from by rw [evalCond_e_sub64 gp gp rb1.rflags.df]; simp] at hs344
      refine step_seq hc344 hs344 (by sep_perm) ?_
      simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
      have h352 : (344 + ([0x74#8, 0x06#8].length + 6)) = 352 := rfl
      rw [h352]
      have hs352 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 352#64) (disp := 0#64) (vOld := gp)
        (bs := [0x48#8, 0x89#8, 0x0a#8]) (base := .rdx) (src := .rcx) (rb := rb2)
        (hext _) (by decide) (by decide) (by decide)
      rw [show rb2.readReg64 .rdx = gpp from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1],
          show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
          BitVec.add_zero] at hs352
      refine step_seq hc352 hs352 (by sep_perm) ?_
      rw [bv64_add_ofNat]
      refine X86.Reaches.mono_pre
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)
        (hfin rb2
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rsp (by decide), hrsp])
          (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbx (by decide), hrbx])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbp (by decide), hrbp])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r12 (by decide), hr12])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r13 (by decide), hr13])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r14 (by decide), hr14])
          (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r15 (by decide), hr15]))
    | right gpp gppb gppd gppsib =>
      dsimp only [rbZipperPar, RbPtrStep.nodePtr] at hrdx1
      have hrootEq : (rbPlugZipper (.right gpp gppb gppd gppsib :: rest')
          (.node gp true gpd u (.node p false pd plT prT))).rootPtr =
          (rbPlugZipper (.right gpp gppb gppd gppsib :: rest') newSub).rootPtr := by
        simp [rbPlugZipper, RbPtrStep.plug, rbPlugZipper_rootPtr]
      rw [hrootEq]
      have hneSub : gp ≠ gppsib.rootPtr →
          X86.Reaches cfg (base + 341#64)
            (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              X86.ptsToU64 endNode .full (rbPlugZipper (.right gpp gppb gppd gppsib :: rest') newSub).rootPtr ∗
              X86.ptsToU64 gpp .full gppsib.rootPtr ∗ X86.ptsToU64 (gpp + 8#64) .full gp ∗
              X86.ptsToU64 (gpp + 16#64) .full (rbZipperPar endNode rest') ∗
              X86.ptsToU8 (gpp + 24#64) .full (if gppb then 1#8 else 0#8) ∗ RbNodePay pay gpp gppd ∗
              RbPtrTreeOwn pay gpp gppsib ∗ RbPtrZipperOwn pay endNode gpp rest' ∗
              X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full plT.rootPtr ∗
              X86.ptsToU64 (gp + 16#64) .full gpp ∗
              X86.ptsToU8 (gp + 24#64) .full 0#8 ∗ RbNodePay pay gp gpd ∗
              RbPtrTreeOwn pay gp u ∗ RbPtrTreeOwn pay gp plT ∗
              X86.ptsToU64 p .full plT.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full prT.rootPtr ∗
              X86.ptsToU64 (p + 16#64) .full gpp ∗
              X86.ptsToU8 (p + 24#64) .full 1#8 ∗ RbNodePay pay p pd ∗
              RbPtrTreeOwn pay p prT)
            (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
              X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
        intro hneSib
        have hs341 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 341#64) (disp := 0#64) (v := gppsib.rootPtr)
          (bs := [0x48#8, 0x3b#8, 0x02#8]) (reg := .rax) (base := .rdx) (rb := rb1) (q := .full)
          (vr := gp) (vb := gpp) (hext _) (by decide) (by decide) (by decide) hrax1 hrdx1
        rw [BitVec.add_zero] at hs341
        refine step_seq hc341 hs341 (by sep_perm) ?_
        rw [bv64_add_ofNat]
        let rb2 := { rb1 with rflags := (computeSub .Q64 gp gppsib.rootPtr false rb1.rflags.df).2 }
        have hs344 := step_jcc_rel (cfg := cfg) (pc := base + 344#64) (disp := 6#64)
          (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
        rw [show evalCond .e rb2.rflags = false from by
          rw [evalCond_e_sub64 gp gppsib.rootPtr rb1.rflags.df]; simp [hneSib]] at hs344
        refine step_seq hc344 hs344 (by sep_perm) ?_
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
        have hs346 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 346#64) (disp := 8#64) (vOld := gp)
          (bs := [0x48#8, 0x89#8, 0x4a#8, 0x08#8]) (base := .rdx) (src := .rcx) (rb := rb2)
          (hext _) (by decide) (by decide) (by decide)
        rw [show rb2.readReg64 .rdx = gpp from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdx1],
            show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1]] at hs346
        refine step_seq hc346 hs346 (by sep_perm) ?_
        rw [bv64_add_ofNat]
        refine step_seq hc350 (step_jmp_rel (cfg := cfg) (pc := base + 350#64) (disp := 3#64)
          (bs := [0xeb#8, 0x03#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
        rw [bv64_add_ofNat, bv64_add_ofNat]
        have h355 : (350 + ([0xeb#8, 0x03#8].length + 3)) = 355 := rfl
        rw [h355]
        refine X86.Reaches.mono_pre
          (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm)
          (hfin rb2
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rsp (by decide), hrsp])
            (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbx (by decide), hrbx])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .rbp (by decide), hrbp])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r12 (by decide), hr12])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r13 (by decide), hr13])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r14 (by decide), hr14])
            (by dsimp only [rb2]; rw [readReg64_mk_flags, hreg1 .r15 (by decide), hr15]))
      refine X86.Reaches.mono_pre
        (by dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, rbZipperPar, RbPtrStep.nodePtr]; sep_perm) ?_
      cases gppsib with
      | empty =>
        refine X86.Reaches.mono_pre
          (X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay gp gpd ∗ _))
            (X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup)
              (by sep_perm : _ ⊢ (⌜RbNodeAddrWf gp⌝ ∗ _)))) ?_
        refine X86.reaches_pure_elim fun hwf =>
          X86.Reaches.mono_pre (by sep_perm) (hneSub hwf.1)
      | node sp sb sd sl sr =>
        refine X86.Reaches.mono_pre
          (P' := X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 sp .full sl.rootPtr ∗ _)
          (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
        refine reaches_ptsToU64_ne fun hne =>
          X86.Reaches.mono_pre
            (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
            (hneSub hne)

/-- Terminal RR/RL recolor + left-rotate on `gp` (`0x131..0x16a`). -/
theorem bal_left_rot_finish {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode gp p : BitVec 64} {cap bh : Nat}
    {gpd pd : α} {plT prT u : RbPtrTree α} {rest : List (RbPtrStep α)} {refTree : RbPtrTree α}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeBalanceAfterInsertCanonAtom pl slice = true)
    (hrdx : rbMid.readReg64 .rdx = p)
    (hrax : rbMid.readReg64 .rax = gp)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15)
    (hnewCwf : (RbPtrTree.node p true pd (.node gp false gpd u plT) prT).ColorWf)
    (hnewBh : (RbPtrTree.node p true pd (.node gp false gpd u plT) prT).blackHeight? = some (bh + 1))
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1))
    (hent : (rbPlugZipper rest (.node p true pd (.node gp false gpd u plT) prT)).toEntries = refTree.toEntries)
    (hallNe : (rbPlugZipper rest (.node p true pd (.node gp false gpd u plT) prT)).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeBalanceAfterInsertCanonAtom.id + 305#64)
      (X86.codeAt (pl.atomAddr treeBalanceAfterInsertCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd u (.node p false pd plT prT))).rootPtr ∗
        RbPtrZipperOwn pay endNode gp rest ∗
        X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
        X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗
        RbPtrTreeOwn pay gp u ∗
        X86.ptsToU64 p .full plT.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full prT.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full gp ∗
        X86.ptsToU8 (p + 24#64) .full 0#8 ∗ RbNodePay pay p pd ∗
        RbPtrTreeOwn pay p plT ∗ RbPtrTreeOwn pay p prT)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
  let base := pl.atomAddr treeBalanceAfterInsertCanonAtom.id
  have hc305 : X86.codeAt base slice ⊢ X86.codeAt (base + 305#64) [0xc6#8, 0x42#8, 0x18#8, 0x01#8] :=
    codeAt_atom_noReloc_eq (off := 305) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc309 : X86.codeAt base slice ⊢ X86.codeAt (base + 309#64) [0xc6#8, 0x40#8, 0x18#8, 0x00#8] :=
    codeAt_atom_noReloc_eq (off := 309) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc313 : X86.codeAt base slice ⊢ X86.codeAt (base + 313#64) [0x48#8, 0x8b#8, 0x48#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 313) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc317 : X86.codeAt base slice ⊢ X86.codeAt (base + 317#64) [0x48#8, 0x8b#8, 0x11#8] :=
    codeAt_atom_noReloc_eq (off := 317) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc320 : X86.codeAt base slice ⊢ X86.codeAt (base + 320#64) [0x48#8, 0x89#8, 0x50#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 320) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc324 : X86.codeAt base slice ⊢ X86.codeAt (base + 324#64) [0x48#8, 0x85#8, 0xd2#8] :=
    codeAt_atom_noReloc_eq (off := 324) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc327 : X86.codeAt base slice ⊢ X86.codeAt (base + 327#64) [0x74#8, 0x04#8] :=
    codeAt_atom_noReloc_eq (off := 327) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc329 : X86.codeAt base slice ⊢ X86.codeAt (base + 329#64) [0x48#8, 0x89#8, 0x42#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 329) (len := 4) hreal (by decide) (by decide) (by decide)
  -- 0x131: movb $1, [rdx+24] (`p.is_black = true`)
  have hs305 := step_mov_mem8_imm (cfg := cfg) (pc := base + 305#64) (disp := 24#64) (imm := 1#64)
    (bs := [0xc6#8, 0x42#8, 0x18#8, 0x01#8]) (base := .rdx) (rb := rbMid) (bOld := 0#8)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdx, show (1#64 : BitVec 64).truncate 8 = 1#8 from rfl] at hs305
  refine step_seq hc305 hs305 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x135: movb $0, [rax+24] (`gp.is_black = false`)
  have hs309 := step_mov_mem8_imm (cfg := cfg) (pc := base + 309#64) (disp := 24#64) (imm := 0#64)
    (bs := [0xc6#8, 0x40#8, 0x18#8, 0x00#8]) (base := .rax) (rb := rbMid) (bOld := 1#8)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrax, show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl] at hs309
  refine step_seq hc309 hs309 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x139: mov rcx, [rax+8] (= p)
  have hs313 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 313#64) (disp := 8#64) (v := p)
    (bs := [0x48#8, 0x8b#8, 0x48#8, 0x08#8]) (dst := .rcx) (base := .rax) (rb := rbMid) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrax] at hs313
  refine step_seq hc313 hs313 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rcx p
  -- 0x13d: mov rdx, [rcx] (= plT.rootPtr)
  have hs317 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 317#64) (disp := 0#64) (v := plT.rootPtr)
    (bs := [0x48#8, 0x8b#8, 0x11#8]) (dst := .rdx) (base := .rcx) (rb := rb1) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [show rb1.readReg64 .rcx = p from readReg64_writeReg64_eq _ _ _, BitVec.add_zero] at hs317
  refine step_seq hc317 hs317 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rdx plT.rootPtr
  have hrax2 : rb2.readReg64 .rax = gp := by
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrax]
  have hrcx2 : rb2.readReg64 .rcx = p := by
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hrdx2 : rb2.readReg64 .rdx = plT.rootPtr := readReg64_writeReg64_eq _ _ _
  -- 0x140: mov [rax+8], rdx (`gp.right = plT.rootPtr`)
  have hs320 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 320#64) (disp := 8#64) (vOld := p)
    (bs := [0x48#8, 0x89#8, 0x50#8, 0x08#8]) (base := .rax) (src := .rdx) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrax2, hrdx2] at hs320
  refine step_seq hc320 hs320 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x144: test rdx, rdx
  refine step_seq_af hc324 (step_test_reg64_self (cfg := cfg) (pc := base + 324#64) (r := .rdx)
    (bs := [0x48#8, 0x85#8, 0xd2#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb3 hag3 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs3, _, _, hdf3, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
  have hreg3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r := fun r => congrArg (fun f => f.get r) hregs3
  have hreg3_m : ∀ r, r ≠ .rcx → r ≠ .rdx → rb3.readReg64 r = rbMid.readReg64 r := fun r h1 h2 => by
    rw [hreg3 r]; dsimp only [rb2, rb1]
    rw [readReg64_writeReg64_ne _ h2.symm, readReg64_writeReg64_ne _ h1.symm]
  have hdf3' : rb3.rflags.df = rb.rflags.df := by
    rw [hdf3, computeLogicFlags_df]; dsimp only [rb2, rb1]; rw [rflags_writeReg64, rflags_writeReg64, hdf]
  have hzf3' : evalCond .e rb3.rflags = decide (plT.rootPtr = 0#64) := by
    change rb3.rflags.zf = decide (plT.rootPtr = 0#64)
    rw [hzf3, hrdx2]; exact evalCond_e_logic64 plT.rootPtr rb2.rflags.df
  -- 0x147: je +4 (to 0x14d)
  have hs327 := step_jcc_rel (cfg := cfg) (pc := base + 327#64) (disp := 4#64)
    (bs := [0x74#8, 0x04#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  rw [hzf3'] at hs327
  refine step_seq hc327 hs327 (by sep_perm) ?_
  cases plT with
  | empty =>
    simp only [RbPtrTree.rootPtr, decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h333 : (327 + ([0x74#8, 0x04#8].length + 4)) = 333 := rfl
    rw [h333]
    refine X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm)
      (bal_left_rot_link (rb := rb) (rbMid := rb3) (plT := .empty) (refTree := refTree)
        hext hreal (by rw [hreg3_m .rax (by decide) (by decide), hrax])
        (by rw [hreg3 .rcx, hrcx2]) (by rw [hreg3_m .rsp (by decide) (by decide), hrsp]) hdf3'
        (by rw [hreg3_m .rbx (by decide) (by decide), hrbx]) (by rw [hreg3_m .rbp (by decide) (by decide), hrbp])
        (by rw [hreg3_m .r12 (by decide) (by decide), hr12]) (by rw [hreg3_m .r13 (by decide) (by decide), hr13])
        (by rw [hreg3_m .r14 (by decide) (by decide), hr14]) (by rw [hreg3_m .r15 (by decide) (by decide), hr15])
        hnewCwf hnewBh hrestCwf hrestBh hent hallNe)
  | node bn bb bd bl br =>
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay p (.node bn bb bd bl br) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup)
          (by sep_perm : _ ⊢ (⌜RbNodeAddrWf bn⌝ ∗ (X86.codeAt base slice ∗ _))))) ?_
    refine X86.reaches_pure_elim fun hbnWf => ?_
    have hbnNe : bn ≠ 0#64 := hbnWf.1
    simp only [RbPtrTree.rootPtr, hbnNe, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hs329 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 329#64) (disp := 16#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x42#8, 0x10#8]) (base := .rdx) (src := .rax) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rdx = bn from by rw [hreg3 .rdx, hrdx2]; rfl,
        show rb3.readReg64 .rax = gp from by rw [hreg3_m .rax (by decide) (by decide), hrax]] at hs329
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay p (.node bn bb bd bl br) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbNode_reparent_parent) (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)))) ?_
    refine step_seq hc329 hs329 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre
      (X86.Entails.trans
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm :
          _ ⊢ (_ ∗ (X86.codeAt base slice ∗ X86.codeAt base slice ∗ ⌜RbNodeAddrWf bn⌝)))
        (X86.sepConj_elim_left _ _))
      (bal_left_rot_link (rb := rb) (rbMid := rb3) (plT := .node bn bb bd bl br) (refTree := refTree)
        hext hreal (by rw [hreg3_m .rax (by decide) (by decide), hrax])
        (by rw [hreg3 .rcx, hrcx2]) (by rw [hreg3_m .rsp (by decide) (by decide), hrsp]) hdf3'
        (by rw [hreg3_m .rbx (by decide) (by decide), hrbx]) (by rw [hreg3_m .rbp (by decide) (by decide), hrbp])
        (by rw [hreg3_m .r12 (by decide) (by decide), hr12]) (by rw [hreg3_m .r13 (by decide) (by decide), hr13])
        (by rw [hreg3_m .r14 (by decide) (by decide), hr14]) (by rw [hreg3_m .r15 (by decide) (by decide), hr15])
        hnewCwf hnewBh hrestCwf hrestBh hent hallNe)

/-! ## 3. Inner LR (`0x87..0xe8`) & RL (`0xae..0x12d`) Rotations -/

/-- LR pre-rotation (`0x87..0xe8`): left-rotates `p` (with right child `x`) under left-child slot
    of `gp`, then hands off to `bal_right_rot_finish` at `0xeb`. -/
theorem bal_lr_rot {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode gp p x : BitVec 64} {cap bh : Nat}
    {gpd pd xd : α} {psib xl xr u : RbPtrTree α} {rest : List (RbPtrStep α)} {refTree : RbPtrTree α}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeBalanceAfterInsertCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = gp) (hrcx : rbMid.readReg64 .rcx = p)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp) (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx) (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12) (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14) (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15)
    (hnewCwf : (RbPtrTree.node x true xd (.node p false pd psib xl) (.node gp false gpd xr u)).ColorWf)
    (hnewBh : (RbPtrTree.node x true xd (.node p false pd psib xl) (.node gp false gpd xr u)).blackHeight? = some (bh + 1))
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1))
    (hent : (rbPlugZipper rest (.node x true xd (.node p false pd psib xl) (.node gp false gpd xr u))).toEntries = refTree.toEntries)
    (hallNe : (rbPlugZipper rest (.node x true xd (.node p false pd psib xl) (.node gp false gpd xr u))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeBalanceAfterInsertCanonAtom.id + 135#64)
      (X86.codeAt (pl.atomAddr treeBalanceAfterInsertCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd (.node p false pd psib (.node x false xd xl xr)) u)).rootPtr ∗
        RbPtrZipperOwn pay endNode gp rest ∗
        X86.ptsToU64 gp .full p ∗ X86.ptsToU64 (gp + 8#64) .full u.rootPtr ∗
        X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
        X86.ptsToU64 p .full psib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full x ∗
        X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
        RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗
        X86.ptsToU64 x .full xl.rootPtr ∗ X86.ptsToU64 (x + 8#64) .full xr.rootPtr ∗
        X86.ptsToU64 (x + 16#64) .full p ∗ X86.ptsToU8 (x + 24#64) .full 0#8 ∗
        RbNodePay pay x xd ∗ RbPtrTreeOwn pay x xl ∗ RbPtrTreeOwn pay x xr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
  let base := pl.atomAddr treeBalanceAfterInsertCanonAtom.id
  have hc135 : X86.codeAt base slice ⊢ X86.codeAt (base + 135#64) [0x48#8, 0x8b#8, 0x71#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 135) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc139 : X86.codeAt base slice ⊢ X86.codeAt (base + 139#64) [0x48#8, 0x8b#8, 0x16#8] :=
    codeAt_atom_noReloc_eq (off := 139) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc142 : X86.codeAt base slice ⊢ X86.codeAt (base + 142#64) [0x48#8, 0x89#8, 0x51#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 142) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc146 : X86.codeAt base slice ⊢ X86.codeAt (base + 146#64) [0x48#8, 0x85#8, 0xd2#8] :=
    codeAt_atom_noReloc_eq (off := 146) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc149 : X86.codeAt base slice ⊢ X86.codeAt (base + 149#64) [0x74#8, 0x3f#8] :=
    codeAt_atom_noReloc_eq (off := 149) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc151 : X86.codeAt base slice ⊢ X86.codeAt (base + 151#64) [0x48#8, 0x89#8, 0x4a#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 151) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc155 : X86.codeAt base slice ⊢ X86.codeAt (base + 155#64) [0x48#8, 0x8b#8, 0x41#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 155) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc159 : X86.codeAt base slice ⊢ X86.codeAt (base + 159#64) [0x48#8, 0x3b#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 159) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc162 : X86.codeAt base slice ⊢ X86.codeAt (base + 162#64) [0x48#8, 0x89#8, 0x46#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 162) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc166 : X86.codeAt base slice ⊢ X86.codeAt (base + 166#64) [0x74#8, 0x32#8] :=
    codeAt_atom_noReloc_eq (off := 166) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc214 : X86.codeAt base slice ⊢ X86.codeAt (base + 214#64) [0x48#8, 0x89#8, 0x46#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 214) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc218 : X86.codeAt base slice ⊢ X86.codeAt (base + 218#64) [0x48#8, 0x89#8, 0x30#8] :=
    codeAt_atom_noReloc_eq (off := 218) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc221 : X86.codeAt base slice ⊢ X86.codeAt (base + 221#64) [0x48#8, 0x89#8, 0x0e#8] :=
    codeAt_atom_noReloc_eq (off := 221) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc224 : X86.codeAt base slice ⊢ X86.codeAt (base + 224#64) [0x48#8, 0x89#8, 0x71#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 224) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc228 : X86.codeAt base slice ⊢ X86.codeAt (base + 228#64) [0x48#8, 0x8b#8, 0x46#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 228) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc232 : X86.codeAt base slice ⊢ X86.codeAt (base + 232#64) [0x48#8, 0x8b#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 232) (len := 3) hreal (by decide) (by decide) (by decide)
  have hrootEq : (rbPlugZipper rest (.node gp true gpd (.node p false pd psib (.node x false xd xl xr)) u)).rootPtr =
      (rbPlugZipper rest (.node gp true gpd (.node x false xd (.node p false pd psib xl) xr) u)).rootPtr := by
    simp [rbPlugZipper_rootPtr]
  rw [hrootEq]
  -- Shared join at 0xda (`mov [rax], rsi; mov [rsi], rcx; mov [rcx+16], rsi; mov rax, [rsi+16]; mov rdx, [rax]`)
  have hjoin : ∀ (rbJ : X86Regs),
      rbJ.readReg64 .rax = gp → rbJ.readReg64 .rcx = p → rbJ.readReg64 .rsi = x →
      rbJ.readReg64 .rsp = rb.readReg64 .rsp → rbJ.rflags.df = rb.rflags.df →
      rbJ.readReg64 .rbx = rb.readReg64 .rbx → rbJ.readReg64 .rbp = rb.readReg64 .rbp →
      rbJ.readReg64 .r12 = rb.readReg64 .r12 → rbJ.readReg64 .r13 = rb.readReg64 .r13 →
      rbJ.readReg64 .r14 = rb.readReg64 .r14 → rbJ.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 218#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbJ ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd (.node x false xd (.node p false pd psib xl) xr) u)).rootPtr ∗
          RbPtrZipperOwn pay endNode gp rest ∗
          X86.ptsToU64 gp .full p ∗ X86.ptsToU64 (gp + 8#64) .full u.rootPtr ∗
          X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
          X86.ptsToU64 p .full psib.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full xl.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
          RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗ RbPtrTreeOwn pay p xl ∗
          X86.ptsToU64 x .full xl.rootPtr ∗ X86.ptsToU64 (x + 8#64) .full xr.rootPtr ∗
          X86.ptsToU64 (x + 16#64) .full gp ∗ X86.ptsToU8 (x + 24#64) .full 0#8 ∗
          RbNodePay pay x xd ∗ RbPtrTreeOwn pay x xr)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
    intro rbJ hraxJ hrcxJ hrsiJ hrspJ hdfJ hrbxJ hrbpJ hr12J hr13J hr14J hr15J
    have hs218 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 218#64) (disp := 0#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x30#8]) (base := .rax) (src := .rsi) (rb := rbJ)
      (hext _) (by decide) (by decide) (by decide)
    rw [hraxJ, hrsiJ, BitVec.add_zero] at hs218
    refine step_seq hc218 hs218 (by sep_perm) ?_; rw [bv64_add_ofNat]
    have hs221 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 221#64) (disp := 0#64) (vOld := xl.rootPtr)
      (bs := [0x48#8, 0x89#8, 0x0e#8]) (base := .rsi) (src := .rcx) (rb := rbJ)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrsiJ, hrcxJ, BitVec.add_zero] at hs221
    refine step_seq hc221 hs221 (by sep_perm) ?_; rw [bv64_add_ofNat]
    have hs224 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 224#64) (disp := 16#64) (vOld := gp)
      (bs := [0x48#8, 0x89#8, 0x71#8, 0x10#8]) (base := .rcx) (src := .rsi) (rb := rbJ)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrcxJ, hrsiJ] at hs224
    refine step_seq hc224 hs224 (by sep_perm) ?_; rw [bv64_add_ofNat]
    have hs228 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 228#64) (disp := 16#64) (v := gp)
      (bs := [0x48#8, 0x8b#8, 0x46#8, 0x10#8]) (dst := .rax) (base := .rsi) (rb := rbJ) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrsiJ] at hs228
    refine step_seq hc228 hs228 (by sep_perm) ?_; rw [bv64_add_ofNat]
    let rbK := rbJ.writeReg64 .rax gp
    have hs232 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 232#64) (disp := 0#64) (v := x)
      (bs := [0x48#8, 0x8b#8, 0x10#8]) (dst := .rdx) (base := .rax) (rb := rbK) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rbK.readReg64 .rax = gp from readReg64_writeReg64_eq _ _ _, BitVec.add_zero] at hs232
    refine step_seq hc232 hs232 (by sep_perm) ?_; rw [bv64_add_ofNat]
    let rbL := rbK.writeReg64 .rdx x
    have hregL : ∀ r, r ≠ .rdx → r ≠ .rax → rbL.readReg64 r = rbJ.readReg64 r := fun r h1 h2 => by
      dsimp only [rbL, rbK]; rw [readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
    refine X86.Reaches.mono_pre
      (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
      (bal_right_rot_finish (rb := rb) (rbMid := rbL) (p := x) (pd := xd)
        (plT := .node p false pd psib xl) (prT := xr) (refTree := refTree)
        hext hreal
        (by rw [hregL .rsi (by decide) (by decide), hrsiJ])
        (by dsimp only [rbL, rbK]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (readReg64_writeReg64_eq _ _ _)
        (by rw [hregL .rsp (by decide) (by decide), hrspJ])
        (by dsimp only [rbL, rbK]; rw [rflags_writeReg64, rflags_writeReg64, hdfJ])
        (by rw [hregL .rbx (by decide) (by decide), hrbxJ])
        (by rw [hregL .rbp (by decide) (by decide), hrbpJ])
        (by rw [hregL .r12 (by decide) (by decide), hr12J])
        (by rw [hregL .r13 (by decide) (by decide), hr13J])
        (by rw [hregL .r14 (by decide) (by decide), hr14J])
        (by rw [hregL .r15 (by decide) (by decide), hr15J])
        hnewCwf hnewBh hrestCwf hrestBh hent hallNe)
  -- 0x87: mov rsi, [rcx+8] (= x); 0x8b: mov rdx, [rsi] (= xl.rootPtr); 0x8e: mov [rcx+8], rdx
  have hs135 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 135#64) (disp := 8#64) (v := x)
    (bs := [0x48#8, 0x8b#8, 0x71#8, 0x08#8]) (dst := .rsi) (base := .rcx) (rb := rbMid) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrcx] at hs135
  refine step_seq hc135 hs135 (by sep_perm) ?_; rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rsi x
  have hs139 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 139#64) (disp := 0#64) (v := xl.rootPtr)
    (bs := [0x48#8, 0x8b#8, 0x16#8]) (dst := .rdx) (base := .rsi) (rb := rb1) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [show rb1.readReg64 .rsi = x from readReg64_writeReg64_eq _ _ _, BitVec.add_zero] at hs139
  refine step_seq hc139 hs139 (by sep_perm) ?_; rw [bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rdx xl.rootPtr
  have hrcx2 : rb2.readReg64 .rcx = p := by
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrcx]
  have hrdx2 : rb2.readReg64 .rdx = xl.rootPtr := readReg64_writeReg64_eq _ _ _
  have hrsi2 : rb2.readReg64 .rsi = x := by
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  have hs142 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 142#64) (disp := 8#64) (vOld := x)
    (bs := [0x48#8, 0x89#8, 0x51#8, 0x08#8]) (base := .rcx) (src := .rdx) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrcx2, hrdx2] at hs142
  refine step_seq hc142 hs142 (by sep_perm) ?_; rw [bv64_add_ofNat]
  refine step_seq_af hc146 (step_test_reg64_self (cfg := cfg) (pc := base + 146#64) (r := .rdx)
    (bs := [0x48#8, 0x85#8, 0xd2#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb3 hag3 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs3, _, _, hdf3, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
  have hreg3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r := fun r => congrArg (fun f => f.get r) hregs3
  have hreg3_m : ∀ r, r ≠ .rdx → r ≠ .rsi → rb3.readReg64 r = rbMid.readReg64 r := fun r h1 h2 => by
    rw [hreg3 r]; dsimp only [rb2, rb1]
    rw [readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
  have hdf3' : rb3.rflags.df = rb.rflags.df := by
    rw [hdf3, computeLogicFlags_df]; dsimp only [rb2, rb1]; rw [rflags_writeReg64, rflags_writeReg64, hdf]
  have hzf3' : evalCond .e rb3.rflags = decide (xl.rootPtr = 0#64) := by
    change rb3.rflags.zf = decide (xl.rootPtr = 0#64)
    rw [hzf3, hrdx2]; exact evalCond_e_logic64 xl.rootPtr rb2.rflags.df
  have hs149 := step_jcc_rel (cfg := cfg) (pc := base + 149#64) (disp := 63#64)
    (bs := [0x74#8, 0x3f#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  rw [hzf3'] at hs149
  refine step_seq hc149 hs149 (by sep_perm) ?_
  cases xl with
  | empty =>
    simp only [RbPtrTree.rootPtr, decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h214 : (149 + ([0x74#8, 0x3f#8].length + 63)) = 214 := rfl
    rw [h214]
    have hs214 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 214#64) (disp := 16#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x46#8, 0x10#8]) (base := .rsi) (src := .rax) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rsi = x from by rw [hreg3 .rsi, hrsi2],
        show rb3.readReg64 .rax = gp from by rw [hreg3_m .rax (by decide) (by decide), hrax]] at hs214
    refine step_seq hc214 hs214 (by sep_perm) ?_; rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm)
      (hjoin rb3
        (by rw [hreg3_m .rax (by decide) (by decide), hrax])
        (by rw [hreg3 .rcx, hrcx2]) (by rw [hreg3 .rsi, hrsi2])
        (by rw [hreg3_m .rsp (by decide) (by decide), hrsp]) hdf3'
        (by rw [hreg3_m .rbx (by decide) (by decide), hrbx]) (by rw [hreg3_m .rbp (by decide) (by decide), hrbp])
        (by rw [hreg3_m .r12 (by decide) (by decide), hr12]) (by rw [hreg3_m .r13 (by decide) (by decide), hr13])
        (by rw [hreg3_m .r14 (by decide) (by decide), hr14]) (by rw [hreg3_m .r15 (by decide) (by decide), hr15]))
  | node bn bb bd bl br =>
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay x (.node bn bb bd bl br) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup)
          (by sep_perm : _ ⊢ (⌜RbNodeAddrWf bn⌝ ∗ (X86.codeAt base slice ∗ _))))) ?_
    refine X86.reaches_pure_elim fun hbnWf => ?_
    have hbnNe : bn ≠ 0#64 := hbnWf.1
    simp only [RbPtrTree.rootPtr, hbnNe, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hs151 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 151#64) (disp := 16#64) (vOld := x)
      (bs := [0x48#8, 0x89#8, 0x4a#8, 0x10#8]) (base := .rdx) (src := .rcx) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rdx = bn from by rw [hreg3 .rdx, hrdx2]; rfl,
        show rb3.readReg64 .rcx = p from by rw [hreg3 .rcx, hrcx2]] at hs151
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay x (.node bn bb bd bl br) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbNode_reparent_parent) (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)))) ?_
    refine step_seq hc151 hs151 (by sep_perm) ?_; rw [bv64_add_ofNat]
    have hs155 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 155#64) (disp := 16#64) (v := gp)
      (bs := [0x48#8, 0x8b#8, 0x41#8, 0x10#8]) (dst := .rax) (base := .rcx) (rb := rb3) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rcx = p from by rw [hreg3 .rcx, hrcx2]] at hs155
    refine step_seq hc155 hs155 (by sep_perm) ?_; rw [bv64_add_ofNat]
    let rb4 := rb3.writeReg64 .rax gp
    have hrax4 : rb4.readReg64 .rax = gp := readReg64_writeReg64_eq _ _ _
    have hrcx4 : rb4.readReg64 .rcx = p := by dsimp only [rb4]; rw [readReg64_writeReg64_ne _ (by decide), hreg3 .rcx, hrcx2]
    have hrsi4 : rb4.readReg64 .rsi = x := by dsimp only [rb4]; rw [readReg64_writeReg64_ne _ (by decide), hreg3 .rsi, hrsi2]
    have hs159 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 159#64) (disp := 0#64) (v := p)
      (bs := [0x48#8, 0x3b#8, 0x08#8]) (reg := .rcx) (base := .rax) (rb := rb4) (q := .full)
      (vr := p) (vb := gp) (hext _) (by decide) (by decide) (by decide) hrcx4 hrax4
    rw [BitVec.add_zero] at hs159
    refine step_seq hc159 hs159 (by sep_perm) ?_; rw [bv64_add_ofNat]
    let rb5 := { rb4 with rflags := (computeSub .Q64 p p false rb4.rflags.df).2 }
    have hs162 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 162#64) (disp := 16#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x46#8, 0x10#8]) (base := .rsi) (src := .rax) (rb := rb5)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb5.readReg64 .rsi = x from by dsimp only [rb5]; rw [readReg64_mk_flags, hrsi4],
        show rb5.readReg64 .rax = gp from by dsimp only [rb5]; rw [readReg64_mk_flags, hrax4]] at hs162
    refine step_seq hc162 hs162 (by sep_perm) ?_; rw [bv64_add_ofNat]
    have hs166 := step_jcc_rel (cfg := cfg) (pc := base + 166#64) (disp := 50#64)
      (bs := [0x74#8, 0x32#8]) (cc := .e) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .e rb5.rflags = true from by rw [evalCond_e_sub64 p p rb4.rflags.df]; simp] at hs166
    refine step_seq hc166 hs166 (by sep_perm) ?_
    simp only [↓reduceIte]; rw [bv64_add_ofNat, bv64_add_ofNat]
    have h218 : (166 + ([0x74#8, 0x32#8].length + 50)) = 218 := rfl
    rw [h218]
    have hreg5_m : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → rb5.readReg64 r = rbMid.readReg64 r := fun r h1 h2 h3 => by
      dsimp only [rb5, rb4]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, hreg3_m r h2 h3]
    refine X86.Reaches.mono_pre
      (X86.Entails.trans
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm :
          _ ⊢ (_ ∗ (X86.codeAt base slice ∗ X86.codeAt base slice ∗ ⌜RbNodeAddrWf bn⌝)))
        (X86.sepConj_elim_left _ _))
      (hjoin rb5
        (by dsimp only [rb5]; rw [readReg64_mk_flags, hrax4])
        (by dsimp only [rb5]; rw [readReg64_mk_flags, hrcx4])
        (by dsimp only [rb5]; rw [readReg64_mk_flags, hrsi4])
        (by rw [hreg5_m .rsp (by decide) (by decide) (by decide), hrsp])
        (by dsimp only [rb5, rb4]; rw [computeSub_df, rflags_writeReg64, hdf3'])
        (by rw [hreg5_m .rbx (by decide) (by decide) (by decide), hrbx])
        (by rw [hreg5_m .rbp (by decide) (by decide) (by decide), hrbp])
        (by rw [hreg5_m .r12 (by decide) (by decide) (by decide), hr12])
        (by rw [hreg5_m .r13 (by decide) (by decide) (by decide), hr13])
        (by rw [hreg5_m .r14 (by decide) (by decide) (by decide), hr14])
        (by rw [hreg5_m .r15 (by decide) (by decide) (by decide), hr15]))

/-- RL pre-rotation (`0xae..0x12d`): right-rotates `p` (with left child `x`) under right-child slot
    of `gp`, then falls into `bal_left_rot_finish` at `0x131`. -/
theorem bal_rl_rot {α : Type} {cfg : RunCfg} {pl : LinkPlacement}
    {pay : BitVec 64 → α → X86.SepProp} {slice : List (BitVec 8)}
    {rb rbMid : X86Regs} {retAddr endNode gp p x : BitVec 64} {cap bh : Nat}
    {gpd pd xd : α} {psib xl xr u : RbPtrTree α} {rest : List (RbPtrStep α)} {refTree : RbPtrTree α}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeBalanceAfterInsertCanonAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = gp) (hrcx : rbMid.readReg64 .rcx = p) (hrdx : rbMid.readReg64 .rdx = x)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp) (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx) (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12) (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14) (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15)
    (hnewCwf : (RbPtrTree.node x true xd (.node gp false gpd u xl) (.node p false pd xr psib)).ColorWf)
    (hnewBh : (RbPtrTree.node x true xd (.node gp false gpd u xl) (.node p false pd xr psib)).blackHeight? = some (bh + 1))
    (hrestCwf : RbZipperColorWf rest) (hrestBh : RbZipperBh rest (bh + 1))
    (hent : (rbPlugZipper rest (.node x true xd (.node gp false gpd u xl) (.node p false pd xr psib))).toEntries = refTree.toEntries)
    (hallNe : (rbPlugZipper rest (.node x true xd (.node gp false gpd u xl) (.node p false pd xr psib))).AllPtrsNe endNode) :
    X86.Reaches cfg (pl.atomAddr treeBalanceAfterInsertCanonAtom.id + 174#64)
      (X86.codeAt (pl.atomAddr treeBalanceAfterInsertCanonAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd u (.node p false pd (.node x false xd xl xr) psib))).rootPtr ∗
        RbPtrZipperOwn pay endNode gp rest ∗
        X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
        X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
        X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
        X86.ptsToU64 p .full x ∗ X86.ptsToU64 (p + 8#64) .full psib.rootPtr ∗
        X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
        RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗
        X86.ptsToU64 x .full xl.rootPtr ∗ X86.ptsToU64 (x + 8#64) .full xr.rootPtr ∗
        X86.ptsToU64 (x + 16#64) .full p ∗ X86.ptsToU8 (x + 24#64) .full 0#8 ∗
        RbNodePay pay x xd ∗ RbPtrTreeOwn pay x xl ∗ RbPtrTreeOwn pay x xr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
  let base := pl.atomAddr treeBalanceAfterInsertCanonAtom.id
  have hc174 : X86.codeAt base slice ⊢ X86.codeAt (base + 174#64) [0x48#8, 0x8b#8, 0x72#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 174) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc178 : X86.codeAt base slice ⊢ X86.codeAt (base + 178#64) [0x48#8, 0x89#8, 0x31#8] :=
    codeAt_atom_noReloc_eq (off := 178) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc181 : X86.codeAt base slice ⊢ X86.codeAt (base + 181#64) [0x48#8, 0x85#8, 0xf6#8] :=
    codeAt_atom_noReloc_eq (off := 181) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc184 : X86.codeAt base slice ⊢ X86.codeAt (base + 184#64) [0x74#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 184) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc186 : X86.codeAt base slice ⊢ X86.codeAt (base + 186#64) [0x48#8, 0x89#8, 0x4e#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 186) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc190 : X86.codeAt base slice ⊢ X86.codeAt (base + 190#64) [0x48#8, 0x8b#8, 0x41#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 190) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc194 : X86.codeAt base slice ⊢ X86.codeAt (base + 194#64) [0x48#8, 0x89#8, 0x42#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 194) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc198 : X86.codeAt base slice ⊢ X86.codeAt (base + 198#64) [0x48#8, 0x3b#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 198) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc201 : X86.codeAt base slice ⊢ X86.codeAt (base + 201#64) [0x74#8, 0x57#8] :=
    codeAt_atom_noReloc_eq (off := 201) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc203 : X86.codeAt base slice ⊢ X86.codeAt (base + 203#64) [0x48#8, 0x89#8, 0x50#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 203) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc207 : X86.codeAt base slice ⊢ X86.codeAt (base + 207#64) [0xeb#8, 0x54#8] :=
    codeAt_atom_noReloc_eq (off := 207) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc293 : X86.codeAt base slice ⊢ X86.codeAt (base + 293#64) [0x48#8, 0x89#8, 0x4a#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 293) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc297 : X86.codeAt base slice ⊢ X86.codeAt (base + 297#64) [0x48#8, 0x89#8, 0x51#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 297) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc301 : X86.codeAt base slice ⊢ X86.codeAt (base + 301#64) [0x48#8, 0x8b#8, 0x42#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 301) (len := 4) hreal (by decide) (by decide) (by decide)
  have hrootEq : (rbPlugZipper rest (.node gp true gpd u (.node p false pd (.node x false xd xl xr) psib))).rootPtr =
      (rbPlugZipper rest (.node gp true gpd u (.node x false xd xl (.node p false pd xr psib)))).rootPtr := by
    simp [rbPlugZipper_rootPtr]
  rw [hrootEq]
  -- Shared join at 0xc2 (`mov [rdx+16], rax; cmp rcx, [rax]; je 0x122 [not taken]; mov [rax+8], rdx; jmp 0x125; ...`)
  have hjoin : ∀ (rbJ : X86Regs),
      rbJ.readReg64 .rax = gp → rbJ.readReg64 .rcx = p → rbJ.readReg64 .rdx = x →
      rbJ.readReg64 .rsp = rb.readReg64 .rsp → rbJ.rflags.df = rb.rflags.df →
      rbJ.readReg64 .rbx = rb.readReg64 .rbx → rbJ.readReg64 .rbp = rb.readReg64 .rbp →
      rbJ.readReg64 .r12 = rb.readReg64 .r12 → rbJ.readReg64 .r13 = rb.readReg64 .r13 →
      rbJ.readReg64 .r14 = rb.readReg64 .r14 → rbJ.readReg64 .r15 = rb.readReg64 .r15 →
      X86.Reaches cfg (base + 194#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbJ ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd u (.node x false xd xl (.node p false pd xr psib)))).rootPtr ∗
          RbPtrZipperOwn pay endNode gp rest ∗
          X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
          X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
          X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
          X86.ptsToU64 p .full xr.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full psib.rootPtr ∗
          X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
          RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗ RbPtrTreeOwn pay p xr ∗
          X86.ptsToU64 x .full xl.rootPtr ∗ X86.ptsToU64 (x + 8#64) .full xr.rootPtr ∗
          X86.ptsToU64 (x + 16#64) .full p ∗ X86.ptsToU8 (x + 24#64) .full 0#8 ∗
          RbNodePay pay x xd ∗ RbPtrTreeOwn pay x xl)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
    intro rbJ hraxJ hrcxJ hrdxJ hrspJ hdfJ hrbxJ hrbpJ hr12J hr13J hr14J hr15J
    have hneU : p ≠ u.rootPtr →
        X86.Reaches cfg (base + 194#64)
          (X86.codeAt base slice ∗ X86.regsOwn rbJ ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            X86.ptsToU64 endNode .full (rbPlugZipper rest (.node gp true gpd u (.node x false xd xl (.node p false pd xr psib)))).rootPtr ∗
            RbPtrZipperOwn pay endNode gp rest ∗
            X86.ptsToU64 gp .full u.rootPtr ∗ X86.ptsToU64 (gp + 8#64) .full p ∗
            X86.ptsToU64 (gp + 16#64) .full (rbZipperPar endNode rest) ∗
            X86.ptsToU8 (gp + 24#64) .full 1#8 ∗ RbNodePay pay gp gpd ∗ RbPtrTreeOwn pay gp u ∗
            X86.ptsToU64 p .full xr.rootPtr ∗ X86.ptsToU64 (p + 8#64) .full psib.rootPtr ∗
            X86.ptsToU64 (p + 16#64) .full gp ∗ X86.ptsToU8 (p + 24#64) .full 0#8 ∗
            RbNodePay pay p pd ∗ RbPtrTreeOwn pay p psib ∗ RbPtrTreeOwn pay p xr ∗
            X86.ptsToU64 x .full xl.rootPtr ∗ X86.ptsToU64 (x + 8#64) .full xr.rootPtr ∗
            X86.ptsToU64 (x + 16#64) .full p ∗ X86.ptsToU8 (x + 24#64) .full 0#8 ∗
            RbNodePay pay x xd ∗ RbPtrTreeOwn pay x xl)
          (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
            X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ RbBalPost pay endNode refTree) := by
      intro hne
      have hs194 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 194#64) (disp := 16#64) (vOld := p)
        (bs := [0x48#8, 0x89#8, 0x42#8, 0x10#8]) (base := .rdx) (src := .rax) (rb := rbJ)
        (hext _) (by decide) (by decide) (by decide)
      rw [hrdxJ, hraxJ] at hs194
      refine step_seq hc194 hs194 (by sep_perm) ?_; rw [bv64_add_ofNat]
      have hs198 := step_cmp_rm64_clean (cfg := cfg) (pc := base + 198#64) (disp := 0#64) (v := u.rootPtr)
        (bs := [0x48#8, 0x3b#8, 0x08#8]) (reg := .rcx) (base := .rax) (rb := rbJ) (q := .full)
        (vr := p) (vb := gp) (hext _) (by decide) (by decide) (by decide) hrcxJ hraxJ
      rw [BitVec.add_zero] at hs198
      refine step_seq hc198 hs198 (by sep_perm) ?_; rw [bv64_add_ofNat]
      let rbK := { rbJ with rflags := (computeSub .Q64 p u.rootPtr false rbJ.rflags.df).2 }
      have hs201 := step_jcc_rel (cfg := cfg) (pc := base + 201#64) (disp := 87#64)
        (bs := [0x74#8, 0x57#8]) (cc := .e) (rb := rbK) (hext _) (by decide) (by decide) (by decide)
      rw [show evalCond .e rbK.rflags = false from by rw [evalCond_e_sub64 p u.rootPtr rbJ.rflags.df]; simp [hne]] at hs201
      refine step_seq hc201 hs201 (by sep_perm) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv64_add_ofNat]
      have hs203 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 203#64) (disp := 8#64) (vOld := p)
        (bs := [0x48#8, 0x89#8, 0x50#8, 0x08#8]) (base := .rax) (src := .rdx) (rb := rbK)
        (hext _) (by decide) (by decide) (by decide)
      rw [show rbK.readReg64 .rax = gp from by dsimp only [rbK]; rw [readReg64_mk_flags, hraxJ],
          show rbK.readReg64 .rdx = x from by dsimp only [rbK]; rw [readReg64_mk_flags, hrdxJ]] at hs203
      refine step_seq hc203 hs203 (by sep_perm) ?_; rw [bv64_add_ofNat]
      refine step_seq hc207 (step_jmp_rel (cfg := cfg) (pc := base + 207#64) (disp := 84#64)
        (bs := [0xeb#8, 0x54#8]) (rb := rbK) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
      rw [bv64_add_ofNat, bv64_add_ofNat]
      have h293 : (207 + ([0xeb#8, 0x54#8].length + 84)) = 293 := rfl
      rw [h293]
      have hs293 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 293#64) (disp := 8#64) (vOld := xr.rootPtr)
        (bs := [0x48#8, 0x89#8, 0x4a#8, 0x08#8]) (base := .rdx) (src := .rcx) (rb := rbK)
        (hext _) (by decide) (by decide) (by decide)
      rw [show rbK.readReg64 .rdx = x from by dsimp only [rbK]; rw [readReg64_mk_flags, hrdxJ],
          show rbK.readReg64 .rcx = p from by dsimp only [rbK]; rw [readReg64_mk_flags, hrcxJ]] at hs293
      refine step_seq hc293 hs293 (by sep_perm) ?_; rw [bv64_add_ofNat]
      have hs297 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 297#64) (disp := 16#64) (vOld := gp)
        (bs := [0x48#8, 0x89#8, 0x51#8, 0x10#8]) (base := .rcx) (src := .rdx) (rb := rbK)
        (hext _) (by decide) (by decide) (by decide)
      rw [show rbK.readReg64 .rcx = p from by dsimp only [rbK]; rw [readReg64_mk_flags, hrcxJ],
          show rbK.readReg64 .rdx = x from by dsimp only [rbK]; rw [readReg64_mk_flags, hrdxJ]] at hs297
      refine step_seq hc297 hs297 (by sep_perm) ?_; rw [bv64_add_ofNat]
      have hs301 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 301#64) (disp := 16#64) (v := gp)
        (bs := [0x48#8, 0x8b#8, 0x42#8, 0x10#8]) (dst := .rax) (base := .rdx) (rb := rbK) (q := .full)
        (hext _) (by decide) (by decide) (by decide)
      rw [show rbK.readReg64 .rdx = x from by dsimp only [rbK]; rw [readReg64_mk_flags, hrdxJ]] at hs301
      refine step_seq hc301 hs301 (by sep_perm) ?_; rw [bv64_add_ofNat]
      let rbL := rbK.writeReg64 .rax gp
      have hregL : ∀ r, r ≠ .rax → rbL.readReg64 r = rbJ.readReg64 r := fun r h1 => by
        dsimp only [rbL, rbK]; rw [readReg64_writeReg64_ne _ h1.symm, readReg64_mk_flags]
      refine X86.Reaches.mono_pre
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
        (bal_left_rot_finish (rb := rb) (rbMid := rbL) (p := x) (pd := xd)
          (plT := xl) (prT := .node p false pd xr psib) (refTree := refTree)
          hext hreal
          (by rw [hregL .rdx (by decide), hrdxJ])
          (readReg64_writeReg64_eq _ _ _)
          (by rw [hregL .rsp (by decide), hrspJ])
          (by dsimp only [rbL, rbK]; rw [rflags_writeReg64, computeSub_df, hdfJ])
          (by rw [hregL .rbx (by decide), hrbxJ])
          (by rw [hregL .rbp (by decide), hrbpJ])
          (by rw [hregL .r12 (by decide), hr12J])
          (by rw [hregL .r13 (by decide), hr13J])
          (by rw [hregL .r14 (by decide), hr14J])
          (by rw [hregL .r15 (by decide), hr15J])
          hnewCwf hnewBh hrestCwf hrestBh hent hallNe)
    cases u with
    | empty =>
      refine X86.Reaches.mono_pre
        (X86.Entails.trans (by sep_perm : _ ⊢ (RbNodePay pay p pd ∗ _))
          (X86.Entails.trans (X86.sepConj_mono_left _ rbNodePay_wf_dup)
            (by sep_perm : _ ⊢ (⌜RbNodeAddrWf p⌝ ∗ _)))) ?_
      refine X86.reaches_pure_elim fun hwf =>
        X86.Reaches.mono_pre (by sep_perm) (hneU hwf.1)
    | node un ub ud ul ur =>
      refine X86.Reaches.mono_pre
        (P' := X86.ptsToU64 p .full xr.rootPtr ∗ X86.ptsToU64 un .full ul.rootPtr ∗ _)
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm) ?_
      refine reaches_ptsToU64_ne fun hne =>
        X86.Reaches.mono_pre
          (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm)
          (hneU hne)
  -- 0xae: mov rsi, [rdx+8] (= xr.rootPtr); 0xb2: mov [rcx], rsi; 0xb5: test rsi, rsi; 0xb8: je 0xc2
  have hs174 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 174#64) (disp := 8#64) (v := xr.rootPtr)
    (bs := [0x48#8, 0x8b#8, 0x72#8, 0x08#8]) (dst := .rsi) (base := .rdx) (rb := rbMid) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdx] at hs174
  refine step_seq hc174 hs174 (by sep_perm) ?_; rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rsi xr.rootPtr
  have hrcx1 : rb1.readReg64 .rcx = p := by dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide), hrcx]
  have hrsi1 : rb1.readReg64 .rsi = xr.rootPtr := readReg64_writeReg64_eq _ _ _
  have hs178 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 178#64) (disp := 0#64) (vOld := x)
    (bs := [0x48#8, 0x89#8, 0x31#8]) (base := .rcx) (src := .rsi) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrcx1, hrsi1, BitVec.add_zero] at hs178
  refine step_seq hc178 hs178 (by sep_perm) ?_; rw [bv64_add_ofNat]
  refine step_seq_af hc181 (step_test_reg64_self (cfg := cfg) (pc := base + 181#64) (r := .rsi)
    (bs := [0x48#8, 0x85#8, 0xf6#8]) (rb := rb1) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb2 hag2 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_all hag2
  have hreg2 : ∀ r, rb2.readReg64 r = rb1.readReg64 r := fun r => congrArg (fun f => f.get r) hregs2
  have hreg2_m : ∀ r, r ≠ .rsi → rb2.readReg64 r = rbMid.readReg64 r := fun r hne => by
    rw [hreg2 r]; dsimp only [rb1]; rw [readReg64_writeReg64_ne _ hne.symm]
  have hdf2' : rb2.rflags.df = rb.rflags.df := by rw [hdf2, computeLogicFlags_df, rflags_writeReg64, hdf]
  have hzf2' : evalCond .e rb2.rflags = decide (xr.rootPtr = 0#64) := by
    change rb2.rflags.zf = decide (xr.rootPtr = 0#64)
    rw [hzf2, hrsi1]; exact evalCond_e_logic64 xr.rootPtr rb1.rflags.df
  have hs184 := step_jcc_rel (cfg := cfg) (pc := base + 184#64) (disp := 8#64)
    (bs := [0x74#8, 0x08#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
  rw [hzf2'] at hs184
  refine step_seq hc184 hs184 (by sep_perm) ?_
  cases xr with
  | empty =>
    simp only [RbPtrTree.rootPtr, decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h194 : (184 + ([0x74#8, 0x08#8].length + 8)) = 194 := rfl
    rw [h194]
    refine X86.Reaches.mono_pre (by dsimp only [RbPtrTreeOwn, RbPtrTree.rootPtr]; sep_perm)
      (hjoin rb2
        (by rw [hreg2_m .rax (by decide), hrax])
        (by rw [hreg2_m .rcx (by decide), hrcx])
        (by rw [hreg2_m .rdx (by decide), hrdx])
        (by rw [hreg2_m .rsp (by decide), hrsp]) hdf2'
        (by rw [hreg2_m .rbx (by decide), hrbx]) (by rw [hreg2_m .rbp (by decide), hrbp])
        (by rw [hreg2_m .r12 (by decide), hr12]) (by rw [hreg2_m .r13 (by decide), hr13])
        (by rw [hreg2_m .r14 (by decide), hr14]) (by rw [hreg2_m .r15 (by decide), hr15]))
  | node bn bb bd bl br =>
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay x (.node bn bb bd bl br) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbPtrTreeOwn_node_wf_dup)
          (by sep_perm : _ ⊢ (⌜RbNodeAddrWf bn⌝ ∗ (X86.codeAt base slice ∗ _))))) ?_
    refine X86.reaches_pure_elim fun hbnWf => ?_
    have hbnNe : bn ≠ 0#64 := hbnWf.1
    simp only [RbPtrTree.rootPtr, hbnNe, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hs186 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 186#64) (disp := 16#64) (vOld := x)
      (bs := [0x48#8, 0x89#8, 0x4e#8, 0x10#8]) (base := .rsi) (src := .rcx) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rsi = bn from by rw [hreg2 .rsi, hrsi1]; rfl,
        show rb2.readReg64 .rcx = p from by rw [hreg2_m .rcx (by decide), hrcx]] at hs186
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm : _ ⊢ (RbPtrTreeOwn pay x (.node bn bb bd bl br) ∗ _))
        (X86.Entails.trans (X86.sepConj_mono_left _ rbNode_reparent_parent) (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)))) ?_
    refine step_seq hc186 hs186 (by sep_perm) ?_; rw [bv64_add_ofNat]
    have hs190 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 190#64) (disp := 16#64) (v := gp)
      (bs := [0x48#8, 0x8b#8, 0x41#8, 0x10#8]) (dst := .rax) (base := .rcx) (rb := rb2) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rcx = p from by rw [hreg2_m .rcx (by decide), hrcx]] at hs190
    refine step_seq hc190 hs190 (by sep_perm) ?_; rw [bv64_add_ofNat]
    let rb3 := rb2.writeReg64 .rax gp
    have hreg3_m : ∀ r, r ≠ .rax → r ≠ .rsi → rb3.readReg64 r = rbMid.readReg64 r := fun r h1 h2 => by
      dsimp only [rb3]; rw [readReg64_writeReg64_ne _ h1.symm, hreg2_m r h2]
    refine X86.Reaches.mono_pre
      (X86.Entails.trans
        (by dsimp only [RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]; sep_perm :
          _ ⊢ (_ ∗ (X86.codeAt base slice ∗ X86.codeAt base slice ∗ ⌜RbNodeAddrWf bn⌝)))
        (X86.sepConj_elim_left _ _))
      (hjoin rb3 (readReg64_writeReg64_eq _ _ _)
        (by rw [hreg3_m .rcx (by decide) (by decide), hrcx])
        (by rw [hreg3_m .rdx (by decide) (by decide), hrdx])
        (by rw [hreg3_m .rsp (by decide) (by decide), hrsp])
        (by dsimp only [rb3]; rw [rflags_writeReg64, hdf2'])
        (by rw [hreg3_m .rbx (by decide) (by decide), hrbx]) (by rw [hreg3_m .rbp (by decide) (by decide), hrbp])
        (by rw [hreg3_m .r12 (by decide) (by decide), hr12]) (by rw [hreg3_m .r13 (by decide) (by decide), hr13])
        (by rw [hreg3_m .r14 (by decide) (by decide), hr14]) (by rw [hreg3_m .r15 (by decide) (by decide), hr15]))

end VerifiedLibraries.LibcxxX86

end
