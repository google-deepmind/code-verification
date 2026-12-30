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
# LLVM `libc++` `std::__tree` Rotation Proofs (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRot`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proofs for the two zero-relocation x86-64
`<__tree>` rotation primitives matched against `RbTreeAtoms`:
1. `__tree_left_rotate` (`treeLeftRotateCanonAtom`, `50` B, `16` insns, `0` stack)
2. `__tree_right_rotate` (`treeRightRotateCanonAtom`, `50` B, `16` insns, `0` stack)
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

private theorem finish_ret_drop_rb {cfg : RunCfg} {pc retAddr : BitVec 64} {cap : Nat}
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

private theorem sysvPreserved_ret_rb {rb rbPre : X86Regs}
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

private theorem readRets_writeRsp_rb {rbPre : X86Regs} {newRsp v : BitVec 64}
    (hrax : rbPre.readReg64 .rax = v) :
    readCallConvRets sysv6Cc (rbPre.writeReg64 .rsp newRsp) = [.int .w64 v] := by
  change [Val.int .w64 ((rbPre.writeReg64 .rsp newRsp).readReg64 .rax)] = [Val.int .w64 v]
  rw [readReg64_writeReg64_ne _ (by decide), hrax]

/-! ## 1. `__tree_left_rotate` & `__tree_right_rotate` -/

/-- Pre/post ownership for `__tree_left_rotate(x)` where `y = x.right ≠ 0`, `b = y.left`,
    `p = x.parent`, and `isLeft` records whether `x` is `p`'s left child (`p.left = x`) or
    right child (`p.left = pOther ≠ x ∧ p.right = x`). -/
@[expose] def treeLeftRotateSpec (x y b p pOther : BitVec 64) (isLeft : Bool) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 x) ∧ (isLeft = false → pOther ≠ x)⌝ ∗
        X86.ptsToU64 (x + 8#64) .full y ∗ X86.ptsToU64 (x + 16#64) .full p ∗
        X86.ptsToU64 y .full b ∗ X86.ptsToU64 (y + 16#64) .full x ∗
        (if b = 0#64 then X86.emp else X86.ptsToU64 (b + 16#64) .full y) ∗
        (if isLeft then X86.ptsToU64 p .full x
         else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full x)
      post := fun _ _ =>
        X86.ptsToU64 (x + 8#64) .full b ∗ X86.ptsToU64 (x + 16#64) .full y ∗
        X86.ptsToU64 y .full x ∗ X86.ptsToU64 (y + 16#64) .full p ∗
        (if b = 0#64 then X86.emp else X86.ptsToU64 (b + 16#64) .full x) ∗
        (if isLeft then X86.ptsToU64 p .full y
         else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full y) }

/-- Second half (`0x14..0x31`) of `__tree_left_rotate`, factored with opaque `rbMid`. -/
private theorem tree_left_rotate_tail {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rbMid : X86Regs} {retAddr x y b p pOther : BitVec 64}
    {isLeft : Bool} {cap : Nat} {BRes : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeLeftRotateCanonAtom pl slice = true)
    (hneOther : isLeft = false → pOther ≠ x)
    (hrdi : rbMid.readReg64 .rdi = x)
    (hrax : rbMid.readReg64 .rax = y)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15) :
    let base := pl.atomAddr treeLeftRotateCanonAtom.id
    X86.Reaches cfg (base + 20#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (x + 8#64) .full b ∗ X86.ptsToU64 (x + 16#64) .full p ∗
        X86.ptsToU64 y .full b ∗ X86.ptsToU64 (y + 16#64) .full x ∗ BRes ∗
        (if isLeft then X86.ptsToU64 p .full x
         else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full x))
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 (x + 8#64) .full b ∗ X86.ptsToU64 (x + 16#64) .full y ∗
        X86.ptsToU64 y .full x ∗ X86.ptsToU64 (y + 16#64) .full p ∗ BRes ∗
        (if isLeft then X86.ptsToU64 p .full y
         else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full y)) := by
  intro base
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0x48#8, 0x8b#8, 0x4f#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 20) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 24#64) [0x48#8, 0x89#8, 0x48#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 24) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x48#8, 0x3b#8, 0x39#8] :=
    codeAt_atom_noReloc_eq (off := 28) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 31#64) [0x74#8, 0x06#8] :=
    codeAt_atom_noReloc_eq (off := 31) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc42 : X86.codeAt base slice ⊢ X86.codeAt (base + 42#64) [0x48#8, 0x89#8, 0x38#8] :=
    codeAt_atom_noReloc_eq (off := 42) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc45 : X86.codeAt base slice ⊢ X86.codeAt (base + 45#64) [0x48#8, 0x89#8, 0x47#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 45) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc49 : X86.codeAt base slice ⊢ X86.codeAt (base + 49#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 49) (len := 1) hreal (by decide) (by decide) (by decide)
  -- 0x14: mov rcx, [rdi + 16] (= p)
  have hs20 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 20#64) (disp := 16#64) (v := p)
    (bs := [0x48#8, 0x8b#8, 0x4f#8, 0x10#8]) (dst := .rcx) (base := .rdi) (rb := rbMid) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi] at hs20
  refine step_seq hc20 hs20 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rcx p
  -- 0x18: mov [rax + 16], rcx (y.parent := p)
  have hs24 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 24#64) (disp := 16#64) (vOld := x)
    (bs := [0x48#8, 0x89#8, 0x48#8, 0x10#8]) (base := .rax) (src := .rcx) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  have hrax1 : rb1.readReg64 .rax = y := by rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrdi1 : rb1.readReg64 .rdi = x := by rw [readReg64_writeReg64_ne _ (by decide), hrdi]
  have hrcx1 : rb1.readReg64 .rcx = p := readReg64_writeReg64_eq _ _ _
  rw [hrax1, hrcx1] at hs24
  refine step_seq hc24 hs24 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  cases isLeft
  · -- isLeft = false: p.left = pOther ≠ x, p.right = x
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : pOther ≠ x := hneOther rfl
    -- 0x1c: cmp rdi, [rcx]
    have hs28 := step_cmp_reg64_mem64 (cfg := cfg) (pc := base + 28#64) (disp := 0#64) (v := pOther)
      (bs := [0x48#8, 0x3b#8, 0x39#8]) (reg := .rdi) (base := .rcx) (rb := rb1) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at hs28
    rw [hrdi1, hrcx1, BitVec.add_zero] at hs28
    refine step_seq hc28 hs28 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := { rb1 with rflags := (computeSub .Q64 x pOther false rb1.rflags.df).2 }
    -- 0x1f: je +6 (not taken!)
    have hs31 := step_jcc_rel (cfg := cfg) (pc := base + 31#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .e rb2.rflags = false from by
      rw [evalCond_e_sub64 x pOther rb1.rflags.df]; simp [hne.symm]] at hs31
    refine step_seq hc31 hs31 (by sep_perm) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    -- 0x21: mov [rcx + 8], rax; 0x25: jmp +3 (to 0x2a)
    have hc33 : X86.codeAt base slice ⊢ X86.codeAt (base + 33#64) [0x48#8, 0x89#8, 0x41#8, 0x08#8] :=
      codeAt_atom_noReloc_eq (off := 33) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc37 : X86.codeAt base slice ⊢ X86.codeAt (base + 37#64) [0xeb#8, 0x03#8] :=
      codeAt_atom_noReloc_eq (off := 37) (len := 2) hreal (by decide) (by decide) (by decide)
    have hs33 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 33#64) (disp := 8#64) (vOld := x)
      (bs := [0x48#8, 0x89#8, 0x41#8, 0x08#8]) (base := .rcx) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
        show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1]] at hs33
    refine step_seq hc33 hs33 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine step_seq hc37 (step_jmp_rel (cfg := cfg) (pc := base + 37#64) (disp := 3#64)
      (bs := [0xeb#8, 0x03#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h42 : (37 + ([0xeb#8, 0x03#8].length + 3)) = 42 := rfl
    rw [h42]
    -- 0x2a: mov [rax], rdi (y.left := x); 0x2d: mov [rdi + 16], rax (x.parent := y); 0x31: ret
    have hs42 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 42#64) (disp := 0#64) (vOld := b)
      (bs := [0x48#8, 0x89#8, 0x38#8]) (base := .rax) (src := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1],
        show rb2.readReg64 .rdi = x from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdi1],
        BitVec.add_zero] at hs42
    refine step_seq hc42 hs42 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hs45 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 45#64) (disp := 16#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x47#8, 0x10#8]) (base := .rdi) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rdi = x from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdi1],
        show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1]] at hs45
    refine step_seq hc45 hs45 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine finish_ret_drop_rb (rbPre := rb2)
      (PostRes := X86.ptsToU64 (x + 8#64) .full b ∗ X86.ptsToU64 (x + 16#64) .full y ∗
        X86.ptsToU64 y .full x ∗ X86.ptsToU64 (y + 16#64) .full p ∗ BRes ∗
        X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full y)
      (hext _) hc49
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsp])
      ?_ (by sep_perm) X86.Entails.rfl
    exact sysvPreserved_ret_rb
      (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrbx])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrbp])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr12])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr13])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr14])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr15])
  · -- isLeft = true: p.left = x
    simp only [↓reduceIte]
    have hs28 := step_cmp_reg64_mem64 (cfg := cfg) (pc := base + 28#64) (disp := 0#64) (v := x)
      (bs := [0x48#8, 0x3b#8, 0x39#8]) (reg := .rdi) (base := .rcx) (rb := rb1) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at hs28
    rw [hrdi1, hrcx1, BitVec.add_zero] at hs28
    refine step_seq hc28 hs28 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := { rb1 with rflags := (computeSub .Q64 x x false rb1.rflags.df).2 }
    have hs31 := step_jcc_rel (cfg := cfg) (pc := base + 31#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .e rb2.rflags = true from by
      rw [evalCond_e_sub64 x x rb1.rflags.df]; simp] at hs31
    refine step_seq hc31 hs31 (by sep_perm) ?_
    simp only [↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h39 : (31 + ([0x74#8, 0x06#8].length + 6)) = 39 := rfl
    rw [h39]
    -- 0x27: mov [rcx], rax (p.left := y)
    have hc39 : X86.codeAt base slice ⊢ X86.codeAt (base + 39#64) [0x48#8, 0x89#8, 0x01#8] :=
      codeAt_atom_noReloc_eq (off := 39) (len := 3) hreal (by decide) (by decide) (by decide)
    have hs39 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 39#64) (disp := 0#64) (vOld := x)
      (bs := [0x48#8, 0x89#8, 0x01#8]) (base := .rcx) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
        show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1],
        BitVec.add_zero] at hs39
    refine step_seq hc39 hs39 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    -- 0x2a: mov [rax], rdi; 0x2d: mov [rdi + 16], rax; 0x31: ret
    have hs42 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 42#64) (disp := 0#64) (vOld := b)
      (bs := [0x48#8, 0x89#8, 0x38#8]) (base := .rax) (src := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1],
        show rb2.readReg64 .rdi = x from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdi1],
        BitVec.add_zero] at hs42
    refine step_seq hc42 hs42 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hs45 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 45#64) (disp := 16#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x47#8, 0x10#8]) (base := .rdi) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rdi = x from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdi1],
        show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1]] at hs45
    refine step_seq hc45 hs45 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine finish_ret_drop_rb (rbPre := rb2)
      (PostRes := X86.ptsToU64 (x + 8#64) .full b ∗ X86.ptsToU64 (x + 16#64) .full y ∗
        X86.ptsToU64 y .full x ∗ X86.ptsToU64 (y + 16#64) .full p ∗ BRes ∗
        X86.ptsToU64 p .full y)
      (hext _) hc49
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsp])
      ?_ (by sep_perm) X86.Entails.rfl
    exact sysvPreserved_ret_rb
      (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrbx])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrbp])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr12])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr13])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr14])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr15])

theorem libcxx_tree_left_rotate_fnSpecAt {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (x y b p pOther : BitVec 64) (isLeft : Bool)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hMatch : isTreeLeftRotateAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (treeLeftRotateSpec x y b p pOther isLeft) := by
  have hmatch' : atom.bytes = treeLeftRotateCanonAtom.bytes ∧ atom.relocs = [] := by
    simpa [isTreeLeftRotateAtom, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] using hMatch
  have htrans := codeAtomLoaded_of_zeroReloc_match atom treeLeftRotateCanonAtom pl
    hmatch'.1 hmatch'.2 rfl rfl
  let pl' := remapAtomPl pl atom.id treeLeftRotateCanonAtom.id
  have haddr : pl.atomAddr atom.id = pl'.atomAddr treeLeftRotateCanonAtom.id :=
    (remapAtomPl_atomAddr_self pl atom.id treeLeftRotateCanonAtom.id).symm
  rw [haddr]
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl'.atomAddr treeLeftRotateCanonAtom.id
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.trans hCode htrans)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [treeLeftRotateSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 x) ∧
        (isLeft = false → pOther ≠ x)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨harg, hneOther⟩ => ?_
  have hrdi : rb.readReg64 .rdi = x := by injection harg with h; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x48#8, 0x8b#8, 0x47#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x8b#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 4) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x48#8, 0x89#8, 0x4f#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 7) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 11#64) [0x48#8, 0x85#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq (off := 11) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc14 : X86.codeAt base slice ⊢ X86.codeAt (base + 14#64) [0x74#8, 0x04#8] :=
    codeAt_atom_noReloc_eq (off := 14) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      X86.ptsToU64 (x + 8#64) .full y ∗ X86.ptsToU64 (x + 16#64) .full p ∗
      X86.ptsToU64 y .full b ∗ X86.ptsToU64 (y + 16#64) .full x ∗
      (if b = 0#64 then X86.emp else X86.ptsToU64 (b + 16#64) .full y) ∗
      (if isLeft then X86.ptsToU64 p .full x
       else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full x)))
    (by sep_perm) ?_
  -- 0x00: mov rax, [rdi + 8] (= y)
  have hs0 := step_mov_reg64_mem64 (cfg := cfg) (pc := base) (disp := 8#64) (v := y)
    (bs := [0x48#8, 0x8b#8, 0x47#8, 0x08#8]) (dst := .rax) (base := .rdi) (rb := rb) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi] at hs0
  refine step_seq hc0 hs0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax y
  -- 0x04: mov rcx, [rax] (= b)
  have hs4 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 4#64) (disp := 0#64) (v := b)
    (bs := [0x48#8, 0x8b#8, 0x08#8]) (dst := .rcx) (base := .rax) (rb := rb1) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [readReg64_writeReg64_eq, BitVec.add_zero] at hs4
  refine step_seq hc4 hs4 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rcx b
  -- 0x07: mov [rdi + 8], rcx (x.right := b)
  have hs7 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 7#64) (disp := 8#64) (vOld := y)
    (bs := [0x48#8, 0x89#8, 0x4f#8, 0x08#8]) (base := .rdi) (src := .rcx) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  have hrdi2 : rb2.readReg64 .rdi = x := by
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi]
  rw [hrdi2, show rb2.readReg64 .rcx = b from readReg64_writeReg64_eq _ _ _] at hs7
  refine step_seq hc7 hs7 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x0b: test rcx, rcx
  refine step_seq_af hc11 (step_test_reg64_self (cfg := cfg) (pc := base + 11#64) (r := .rcx)
    (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb3 hag3 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs3, _, _, hdf3, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
  have hreg3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregs3
  have hreg3_rb : ∀ r, r ≠ .rcx → r ≠ .rax → rb3.readReg64 r = rb.readReg64 r := by
    intro r h1 h2
    rw [hreg3 r]; dsimp only [rb2, rb1]
    rw [readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
  have hdf3' : rb3.rflags.df = rb.rflags.df := by
    rw [hdf3, computeLogicFlags_df]; rfl
  have hzf3' : evalCond .e rb3.rflags = decide (b = 0#64) := by
    change rb3.rflags.zf = decide (b = 0#64)
    rw [hzf3, show rb2.readReg64 .rcx = b from readReg64_writeReg64_eq _ _ _]
    exact evalCond_e_logic64 b rb2.rflags.df
  -- 0x0e: je +4 (to 0x14)
  have hs14 := step_jcc_rel (cfg := cfg) (pc := base + 14#64) (disp := 4#64)
    (bs := [0x74#8, 0x04#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  rw [hzf3'] at hs14
  refine step_seq hc14 hs14 (by sep_perm) ?_
  by_cases hb0 : b = 0#64
  · subst hb0
    simp only [decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h20 : (14 + ([0x74#8, 0x04#8].length + 4)) = 20 := rfl
    rw [h20]
    refine X86.Reaches.mono_pre (by sep_perm)
      (tree_left_rotate_tail (rb := rb) (rbMid := rb3) (BRes := X86.emp)
        hext hreal hneOther
        (by rw [hreg3_rb .rdi (by decide) (by decide), hrdi])
        (by rw [hreg3 .rax]; dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (hreg3_rb .rsp (by decide) (by decide)) hdf3'
        (hreg3_rb .rbx (by decide) (by decide)) (hreg3_rb .rbp (by decide) (by decide))
        (hreg3_rb .r12 (by decide) (by decide)) (hreg3_rb .r13 (by decide) (by decide))
        (hreg3_rb .r14 (by decide) (by decide)) (hreg3_rb .r15 (by decide) (by decide)))
  · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x48#8, 0x89#8, 0x79#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 16) (len := 4) hreal (by decide) (by decide) (by decide)
    -- 0x10: mov [rcx + 16], rdi (b.parent := x)
    have hs16 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 16#64) (disp := 16#64) (vOld := y)
      (bs := [0x48#8, 0x89#8, 0x79#8, 0x10#8]) (base := .rcx) (src := .rdi) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rcx = b from by rw [hreg3 .rcx]; exact readReg64_writeReg64_eq _ _ _,
        show rb3.readReg64 .rdi = x from by rw [hreg3_rb .rdi (by decide) (by decide), hrdi]] at hs16
    refine step_seq hc16 hs16 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre (by sep_perm)
      (tree_left_rotate_tail (rb := rb) (rbMid := rb3) (BRes := X86.ptsToU64 (b + 16#64) .full x)
        hext hreal hneOther
        (by rw [hreg3_rb .rdi (by decide) (by decide), hrdi])
        (by rw [hreg3 .rax]; dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (hreg3_rb .rsp (by decide) (by decide)) hdf3'
        (hreg3_rb .rbx (by decide) (by decide)) (hreg3_rb .rbp (by decide) (by decide))
        (hreg3_rb .r12 (by decide) (by decide)) (hreg3_rb .r13 (by decide) (by decide))
        (hreg3_rb .r14 (by decide) (by decide)) (hreg3_rb .r15 (by decide) (by decide)))

/-- Pre/post ownership for `__tree_right_rotate(x)` where `y = x.left ≠ 0`, `b = y.right`,
    `p = x.parent`, and `isLeft` records whether `x` is `p`'s left child or right child. -/
@[expose] def treeRightRotateSpec (x y b p pOther : BitVec 64) (isLeft : Bool) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.head? = some (.int .w64 x) ∧ (isLeft = false → pOther ≠ x)⌝ ∗
        X86.ptsToU64 x .full y ∗ X86.ptsToU64 (x + 16#64) .full p ∗
        X86.ptsToU64 (y + 8#64) .full b ∗ X86.ptsToU64 (y + 16#64) .full x ∗
        (if b = 0#64 then X86.emp else X86.ptsToU64 (b + 16#64) .full y) ∗
        (if isLeft then X86.ptsToU64 p .full x
         else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full x)
      post := fun _ _ =>
        X86.ptsToU64 x .full b ∗ X86.ptsToU64 (x + 16#64) .full y ∗
        X86.ptsToU64 (y + 8#64) .full x ∗ X86.ptsToU64 (y + 16#64) .full p ∗
        (if b = 0#64 then X86.emp else X86.ptsToU64 (b + 16#64) .full x) ∗
        (if isLeft then X86.ptsToU64 p .full y
         else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full y) }

private theorem tree_right_rotate_tail {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rbMid : X86Regs} {retAddr x y b p pOther : BitVec 64}
    {isLeft : Bool} {cap : Nat} {BRes : X86.SepProp}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice treeRightRotateCanonAtom pl slice = true)
    (hneOther : isLeft = false → pOther ≠ x)
    (hrdi : rbMid.readReg64 .rdi = x) (hrax : rbMid.readReg64 .rax = y)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp) (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx) (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12) (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14) (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15) :
    let base := pl.atomAddr treeRightRotateCanonAtom.id
    X86.Reaches cfg (base + 19#64)
      (X86.codeAt base slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 x .full b ∗ X86.ptsToU64 (x + 16#64) .full p ∗
        X86.ptsToU64 (y + 8#64) .full b ∗ X86.ptsToU64 (y + 16#64) .full x ∗ BRes ∗
        (if isLeft then X86.ptsToU64 p .full x
         else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full x))
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 x .full b ∗ X86.ptsToU64 (x + 16#64) .full y ∗
        X86.ptsToU64 (y + 8#64) .full x ∗ X86.ptsToU64 (y + 16#64) .full p ∗ BRes ∗
        (if isLeft then X86.ptsToU64 p .full y
         else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full y)) := by
  intro base
  have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x48#8, 0x8b#8, 0x4f#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 19) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x48#8, 0x89#8, 0x48#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 23) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0x48#8, 0x3b#8, 0x39#8] :=
    codeAt_atom_noReloc_eq (off := 27) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc30 : X86.codeAt base slice ⊢ X86.codeAt (base + 30#64) [0x74#8, 0x06#8] :=
    codeAt_atom_noReloc_eq (off := 30) (len := 2) hreal (by decide) (by decide) (by decide)
  have hc41 : X86.codeAt base slice ⊢ X86.codeAt (base + 41#64) [0x48#8, 0x89#8, 0x78#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 41) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc45 : X86.codeAt base slice ⊢ X86.codeAt (base + 45#64) [0x48#8, 0x89#8, 0x47#8, 0x10#8] :=
    codeAt_atom_noReloc_eq (off := 45) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc49 : X86.codeAt base slice ⊢ X86.codeAt (base + 49#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq (off := 49) (len := 1) hreal (by decide) (by decide) (by decide)
  have hs19 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 19#64) (disp := 16#64) (v := p)
    (bs := [0x48#8, 0x8b#8, 0x4f#8, 0x10#8]) (dst := .rcx) (base := .rdi) (rb := rbMid) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi] at hs19
  refine step_seq hc19 hs19 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb1 := rbMid.writeReg64 .rcx p
  have hrax1 : rb1.readReg64 .rax = y := by rw [readReg64_writeReg64_ne _ (by decide), hrax]
  have hrdi1 : rb1.readReg64 .rdi = x := by rw [readReg64_writeReg64_ne _ (by decide), hrdi]
  have hrcx1 : rb1.readReg64 .rcx = p := readReg64_writeReg64_eq _ _ _
  have hs23 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 23#64) (disp := 16#64) (vOld := x)
    (bs := [0x48#8, 0x89#8, 0x48#8, 0x10#8]) (base := .rax) (src := .rcx) (rb := rb1)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrax1, hrcx1] at hs23
  refine step_seq hc23 hs23 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : pOther ≠ x := hneOther rfl
    have hs27 := step_cmp_reg64_mem64 (cfg := cfg) (pc := base + 27#64) (disp := 0#64) (v := pOther)
      (bs := [0x48#8, 0x3b#8, 0x39#8]) (reg := .rdi) (base := .rcx) (rb := rb1) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at hs27
    rw [hrdi1, hrcx1, BitVec.add_zero] at hs27
    refine step_seq hc27 hs27 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := { rb1 with rflags := (computeSub .Q64 x pOther false rb1.rflags.df).2 }
    have hs30 := step_jcc_rel (cfg := cfg) (pc := base + 30#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .e rb2.rflags = false from by
      rw [evalCond_e_sub64 x pOther rb1.rflags.df]; simp [hne.symm]] at hs30
    refine step_seq hc30 hs30 (by sep_perm) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0x48#8, 0x89#8, 0x41#8, 0x08#8] :=
      codeAt_atom_noReloc_eq (off := 32) (len := 4) hreal (by decide) (by decide) (by decide)
    have hc36 : X86.codeAt base slice ⊢ X86.codeAt (base + 36#64) [0xeb#8, 0x03#8] :=
      codeAt_atom_noReloc_eq (off := 36) (len := 2) hreal (by decide) (by decide) (by decide)
    have hs32 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 32#64) (disp := 8#64) (vOld := x)
      (bs := [0x48#8, 0x89#8, 0x41#8, 0x08#8]) (base := .rcx) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
        show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1]] at hs32
    refine step_seq hc32 hs32 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine step_seq hc36 (step_jmp_rel (cfg := cfg) (pc := base + 36#64) (disp := 3#64)
      (bs := [0xeb#8, 0x03#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h41 : (36 + ([0xeb#8, 0x03#8].length + 3)) = 41 := rfl
    rw [h41]
    have hs41 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 41#64) (disp := 8#64) (vOld := b)
      (bs := [0x48#8, 0x89#8, 0x78#8, 0x08#8]) (base := .rax) (src := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1],
        show rb2.readReg64 .rdi = x from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdi1]] at hs41
    refine step_seq hc41 hs41 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hs45 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 45#64) (disp := 16#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x47#8, 0x10#8]) (base := .rdi) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rdi = x from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdi1],
        show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1]] at hs45
    refine step_seq hc45 hs45 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine finish_ret_drop_rb (rbPre := rb2)
      (PostRes := X86.ptsToU64 x .full b ∗ X86.ptsToU64 (x + 16#64) .full y ∗
        X86.ptsToU64 (y + 8#64) .full x ∗ X86.ptsToU64 (y + 16#64) .full p ∗ BRes ∗
        X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full y)
      (hext _) hc49
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsp])
      ?_ (by sep_perm) X86.Entails.rfl
    exact sysvPreserved_ret_rb
      (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrbx])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrbp])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr12])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr13])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr14])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr15])
  · simp only [↓reduceIte]
    have hs27 := step_cmp_reg64_mem64 (cfg := cfg) (pc := base + 27#64) (disp := 0#64) (v := x)
      (bs := [0x48#8, 0x3b#8, 0x39#8]) (reg := .rdi) (base := .rcx) (rb := rb1) (q := .full)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at hs27
    rw [hrdi1, hrcx1, BitVec.add_zero] at hs27
    refine step_seq hc27 hs27 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb2 := { rb1 with rflags := (computeSub .Q64 x x false rb1.rflags.df).2 }
    have hs30 := step_jcc_rel (cfg := cfg) (pc := base + 30#64) (disp := 6#64)
      (bs := [0x74#8, 0x06#8]) (cc := .e) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [show evalCond .e rb2.rflags = true from by
      rw [evalCond_e_sub64 x x rb1.rflags.df]; simp] at hs30
    refine step_seq hc30 hs30 (by sep_perm) ?_
    simp only [↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h38 : (30 + ([0x74#8, 0x06#8].length + 6)) = 38 := rfl
    rw [h38]
    have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 38#64) [0x48#8, 0x89#8, 0x01#8] :=
      codeAt_atom_noReloc_eq (off := 38) (len := 3) hreal (by decide) (by decide) (by decide)
    have hs38 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 38#64) (disp := 0#64) (vOld := x)
      (bs := [0x48#8, 0x89#8, 0x01#8]) (base := .rcx) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rcx = p from by dsimp only [rb2]; rw [readReg64_mk_flags, hrcx1],
        show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1],
        BitVec.add_zero] at hs38
    refine step_seq hc38 hs38 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hs41 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 41#64) (disp := 8#64) (vOld := b)
      (bs := [0x48#8, 0x89#8, 0x78#8, 0x08#8]) (base := .rax) (src := .rdi) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1],
        show rb2.readReg64 .rdi = x from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdi1]] at hs41
    refine step_seq hc41 hs41 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    have hs45 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 45#64) (disp := 16#64) (vOld := p)
      (bs := [0x48#8, 0x89#8, 0x47#8, 0x10#8]) (base := .rdi) (src := .rax) (rb := rb2)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb2.readReg64 .rdi = x from by dsimp only [rb2]; rw [readReg64_mk_flags, hrdi1],
        show rb2.readReg64 .rax = y from by dsimp only [rb2]; rw [readReg64_mk_flags, hrax1]] at hs45
    refine step_seq hc45 hs45 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine finish_ret_drop_rb (rbPre := rb2)
      (PostRes := X86.ptsToU64 x .full b ∗ X86.ptsToU64 (x + 16#64) .full y ∗
        X86.ptsToU64 (y + 8#64) .full x ∗ X86.ptsToU64 (y + 16#64) .full p ∗ BRes ∗
        X86.ptsToU64 p .full y)
      (hext _) hc49
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsp])
      ?_ (by sep_perm) X86.Entails.rfl
    exact sysvPreserved_ret_rb
      (by dsimp only [rb2, rb1]; rw [computeSub_df, rflags_writeReg64, hdf])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrbx])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrbp])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr12])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr13])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr14])
      (by dsimp only [rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hr15])

theorem libcxx_tree_right_rotate_fnSpecAt {cfg : RunCfg} {atom : CodeAtom} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (x y b p pOther : BitVec 64) (isLeft : Bool)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hMatch : isTreeRightRotateAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx (treeRightRotateSpec x y b p pOther isLeft) := by
  have hmatch' : atom.bytes = treeRightRotateCanonAtom.bytes ∧ atom.relocs = [] := by
    simpa [isTreeRightRotateAtom, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] using hMatch
  have htrans := codeAtomLoaded_of_zeroReloc_match atom treeRightRotateCanonAtom pl
    hmatch'.1 hmatch'.2 rfl rfl
  let pl' := remapAtomPl pl atom.id treeRightRotateCanonAtom.id
  have haddr : pl.atomAddr atom.id = pl'.atomAddr treeRightRotateCanonAtom.id :=
    (remapAtomPl_atomAddr_self pl atom.id treeRightRotateCanonAtom.id).symm
  rw [haddr]
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl'.atomAddr treeRightRotateCanonAtom.id
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.Entails.trans hCode htrans)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).head? = some (Val.int .w64 (rb.readReg64 .rdi)) := rfl
  dsimp only [treeRightRotateSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜some (Val.int .w64 (rb.readReg64 .rdi)) = some (Val.int .w64 x) ∧
        (isLeft = false → pOther ≠ x)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨harg, hneOther⟩ => ?_
  have hrdi : rb.readReg64 .rdi = x := by injection harg with h; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x48#8, 0x8b#8, 0x07#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x8b#8, 0x48#8, 0x08#8] :=
    codeAt_atom_noReloc_eq (off := 3) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x48#8, 0x89#8, 0x0f#8] :=
    codeAt_atom_noReloc_eq (off := 7) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [0x48#8, 0x85#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq (off := 10) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [0x74#8, 0x04#8] :=
    codeAt_atom_noReloc_eq (off := 13) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      X86.ptsToU64 x .full y ∗ X86.ptsToU64 (x + 16#64) .full p ∗
      X86.ptsToU64 (y + 8#64) .full b ∗ X86.ptsToU64 (y + 16#64) .full x ∗
      (if b = 0#64 then X86.emp else X86.ptsToU64 (b + 16#64) .full y) ∗
      (if isLeft then X86.ptsToU64 p .full x
       else X86.ptsToU64 p .full pOther ∗ X86.ptsToU64 (p + 8#64) .full x)))
    (by sep_perm) ?_
  -- 0x00: mov rax, [rdi] (= y)
  have hs0 := step_mov_reg64_mem64 (cfg := cfg) (pc := base) (disp := 0#64) (v := y)
    (bs := [0x48#8, 0x8b#8, 0x07#8]) (dst := .rax) (base := .rdi) (rb := rb) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi, BitVec.add_zero] at hs0
  refine step_seq hc0 hs0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax y
  -- 0x03: mov rcx, [rax + 8] (= b)
  have hs3 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 3#64) (disp := 8#64) (v := b)
    (bs := [0x48#8, 0x8b#8, 0x48#8, 0x08#8]) (dst := .rcx) (base := .rax) (rb := rb1) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [readReg64_writeReg64_eq] at hs3
  refine step_seq hc3 hs3 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rcx b
  -- 0x07: mov [rdi], rcx (x.left := b)
  have hs7 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 7#64) (disp := 0#64) (vOld := y)
    (bs := [0x48#8, 0x89#8, 0x0f#8]) (base := .rdi) (src := .rcx) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  have hrdi2 : rb2.readReg64 .rdi = x := by
    dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi]
  rw [hrdi2, show rb2.readReg64 .rcx = b from readReg64_writeReg64_eq _ _ _, BitVec.add_zero] at hs7
  refine step_seq hc7 hs7 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  -- 0x0a: test rcx, rcx
  refine step_seq_af hc10 (step_test_reg64_self (cfg := cfg) (pc := base + 10#64) (r := .rcx)
    (bs := [0x48#8, 0x85#8, 0xc9#8]) (rb := rb2) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb3 hag3 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs3, _, _, hdf3, hzf3, _, _, _⟩ := agreeExcept_af_all hag3
  have hreg3 : ∀ r, rb3.readReg64 r = rb2.readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregs3
  have hreg3_rb : ∀ r, r ≠ .rcx → r ≠ .rax → rb3.readReg64 r = rb.readReg64 r := by
    intro r h1 h2
    rw [hreg3 r]; dsimp only [rb2, rb1]
    rw [readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h2.symm]
  have hdf3' : rb3.rflags.df = rb.rflags.df := by
    rw [hdf3, computeLogicFlags_df]; rfl
  have hzf3' : evalCond .e rb3.rflags = decide (b = 0#64) := by
    change rb3.rflags.zf = decide (b = 0#64)
    rw [hzf3, show rb2.readReg64 .rcx = b from readReg64_writeReg64_eq _ _ _]
    exact evalCond_e_logic64 b rb2.rflags.df
  have hs13 := step_jcc_rel (cfg := cfg) (pc := base + 13#64) (disp := 4#64)
    (bs := [0x74#8, 0x04#8]) (cc := .e) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
  rw [hzf3'] at hs13
  refine step_seq hc13 hs13 (by sep_perm) ?_
  by_cases hb0 : b = 0#64
  · subst hb0
    simp only [decide_true, ↓reduceIte]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have h19 : (13 + ([0x74#8, 0x04#8].length + 4)) = 19 := rfl
    rw [h19]
    refine X86.Reaches.mono_pre (by sep_perm)
      (tree_right_rotate_tail (rb := rb) (rbMid := rb3) (BRes := X86.emp)
        hext hreal hneOther
        (by rw [hreg3_rb .rdi (by decide) (by decide), hrdi])
        (by rw [hreg3 .rax]; dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (hreg3_rb .rsp (by decide) (by decide)) hdf3'
        (hreg3_rb .rbx (by decide) (by decide)) (hreg3_rb .rbp (by decide) (by decide))
        (hreg3_rb .r12 (by decide) (by decide)) (hreg3_rb .r13 (by decide) (by decide))
        (hreg3_rb .r14 (by decide) (by decide)) (hreg3_rb .r15 (by decide) (by decide)))
  · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat]
    have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0x48#8, 0x89#8, 0x79#8, 0x10#8] :=
      codeAt_atom_noReloc_eq (off := 15) (len := 4) hreal (by decide) (by decide) (by decide)
    have hs15 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 15#64) (disp := 16#64) (vOld := y)
      (bs := [0x48#8, 0x89#8, 0x79#8, 0x10#8]) (base := .rcx) (src := .rdi) (rb := rb3)
      (hext _) (by decide) (by decide) (by decide)
    rw [show rb3.readReg64 .rcx = b from by rw [hreg3 .rcx]; exact readReg64_writeReg64_eq _ _ _,
        show rb3.readReg64 .rdi = x from by rw [hreg3_rb .rdi (by decide) (by decide), hrdi]] at hs15
    refine step_seq hc15 hs15 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    refine X86.Reaches.mono_pre (by sep_perm)
      (tree_right_rotate_tail (rb := rb) (rbMid := rb3) (BRes := X86.ptsToU64 (b + 16#64) .full x)
        hext hreal hneOther
        (by rw [hreg3_rb .rdi (by decide) (by decide), hrdi])
        (by rw [hreg3 .rax]; dsimp only [rb2, rb1]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (hreg3_rb .rsp (by decide) (by decide)) hdf3'
        (hreg3_rb .rbx (by decide) (by decide)) (hreg3_rb .rbp (by decide) (by decide))
        (hreg3_rb .r12 (by decide) (by decide)) (hreg3_rb .r13 (by decide) (by decide))
        (hreg3_rb .r14 (by decide) (by decide)) (hreg3_rb .r15 (by decide) (by decide)))


end VerifiedLibraries.LibcxxX86

end
