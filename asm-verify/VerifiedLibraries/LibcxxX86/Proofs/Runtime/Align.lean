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
public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::align` Runtime Proof (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.Align`)

Layout-parametric `ProofLib.X86.ABI.FnSpecAt` proof for `std::__1::align` (`memory.cpp`,
`std_1_alignAtom`, `58` B, `0` relocs, `0` stack) covering insufficient space, alignment overflow,
and aligned success.
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

private theorem finish_ret_drop_a {cfg : RunCfg} {pc retAddr : BitVec 64} {cap : Nat}
    {C Pre PostRes Drop : X86.SepProp} {postFun : X86Regs → X86.SepProp} {rb rbPre : X86Regs}
    [X86.SepPersistent C]
    (hext : cfg.prog.externAt? pc = none) (hcRet : C ⊢ X86.codeAt pc [0xc3#8])
    (hrsp : rbPre.readReg64 .rsp = rb.readReg64 .rsp)
    (hpres : SysvPreserved sysv6Cc rb (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    (hpre : Pre ⊢ ((C ∗ X86.regsOwn rbPre ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ PostRes) ∗ Drop))
    (hpost : PostRes ⊢ postFun (rbPre.writeReg64 .rsp (rb.readReg64 .rsp + 8#64))) :
    X86.Reaches cfg pc Pre (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs,
      ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      postFun rb') :=
  finish_ret_step hext hcRet hrsp hpres (X86.Entails.trans hpre (X86.sepConj_elim_left _ _)) hpost

private theorem sysvPreserved_ret {rb rbPre : X86Regs}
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

private theorem readRets_writeRsp {rbPre : X86Regs} {newRsp v : BitVec 64}
    (hrax : rbPre.readReg64 .rax = v) :
    readCallConvRets sysv6Cc (rbPre.writeReg64 .rsp newRsp) = [.int .w64 v] := by
  change [Val.int .w64 ((rbPre.writeReg64 .rsp newRsp).readReg64 .rax)] = [Val.int .w64 v]
  rw [readReg64_writeReg64_ne _ (by decide), hrax]

/-- Clean `sub dst, src` step without `let`/`have` wrappers or `computeSub` in the register value. -/
private theorem step_sub64_clean {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs} {a b : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length))
    (ha : rb.readReg64 dst = a) (hb : rb.readReg64 src = b) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb.writeReg64 dst (a - b) with
          rflags := (computeSub .Q64 a b false rb.rflags.df).2 }) := by
  have h := step_sub_reg64_reg64 (cfg := cfg) (pc := pc) (bs := bs) (dst := dst) (src := src)
    (rb := rb) hext hpos hle15 hdec
  rw [ha, hb] at h
  simpa only [sub64_compute_val] using h

private theorem step_add64_imm_clean {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs} {a : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length))
    (ha : rb.readReg64 r = a) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb.writeReg64 r (a + imm) with
          rflags := (computeAdd .Q64 a imm false rb.rflags.df).2 }) := by
  have h := step_add_reg64_imm (cfg := cfg) (pc := pc) (imm := imm) (bs := bs) (r := r)
    (rb := rb) hext hpos hle15 hdec
  rw [ha] at h
  simpa only [add64_compute_val] using h

private theorem step_neg64_clean {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs} {a : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .neg .Q64 (.reg r), bs.length))
    (ha : rb.readReg64 r = a) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb.writeReg64 r (0#64 - a) with
          rflags := (computeSub .Q64 0#64 a false rb.rflags.df).2 }) := by
  have h := step_neg_reg64 (cfg := cfg) (pc := pc) (bs := bs) (r := r)
    (rb := rb) hext hpos hle15 hdec
  rw [ha] at h
  simpa only [sub64_compute_val] using h

private theorem step_cmp64_clean {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {a b : Reg64} {rb : X86Regs} {va vb : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg a) (.reg b), bs.length))
    (ha : rb.readReg64 a = va) (hb : rb.readReg64 b = vb) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn { rb with rflags := (computeSub .Q64 va vb false rb.rflags.df).2 }) := by
  have h := step_cmp_reg64_reg64 (cfg := cfg) (pc := pc) (bs := bs) (a := a) (b := b)
    (rb := rb) hext hpos hle15 hdec
  rw [ha, hb] at h
  exact h

/-- Pure specification of `std::__1::align(alignment, size, ptr, space)`: returns
    `some (alignedPtr, remainingSpace)` on success, or `none` if insufficient space. -/
@[expose] def stdAlignResult (alignment size ptrVal spaceVal : BitVec 64) :
    Option (BitVec 64 × BitVec 64) :=
  if spaceVal.toNat < size.toNat then none
  else
    let aligned := (ptrVal + alignment + 0xffffffffffffffff#64) &&& (0#64 - alignment)
    let diff := aligned - ptrVal
    if (spaceVal - size).toNat < diff.toNat then none
    else some (aligned, spaceVal - diff)

@[expose] def stdAlignPost (ptrAddr spaceAddr ptrVal spaceVal : BitVec 64)
    (res : Option (BitVec 64 × BitVec 64)) (rets : List Val) : X86.SepProp :=
  match res with
  | none =>
    ⌜rets = [.int .w64 0#64]⌝ ∗
    X86.ptsToU64 ptrAddr .full ptrVal ∗ X86.ptsToU64 spaceAddr .full spaceVal
  | some (newPtr, newSpace) =>
    ⌜rets = [.int .w64 newPtr]⌝ ∗
    X86.ptsToU64 ptrAddr .full newPtr ∗ X86.ptsToU64 spaceAddr .full newSpace

@[expose] def stdAlignSpec (alignment size ptrAddr spaceAddr ptrVal spaceVal : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 4 = [.int .w64 alignment, .int .w64 size, .int .w64 ptrAddr, .int .w64 spaceAddr]⌝ ∗
        X86.ptsToU64 ptrAddr .full ptrVal ∗ X86.ptsToU64 spaceAddr .full spaceVal
      post := fun _ rets =>
        stdAlignPost ptrAddr spaceAddr ptrVal spaceVal (stdAlignResult alignment size ptrVal spaceVal) rets }

/-- Phase 2b of `std::__1::align` (`0x22..0x39`), factored with opaque `rb9`. -/
private theorem std_align_tail_reaches {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rb9 : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {size ptrAddr spaceAddr ptrVal spaceVal aligned : BitVec 64}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice std_1_alignAtom pl slice = true)
    (hrax : rb9.readReg64 .rax = aligned)
    (hrdi : rb9.readReg64 .rdi = spaceVal)
    (hrdx : rb9.readReg64 .rdx = ptrAddr)
    (hrcx : rb9.readReg64 .rcx = spaceAddr)
    (hr8 : rb9.readReg64 .r8 = spaceVal - size)
    (hr9 : rb9.readReg64 .r9 = ptrVal)
    (hrsp : rb9.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf : rb9.rflags.df = rb.rflags.df)
    (hrbx : rb9.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rb9.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rb9.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rb9.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rb9.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rb9.readReg64 .r15 = rb.readReg64 .r15) :
    X86.Reaches cfg (pl.atomAddr std_1_alignAtom.id + 34#64)
      (X86.codeAt (pl.atomAddr std_1_alignAtom.id) slice ∗ X86.regsOwn rb9 ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 ptrAddr .full ptrVal ∗ X86.ptsToU64 spaceAddr .full spaceVal)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        stdAlignPost ptrAddr spaceAddr ptrVal spaceVal
          (if (spaceVal - size).toNat < (aligned - ptrVal).toNat then none else some (aligned, spaceVal - (aligned - ptrVal)))
          (readCallConvRets sysv6Cc rb')) := by
  let base := pl.atomAddr std_1_alignAtom.id
  let diff := aligned - ptrVal
  have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 34#64) [0x48#8, 0x89#8, 0xc6#8] :=
    codeAt_atom_noReloc_eq (off := 34) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc37 : X86.codeAt base slice ⊢ X86.codeAt (base + 37#64) [0x4c#8, 0x29#8, 0xce#8] :=
    codeAt_atom_noReloc_eq (off := 37) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc40 : X86.codeAt base slice ⊢ X86.codeAt (base + 40#64) [0x4c#8, 0x39#8, 0xc6#8] :=
    codeAt_atom_noReloc_eq (off := 40) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc43 : X86.codeAt base slice ⊢ X86.codeAt (base + 43#64) [0x76#8, 0x03#8] :=
    codeAt_atom_noReloc_eq (off := 43) (len := 2) hreal (by decide) (by decide) (by decide)
  -- 0x22: mov rsi, rax (= aligned)
  have hs34 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 34#64)
    (bs := [0x48#8, 0x89#8, 0xc6#8]) (dst := .rsi) (src := .rax) (rb := rb9)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrax] at hs34
  refine step_seq hc34 hs34 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb10 := rb9.writeReg64 .rsi aligned
  -- 0x25: sub rsi, r9 (= diff)
  have hs37 := step_sub64_clean (cfg := cfg) (pc := base + 37#64)
    (bs := [0x4c#8, 0x29#8, 0xce#8]) (dst := .rsi) (src := .r9) (rb := rb10)
    (a := aligned) (b := ptrVal) (hext _) (by decide) (by decide) (by decide)
    (readReg64_writeReg64_eq _ _ _)
    (by dsimp only [rb10]; rw [readReg64_writeReg64_ne _ (by decide), hr9])
  refine step_seq hc37 hs37 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb11 := { rb10.writeReg64 .rsi diff with
    rflags := (computeSub .Q64 aligned ptrVal false rb10.rflags.df).2 }
  have hreg11 : ∀ r, r ≠ .rsi → rb11.readReg64 r = rb9.readReg64 r := by
    intro r hne; dsimp only [rb11, rb10]
    rw [readReg64_mk_flags, readReg64_writeReg64_ne _ hne.symm, readReg64_writeReg64_ne _ hne.symm]
  have hrsi11 : rb11.readReg64 .rsi = diff := by
    dsimp only [rb11]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
  -- 0x28: cmp rsi, r8 (diff vs spaceVal - size)
  have hs40 := step_cmp64_clean (cfg := cfg) (pc := base + 40#64)
    (bs := [0x4c#8, 0x39#8, 0xc6#8]) (a := .rsi) (b := .r8) (rb := rb11)
    (va := diff) (vb := spaceVal - size) (hext _) (by decide) (by decide) (by decide)
    hrsi11 (by rw [hreg11 .r8 (by decide), hr8])
  refine step_seq hc40 hs40 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb12 := { rb11 with rflags := (computeSub .Q64 diff (spaceVal - size) false rb11.rflags.df).2 }
  have hreg12 : ∀ r, r ≠ .rsi → rb12.readReg64 r = rb9.readReg64 r := fun r hne => by
    dsimp only [rb12]; rw [readReg64_mk_flags, hreg11 r hne]
  have hdf12 : rb12.rflags.df = rb.rflags.df := by
    dsimp only [rb12, rb11, rb10]
    rw [computeSub_df, computeSub_df, rflags_writeReg64]; exact hdf
  -- 0x2b: jbe +3 (to 0x30)
  have hs43 := step_jcc_rel (cfg := cfg) (pc := base + 43#64) (disp := 3#64)
    (bs := [0x76#8, 0x03#8]) (cc := .be) (rb := rb12) (hext _) (by decide) (by decide) (by decide)
  rw [show evalCond .be rb12.rflags = decide (diff.toNat ≤ (spaceVal - size).toNat) from
    evalCond_be_sub64 diff (spaceVal - size) rb11.rflags.df] at hs43
  refine step_seq hc43 hs43 (by sep_perm) ?_
  by_cases hlt2 : (spaceVal - size).toNat < (aligned - ptrVal).toNat
  · have hnotle2 : ¬ diff.toNat ≤ (spaceVal - size).toNat := by dsimp only [diff]; omega
    simp only [hnotle2, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte, stdAlignPost]
    rw [bv64_add_ofNat]
    have hc45 : X86.codeAt base slice ⊢ X86.codeAt (base + 45#64) [0x31#8, 0xc0#8] :=
      codeAt_atom_noReloc_eq (off := 45) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc47 : X86.codeAt base slice ⊢ X86.codeAt (base + 47#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 47) (len := 1) hreal (by decide) (by decide) (by decide)
    refine step_seq_af hc45 (step_xor_eax_eax (cfg := cfg) (pc := base + 45#64) (rb := rb12) (hext _))
      (by sep_perm) fun rb13 hag13 => ?_
    rw [bv64_add_ofNat]
    obtain ⟨hregs13, _, _, hdf13, _, _, _, _⟩ := agreeExcept_af_all hag13
    have hreg13 : ∀ r, rb13.readReg64 r = (rb12.writeReg64 .rax 0#64).readReg64 r :=
      fun r => congrArg (fun f => f.get r) hregs13
    have hrax13 : rb13.readReg64 .rax = 0#64 := by rw [hreg13 .rax, readReg64_writeReg64_eq]
    have hreg13_9 : ∀ r, r ≠ .rax → r ≠ .rsi → rb13.readReg64 r = rb9.readReg64 r := by
      intro r h1 h2; rw [hreg13 r, readReg64_writeReg64_ne _ h1.symm, hreg12 r h2]
    refine finish_ret_drop_a (rbPre := rb13)
      (PostRes := X86.ptsToU64 ptrAddr .full ptrVal ∗ X86.ptsToU64 spaceAddr .full spaceVal)
      (hext _) hc47 (by rw [hreg13_9 .rsp (by decide) (by decide), hrsp])
      ?_ (by sep_perm) ?_
    · exact sysvPreserved_ret (by rw [hdf13, computeLogicFlags_df]; exact hdf12)
        (by rw [hreg13_9 .rbx (by decide) (by decide), hrbx])
        (by rw [hreg13_9 .rbp (by decide) (by decide), hrbp])
        (by rw [hreg13_9 .r12 (by decide) (by decide), hr12])
        (by rw [hreg13_9 .r13 (by decide) (by decide), hr13])
        (by rw [hreg13_9 .r14 (by decide) (by decide), hr14])
        (by rw [hreg13_9 .r15 (by decide) (by decide), hr15])
    · exact X86.pure_sepConj_intro_left (readRets_writeRsp hrax13) X86.Entails.rfl
  · have hle2 : diff.toNat ≤ (spaceVal - size).toNat := by dsimp only [diff]; omega
    simp only [hle2, hlt2, decide_true, ↓reduceIte, stdAlignPost]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have hc48 : X86.codeAt base slice ⊢ X86.codeAt (base + 48#64) [0x48#8, 0x89#8, 0x02#8] :=
      codeAt_atom_noReloc_eq (off := 48) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc51 : X86.codeAt base slice ⊢ X86.codeAt (base + 51#64) [0x48#8, 0x29#8, 0xf7#8] :=
      codeAt_atom_noReloc_eq (off := 51) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc54 : X86.codeAt base slice ⊢ X86.codeAt (base + 54#64) [0x48#8, 0x89#8, 0x39#8] :=
      codeAt_atom_noReloc_eq (off := 54) (len := 3) hreal (by decide) (by decide) (by decide)
    have hc57 : X86.codeAt base slice ⊢ X86.codeAt (base + 57#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 57) (len := 1) hreal (by decide) (by decide) (by decide)
    have hrdx12 : rb12.readReg64 .rdx = ptrAddr := by rw [hreg12 .rdx (by decide), hrdx]
    have hrax12 : rb12.readReg64 .rax = aligned := by rw [hreg12 .rax (by decide), hrax]
    -- 0x30: mov [rdx], rax
    have hs48 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 48#64) (disp := 0#64) (vOld := ptrVal)
      (bs := [0x48#8, 0x89#8, 0x02#8]) (base := .rdx) (src := .rax) (rb := rb12)
      (hext _) (by decide) (by decide) (by decide)
    rw [hrdx12, hrax12, BitVec.add_zero] at hs48
    refine step_seq hc48 hs48 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    -- 0x33: sub rdi, rsi (= spaceVal - diff)
    have hs51 := step_sub64_clean (cfg := cfg) (pc := base + 51#64)
      (bs := [0x48#8, 0x29#8, 0xf7#8]) (dst := .rdi) (src := .rsi) (rb := rb12)
      (a := spaceVal) (b := diff) (hext _) (by decide) (by decide) (by decide)
      (by rw [hreg12 .rdi (by decide), hrdi])
      (by dsimp only [rb12]; rw [readReg64_mk_flags, hrsi11])
    refine step_seq hc51 hs51 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    let rb13 := { rb12.writeReg64 .rdi (spaceVal - diff) with
      rflags := (computeSub .Q64 spaceVal diff false rb12.rflags.df).2 }
    have hreg13_9 : ∀ r, r ≠ .rdi → r ≠ .rsi → rb13.readReg64 r = rb9.readReg64 r := by
      intro r h0 h2; dsimp only [rb13]
      rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h0.symm, hreg12 r h2]
    -- 0x36: mov [rcx], rdi
    have hs54 := step_mov_mem64_reg64 (cfg := cfg) (pc := base + 54#64) (disp := 0#64) (vOld := spaceVal)
      (bs := [0x48#8, 0x89#8, 0x39#8]) (base := .rcx) (src := .rdi) (rb := rb13)
      (hext _) (by decide) (by decide) (by decide)
    have hrcx13 : rb13.readReg64 .rcx = spaceAddr := by rw [hreg13_9 .rcx (by decide) (by decide), hrcx]
    have hrdi13 : rb13.readReg64 .rdi = spaceVal - diff := by
      dsimp only [rb13]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
    rw [hrcx13, hrdi13, BitVec.add_zero] at hs54
    refine step_seq hc54 hs54 (by sep_perm) ?_
    rw [bv64_add_ofNat]
    -- 0x39: ret
    have hrax13 : rb13.readReg64 .rax = aligned := by rw [hreg13_9 .rax (by decide) (by decide), hrax]
    refine finish_ret_drop_a (rbPre := rb13)
      (PostRes := X86.ptsToU64 ptrAddr .full aligned ∗ X86.ptsToU64 spaceAddr .full (spaceVal - diff))
      (hext _) hc57 (by rw [hreg13_9 .rsp (by decide) (by decide), hrsp])
      ?_ (by sep_perm) ?_
    · exact sysvPreserved_ret (by dsimp only [rb13]; rw [computeSub_df]; exact hdf12)
        (by rw [hreg13_9 .rbx (by decide) (by decide), hrbx])
        (by rw [hreg13_9 .rbp (by decide) (by decide), hrbp])
        (by rw [hreg13_9 .r12 (by decide) (by decide), hr12])
        (by rw [hreg13_9 .r13 (by decide) (by decide), hr13])
        (by rw [hreg13_9 .r14 (by decide) (by decide), hr14])
        (by rw [hreg13_9 .r15 (by decide) (by decide), hr15])
    · exact X86.pure_sepConj_intro_left (readRets_writeRsp hrax13) X86.Entails.rfl

/-- Phase 2a of `std::__1::align` (`0x11..0x22`), factored with opaque `rbMid`. -/
private theorem std_align_body_reaches {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb rbMid : X86Regs} {retAddr : BitVec 64} {cap : Nat}
    {alignment size ptrAddr spaceAddr ptrVal spaceVal : BitVec 64}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice std_1_alignAtom pl slice = true)
    (hrax : rbMid.readReg64 .rax = alignment)
    (hrdi : rbMid.readReg64 .rdi = spaceVal)
    (hrdx : rbMid.readReg64 .rdx = ptrAddr)
    (hrcx : rbMid.readReg64 .rcx = spaceAddr)
    (hr8 : rbMid.readReg64 .r8 = spaceVal - size)
    (hrsp : rbMid.readReg64 .rsp = rb.readReg64 .rsp)
    (hdf : rbMid.rflags.df = rb.rflags.df)
    (hrbx : rbMid.readReg64 .rbx = rb.readReg64 .rbx)
    (hrbp : rbMid.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12 : rbMid.readReg64 .r12 = rb.readReg64 .r12)
    (hr13 : rbMid.readReg64 .r13 = rb.readReg64 .r13)
    (hr14 : rbMid.readReg64 .r14 = rb.readReg64 .r14)
    (hr15 : rbMid.readReg64 .r15 = rb.readReg64 .r15) :
    X86.Reaches cfg (pl.atomAddr std_1_alignAtom.id + 17#64)
      (X86.codeAt (pl.atomAddr std_1_alignAtom.id) slice ∗ X86.regsOwn rbMid ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 ptrAddr .full ptrVal ∗ X86.ptsToU64 spaceAddr .full spaceVal)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb' : X86Regs, ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        stdAlignPost ptrAddr spaceAddr ptrVal spaceVal
          (if (spaceVal - size).toNat < (((ptrVal + alignment + 0xffffffffffffffff#64) &&& (0#64 - alignment)) - ptrVal).toNat
           then none
           else some ((ptrVal + alignment + 0xffffffffffffffff#64) &&& (0#64 - alignment),
                      spaceVal - (((ptrVal + alignment + 0xffffffffffffffff#64) &&& (0#64 - alignment)) - ptrVal)))
          (readCallConvRets sysv6Cc rb')) := by
  let base := pl.atomAddr std_1_alignAtom.id
  let aligned := (ptrVal + alignment + 0xffffffffffffffff#64) &&& (0#64 - alignment)
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [0x4c#8, 0x8b#8, 0x0a#8] :=
    codeAt_atom_noReloc_eq (off := 17) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0x49#8, 0x8d#8, 0x34#8, 0x01#8] :=
    codeAt_atom_noReloc_eq (off := 20) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 24#64) [0x48#8, 0x83#8, 0xc6#8, 0xff#8] :=
    codeAt_atom_noReloc_eq (off := 24) (len := 4) hreal (by decide) (by decide) (by decide)
  have hc28 : X86.codeAt base slice ⊢ X86.codeAt (base + 28#64) [0x48#8, 0xf7#8, 0xd8#8] :=
    codeAt_atom_noReloc_eq (off := 28) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 31#64) [0x48#8, 0x21#8, 0xf0#8] :=
    codeAt_atom_noReloc_eq (off := 31) (len := 3) hreal (by decide) (by decide) (by decide)
  -- 0x11: mov r9, [rdx] (= ptrVal)
  have hs17 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 17#64) (disp := 0#64) (v := ptrVal)
    (bs := [0x4c#8, 0x8b#8, 0x0a#8]) (dst := .r9) (base := .rdx) (rb := rbMid) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdx, BitVec.add_zero] at hs17
  refine step_seq hc17 hs17 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb5 := rbMid.writeReg64 .r9 ptrVal
  -- 0x14: lea rsi, [r9 + rax] (= ptrVal + alignment)
  have hs20 := step_lea_sib1 (cfg := cfg) (pc := base + 20#64) (disp := 0#64)
    (bs := [0x49#8, 0x8d#8, 0x34#8, 0x01#8]) (dst := .rsi) (base := .r9) (idx := .rax) (rb := rb5)
    (hext _) (by decide) (by decide) (by decide)
  have hr9_5 : rb5.readReg64 .r9 = ptrVal := readReg64_writeReg64_eq _ _ _
  have hrax5 : rb5.readReg64 .rax = alignment := by
    dsimp only [rb5]; rw [readReg64_writeReg64_ne _ (by decide), hrax]
  rw [hr9_5, hrax5, BitVec.add_zero] at hs20
  refine step_seq hc20 hs20 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb6 := rb5.writeReg64 .rsi (ptrVal + alignment)
  -- 0x18: add rsi, -1
  have hs24 := step_add64_imm_clean (cfg := cfg) (pc := base + 24#64) (imm := 0xffffffffffffffff#64)
    (bs := [0x48#8, 0x83#8, 0xc6#8, 0xff#8]) (r := .rsi) (rb := rb6) (a := ptrVal + alignment)
    (hext _) (by decide) (by decide) (by decide) (readReg64_writeReg64_eq _ _ _)
  refine step_seq hc24 hs24 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb7 := { rb6.writeReg64 .rsi (ptrVal + alignment + 0xffffffffffffffff#64) with
    rflags := (computeAdd .Q64 (ptrVal + alignment) 0xffffffffffffffff#64 false rb6.rflags.df).2 }
  -- 0x1c: neg rax (= 0 - alignment)
  have hrax7 : rb7.readReg64 .rax = alignment := by
    dsimp only [rb7, rb6, rb5]
    rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrax]
  have hs28 := step_neg64_clean (cfg := cfg) (pc := base + 28#64)
    (bs := [0x48#8, 0xf7#8, 0xd8#8]) (r := .rax) (rb := rb7) (a := alignment)
    (hext _) (by decide) (by decide) (by decide) hrax7
  refine step_seq hc28 hs28 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb8 := { rb7.writeReg64 .rax (0#64 - alignment) with
    rflags := (computeSub .Q64 0#64 alignment false rb7.rflags.df).2 }
  -- 0x1f: and rax, rsi (= aligned)
  have hs31 := step_and_reg64_reg64 (cfg := cfg) (pc := base + 31#64)
    (bs := [0x48#8, 0x21#8, 0xf0#8]) (dst := .rax) (src := .rsi) (rb := rb8)
    (hext _) (by decide) (by decide) (by decide)
  have hrax8 : rb8.readReg64 .rax = 0#64 - alignment := by
    dsimp only [rb8]; rw [readReg64_mk_flags, readReg64_writeReg64_eq]
  have hrsi8 : rb8.readReg64 .rsi = ptrVal + alignment + 0xffffffffffffffff#64 := by
    dsimp only [rb8, rb7]
    rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_eq]
  rw [hrax8, hrsi8, BitVec.and_comm (0#64 - alignment)] at hs31
  refine step_seq_af hc31 hs31 (by sep_perm) fun rb9 hag9 => ?_
  rw [bv64_add_ofNat]
  obtain ⟨hregs9, _, _, hdf9, _, _, _, _⟩ := agreeExcept_af_all hag9
  have hreg9 : ∀ r, rb9.readReg64 r = (rb8.writeReg64 .rax aligned).readReg64 r :=
    fun r => congrArg (fun f => f.get r) hregs9
  have hreg9_mid : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .r9 → rb9.readReg64 r = rbMid.readReg64 r := by
    intro r h1 h2 h3
    rw [hreg9 r, readReg64_writeReg64_ne _ h1.symm]
    dsimp only [rb8, rb7, rb6, rb5]
    rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, readReg64_mk_flags,
        readReg64_writeReg64_ne _ h2.symm, readReg64_writeReg64_ne _ h2.symm,
        readReg64_writeReg64_ne _ h3.symm]
  have hreg9_r9 : rb9.readReg64 .r9 = ptrVal := by
    rw [hreg9 .r9, readReg64_writeReg64_ne _ (by decide)]
    dsimp only [rb8, rb7, rb6, rb5]
    rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_eq]
  have hrax9 : rb9.readReg64 .rax = aligned := by
    rw [hreg9 .rax, readReg64_writeReg64_eq]
  have hdf9' : rb9.rflags.df = rb.rflags.df := by
    rw [hdf9, computeLogicFlags_df]
    dsimp only [rb8, rb7, rb6, rb5]
    rw [computeSub_df, computeAdd_df, rflags_writeReg64, rflags_writeReg64]; exact hdf
  have hpc34 : base + BitVec.ofNat 64 (31 + [0x48#8, 0x21#8, 0xf0#8].length) = pl.atomAddr std_1_alignAtom.id + 34#64 := rfl
  rw [hpc34]
  exact X86.Reaches.mono_pre (by sep_perm)
    (std_align_tail_reaches (rb := rb) (rb9 := rb9) (retAddr := retAddr) (cap := cap)
      (size := size) (ptrAddr := ptrAddr) (spaceAddr := spaceAddr)
      (ptrVal := ptrVal) (spaceVal := spaceVal) (aligned := aligned) hext hreal hrax9
      (by rw [hreg9_mid .rdi (by decide) (by decide) (by decide), hrdi])
      (by rw [hreg9_mid .rdx (by decide) (by decide) (by decide), hrdx])
      (by rw [hreg9_mid .rcx (by decide) (by decide) (by decide), hrcx])
      (by rw [hreg9_mid .r8 (by decide) (by decide) (by decide), hr8])
      hreg9_r9
      (by rw [hreg9_mid .rsp (by decide) (by decide) (by decide), hrsp])
      hdf9'
      (by rw [hreg9_mid .rbx (by decide) (by decide) (by decide), hrbx])
      (by rw [hreg9_mid .rbp (by decide) (by decide) (by decide), hrbp])
      (by rw [hreg9_mid .r12 (by decide) (by decide) (by decide), hr12])
      (by rw [hreg9_mid .r13 (by decide) (by decide) (by decide), hr13])
      (by rw [hreg9_mid .r14 (by decide) (by decide) (by decide), hr14])
      (by rw [hreg9_mid .r15 (by decide) (by decide) (by decide), hr15]))

theorem std_align_fnSpecAt {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] (alignment size ptrAddr spaceAddr ptrVal spaceVal : BitVec 64)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_alignAtom pl) :
    FnSpecAt cfg (pl.atomAddr std_1_alignAtom.id) ctx
      (stdAlignSpec alignment size ptrAddr spaceAddr ptrVal spaceVal) := by
  intro rb retAddr cap _ _ _
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr std_1_alignAtom.id
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcode) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hargs : (readCallConvArgs sysv6Cc rb).take 4 =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx)] := rfl
  dsimp only [stdAlignSpec, tlsRes, x86V4Arch, x86V4ArchWith]
  rw [hargs]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜[Val.int .w64 (rb.readReg64 .rdi), Val.int .w64 (rb.readReg64 .rsi),
             Val.int .w64 (rb.readReg64 .rdx), Val.int .w64 (rb.readReg64 .rcx)] =
            [Val.int .w64 alignment, Val.int .w64 size, Val.int .w64 ptrAddr, Val.int .w64 spaceAddr]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun harg => ?_
  have hrdi : rb.readReg64 .rdi = alignment := by injection harg with h _; injection h
  have hrsi : rb.readReg64 .rsi = size := by
    injection harg with _ h; injection h with h _; injection h
  have hrdx : rb.readReg64 .rdx = ptrAddr := by
    injection harg with _ h; injection h with _ h; injection h with h _; injection h
  have hrcx : rb.readReg64 .rcx = spaceAddr := by
    injection harg with _ h; injection h with _ h; injection h with _ h; injection h with h _; injection h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt (base + 0#64) [0x48#8, 0x89#8, 0xf8#8] :=
    codeAt_atom_noReloc_eq (off := 0) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x8b#8, 0x39#8] :=
    codeAt_atom_noReloc_eq (off := 3) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x49#8, 0x89#8, 0xf8#8] :=
    codeAt_atom_noReloc_eq (off := 6) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc9 : X86.codeAt base slice ⊢ X86.codeAt (base + 9#64) [0x49#8, 0x29#8, 0xf0#8] :=
    codeAt_atom_noReloc_eq (off := 9) (len := 3) hreal (by decide) (by decide) (by decide)
  have hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 12#64) [0x73#8, 0x03#8] :=
    codeAt_atom_noReloc_eq (off := 12) (len := 2) hreal (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at hc0
  refine X86.Reaches.mono_pre
    (P' := X86.codeAt base slice ∗ (X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗
      X86.ptsToU64 ptrAddr .full ptrVal ∗ X86.ptsToU64 spaceAddr .full spaceVal))
    (by sep_perm) ?_
  -- 0x0: mov rax, rdi (= alignment)
  have hs0 := step_mov_reg64_reg64 (cfg := cfg) (pc := base)
    (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)
  rw [hrdi] at hs0
  refine step_seq hc0 hs0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax alignment
  -- 0x3: mov rdi, [rcx] (= spaceVal)
  have hs3 := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 3#64) (disp := 0#64) (v := spaceVal)
    (bs := [0x48#8, 0x8b#8, 0x39#8]) (dst := .rdi) (base := .rcx) (rb := rb1) (q := .full)
    (hext _) (by decide) (by decide) (by decide)
  have hrcx1 : rb1.readReg64 .rcx = spaceAddr := by
    dsimp only [rb1]; rw [readReg64_writeReg64_ne _ (by decide), hrcx]
  rw [hrcx1, BitVec.add_zero] at hs3
  refine step_seq hc3 hs3 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb2 := rb1.writeReg64 .rdi spaceVal
  -- 0x6: mov r8, rdi (= spaceVal)
  have hs6 := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 6#64)
    (bs := [0x49#8, 0x89#8, 0xf8#8]) (dst := .r8) (src := .rdi) (rb := rb2)
    (hext _) (by decide) (by decide) (by decide)
  have hrdi2 : rb2.readReg64 .rdi = spaceVal := readReg64_writeReg64_eq _ _ _
  rw [hrdi2] at hs6
  refine step_seq hc6 hs6 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb3 := rb2.writeReg64 .r8 spaceVal
  -- 0x9: sub r8, rsi (= spaceVal - size)
  have hs9 := step_sub64_clean (cfg := cfg) (pc := base + 9#64)
    (bs := [0x49#8, 0x29#8, 0xf0#8]) (dst := .r8) (src := .rsi) (rb := rb3)
    (a := spaceVal) (b := size) (hext _) (by decide) (by decide) (by decide)
    (readReg64_writeReg64_eq _ _ _)
    (by dsimp only [rb3, rb2, rb1]
        rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
            readReg64_writeReg64_ne _ (by decide), hrsi])
  refine step_seq hc9 hs9 (by sep_perm) ?_
  rw [bv64_add_ofNat]
  let rb4 := { rb3.writeReg64 .r8 (spaceVal - size) with
    rflags := (computeSub .Q64 spaceVal size false rb3.rflags.df).2 }
  have hreg4_rb : ∀ r, r ≠ .r8 → r ≠ .rdi → r ≠ .rax → rb4.readReg64 r = rb.readReg64 r := by
    intro r h1 h2 h3
    dsimp only [rb4, rb3, rb2, rb1]
    rw [readReg64_mk_flags, readReg64_writeReg64_ne _ h1.symm, readReg64_writeReg64_ne _ h1.symm,
        readReg64_writeReg64_ne _ h2.symm, readReg64_writeReg64_ne _ h3.symm]
  have hdf4 : rb4.rflags.df = rb.rflags.df := by
    dsimp only [rb4, rb3, rb2, rb1]
    rw [computeSub_df, rflags_writeReg64, rflags_writeReg64, rflags_writeReg64]
  -- 0xc: jae +3 (to 0x11)
  have hs12 := step_jcc_rel (cfg := cfg) (pc := base + 12#64) (disp := 3#64)
    (bs := [0x73#8, 0x03#8]) (cc := .ae) (rb := rb4) (hext _) (by decide) (by decide) (by decide)
  rw [show evalCond .ae rb4.rflags = decide (size.toNat ≤ spaceVal.toNat) from
    evalCond_ae_sub64 spaceVal size rb3.rflags.df] at hs12
  refine step_seq hc12 hs12 (by sep_perm) ?_
  by_cases hlt1 : spaceVal.toNat < size.toNat
  · have hnotle : ¬ size.toNat ≤ spaceVal.toNat := by omega
    simp only [hnotle, decide_false, Bool.false_eq_true, ↓reduceIte, stdAlignResult, hlt1, stdAlignPost]
    rw [bv64_add_ofNat]
    have hc14 : X86.codeAt base slice ⊢ X86.codeAt (base + 14#64) [0x31#8, 0xc0#8] :=
      codeAt_atom_noReloc_eq (off := 14) (len := 2) hreal (by decide) (by decide) (by decide)
    have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 16) (len := 1) hreal (by decide) (by decide) (by decide)
    refine step_seq_af hc14 (step_xor_eax_eax (cfg := cfg) (pc := base + 14#64) (rb := rb4) (hext _))
      (by sep_perm) fun rb5 hag5 => ?_
    rw [bv64_add_ofNat]
    obtain ⟨hregs5, _, _, hdf5, _, _, _, _⟩ := agreeExcept_af_all hag5
    have hreg5 : ∀ r, rb5.readReg64 r = (rb4.writeReg64 .rax 0#64).readReg64 r :=
      fun r => congrArg (fun f => f.get r) hregs5
    have hreg5_rb : ∀ r, r ≠ .r8 → r ≠ .rdi → r ≠ .rax → rb5.readReg64 r = rb.readReg64 r := by
      intro r h1 h2 h3
      rw [hreg5 r, readReg64_writeReg64_ne _ h3.symm, hreg4_rb r h1 h2 h3]
    have hrax5 : rb5.readReg64 .rax = 0#64 := by rw [hreg5 .rax, readReg64_writeReg64_eq]
    refine finish_ret_drop_a (rbPre := rb5)
      (PostRes := X86.ptsToU64 ptrAddr .full ptrVal ∗ X86.ptsToU64 spaceAddr .full spaceVal)
      (hext _) hc16 (hreg5_rb .rsp (by decide) (by decide) (by decide)) ?_ (by sep_perm) ?_
    · exact sysvPreserved_ret (by rw [hdf5, computeLogicFlags_df]; exact hdf4)
        (hreg5_rb .rbx (by decide) (by decide) (by decide))
        (hreg5_rb .rbp (by decide) (by decide) (by decide))
        (hreg5_rb .r12 (by decide) (by decide) (by decide))
        (hreg5_rb .r13 (by decide) (by decide) (by decide))
        (hreg5_rb .r14 (by decide) (by decide) (by decide))
        (hreg5_rb .r15 (by decide) (by decide) (by decide))
    · exact X86.pure_sepConj_intro_left (readRets_writeRsp hrax5) X86.Entails.rfl
  · have hle1 : size.toNat ≤ spaceVal.toNat := by omega
    simp only [hle1, decide_true, ↓reduceIte, stdAlignResult, hlt1]
    rw [bv64_add_ofNat, bv64_add_ofNat]
    have hpc17 : base + BitVec.ofNat 64 (12 + ([0x73#8, 0x03#8].length + 3)) = pl.atomAddr std_1_alignAtom.id + 17#64 := rfl
    rw [hpc17]
    refine X86.Reaches.mono_pre (by sep_perm)
      (std_align_body_reaches (rb := rb) (rbMid := rb4) (retAddr := retAddr) (cap := cap)
        (alignment := alignment) (size := size) (ptrAddr := ptrAddr) (spaceAddr := spaceAddr)
        (ptrVal := ptrVal) (spaceVal := spaceVal) hext hreal
        (by dsimp only [rb4, rb3, rb2, rb1]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (by dsimp only [rb4, rb3, rb2]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide),
              readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (by rw [hreg4_rb .rdx (by decide) (by decide) (by decide), hrdx])
        (by rw [hreg4_rb .rcx (by decide) (by decide) (by decide), hrcx])
        (by dsimp only [rb4]; rw [readReg64_mk_flags, readReg64_writeReg64_eq])
        (hreg4_rb .rsp (by decide) (by decide) (by decide))
        hdf4
        (hreg4_rb .rbx (by decide) (by decide) (by decide))
        (hreg4_rb .rbp (by decide) (by decide) (by decide))
        (hreg4_rb .r12 (by decide) (by decide) (by decide))
        (hreg4_rb .r13 (by decide) (by decide) (by decide))
        (hreg4_rb .r14 (by decide) (by decide) (by decide))
        (hreg4_rb .r15 (by decide) (by decide) (by decide)))

end VerifiedLibraries.LibcxxX86

end
