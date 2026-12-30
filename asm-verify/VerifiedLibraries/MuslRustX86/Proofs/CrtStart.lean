/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.Exit
public import VerifiedLibraries.MuslRustX86.Proofs.InitFiniArray
public import VerifiedLibraries.MuslRustX86.Proofs.TlsTp
public import VerifiedLibraries.MuslRustX86.Proofs.TlsInit
public import ProofLib.X86.Process.StaticCarve
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl CRT Startup Chain (`VerifiedLibraries.MuslRustX86.Proofs.CrtStart`)

Proves end-to-end startup termination and whole-binary `X86.Process.ElfRunsTo` adequacy across
Rust's `x86_64-unknown-linux-musl` static CRT chain:
`_start` (`crt1_text_s0Atom`) → `_start_c` (`start_cAtom`) → `__libc_start_main`
(`libc_start_mainAtom`) → `__init_libc` → `libc_start_main_stage2` (`libc_start_main_stage2Atom`)
→ `libc_start_init` (`libc_start_initAtom`, empty `.init_array`) → `main` → `exit` (`exit_exitAtom`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink X86.Process AsmCore.Process ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-- Core persistent code bundle for `libc_start_main_stage2` independent of `__libc_start_init`
    and `exit` implementations. -/
@[expose] def stage2CoreCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded libc_start_main_stage2Atom pl

instance sepPersistent_stage2CoreCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (stage2CoreCodeBundle pl) := by
  unfold stage2CoreCodeBundle; infer_instance

/-- Persistent code and GOT bundle required for `libc_start_main_stage2` through `exit` on
    binaries with empty `.init_array`/`.fini_array` and weak 1-byte `__stdio_exit`. -/
@[expose] def stage2CodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  CodeAtomLoaded libc_start_initAtom pl ∗
  CodeAtomLoaded crti_init_s3Atom pl ∗
  CodeAtomLoaded crtn_init_s3Atom pl ∗
  GotSlotFrozen pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  exitCodeBundle pl

instance sepPersistent_stage2CodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (stage2CodeBundle pl) := by
  unfold stage2CodeBundle; infer_instance

/-- Core persistent code and GOT bundle for `_start` → `libc_start_main_stage2` independent of
    `__init_libc`, `__libc_start_init`, and `exit` implementations. -/
@[expose] def crtCoreCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded crt1_text_s0Atom pl ∗
  CodeAtomLoaded start_cAtom pl ∗
  CodeAtomLoaded libc_start_mainAtom pl ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "main" false) ∗
  stage2CoreCodeBundle pl

instance sepPersistent_crtCoreCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (crtCoreCodeBundle pl) := by
  unfold crtCoreCodeBundle; infer_instance

/-- Persistent code and GOT bundle required for the full CRT startup chain `_start` → `exit` on
    binaries with empty `.init_array`/`.fini_array` and weak 1-byte `__stdio_exit`. -/
@[expose] def crtCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded crt1_text_s0Atom pl ∗
  CodeAtomLoaded start_cAtom pl ∗
  CodeAtomLoaded libc_start_mainAtom pl ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "main" false) ∗
  stage2CodeBundle pl

instance sepPersistent_crtCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (crtCodeBundle pl) := by
  unfold crtCodeBundle; infer_instance

/-! ## 1. `libc_start_main_stage2` (`libc_start_main_stage2Atom`) -/

private theorem truncate32_signExtend64_crt (v : BitVec 32) :
    (v.signExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.setWidth 32 (v.signExtend 64)).getLsbD i = v.getLsbD i
  simp [BitVec.getLsbD_signExtend, hi]
  intro _; omega

private theorem bv64_and_neg16_of_mod16 {x : BitVec 64} (h : x.toNat % 16 = 0) :
    x &&& 0xfffffffffffffff0#64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases h4 : i < 4
  · have hzero : x.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have hdiv : x.toNat = 16 * (x.toNat / 16) := by omega
      rw [hdiv]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega
    simp [hzero]
  · have hone : (0xfffffffffffffff0#64).getLsbD i = true := by
      have hall : ∀ k : Fin 64, 4 ≤ k.val → (0xfffffffffffffff0#64).getLsbD k.val = true := by decide
      exact hall ⟨i, hi⟩ (Nat.le_of_not_lt h4)
    simp [hone]

private theorem bv64_shl3_eq_mul8 (x : BitVec 64) : x <<< 3 = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

private theorem bv64_sub_add (x a b : BitVec 64) : (x - a) + b = x - (a - b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.neg_sub, ← BitVec.sub_eq_add_neg]

/-- Stage 1 of `libc_start_main_stage2`: straight-line bytes `0..27` up through
    `call __libc_start_init`, with minimal footprint so callers frame the rest. -/
private theorem stage2_prologue_to_init {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice libc_start_main_stage2Atom pl slice = true)
    (hpl : MuslRustX86CrtPlacementCore pl)
    (hrdi : rb.readReg64 .rdi = pl.symAddr "main") :
    let base := pl.atomAddr libc_start_main_stage2AtomId
    let rsp := rb.readReg64 .rsp
    let argc32 := (rb.readReg64 .rsi).truncate 32
    let argc64 := argc32.signExtend 64
    let argv := rb.readReg64 .rdx
    let envp := argv + argc64 * 8#64 + 8#64
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8 ∗
        X86.ptsToUninit (rsp - 48#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr libc_start_initAtomId⌝ ∗
        ∃ₛ rb11 : X86Regs,
          ⌜rb11.readReg64 .rbp = argc64 ∧
           rb11.readReg64 .rbx = pl.symAddr "main" ∧
           rb11.readReg64 .r12 = argv ∧
           rb11.readReg64 .r13 = envp ∧
           rb11.readReg64 .rsp = rsp - 48#64 ∧
           rb11.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb11 ∗
          X86.codeAt base slice ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r13) ∗
          X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .r12) ∗
          X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .rbp) ∗
          X86.ptsToU64 (rsp - 32#64) .full (rb.readReg64 .rbx) ∗
          X86.retSlot (rsp - 48#64) (base + 32#64)) := by
  intro base rsp argc32 argc64 argv envp
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 49 := hb.1
  have hTgtInit : (base + BitVec.ofNat 64 32) + (X86.Obj.word32OfBytesLE slice 28).signExtend 64 =
      pl.atomAddr libc_start_initAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1c, kind := .plt32, target := .sym "__libc_start_init" true, addend := -4 })
      (by simp [libc_start_main_stage2Atom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_main_stage2Atom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.libc_start_init_def 32
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__libc_start_init" + 0#64 = _
    rw [BitVec.add_zero, hpl.libc_start_init_addr]
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 28) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 2) (sub := [0x41#8, 0x55#8]) rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc2 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x48#8, 0x63#8, 0xc6#8] :=
    codeAt_atom_noReloc_eq hreal (off := 2) (len := 3) rfl (by decide) rfl
  have hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x41#8, 0x54#8] :=
    codeAt_atom_noReloc_eq hreal (off := 5) (len := 2) rfl (by decide) rfl
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x4c#8, 0x8d#8, 0x6c#8, 0xc2#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 7) (len := 5) rfl (by decide) rfl
  have hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 12#64) [0x49#8, 0x89#8, 0xd4#8] :=
    codeAt_atom_noReloc_eq hreal (off := 12) (len := 3) rfl (by decide) rfl
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0x55#8] :=
    codeAt_atom_noReloc_eq hreal (off := 15) (len := 1) rfl (by decide) rfl
  have hc16 : X86.codeAt base slice ⊢ X86.codeAt (base + 16#64) [0x48#8, 0x89#8, 0xc5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 16) (len := 3) rfl (by decide) rfl
  have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x53#8] :=
    codeAt_atom_noReloc_eq hreal (off := 19) (len := 1) rfl (by decide) rfl
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0x48#8, 0x89#8, 0xfb#8] :=
    codeAt_atom_noReloc_eq hreal (off := 20) (len := 3) rfl (by decide) rfl
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 23) (len := 4) rfl (by decide) rfl
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0xe8#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 27) (len := 5) (by decide)
    have hsplit : (slice.drop 27).take 5 = (slice.drop 27).take 1 ++ (slice.drop 28).take 4 := list_take_split slice 27 1 4
    have hop : (slice.drop 27).take 1 = [0xe8#8] := by
      simpa [libc_start_main_stage2Atom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 27) (len := 1) rfl
    rw [hsplit, hop, hABs] at h; exact h
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  let rsp5 := rsp - 40#64
  let rsp6 := rsp - 48#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  have hr5 : rsp4 - 8#64 = rsp5 := bv64_sub_sub_8 rsp 32
  have hr6 : rsp5 - 8#64 = rsp6 := bv64_sub_sub_8 rsp 40
  -- 0: push r13
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x55#8]) (src := .r13) (rb := rb)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) ?_
  -- 2: movslq esi, rax
  let rb2 := rb1.writeReg64 .rax argc64
  have hs1 : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x48#8, 0x63#8, 0xc6#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 2#64)
      (bs := [0x48#8, 0x63#8, 0xc6#8]) (dst := .rax) (src := .rsi) (rb := rb1)
      (hext _) (by decide) (by decide) rfl
    have hr1 : rb1.readReg64 .rsi = rb.readReg64 .rsi := rfl
    rw [hr1] at h; simpa [rb2, argc64, argc32, bv64_add_ofNat] using h
  refine step_bind hc2 hs1 (by sep_perm) ?_
  -- 5: push r12
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hs2 : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0x41#8, 0x54#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 5#64) (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb2)
      (hext _) (by decide) (by decide) rfl
    have hsp : rb2.readReg64 .rsp - 8#64 = rsp2 := hr2
    have hr12 : rb2.readReg64 .r12 = rb.readReg64 .r12 := rfl
    dsimp only at h; rw [hsp, hr12] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc5 hs2 (by sep_perm) ?_
  -- 7: lea r13, [rdx + rax*8 + 8]
  let rb4 := rb3.writeReg64 .r13 envp
  have hs3 : X86.Reaches cfg (base + 7#64)
      (X86.codeAt (base + 7#64) [0x4c#8, 0x8d#8, 0x6c#8, 0xc2#8, 0x08#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 12#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_lea_sib8 (cfg := cfg) (pc := base + 7#64) (disp := 8#64)
      (bs := [0x4c#8, 0x8d#8, 0x6c#8, 0xc2#8, 0x08#8]) (dst := .r13) (base := .rdx) (idx := .rax) (rb := rb3)
      (hext _) (by decide) (by decide) rfl
    have hr3a : rb3.readReg64 .rdx = argv := rfl
    have hr3b : rb3.readReg64 .rax = argc64 := rfl
    rw [hr3a, hr3b, bv64_shl3_eq_mul8] at h; simpa [rb4, envp, argc64, bv64_add_ofNat] using h
  refine step_bind hc7 hs3 (by sep_perm) ?_
  -- 12: mov r12, rdx; 15: push rbp; 16: mov rbp, rax; 19: push rbx; 20: mov rbx, rdi; 23: sub rsp, 8
  let rb5 := rb4.writeReg64 .r12 argv
  refine step_bind hc12 (step_mov64_eq (cfg := cfg) (pc := base + 12#64) (pcNext := base + 15#64)
    (bs := [0x49#8, 0x89#8, 0xd4#8]) (dst := .r12) (src := .rdx) (rb := rb4) (rb' := rb5)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rsp rsp3
  have hs5 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0x55#8] ∗ X86.regsOwn rb5 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 16#64⌝ ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 15#64) (bs := [0x55#8]) (src := .rbp) (rb := rb5)
      (hext _) (by decide) (by decide) rfl
    have hsp : rb5.readReg64 .rsp - 8#64 = rsp3 := hr3
    have hrbp : rb5.readReg64 .rbp = rb.readReg64 .rbp := rfl
    dsimp only at h; rw [hsp, hrbp] at h; simpa [rb6, bv64_add_ofNat] using h
  refine step_bind hc15 hs5 (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rbp argc64
  refine step_bind hc16 (step_mov64_eq (cfg := cfg) (pc := base + 16#64) (pcNext := base + 19#64)
    (bs := [0x48#8, 0x89#8, 0xc5#8]) (dst := .rbp) (src := .rax) (rb := rb6) (rb' := rb7)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rsp rsp4
  have hs7 : X86.Reaches cfg (base + 19#64)
      (X86.codeAt (base + 19#64) [0x53#8] ∗ X86.regsOwn rb7 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗ X86.regsOwn rb8 ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 19#64) (bs := [0x53#8]) (src := .rbx) (rb := rb7)
      (hext _) (by decide) (by decide) rfl
    have hsp : rb7.readReg64 .rsp - 8#64 = rsp4 := hr4
    have hrbx : rb7.readReg64 .rbx = rb.readReg64 .rbx := rfl
    dsimp only at h; rw [hsp, hrbx] at h; simpa [rb8, bv64_add_ofNat] using h
  refine step_bind hc19 hs7 (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .rbx (pl.symAddr "main")
  refine step_bind hc20 (step_mov64_eq (cfg := cfg) (pc := base + 20#64) (pcNext := base + 23#64)
    (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb8) (rb' := rb9)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hrdi rfl) (by sep_perm) ?_
  let rf10 := (computeSub .Q64 rsp4 8#64 false rb9.rflags.df).2
  let rb10 := (rb9.writeReg64 .rsp rsp5).setRFlags rf10
  have hs9 : X86.Reaches cfg (base + 23#64)
      (X86.codeAt (base + 23#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb9)
      (fun pc' => ⌜pc' = base + 27#64⌝ ∗ X86.regsOwn rb10) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 23#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb9) (hext _) (by decide) (by decide) rfl
    have hsp0 : rb9.readReg64 .rsp = rsp4 := rfl
    dsimp only at h; rw [hsp0, hr5] at h; simpa [rb10, rf10, bv64_add_ofNat] using h
  refine step_bind hc23 hs9 (by sep_perm) ?_
  -- 27: call __libc_start_init
  let rb11 := rb10.writeReg64 .rsp rsp6
  have hCall1 : X86.Reaches cfg (base + 27#64)
      (X86.codeAt (base + 27#64) [0xe8#8, a0, a1, a2, a3] ∗ X86.regsOwn rb10 ∗ X86.ptsToUninit rsp6 8)
      (fun pc' => ⌜pc' = pl.atomAddr libc_start_initAtomId⌝ ∗ X86.regsOwn rb11 ∗ X86.retSlot rsp6 (base + 32#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 27#64)
      (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
      (bs := [0xe8#8, a0, a1, a2, a3]) (rb := rb10) (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb10.readReg64 .rsp - 8#64 = rsp6 := hr6
    rw [hsp, hAW, bv64_add_ofNat, hTgtInit] at h; simpa [rb11, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗
        X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx))
      (step_with_code hc27 hCall1))
  have hfacts :
      rb11.readReg64 .rbp = argc64 ∧
      rb11.readReg64 .rbx = pl.symAddr "main" ∧
      rb11.readReg64 .r12 = argv ∧
      rb11.readReg64 .r13 = envp ∧
      rb11.readReg64 .rsp = rsp6 ∧
      rb11.rflags.df = rb.rflags.df :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = pl.atomAddr libc_start_initAtomId⌝ ∗ X86.regsOwn rb11 ∗ X86.codeAt base slice ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗
        X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗ X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗
        X86.retSlot rsp6 (base + 32#64))) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb11)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hfacts)

/-- Generalized `libc_start_main_stage2(main, argc, argv)` parameterized over arbitrary
    `__libc_start_init` (`startInitCtx`/`startInitPre`/`startInitPost`) and `exit`
    (`exitCtx`/`exitPre`) contracts. -/
theorem libc_start_main_stage2_terminates_with
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement}
    {startInitCtx startInitPre startInitPost exitCtx exitPre mainCtx : X86.SepProp}
    {startInitStackNeed exitStackNeed : Nat}
    {mainSpec : FnSpec}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86CrtPlacementCore pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 48 + Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed ≤ cap)
    (hrdi : rb.readReg64 .rdi = pl.symAddr "main")
    (hStartInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_initAtomId)
      startInitCtx (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hExit : ExitTerminatesWithAt onExit oom onFault (pl.atomAddr exit_exitAtomId)
      exitCtx exitPre exitStackNeed)
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argv := rb.readReg64 .rdx
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          exitPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argc32 := (rb.readReg64 .rsi).truncate 32
    let argv := rb.readReg64 .rdx
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_main_stage2AtomId)
      (stage2CoreCodeBundle pl ∗ startInitCtx ∗ exitCtx ∗ mainCtx ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        startInitPre ∗
        (startInitPost -∗
          tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
          ∀ₛ rbMain : X86Regs,
            ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
             rbMain.readReg64 .rsi = argv ∧
             rbMain.readReg64 .rdx = envp⌝ -∗
            mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)))
      post := by
  intro argc32 argv envp
  have hcap48 : 48 ≤ cap := by omega
  have hcapInit : startInitStackNeed + 48 ≤ cap := by
    have h1 : startInitStackNeed ≤ Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    omega
  have hcapMain : mainSpec.stackNeed + 48 ≤ cap := by
    have h1 : mainSpec.stackNeed ≤ Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    omega
  have hcapExit : exitStackNeed + 48 ≤ cap := by
    have h1 : exitStackNeed ≤ Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed :=
      Nat.le_max_right _ _
    omega
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr libc_start_main_stage2AtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [stage2CoreCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_start_main_stage2Atom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 49 := hb.1
  have hTgtExit : (base + BitVec.ofNat 64 49) + (X86.Obj.word32OfBytesLE slice 45).signExtend 64 =
      pl.atomAddr exit_exitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x2d, kind := .plt32, target := .sym "exit" false, addend := -4 })
      (by simp [libc_start_main_stage2Atom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_main_stage2Atom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.exit_def 49
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "exit" + 0#64 = _
    rw [BitVec.add_zero, hpl.exit_addr]
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 45) (by omega)
  have hc32 : X86.codeAt base slice ⊢ X86.codeAt (base + 32#64) [0x89#8, 0xef#8] :=
    codeAt_atom_noReloc_eq hreal (off := 32) (len := 2) rfl (by decide) rfl
  have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 34#64) [0x4c#8, 0x89#8, 0xea#8] :=
    codeAt_atom_noReloc_eq hreal (off := 34) (len := 3) rfl (by decide) rfl
  have hc37 : X86.codeAt base slice ⊢ X86.codeAt (base + 37#64) [0x4c#8, 0x89#8, 0xe6#8] :=
    codeAt_atom_noReloc_eq hreal (off := 37) (len := 3) rfl (by decide) rfl
  have hc40 : X86.codeAt base slice ⊢ X86.codeAt (base + 40#64) [0xff#8, 0xd3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 40) (len := 2) rfl (by decide) rfl
  have hc42 : X86.codeAt base slice ⊢ X86.codeAt (base + 42#64) [0x89#8, 0xc7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 42) (len := 2) rfl (by decide) rfl
  have hc44 : X86.codeAt base slice ⊢ X86.codeAt (base + 44#64) [0xe8#8, b0, b1, b2, b3] := by
    have h := codeAt_atom_subslice hreal (off := 44) (len := 5) (by decide)
    have hsplit : (slice.drop 44).take 5 = (slice.drop 44).take 1 ++ (slice.drop 45).take 4 := list_take_split slice 44 1 4
    have hop : (slice.drop 44).take 1 = [0xe8#8] := by
      simpa [libc_start_main_stage2Atom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 44) (len := 1) rfl
    rw [hsplit, hop, hBBs] at h; exact h
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  let rsp5 := rsp - 40#64
  let rsp6 := rsp - 48#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64 - 8#64) (cap - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64 - 8#64 - 8#64) (cap - 8 - 8 - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8 - 8 - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  have hr5 : rsp4 - 8#64 = rsp5 := bv64_sub_sub_8 rsp 32
  have hr6 : rsp5 - 8#64 = rsp6 := bv64_sub_sub_8 rsp 40
  rw [hr2, hr3, hr4, hr5, hr6]
  have hAlign6 : X86.rspAlignedEntry rsp6 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp6.toNat = rsp.toNat - 48 := bv64_toNat_sub_of_le (by omega)
    omega
  -- Stage 1: prologue bytes 0..27 up through `call __libc_start_init`
  let argc64 := argc32.signExtend 64
  have hPro := stage2_prologue_to_init (cfg := cfg) (pl := pl) (slice := slice) (rb := rb) hext hreal hpl hrdi
  dsimp only at hPro
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm)
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame
      (startInitCtx ∗ exitCtx ∗ mainCtx ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗ X86.ptsToUninit rsp5 8 ∗
        startInitPre ∗
        (startInitPost -∗
          tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
          ∀ₛ rbMain : X86Regs,
            ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
             rbMain.readReg64 .rsi = argv ∧ rbMain.readReg64 .rdx = envp⌝ -∗
            mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))) hPro)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb11 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hrbp11, hrbx11, hr12_11, hr13_11, hrsp11_eq, hdf11⟩ => ?_
  have hInitRun := hStartInit rb11 (base + 32#64) (cap - 8 - 8 - 8 - 8 - 8 - 8)
    (by rw [hrsp11_eq]; exact hAlign6) (hdf11.trans hdf) (by dsimp only [voidTransformFnSpec]; omega)
  rw [hrsp11_eq] at hInitRun
  dsimp only [voidTransformFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hInitRun
  simp only [X86.emp_sepConj] at hInitRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ exitCtx ∗ mainCtx ∗
      X86.retSlot rsp retAddr ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
      X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
      X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗ X86.ptsToUninit rsp5 8 ∗
      (startInitPost -∗
        tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧ rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))) hInitRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb12 : X86Regs, ⌜SysvPreserved sysv6Cc rb11 rb12⌝ ∗ X86.regsOwn rb12 ∗
        X86.retSlot rsp6 (base + 32#64) ∗ X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗
        startInitPost) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb12 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((startInitPost ∗ (startInitPost -∗
        tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧ rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ (X86.sepImp_mp_symm _ _)) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb11 rb12⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres12 => ?_
  have hrsp12 : rb12.readReg64 .rsp = rsp5 := by
    have h := hpres12.1; rw [hrsp11_eq] at h
    exact h.trans (bv64_sub_add rsp 48#64 8#64)
  have hrbp12 : rb12.readReg64 .rbp = argc64 := by
    have h := hpres12.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    exact (by injection h : rb12.readReg64 .rbp = rb11.readReg64 .rbp).trans hrbp11
  have hrbx12 : rb12.readReg64 .rbx = pl.symAddr "main" := by
    have h := hpres12.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    exact (by injection h : rb12.readReg64 .rbx = rb11.readReg64 .rbx).trans hrbx11
  have hr12_12 : rb12.readReg64 .r12 = argv := by
    have h := hpres12.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    exact (by injection h : rb12.readReg64 .r12 = rb11.readReg64 .r12).trans hr12_11
  have hr13_12 : rb12.readReg64 .r13 = envp := by
    have h := hpres12.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    exact (by injection h : rb12.readReg64 .r13 = rb11.readReg64 .r13).trans hr13_11
  have hdf12 : rb12.rflags.df = false := hpres12.2.1.trans (hdf11.trans hdf)
  -- 32: mov edi, ebp; 34: mov rdx, r13; 37: mov rsi, r12
  let rb13 := rb12.writeReg64 .rdi (argc32.zeroExtend 64)
  have hs11 : X86.Reaches cfg (base + 32#64)
      (X86.codeAt (base + 32#64) [0x89#8, 0xef#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 34#64⌝ ∗ X86.regsOwn rb13) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 32#64)
      (bs := [0x89#8, 0xef#8]) (dst := .rdi) (src := .rbp) (rb := rb12)
      (hext _) (by decide) (by decide) rfl
    rw [hrbp12, truncate32_signExtend64_crt] at h; simpa [rb13, bv64_add_ofNat] using h
  refine step_bind hc32 hs11 (by sep_perm) ?_
  let rb14 := rb13.writeReg64 .rdx envp
  refine step_bind hc34 (step_mov64_eq (cfg := cfg) (pc := base + 34#64) (pcNext := base + 37#64)
    (bs := [0x4c#8, 0x89#8, 0xea#8]) (dst := .rdx) (src := .r13) (rb := rb13) (rb' := rb14)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hr13_12 rfl) (by sep_perm) ?_
  let rb15 := rb14.writeReg64 .rsi argv
  refine step_bind hc37 (step_mov64_eq (cfg := cfg) (pc := base + 37#64) (pcNext := base + 40#64)
    (bs := [0x4c#8, 0x89#8, 0xe6#8]) (dst := .rsi) (src := .r12) (rb := rb14) (rb' := rb15)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hr12_12 rfl) (by sep_perm) ?_
  -- Convert old retSlot at rsp6 to uninit before `call *rbx`
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp6 (base + 32#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left (X86.Entails.trans
    (X86.sepConj_mono_left _ (by dsimp only [X86.retSlot, X86.ptsToU64]; exact X86.ptsTo_to_uninit rsp6 (AsmCore.leBytes64 (base + 32#64))))
    (X86.bupd_frame_r _ _)) ?_
  change X86.Reaches _ _ (X86.ptsToUninit rsp6 8 ∗ _) _
  -- 40: call *rbx (calls `main`)
  let rb16 := rb15.writeReg64 .rsp rsp6
  have hCall2 : X86.Reaches cfg (base + 40#64)
      (X86.codeAt (base + 40#64) [0xff#8, 0xd3#8] ∗ X86.regsOwn rb15 ∗ X86.ptsToUninit rsp6 8)
      (fun pc' => ⌜pc' = pl.symAddr "main"⌝ ∗ X86.regsOwn rb16 ∗ X86.retSlot rsp6 (base + 42#64)) := by
    have h := step_call_reg64 (cfg := cfg) (pc := base + 40#64) (bs := [0xff#8, 0xd3#8])
      (r := .rbx) (rb := rb15) (hext _) (by decide) (by decide) rfl
    have hsp : rb15.readReg64 .rsp - 8#64 = rsp6 := by change rb12.readReg64 .rsp - 8#64 = rsp6; rw [hrsp12]; exact hr6
    have hbx : rb15.readReg64 .rbx = pl.symAddr "main" := hrbx12
    dsimp only at h; rw [hsp, hbx] at h; simpa [rb16, X86.retSlot, bv64_add_ofNat] using h
  refine step_bind hc40 hCall2 (by sep_perm) ?_
  -- Discharge `∀ₛ rbMain, ... -∗ mainSpec.spec.pre ...` for `rb16`
  have hMainPre : (∀ₛ rbMain : X86Regs,
      ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
       rbMain.readReg64 .rsi = argv ∧ rbMain.readReg64 .rdx = envp⌝ -∗
      mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)) ⊢
      mainSpec.spec.pre (readCallConvArgs sysv6Cc rb16) :=
    elim_sepForall_pure_wand rb16 ⟨rfl, rfl, rfl⟩
  have hMainRun := hMain rb16 (base + 42#64) (cap - 8 - 8 - 8 - 8 - 8 - 8) hAlign6 (by exact hdf12) (by omega)
  have hrsp16_eq : rb16.readReg64 .rsp = rsp6 := rfl
  rw [hrsp16_eq, hMainCc] at hMainRun
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∀ₛ rbMain : X86Regs,
        ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
         rbMain.readReg64 .rsi = argv ∧ rbMain.readReg64 .rdx = envp⌝ -∗
        mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hMainPre) ?_
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ exitCtx ∗
      X86.retSlot rsp retAddr ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
      X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
      X86.ptsToU64 rsp4 .full (rb.readReg64 .rbx) ∗ X86.ptsToUninit rsp5 8) hMainRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb17 : X86Regs, ⌜SysvPreserved sysv6Cc rb16 rb17⌝ ∗ X86.regsOwn rb17 ∗
        X86.retSlot rsp6 (base + 42#64) ∗ X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗
        mainSpec.spec.post (readCallConvArgs sysv6Cc rb16) (readCallConvRets sysv6Cc rb17)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb17 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb16 rb17⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres17 => ?_
  have hrsp17 : rb17.readReg64 .rsp = rsp5 := by
    have h := hpres17.1; change rb17.readReg64 .rsp = rsp6 + 8#64 at h
    exact h.trans (bv64_sub_add rsp 48#64 8#64)
  have hdf17 : rb17.rflags.df = false := hpres17.2.1.trans hdf12
  let retCode := rb17.readReg64 .rax
  have hPost17 := hMainPost rb16 retCode rfl rfl rfl
  rw [readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (mainSpec.spec.post (readCallConvArgs sysv6Cc rb16) [.int .w64 retCode] ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hPost17) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun out' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun err' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun qFs' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun entries' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
      onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
               signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hexit' => ?_
  -- 42: mov edi, eax
  let rb18 := rb17.writeReg64 .rdi ((retCode.truncate 32).zeroExtend 64)
  have hs15 : X86.Reaches cfg (base + 42#64)
      (X86.codeAt (base + 42#64) [0x89#8, 0xc7#8] ∗ X86.regsOwn rb17)
      (fun pc' => ⌜pc' = base + 44#64⌝ ∗ X86.regsOwn rb18) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 42#64)
      (bs := [0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (rb := rb17)
      (hext _) (by decide) (by decide) rfl
    simpa [rb18, retCode, bv64_add_ofNat] using h
  refine step_bind hc42 hs15 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.retSlot rsp6 (base + 42#64) ∗ _)) ?_
  refine X86.Reaches.bupd_left (X86.Entails.trans
    (X86.sepConj_mono_left _ (by dsimp only [X86.retSlot, X86.ptsToU64]; exact X86.ptsTo_to_uninit rsp6 (AsmCore.leBytes64 (base + 42#64))))
    (X86.bupd_frame_r _ _)) ?_
  change X86.Reaches _ _ (X86.ptsToUninit rsp6 8 ∗ _) _
  -- 44: call exit
  let rb19 := rb18.writeReg64 .rsp rsp6
  have hCall3 : X86.Reaches cfg (base + 44#64)
      (X86.codeAt (base + 44#64) [0xe8#8, b0, b1, b2, b3] ∗ X86.regsOwn rb18 ∗ X86.ptsToUninit rsp6 8)
      (fun pc' => ⌜pc' = pl.atomAddr exit_exitAtomId⌝ ∗ X86.regsOwn rb19 ∗ X86.retSlot rsp6 (base + 49#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 44#64)
      (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      (bs := [0xe8#8, b0, b1, b2, b3]) (rb := rb18) (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb18.readReg64 .rsp - 8#64 = rsp6 := by change rb17.readReg64 .rsp - 8#64 = rsp6; rw [hrsp17]; exact hr6
    rw [hsp, hBW, bv64_add_ofNat, hTgtExit] at h; simpa [rb19, X86.retSlot] using h
  refine step_bind hc44 hCall3 (by sep_perm) ?_
  have hExitRun := hExit rb19 (base + 49#64) (cap - 8 - 8 - 8 - 8 - 8 - 8) out' err' qFs' entries' post
    hAlign6 (by exact hdf17) (by omega)
    (fun fs hfs => by
      have hrdi19 : (rb19.readReg64 .rdi).truncate 32 = retCode.truncate 32 := by
        change ((retCode.truncate 32).zeroExtend 64).truncate 32 = _
        exact truncate32_zeroExtend64 _
      rw [hrdi19]; exact hexit' fs hfs)
  have hrsp19_eq : rb19.readReg64 .rsp = rsp6 := rfl
  rw [hrsp19_eq] at hExitRun
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((exitCtx ∗ exitPre ∗ X86.regsOwn rb19 ∗ X86.retSlot rsp6 (base + 49#64) ∗
        X86.stackBytes rsp6 (cap - 8 - 8 - 8 - 8 - 8 - 8) ∗
        X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') ∗ _)) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hExitRun

/-- `libc_start_main_stage2(main, argc, argv)` runs empty `__libc_start_init`, calls
    `main((int)argc, argv, envp)`, and passes the return code to weak-stdio `exit`. -/
theorem libc_start_main_stage2_terminates
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {mainCtx : X86.SepProp} {mainSpec : FnSpec}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86CrtPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : Nat.max 96 (mainSpec.stackNeed + 48) ≤ cap)
    (hrdi : rb.readReg64 .rdi = pl.symAddr "main")
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argv := rb.readReg64 .rdx
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argc32 := (rb.readReg64 .rsi).truncate 32
    let argv := rb.readReg64 .rdx
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_main_stage2AtomId)
      (stage2CodeBundle pl ∗ mainCtx ∗ tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))
      post := by
  have hS := libc_start_main_stage2_terminates_with
    (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    (startInitPre := X86.emp) (startInitPost := X86.emp) (startInitStackNeed := 40)
    (exitCtx := exitCodeBundle pl) (exitPre := X86.emp) (exitStackNeed := 48)
    (mainCtx := mainCtx) (mainSpec := mainSpec) (rb := rb) (retAddr := retAddr) (cap := cap) (post := post)
    hpl.toCore halign hdf
    (by
      have h1 : 96 ≤ cap := Nat.le_trans (Nat.le_max_left _ _) hcap
      have h2 : mainSpec.stackNeed + 48 ≤ cap := Nat.le_trans (Nat.le_max_right _ _) hcap
      have h3 : Nat.max (Nat.max 40 mainSpec.stackNeed) 48 ≤ cap - 48 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩
      omega) hrdi
    (libc_start_init_fnSpecAt rfl hpl) hMainCc hMain
    (fun rbE retE capE o e qF ent pE hA hD hC hO =>
      X86.Reaches.mono_pre (by sep_perm)
        (exit_terminates hpl.toMuslRustX86ExitPlacement rbE retE capE o e qF ent pE hA hD hC hO))
    (fun rbM rc h1 h2 h3 =>
      X86.Entails.trans (hMainPost rbM rc h1 h2 h3)
        (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepExists_mono fun _ => X86.sepExists_mono fun _ => by sep_perm))
  refine X86.Reaches.mono_pre ?_ hS
  have hWand : ∀ P : X86.SepProp, P ⊢ (X86.emp -∗ P) := fun P =>
    X86.sepImp_intro (X86.Entails.of_eq (X86.sepConj_emp P))
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = ((rb.readReg64 .rsi).truncate 32).zeroExtend 64 ∧
           rbMain.readReg64 .rsi = rb.readReg64 .rdx ∧
           rbMain.readReg64 .rdx = rb.readReg64 .rdx + ((rb.readReg64 .rsi).truncate 32).signExtend 64 * 8#64 + 8#64⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hWand _)) ?_
  unfold stage2CodeBundle stage2CoreCodeBundle; sep_perm

/-! ## 2. `__libc_start_main` (`libc_start_mainAtom`) -/

/-- Stage 1 of `__libc_start_main`: straight-line bytes `0..25` up through `call __init_libc`,
    with minimal footprint so callers frame the rest. -/
private theorem lsm_prologue_to_init_libc {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs} {argv0 : BitVec 64}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice libc_start_mainAtom pl slice = true)
    (hpl : MuslRustX86CrtPlacementCore pl)
    (hrdi : rb.readReg64 .rdi = pl.symAddr "main") :
    let base := pl.atomAddr libc_start_mainAtomId
    let rsp := rb.readReg64 .rsp
    let argc32 := (rb.readReg64 .rsi).truncate 32
    let argc64 := argc32.signExtend 64
    let argv := rb.readReg64 .rdx
    let envp := argv + argc64 * 8#64 + 8#64
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 argv .discarded argv0 ∗
        X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = pl.symAddr "__init_libc"⌝ ∗
        ∃ₛ rb10 : X86Regs,
          ⌜rb10.readReg64 .rdi = envp ∧
           rb10.readReg64 .rsi = argv0 ∧
           rb10.readReg64 .rbp = argc64 ∧
           rb10.readReg64 .r12 = argv ∧
           rb10.readReg64 .r13 = pl.symAddr "main" ∧
           rb10.readReg64 .rsp = rsp - 32#64 ∧
           rb10.rflags.df = rb.rflags.df⌝ ∗
          X86.regsOwn rb10 ∗
          X86.codeAt base slice ∗ X86.ptsToU64 argv .discarded argv0 ∗
          X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .r13) ∗
          X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .r12) ∗
          X86.ptsToU64 (rsp - 24#64) .full (rb.readReg64 .rbp) ∗
          X86.retSlot (rsp - 32#64) (base + 30#64)) := by
  intro base rsp argc32 argc64 argv envp
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 52 := hb.1
  have hTgtInitLibc : (base + BitVec.ofNat 64 30) + (X86.Obj.word32OfBytesLE slice 26).signExtend 64 =
      pl.symAddr "__init_libc" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1a, kind := .plt32, target := .sym "__init_libc" false, addend := -4 })
      (by simp [libc_start_mainAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [libc_start_mainAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.init_libc_def 30
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__init_libc" + 0#64 = _
    rw [BitVec.add_zero]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 26) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x41#8, 0x55#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 2) (sub := [0x41#8, 0x55#8]) rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc2 : X86.codeAt base slice ⊢ X86.codeAt (base + 2#64) [0x48#8, 0x63#8, 0xc6#8] :=
    codeAt_atom_noReloc_eq hreal (off := 2) (len := 3) rfl (by decide) rfl
  have hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x49#8, 0x89#8, 0xfd#8] :=
    codeAt_atom_noReloc_eq hreal (off := 5) (len := 3) rfl (by decide) rfl
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0x41#8, 0x54#8] :=
    codeAt_atom_noReloc_eq hreal (off := 8) (len := 2) rfl (by decide) rfl
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [0x48#8, 0x8d#8, 0x7c#8, 0xc2#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 10) (len := 5) rfl (by decide) rfl
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0x49#8, 0x89#8, 0xd4#8] :=
    codeAt_atom_noReloc_eq hreal (off := 15) (len := 3) rfl (by decide) rfl
  have hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 18#64) [0x55#8] :=
    codeAt_atom_noReloc_eq hreal (off := 18) (len := 1) rfl (by decide) rfl
  have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 19#64) [0x48#8, 0x8b#8, 0x32#8] :=
    codeAt_atom_noReloc_eq hreal (off := 19) (len := 3) rfl (by decide) rfl
  have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 22#64) [0x48#8, 0x89#8, 0xc5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 22) (len := 3) rfl (by decide) rfl
  have hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 25#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 25) (len := 5) (by decide)
    have hsplit : (slice.drop 25).take 5 = (slice.drop 25).take 1 ++ (slice.drop 26).take 4 := list_take_split slice 25 1 4
    have hop : (slice.drop 25).take 1 = [0xe8#8] := by
      simpa [libc_start_mainAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 25) (len := 1) rfl
    rw [hsplit, hop, hCBs] at h; exact h
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  -- 0: push r13; 2: movslq esi, rax; 5: mov r13, rdi; 8: push r12
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x41#8, 0x55#8]) (src := .r13) (rb := rb)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rax argc64
  have hs1 : X86.Reaches cfg (base + 2#64)
      (X86.codeAt (base + 2#64) [0x48#8, 0x63#8, 0xc6#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 2#64)
      (bs := [0x48#8, 0x63#8, 0xc6#8]) (dst := .rax) (src := .rsi) (rb := rb1)
      (hext _) (by decide) (by decide) rfl
    have hr1 : rb1.readReg64 .rsi = rb.readReg64 .rsi := rfl
    rw [hr1] at h; simpa [rb2, argc64, argc32, bv64_add_ofNat] using h
  refine step_bind hc2 hs1 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .r13 (pl.symAddr "main")
  refine step_bind hc5 (step_mov64_eq (cfg := cfg) (pc := base + 5#64) (pcNext := base + 8#64)
    (bs := [0x49#8, 0x89#8, 0xfd#8]) (dst := .r13) (src := .rdi) (rb := rb2) (rb' := rb3)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hrdi rfl) (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp rsp2
  have hs3 : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0x41#8, 0x54#8] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 10#64⌝ ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 8#64) (bs := [0x41#8, 0x54#8]) (src := .r12) (rb := rb3)
      (hext _) (by decide) (by decide) rfl
    have hsp : rb3.readReg64 .rsp - 8#64 = rsp2 := hr2
    have hr12 : rb3.readReg64 .r12 = rb.readReg64 .r12 := rfl
    dsimp only at h; rw [hsp, hr12] at h; simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hc8 hs3 (by sep_perm) ?_
  -- 10: lea rdi, [rdx + rax*8 + 8]; 15: mov r12, rdx; 18: push rbp; 19: mov rsi, [rdx]; 22: mov rbp, rax
  let rb5 := rb4.writeReg64 .rdi envp
  have hs4 : X86.Reaches cfg (base + 10#64)
      (X86.codeAt (base + 10#64) [0x48#8, 0x8d#8, 0x7c#8, 0xc2#8, 0x08#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 15#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_lea_sib8 (cfg := cfg) (pc := base + 10#64) (disp := 8#64)
      (bs := [0x48#8, 0x8d#8, 0x7c#8, 0xc2#8, 0x08#8]) (dst := .rdi) (base := .rdx) (idx := .rax) (rb := rb4)
      (hext _) (by decide) (by decide) rfl
    have hr4a : rb4.readReg64 .rdx = argv := rfl
    have hr4b : rb4.readReg64 .rax = argc64 := rfl
    rw [hr4a, hr4b, bv64_shl3_eq_mul8] at h; simpa [rb5, envp, argc64, bv64_add_ofNat] using h
  refine step_bind hc10 hs4 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .r12 argv
  refine step_bind hc15 (step_mov64_eq (cfg := cfg) (pc := base + 15#64) (pcNext := base + 18#64)
    (bs := [0x49#8, 0x89#8, 0xd4#8]) (dst := .r12) (src := .rdx) (rb := rb5) (rb' := rb6)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rsp rsp3
  have hs6 : X86.Reaches cfg (base + 18#64)
      (X86.codeAt (base + 18#64) [0x55#8] ∗ X86.regsOwn rb6 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 19#64⌝ ∗ X86.regsOwn rb7 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 18#64) (bs := [0x55#8]) (src := .rbp) (rb := rb6)
      (hext _) (by decide) (by decide) rfl
    have hsp : rb6.readReg64 .rsp - 8#64 = rsp3 := hr3
    have hrbp : rb6.readReg64 .rbp = rb.readReg64 .rbp := rfl
    dsimp only at h; rw [hsp, hrbp] at h; simpa [rb7, bv64_add_ofNat] using h
  refine step_bind hc18 hs6 (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rsi argv0
  have hs7 : X86.Reaches cfg (base + 19#64)
      (X86.codeAt (base + 19#64) [0x48#8, 0x8b#8, 0x32#8] ∗ X86.regsOwn rb7 ∗ X86.ptsToU64 argv .discarded argv0)
      (fun pc' => ⌜pc' = base + 22#64⌝ ∗ X86.regsOwn rb8 ∗ X86.ptsToU64 argv .discarded argv0) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 19#64) (disp := 0#64)
      (bs := [0x48#8, 0x8b#8, 0x32#8]) (dst := .rsi) (base := .rdx) (rb := rb7) (q := .discarded) (v := argv0)
      (hext _) (by decide) (by decide) rfl
    have ha : rb7.readReg64 .rdx + 0#64 = argv := BitVec.add_zero _
    dsimp only at h; rw [ha] at h; simpa [rb8, bv64_add_ofNat] using h
  refine step_bind hc19 hs7 (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .rbp argc64
  refine step_bind hc22 (step_mov64_eq (cfg := cfg) (pc := base + 22#64) (pcNext := base + 25#64)
    (bs := [0x48#8, 0x89#8, 0xc5#8]) (dst := .rbp) (src := .rax) (rb := rb8) (rb' := rb9)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 25: call __init_libc
  let rb10 := rb9.writeReg64 .rsp rsp4
  have hCall1 : X86.Reaches cfg (base + 25#64)
      (X86.codeAt (base + 25#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb9 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.symAddr "__init_libc"⌝ ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp4 (base + 30#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 25#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb9) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb9.readReg64 .rsp - 8#64 = rsp4 := hr4
    rw [hsp, hCW, bv64_add_ofNat, hTgtInitLibc] at h; simpa [rb10, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.ptsToU64 argv .discarded argv0 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp))
      (step_with_code hc25 hCall1))
  have hfacts :
      rb10.readReg64 .rdi = envp ∧
      rb10.readReg64 .rsi = argv0 ∧
      rb10.readReg64 .rbp = argc64 ∧
      rb10.readReg64 .r12 = argv ∧
      rb10.readReg64 .r13 = pl.symAddr "main" ∧
      rb10.readReg64 .rsp = rsp4 ∧
      rb10.rflags.df = rb.rflags.df :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = pl.symAddr "__init_libc"⌝ ∗ X86.regsOwn rb10 ∗ X86.codeAt base slice ∗
        X86.ptsToU64 argv .discarded argv0 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
        X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
        X86.retSlot rsp4 (base + 30#64))) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb10)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hfacts)

/-- Generalized `__libc_start_main(main, argc, argv, ...)` parameterized over arbitrary
    `__libc_start_init` and `exit` contracts. -/
theorem libc_start_main_terminates_with
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement}
    {initCtx startInitCtx startInitPre startInitPost exitCtx exitPre mainCtx : X86.SepProp}
    {startInitStackNeed exitStackNeed : Nat}
    {initSpec mainSpec : FnSpec}
    {rb : X86Regs} {retAddr argv0 : BitVec 64} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86CrtPlacementCore pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : Nat.max (48 + Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed)
              (initSpec.stackNeed + 32) ≤ cap)
    (hrdi : rb.readReg64 .rdi = pl.symAddr "main")
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hStartInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_initAtomId)
      startInitCtx (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hExit : ExitTerminatesWithAt onExit oom onFault (pl.atomAddr exit_exitAtomId)
      exitCtx exitPre exitStackNeed)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argv := rb.readReg64 .rdx
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        startInitPre ∗
        (startInitPost -∗
          tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
          ∀ₛ rbMain : X86Regs,
            ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
             rbMain.readReg64 .rsi = argv ∧
             rbMain.readReg64 .rdx = envp⌝ -∗
            mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argv := rb.readReg64 .rdx
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          exitPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argc32 := (rb.readReg64 .rsi).truncate 32
    let argv := rb.readReg64 .rdx
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_mainAtomId)
      (CodeAtomLoaded libc_start_mainAtom pl ∗ stage2CoreCodeBundle pl ∗
        startInitCtx ∗ exitCtx ∗ initCtx ∗ mainCtx ∗
        tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  intro argc32 argv envp
  have hcapStage2 : 48 + Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed ≤ cap :=
    Nat.le_trans (Nat.le_max_left _ _) hcap
  have hcap48 : 48 ≤ cap := by omega
  have hcapInit : initSpec.stackNeed + 32 ≤ cap := Nat.le_trans (Nat.le_max_right _ _) hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr libc_start_mainAtomId
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded libc_start_mainAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 52 := hb.1
  have hTgtStage2 : (base + BitVec.ofNat 64 45) + (X86.Obj.word32OfBytesLE slice 41).signExtend 64 =
      pl.atomAddr libc_start_main_stage2AtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x29, kind := .pc32, target := .atom libc_start_main_stage2AtomId 0, addend := -4 })
      (by simp [libc_start_mainAtom]) (Or.inl rfl)
      (fun r1 hr1 => by simp [libc_start_mainAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      rfl 45
    dsimp only at h; refine h.trans ?_
    change pl.atomAddr libc_start_main_stage2AtomId + 0#64 + 0#64 = _
    rw [BitVec.add_zero, BitVec.add_zero]
  obtain ⟨s0, s1, s2, s3, hSBs, hSW⟩ := slice_word32_take4 (slice := slice) (off := 41) (by omega)
  have hc30 : X86.codeAt base slice ⊢ X86.codeAt (base + 30#64) [0x4c#8, 0x89#8, 0xe2#8] :=
    codeAt_atom_noReloc_eq hreal (off := 30) (len := 3) rfl (by decide) rfl
  have hc33 : X86.codeAt base slice ⊢ X86.codeAt (base + 33#64) [0x89#8, 0xee#8] :=
    codeAt_atom_noReloc_eq hreal (off := 33) (len := 2) rfl (by decide) rfl
  have hc35 : X86.codeAt base slice ⊢ X86.codeAt (base + 35#64) [0x4c#8, 0x89#8, 0xef#8] :=
    codeAt_atom_noReloc_eq hreal (off := 35) (len := 3) rfl (by decide) rfl
  have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 38#64) [0x48#8, 0x8d#8, 0x05#8, s0, s1, s2, s3] := by
    have h := codeAt_atom_subslice hreal (off := 38) (len := 7) (by decide)
    have hsplit : (slice.drop 38).take 7 = (slice.drop 38).take 3 ++ (slice.drop 41).take 4 := list_take_split slice 38 3 4
    have hop : (slice.drop 38).take 3 = [0x48#8, 0x8d#8, 0x05#8] := by
      simpa [libc_start_mainAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 38) (len := 3) rfl
    rw [hsplit, hop, hSBs] at h; exact h
  have hc45 : X86.codeAt base slice ⊢ X86.codeAt (base + 45#64) [0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 45) (len := 1) rfl (by decide) rfl
  have hc46 : X86.codeAt base slice ⊢ X86.codeAt (base + 46#64) [0x41#8, 0x5c#8] :=
    codeAt_atom_noReloc_eq hreal (off := 46) (len := 2) rfl (by decide) rfl
  have hc48 : X86.codeAt base slice ⊢ X86.codeAt (base + 48#64) [0x41#8, 0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 48) (len := 2) rfl (by decide) rfl
  have hc50 : X86.codeAt base slice ⊢ X86.codeAt (base + 50#64) [0xff#8, 0xe0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 50) (len := 2) rfl (by decide) rfl
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8) (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64 - 8#64) (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8 - 8 - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  rw [hr2, hr3, hr4]
  have hAlign4 : X86.rspAlignedEntry rsp4 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp4.toNat = rsp.toNat - 32 := bv64_toNat_sub_of_le (by omega)
    omega
  -- Stage 1: prologue bytes 0..25 up through `call __init_libc`
  let argc64 := argc32.signExtend 64
  have hPro := lsm_prologue_to_init_libc (cfg := cfg) (pl := pl) (slice := slice) (rb := rb)
    (argv0 := argv0) hext hreal hpl hrdi
  dsimp only at hPro
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm)
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame
      (stage2CoreCodeBundle pl ∗ startInitCtx ∗ exitCtx ∗ initCtx ∗ mainCtx ∗
        tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit)) hPro)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb10 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hrdi10, hrsi10, hrbp10, hr12_10, hr13_10, hrsp10_eq, hdf10⟩ => ?_
  have hInitPre : (∀ₛ rbInit : X86Regs,
      ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
      initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit)) ⊢
      initSpec.spec.pre (readCallConvArgs sysv6Cc rb10) :=
    elim_sepForall_pure_wand rb10 ⟨hrdi10, hrsi10⟩
  have hInitRun := hInit rb10 (base + 30#64) (cap - 8 - 8 - 8 - 8) (by rw [hrsp10_eq]; exact hAlign4) (hdf10.trans hdf) (by omega)
  rw [hrsp10_eq, hInitCc] at hInitRun
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∀ₛ rbInit : X86Regs,
        ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
        initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit)) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hInitPre) ?_
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ stage2CoreCodeBundle pl ∗ startInitCtx ∗ exitCtx ∗ mainCtx ∗
      X86.retSlot rsp retAddr ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13) ∗
      X86.ptsToU64 rsp2 .full (rb.readReg64 .r12) ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp) ∗
      X86.ptsToU64 argv .discarded argv0) hInitRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb11 : X86Regs, ⌜SysvPreserved sysv6Cc rb10 rb11⌝ ∗ X86.regsOwn rb11 ∗
        X86.retSlot rsp4 (base + 30#64) ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗
        initSpec.spec.post (readCallConvArgs sysv6Cc rb10) (readCallConvRets sysv6Cc rb11)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb11 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb10 rb11⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres11 => ?_
  have hrsp11 : rb11.readReg64 .rsp = rsp3 := by
    have h := hpres11.1; rw [hrsp10_eq] at h
    exact h.trans (bv64_sub_add rsp 32#64 8#64)
  have hrbp11 : rb11.readReg64 .rbp = argc64 := by
    have h := hpres11.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    exact (by injection h : rb11.readReg64 .rbp = rb10.readReg64 .rbp).trans hrbp10
  have hr12_11 : rb11.readReg64 .r12 = argv := by
    have h := hpres11.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    exact (by injection h : rb11.readReg64 .r12 = rb10.readReg64 .r12).trans hr12_10
  have hr13_11 : rb11.readReg64 .r13 = pl.symAddr "main" := by
    have h := hpres11.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    exact (by injection h : rb11.readReg64 .r13 = rb10.readReg64 .r13).trans hr13_10
  have hdf11 : rb11.rflags.df = false := hpres11.2.1.trans (hdf10.trans hdf)
  -- 30: mov rdx, r12; 33: mov esi, ebp; 35: mov rdi, r13; 38: lea rax, stage2(%rip)
  let rb12 := rb11.writeReg64 .rdx argv
  refine step_bind hc30 (step_mov64_eq (cfg := cfg) (pc := base + 30#64) (pcNext := base + 33#64)
    (bs := [0x4c#8, 0x89#8, 0xe2#8]) (dst := .rdx) (src := .r12) (rb := rb11) (rb' := rb12)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hr12_11 rfl) (by sep_perm) ?_
  let rb13 := rb12.writeReg64 .rsi (argc32.zeroExtend 64)
  have hs12 : X86.Reaches cfg (base + 33#64)
      (X86.codeAt (base + 33#64) [0x89#8, 0xee#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 35#64⌝ ∗ X86.regsOwn rb13) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 33#64)
      (bs := [0x89#8, 0xee#8]) (dst := .rsi) (src := .rbp) (rb := rb12)
      (hext _) (by decide) (by decide) rfl
    have hbp : rb12.readReg64 .rbp = argc64 := hrbp11
    rw [hbp, truncate32_signExtend64_crt] at h; simpa [rb13, bv64_add_ofNat] using h
  refine step_bind hc33 hs12 (by sep_perm) ?_
  let rb14 := rb13.writeReg64 .rdi (pl.symAddr "main")
  refine step_bind hc35 (step_mov64_eq (cfg := cfg) (pc := base + 35#64) (pcNext := base + 38#64)
    (bs := [0x4c#8, 0x89#8, 0xef#8]) (dst := .rdi) (src := .r13) (rb := rb13) (rb' := rb14)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hr13_11 rfl) (by sep_perm) ?_
  let rb15 := rb14.writeReg64 .rax (pl.atomAddr libc_start_main_stage2AtomId)
  have hs14 : X86.Reaches cfg (base + 38#64)
      (X86.codeAt (base + 38#64) [0x48#8, 0x8d#8, 0x05#8, s0, s1, s2, s3] ∗ X86.regsOwn rb14)
      (fun pc' => ⌜pc' = base + 45#64⌝ ∗ X86.regsOwn rb15) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 38#64)
      (disp := (X86.Obj.word32OfBytesLE [s0, s1, s2, s3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x05#8, s0, s1, s2, s3]) (dst := .rax) (rb := rb14)
      (hext _) (by simp) (by simp) (decode_lea_rax_rip s0 s1 s2 s3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hSW, bv64_add_ofNat, hTgtStage2] at h; simpa [rb15] using h
  refine step_bind hc38 hs14 (by sep_perm) ?_
  -- 45: pop rbp; 46: pop r12; 48: pop r13
  have hrsp32 : rsp3 + 8#64 = rsp2 := bv64_sub_add rsp 24#64 8#64
  have hrsp21 : rsp2 + 8#64 = rsp1 := bv64_sub_add rsp 16#64 8#64
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rb16 := (rb15.writeReg64 .rsp rsp2).writeReg64 .rbp (rb.readReg64 .rbp)
  have hs15 : X86.Reaches cfg (base + 45#64)
      (X86.codeAt (base + 45#64) [0x5d#8] ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 46#64⌝ ∗ X86.regsOwn rb16 ∗ X86.ptsToU64 rsp3 .full (rb.readReg64 .rbp)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 45#64) (bs := [0x5d#8]) (dst := .rbp) (rb := rb15)
      (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) rfl
    have hr15 : rb15.readReg64 .rsp = rsp3 := hrsp11
    dsimp only at h; rw [hr15, hrsp32] at h; simpa [rb16, bv64_add_ofNat] using h
  refine step_bind hc45 hs15 (by sep_perm) ?_
  let rb17 := (rb16.writeReg64 .rsp rsp1).writeReg64 .r12 (rb.readReg64 .r12)
  have hs16 : X86.Reaches cfg (base + 46#64)
      (X86.codeAt (base + 46#64) [0x41#8, 0x5c#8] ∗ X86.regsOwn rb16 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12))
      (fun pc' => ⌜pc' = base + 48#64⌝ ∗ X86.regsOwn rb17 ∗ X86.ptsToU64 rsp2 .full (rb.readReg64 .r12)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 46#64) (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb16)
      (q := .full) (v := rb.readReg64 .r12) (hext _) (by decide) (by decide) rfl
    have hr16 : rb16.readReg64 .rsp = rsp2 := rfl
    dsimp only at h; rw [hr16, hrsp21] at h; simpa [rb17, bv64_add_ofNat] using h
  refine step_bind hc46 hs16 (by sep_perm) ?_
  let rb18 := (rb17.writeReg64 .rsp rsp).writeReg64 .r13 (rb.readReg64 .r13)
  have hs17 : X86.Reaches cfg (base + 48#64)
      (X86.codeAt (base + 48#64) [0x41#8, 0x5d#8] ∗ X86.regsOwn rb17 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13))
      (fun pc' => ⌜pc' = base + 50#64⌝ ∗ X86.regsOwn rb18 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .r13)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 48#64) (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb17)
      (q := .full) (v := rb.readReg64 .r13) (hext _) (by decide) (by decide) rfl
    have hr17 : rb17.readReg64 .rsp = rsp1 := rfl
    dsimp only at h; rw [hr17, hrsp10] at h; simpa [rb18, bv64_add_ofNat] using h
  refine step_bind hc48 hs17 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp3) (v := base + 30#64) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr4]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp2) (v := rb.readReg64 .rbp) (cap := cap - 8 - 8)
    (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp1) (v := rb.readReg64 .r12) (cap := cap - 8)
    (by omega) (by omega) (by rw [hr2]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .r13) (cap := cap)
    (by omega) h264 (by sep_perm) ?_
  -- 50: jmp *rax (tail-jumps to `libc_start_main_stage2`)
  have hs18 : X86.Reaches cfg (base + 50#64)
      (X86.codeAt (base + 50#64) [0xff#8, 0xe0#8] ∗ X86.regsOwn rb18)
      (fun pc' => ⌜pc' = pl.atomAddr libc_start_main_stage2AtomId⌝ ∗ X86.regsOwn rb18) := by
    have h := step_jmp_reg64 (cfg := cfg) (pc := base + 50#64) (bs := [0xff#8, 0xe0#8])
      (r := .rax) (rb := rb18) (hext _) (by decide) (by decide) rfl
    have hax : rb18.readReg64 .rax = pl.atomAddr libc_start_main_stage2AtomId := rfl
    rw [hax] at h; exact h
  refine step_bind hc50 hs18 (by sep_perm) ?_
  have hPost11 := hInitPost rb10 (readCallConvRets sysv6Cc rb11) hrdi10 hrsi10
  have hrsp18 : rb18.readReg64 .rsp = rsp := rfl
  have hrdx18 : rb18.readReg64 .rdx = argv := rfl
  have hrsi18_tr : (rb18.readReg64 .rsi).truncate 32 = argc32 := by
    change (argc32.zeroExtend 64).truncate 32 = argc32; exact truncate32_zeroExtend64 _
  have hStage2 := libc_start_main_stage2_terminates_with (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (startInitCtx := startInitCtx) (startInitPre := startInitPre)
    (startInitPost := startInitPost) (startInitStackNeed := startInitStackNeed)
    (exitCtx := exitCtx) (exitPre := exitPre) (exitStackNeed := exitStackNeed)
    (mainCtx := mainCtx) (mainSpec := mainSpec) (rb := rb18) (retAddr := retAddr)
    (cap := cap) (post := post) hpl halign (by exact hdf11) hcapStage2 rfl hStartInit hMainCc hMain hExit
    (fun rbM rc h1 h2 h3 => by
      simp only [hrsi18_tr, hrdx18] at h1 h2 h3
      exact hMainPost rbM rc h1 h2 h3)
  dsimp only at hStage2
  rw [hrsp18, hrsi18_tr, hrdx18] at hStage2
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (initSpec.spec.post (readCallConvArgs sysv6Cc rb10) (readCallConvRets sysv6Cc rb11) ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hPost11) ?_
  refine X86.Reaches.mono_pre (by dsimp only [X86.retSlot]; sep_perm :
      _ ⊢ ((stage2CoreCodeBundle pl ∗ startInitCtx ∗ exitCtx ∗ mainCtx ∗
        X86.regsOwn rb18 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗
        startInitPre ∗
        (startInitPost -∗
          tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
          ∀ₛ rbMain : X86Regs,
            ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
             rbMain.readReg64 .rsi = argv ∧ rbMain.readReg64 .rdx = envp⌝ -∗
            mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))) ∗ _)) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hStage2

/-- `__libc_start_main(main, argc, argv, ...)` calls `__init_libc(envp, argv[0])`, restores
    callee-saved registers, and tail-jumps to `libc_start_main_stage2`. -/
theorem libc_start_main_terminates
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {initCtx mainCtx : X86.SepProp} {initSpec mainSpec : FnSpec}
    {rb : X86Regs} {retAddr argv0 : BitVec 64} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86CrtPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : Nat.max (Nat.max 96 (mainSpec.stackNeed + 48)) (initSpec.stackNeed + 32) ≤ cap)
    (hrdi : rb.readReg64 .rdi = pl.symAddr "main")
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argv := rb.readReg64 .rdx
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 := (rb.readReg64 .rsi).truncate 32
      let argv := rb.readReg64 .rdx
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argc32 := (rb.readReg64 .rsi).truncate 32
    let argv := rb.readReg64 .rdx
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_mainAtomId)
      (CodeAtomLoaded libc_start_mainAtom pl ∗ stage2CodeBundle pl ∗ initCtx ∗ mainCtx ∗
        tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  have hL := libc_start_main_terminates_with
    (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    (initCtx := initCtx) (startInitPre := X86.emp) (startInitPost := X86.emp) (startInitStackNeed := 40)
    (exitCtx := exitCodeBundle pl) (exitPre := X86.emp) (exitStackNeed := 48)
    (mainCtx := mainCtx) (initSpec := initSpec) (mainSpec := mainSpec)
    (rb := rb) (retAddr := retAddr) (argv0 := argv0) (cap := cap) (post := post)
    hpl.toCore halign hdf
    (by
      have hL1 := Nat.le_trans (Nat.le_max_left _ _) hcap
      have hR := Nat.le_trans (Nat.le_max_right _ _) hcap
      have h1 := Nat.le_trans (Nat.le_max_left _ _) hL1
      have h2 := Nat.le_trans (Nat.le_max_right _ _) hL1
      have h3 : Nat.max (Nat.max 40 mainSpec.stackNeed) 48 ≤ cap - 48 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩
      exact Nat.max_le.mpr ⟨by omega, hR⟩) hrdi hInitCc hMainCc hInit
    (libc_start_init_fnSpecAt rfl hpl) hMain
    (fun rbE retE capE o e qF ent pE hA hD hC hO =>
      X86.Reaches.mono_pre (by sep_perm)
        (exit_terminates hpl.toMuslRustX86ExitPlacement rbE retE capE o e qF ent pE hA hD hC hO))
    (fun rbI rets h1 h2 =>
      X86.Entails.trans (hInitPost rbI rets h1 h2)
        (X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
          (X86.sepConj_mono_right _ (X86.sepImp_intro (X86.Entails.of_eq (X86.sepConj_emp _))))))
    (fun rbM rc h1 h2 h3 =>
      X86.Entails.trans (hMainPost rbM rc h1 h2 h3)
        (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepExists_mono fun _ => X86.sepExists_mono fun _ => by sep_perm))
  exact X86.Reaches.mono_pre (by unfold stage2CodeBundle stage2CoreCodeBundle; sep_perm) hL

/-! ## 3. `_start_c` (`start_cAtom`) & `_start` (`crt1_text_s0Atom`) -/

/-- Generalized `_start_c(p)` parameterized over arbitrary `__libc_start_init` and `exit` contracts. -/
theorem start_c_terminates_with
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement}
    {initCtx startInitCtx startInitPre startInitPost exitCtx exitPre mainCtx : X86.SepProp}
    {startInitStackNeed exitStackNeed : Nat}
    {initSpec mainSpec : FnSpec}
    {rb : X86Regs} {retAddr argc64Val argv0 : BitVec 64} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86CrtPlacementCore pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : Nat.max (48 + Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed)
              (initSpec.stackNeed + 32) ≤ cap)
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hStartInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_initAtomId)
      startInitCtx (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hExit : ExitTerminatesWithAt onExit oom onFault (pl.atomAddr exit_exitAtomId)
      exitCtx exitPre exitStackNeed)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let sp := rb.readReg64 .rdi
      let argc32 := argc64Val.truncate 32
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        startInitPre ∗
        (startInitPost -∗
          tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
          ∀ₛ rbMain : X86Regs,
            ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
             rbMain.readReg64 .rsi = argv ∧
             rbMain.readReg64 .rdx = envp⌝ -∗
            mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let sp := rb.readReg64 .rdi
      let argc32 := argc64Val.truncate 32
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          exitPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let sp := rb.readReg64 .rdi
    let argc32 := argc64Val.truncate 32
    let argv := sp + 8#64
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr start_cAtomId)
      (CodeAtomLoaded start_cAtom pl ∗ CodeAtomLoaded libc_start_mainAtom pl ∗
        GotSlotFrozen pl (.sym "_fini" true) ∗ GotSlotFrozen pl (.sym "_init" true) ∗
        GotSlotFrozen pl (.sym "main" false) ∗ stage2CoreCodeBundle pl ∗
        startInitCtx ∗ exitCtx ∗ initCtx ∗ mainCtx ∗
        tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  intro sp argc32 argv envp
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr start_cAtomId
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 36 := hb.1
  have hrealBytes : codeAtomRealizesBytes pl base 0 start_cAtom.bytes slice
      (sortRelocsByOffset start_cAtom.relocs) = true := by
    unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal; exact hreal.2
  let rFini : RelocSite := { offset := 0xd, kind := .gotpcrel, target := .sym "_fini" true, addend := -4 }
  let rInit : RelocSite := { offset := 0x14, kind := .gotpcrel, target := .sym "_init" true, addend := -4 }
  let rMain : RelocSite := { offset := 0x1b, kind := .gotpcrel, target := .sym "main" false, addend := -4 }
  have hG1 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rFini) (by decide) rfl
  obtain ⟨a0, a1, a2, s0, s1, s2, s3, s4, s5, s6, hta1, hts1, hchk1⟩ := hG1
  have ha1Eq : [a0, a1, a2] = [0x4c#8, 0x8b#8, 0x05#8] := by rw [← hta1]; decide
  rcases List.cons.inj ha1Eq with ⟨rfl, ha1Eq'⟩; rcases List.cons.inj ha1Eq' with ⟨rfl, ha1Eq''⟩
  rcases List.cons.inj ha1Eq'' with ⟨rfl, _⟩
  have hG2 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rInit) (by decide) rfl
  obtain ⟨b0, b1, b2, t0, t1, t2, t3, t4, t5, t6, hta2, hts2, hchk2⟩ := hG2
  have ha2Eq : [b0, b1, b2] = [0x48#8, 0x8b#8, 0x0d#8] := by rw [← hta2]; decide
  rcases List.cons.inj ha2Eq with ⟨rfl, ha2Eq'⟩; rcases List.cons.inj ha2Eq' with ⟨rfl, ha2Eq''⟩
  rcases List.cons.inj ha2Eq'' with ⟨rfl, _⟩
  have hG3 := codeAtomRealizesBytes_got7 hrealBytes (by decide) (by decide) (by decide) (by decide) (by decide)
    (r := rMain) (by decide) rfl
  obtain ⟨c0, c1, c2, u0, u1, u2, u3, u4, u5, u6, hta3, hts3, hchk3⟩ := hG3
  have ha3Eq : [c0, c1, c2] = [0x48#8, 0x8b#8, 0x3d#8] := by rw [← hta3]; decide
  rcases List.cons.inj ha3Eq with ⟨rfl, ha3Eq'⟩; rcases List.cons.inj ha3Eq' with ⟨rfl, ha3Eq''⟩
  rcases List.cons.inj ha3Eq'' with ⟨rfl, _⟩
  have hTgtLsm : (base + BitVec.ofNat 64 36) + (X86.Obj.word32OfBytesLE slice 32).signExtend 64 =
      pl.atomAddr libc_start_mainAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x20, kind := .plt32, target := .sym "__libc_start_main" false, addend := -4 })
      (by simp [start_cAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [start_cAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.libc_start_main_def 36
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__libc_start_main" + 0#64 = _
    rw [BitVec.add_zero, hpl.libc_start_main_addr]
  obtain ⟨j0, j1, j2, j3, hJBs, hJW⟩ := slice_word32_take4 (slice := slice) (off := 32) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x8b#8, 0x37#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 3) (sub := [0x48#8, 0x8b#8, 0x37#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x8d#8, 0x57#8, 0x08#8] :=
    codeAt_atom_noReloc_eq hreal (off := 3) (len := 4) (by decide) (by decide) (by decide)
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x45#8, 0x31#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq hreal (off := 7) (len := 3) (by decide) (by decide) (by decide)
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [s0, s1, s2, s3, s4, s5, s6] := by
    have h := codeAt_atom_subslice hreal (off := 10) (len := 7) (by decide)
    rw [show (slice.drop 10).take 7 = [s0, s1, s2, s3, s4, s5, s6] from hts1] at h; exact h
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [t0, t1, t2, t3, t4, t5, t6] := by
    have h := codeAt_atom_subslice hreal (off := 17) (len := 7) (by decide)
    rw [show (slice.drop 17).take 7 = [t0, t1, t2, t3, t4, t5, t6] from hts2] at h; exact h
  have hc24 : X86.codeAt base slice ⊢ X86.codeAt (base + 24#64) [u0, u1, u2, u3, u4, u5, u6] := by
    have h := codeAt_atom_subslice hreal (off := 24) (len := 7) (by decide)
    rw [show (slice.drop 24).take 7 = [u0, u1, u2, u3, u4, u5, u6] from hts3] at h; exact h
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 31#64) [0xe9#8, j0, j1, j2, j3] := by
    have h := codeAt_atom_subslice hreal (off := 31) (len := 5) (by decide)
    have hsplit : (slice.drop 31).take 5 = (slice.drop 31).take 1 ++ (slice.drop 32).take 4 := list_take_split slice 31 1 4
    have hop : (slice.drop 31).take 1 = [0xe9#8] := by
      simpa [start_cAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 31) (len := 1) (by decide)
    rw [hsplit, hop, hJBs] at h; exact h
  -- 0: mov rsi, [rdi]
  let rb1 := rb.writeReg64 .rsi argc64Val
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0x48#8, 0x8b#8, 0x37#8] ∗ X86.regsOwn rb ∗ X86.ptsToU64 sp .discarded argc64Val)
      (fun pc' => ⌜pc' = base + 3#64⌝ ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 sp .discarded argc64Val) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base) (disp := 0#64)
      (bs := [0x48#8, 0x8b#8, 0x37#8]) (dst := .rsi) (base := .rdi) (rb := rb)
      (q := .discarded) (v := argc64Val) (hext _) (by decide) (by decide) (by decide)
    have ha : rb.readReg64 .rdi + 0#64 = sp := BitVec.add_zero _
    dsimp only at h; rw [ha] at h; simpa [rb1] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 3: lea rdx, [rdi + 8]
  let rb2 := rb1.writeReg64 .rdx argv
  have hs1 : X86.Reaches cfg (base + 3#64)
      (X86.codeAt (base + 3#64) [0x48#8, 0x8d#8, 0x57#8, 0x08#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 3#64) (disp := 8#64)
      (bs := [0x48#8, 0x8d#8, 0x57#8, 0x08#8]) (dst := .rdx) (base := .rdi) (rb := rb1)
      (hext _) (by decide) (by decide) (by decide)
    have hr1 : rb1.readReg64 .rdi = sp := rfl
    rw [hr1] at h; simpa [rb2, argv, sp, bv64_add_ofNat] using h
  refine step_bind hc3 hs1 (by sep_perm) ?_
  -- 7: xor r9d, r9d
  refine step_bind_exists_pure hc7 (step_xor_reg32_self (cfg := cfg) (pc := base + 7#64)
    (bs := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9) (rb := rb2) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb3 hag3 => ?_
  -- 10: mov r8, _fini@GOTPCREL(%rip)
  let rb4 := rb3.writeReg64 .r8 (pl.codeTargetBase rFini.target)
  have hs3 : X86.Reaches cfg (base + 10#64)
      (X86.codeAt (base + 10#64) [s0, s1, s2, s3, s4, s5, s6] ∗
        GotSlotFrozen pl (.sym "_fini" true) ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 17#64⌝ ∗
        GotSlotFrozen pl (.sym "_fini" true) ∗ X86.regsOwn rb4) :=
    step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 10) (r := rFini)
      (a0 := 0x4c#8) (a2 := 0x05#8) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
      (dst := .r8) (rb := rb3) (hext _) rfl hpl.fini_def rfl rfl (by decide) (by decide)
      decode_lea_r8_rip decode_mov_r8_rip decode_mov_r8_imm32s hchk1
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind hc10 hs3 (by sep_perm) ?_
  -- 17: mov rcx, _init@GOTPCREL(%rip)
  let rb5 := rb4.writeReg64 .rcx (pl.codeTargetBase rInit.target)
  have hs4 : X86.Reaches cfg (base + 17#64)
      (X86.codeAt (base + 17#64) [t0, t1, t2, t3, t4, t5, t6] ∗
        GotSlotFrozen pl (.sym "_init" true) ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 24#64⌝ ∗
        GotSlotFrozen pl (.sym "_init" true) ∗ X86.regsOwn rb5) :=
    step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 17) (r := rInit)
      (a0 := 0x48#8) (a2 := 0x0d#8) (s0 := t0) (s1 := t1) (s2 := t2) (s3 := t3) (s4 := t4) (s5 := t5) (s6 := t6)
      (dst := .rcx) (rb := rb4) (hext _) rfl hpl.init_def rfl rfl (by decide) (by decide)
      decode_lea_rcx_rip decode_mov_rcx_rip decode_mov_rcx_imm32s hchk2
  refine step_bind hc17 hs4 (by sep_perm) ?_
  -- 24: mov rdi, main@GOTPCREL(%rip)
  have hMainCode : pl.codeTargetBase rMain.target = pl.symAddr "main" := by
    simp [rMain, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hpl.main_def]
  let rb6 := rb5.writeReg64 .rdi (pl.symAddr "main")
  have hs5 : X86.Reaches cfg (base + 24#64)
      (X86.codeAt (base + 24#64) [u0, u1, u2, u3, u4, u5, u6] ∗
        GotSlotFrozen pl (.sym "main" false) ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 31#64⌝ ∗
        GotSlotFrozen pl (.sym "main" false) ∗ X86.regsOwn rb6) := by
    have h := step_got_load_reg64 (cfg := cfg) (pl := pl) (base := base) (off := 24) (r := rMain)
      (a0 := 0x48#8) (a2 := 0x3d#8) (s0 := u0) (s1 := u1) (s2 := u2) (s3 := u3) (s4 := u4) (s5 := u5) (s6 := u6)
      (dst := .rdi) (rb := rb5) (hext _) rfl hpl.main_def rfl rfl (by decide) (by decide)
      decode_lea_rdi_rip decode_mov_rdi_rip decode_mov_rdi_imm32s hchk3
    simpa [rb6, hMainCode] using h
  refine step_bind hc24 hs5 (by sep_perm) ?_
  -- 31: jmp __libc_start_main
  have hs6 : X86.Reaches cfg (base + 31#64)
      (X86.codeAt (base + 31#64) [0xe9#8, j0, j1, j2, j3] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = pl.atomAddr libc_start_mainAtomId⌝ ∗ X86.regsOwn rb6) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 31#64)
      (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
      (bs := [0xe9#8, j0, j1, j2, j3]) (rb := rb6) (hext _) (by simp) (by simp) (decode_jmpRel_5 j0 j1 j2 j3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hJW, bv64_add_ofNat, hTgtLsm] at h; exact h
  refine step_bind hc31 hs6 (by sep_perm) ?_
  have hrsp6 : rb6.readReg64 .rsp = rb.readReg64 .rsp := by
    change rb3.readReg64 .rsp = _; rw [agreeExcept_af_regs hag3]; rfl
  have hrsi6 : rb6.readReg64 .rsi = argc64Val := by
    change rb3.readReg64 .rsi = _; rw [agreeExcept_af_regs hag3]; rfl
  have hrdx6 : rb6.readReg64 .rdx = argv := by
    change rb3.readReg64 .rdx = _; rw [agreeExcept_af_regs hag3]; rfl
  have hdf6 : rb6.rflags.df = false := by
    change rb3.rflags.df = false; rw [agreeExcept_af_df hag3]; exact hdf
  have hLsm := libc_start_main_terminates_with (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (initCtx := initCtx) (startInitCtx := startInitCtx) (startInitPre := startInitPre)
    (startInitPost := startInitPost) (startInitStackNeed := startInitStackNeed)
    (exitCtx := exitCtx) (exitPre := exitPre) (exitStackNeed := exitStackNeed)
    (mainCtx := mainCtx) (initSpec := initSpec) (mainSpec := mainSpec)
    (rb := rb6) (retAddr := retAddr) (argv0 := argv0) (cap := cap) (post := post)
    hpl (by rw [hrsp6]; exact halign) hdf6 hcap rfl hInitCc hMainCc hInit hStartInit hMain hExit
    (fun rbI rets h1 h2 => by simp only [hrsi6, hrdx6] at h1 h2 ⊢; exact hInitPost rbI rets h1 h2)
    (fun rbM rc h1 h2 h3 => by simp only [hrsi6, hrdx6] at h1 h2 h3; exact hMainPost rbM rc h1 h2 h3)
  dsimp only at hLsm
  rw [hrsp6, hrsi6, hrdx6] at hLsm
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded libc_start_mainAtom pl ∗ stage2CoreCodeBundle pl ∗
        startInitCtx ∗ exitCtx ∗ initCtx ∗ mainCtx ∗
        tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb6 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit)) ∗ _)) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hLsm

/-- `_start_c(p)` loads `argc = *p` (64-bit), `argv = p + 8`, resolves `_fini`, `_init`, and
    `main` via `GOTPCREL`, and tail-jumps to `__libc_start_main`. -/
theorem start_c_terminates
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {initCtx mainCtx : X86.SepProp} {initSpec mainSpec : FnSpec}
    {rb : X86Regs} {retAddr argc64Val argv0 : BitVec 64} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86CrtPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : Nat.max (Nat.max 96 (mainSpec.stackNeed + 48)) (initSpec.stackNeed + 32) ≤ cap)
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let sp := rb.readReg64 .rdi
      let argc32 := argc64Val.truncate 32
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let sp := rb.readReg64 .rdi
      let argc32 := argc64Val.truncate 32
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let sp := rb.readReg64 .rdi
    let argc32 := argc64Val.truncate 32
    let argv := sp + 8#64
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr start_cAtomId)
      (CodeAtomLoaded start_cAtom pl ∗ CodeAtomLoaded libc_start_mainAtom pl ∗
        GotSlotFrozen pl (.sym "_fini" true) ∗ GotSlotFrozen pl (.sym "_init" true) ∗
        GotSlotFrozen pl (.sym "main" false) ∗ stage2CodeBundle pl ∗
        initCtx ∗ mainCtx ∗ tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  have hS := start_c_terminates_with
    (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    (initCtx := initCtx) (startInitPre := X86.emp) (startInitPost := X86.emp) (startInitStackNeed := 40)
    (exitCtx := exitCodeBundle pl) (exitPre := X86.emp) (exitStackNeed := 48)
    (mainCtx := mainCtx) (initSpec := initSpec) (mainSpec := mainSpec)
    (rb := rb) (retAddr := retAddr) (argc64Val := argc64Val) (argv0 := argv0) (cap := cap) (post := post)
    hpl.toCore halign hdf
    (by
      have hL1 := Nat.le_trans (Nat.le_max_left _ _) hcap
      have hR := Nat.le_trans (Nat.le_max_right _ _) hcap
      have h1 := Nat.le_trans (Nat.le_max_left _ _) hL1
      have h2 := Nat.le_trans (Nat.le_max_right _ _) hL1
      have h3 : Nat.max (Nat.max 40 mainSpec.stackNeed) 48 ≤ cap - 48 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩
      exact Nat.max_le.mpr ⟨by omega, hR⟩) hInitCc hMainCc hInit
    (libc_start_init_fnSpecAt rfl hpl) hMain
    (fun rbE retE capE o e qF ent pE hA hD hC hO =>
      X86.Reaches.mono_pre (by sep_perm)
        (exit_terminates hpl.toMuslRustX86ExitPlacement rbE retE capE o e qF ent pE hA hD hC hO))
    (fun rbI rets h1 h2 =>
      X86.Entails.trans (hInitPost rbI rets h1 h2)
        (X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
          (X86.sepConj_mono_right _ (X86.sepImp_intro (X86.Entails.of_eq (X86.sepConj_emp _))))))
    (fun rbM rc h1 h2 h3 =>
      X86.Entails.trans (hMainPost rbM rc h1 h2 h3)
        (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepExists_mono fun _ => X86.sepExists_mono fun _ => by sep_perm))
  exact X86.Reaches.mono_pre (by unfold stage2CodeBundle stage2CoreCodeBundle; sep_perm) hS

/-- Generalized `_start` (`crt1_text_s0Atom`) parameterized over arbitrary `__libc_start_init`
    and `exit` contracts. -/
theorem start_terminates_with
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement}
    {initCtx startInitCtx startInitPre startInitPost exitCtx exitPre mainCtx : X86.SepProp}
    {startInitStackNeed exitStackNeed : Nat}
    {initSpec mainSpec : FnSpec}
    {sp argc64Val argv0 : BitVec 64} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86CrtPlacementCore pl)
    (hmod16 : sp.toNat % 16 = 0)
    (hcap : Nat.max (48 + Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed)
              (initSpec.stackNeed + 32) + 8 ≤ cap)
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hStartInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_initAtomId)
      startInitCtx (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hExit : ExitTerminatesWithAt onExit oom onFault (pl.atomAddr exit_exitAtomId)
      exitCtx exitPre exitStackNeed)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let argc32 := argc64Val.truncate 32
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        startInitPre ∗
        (startInitPost -∗
          tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
          ∀ₛ rbMain : X86Regs,
            ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
             rbMain.readReg64 .rsi = argv ∧
             rbMain.readReg64 .rdx = envp⌝ -∗
            mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 := argc64Val.truncate 32
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          exitPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argc32 := argc64Val.truncate 32
    let argv := sp + 8#64
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr crt1_text_s0AtomId)
      (crtCoreCodeBundle pl ∗ startInitCtx ∗ exitCtx ∗ initCtx ∗ mainCtx ∗
        tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
        X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  intro argc32 argv envp
  have hcapSub8 : Nat.max (48 + Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed) exitStackNeed)
      (initSpec.stackNeed + 32) ≤ cap - 8 := by omega
  have hcap8 : 8 ≤ cap := by omega
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr crt1_text_s0AtomId
  let rb0 := initX86Regs sp
  dsimp only [crtCoreCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes sp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded crt1_text_s0Atom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 22 := hb.1
  have hStartCPc : (base + BitVec.ofNat 64 22) + (X86.Obj.word32OfBytesLE slice 18).signExtend 64 =
      pl.atomAddr start_cAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x12, kind := .plt32, target := .sym "_start_c" false, addend := -4 })
      (by simp [crt1_text_s0Atom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [crt1_text_s0Atom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.start_c_def 22
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "_start_c" + 0#64 = _
    rw [BitVec.add_zero, hpl.start_c_addr]
  obtain ⟨d0, d1, d2, d3, hDBs, _⟩ := slice_word32_take4 (slice := slice) (off := 9) (by omega)
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 18) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x31#8, 0xed#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 3) (sub := [0x48#8, 0x31#8, 0xed#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc3 : X86.codeAt base slice ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x89#8, 0xe7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 3) (len := 3) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x48#8, 0x8d#8, 0x35#8, d0, d1, d2, d3] := by
    have h := codeAt_atom_subslice hreal (off := 6) (len := 7) (by decide)
    have hsplit : (slice.drop 6).take 7 = (slice.drop 6).take 3 ++ (slice.drop 9).take 4 := list_take_split slice 6 3 4
    have hop : (slice.drop 6).take 3 = [0x48#8, 0x8d#8, 0x35#8] := by
      simpa [crt1_text_s0Atom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 6) (len := 3) (by decide)
    rw [hsplit, hop, hDBs] at h; exact h
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [0x48#8, 0x83#8, 0xe4#8, 0xf0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 13) (len := 4) (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 17) (len := 5) (by decide)
    have hsplit : (slice.drop 17).take 5 = (slice.drop 17).take 1 ++ (slice.drop 18).take 4 := list_take_split slice 17 1 4
    have hop : (slice.drop 17).take 1 = [0xe8#8] := by
      simpa [crt1_text_s0Atom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 17) (len := 1) (by decide)
    rw [hsplit, hop, hCBs] at h; exact h
  -- 0: xor rbp, rbp
  refine step_bind_exists_pure hc0 (step_xor_reg64_self (cfg := cfg) (pc := base)
    (bs := [0x48#8, 0x31#8, 0xed#8]) (r := .rbp) (rb := rb0) (hext _) (by decide) (by decide) (by decide))
    (by sep_perm) fun rb1 hag1 => ?_
  -- 3: mov rdi, rsp
  have hrsp1 : rb1.readReg64 .rsp = sp := by rw [agreeExcept_af_regs hag1]; rfl
  let rb2 := rb1.writeReg64 .rdi sp
  dsimp only [List.length_cons, List.length_nil]
  refine step_bind hc3 (step_mov64_eq (cfg := cfg) (pc := base + 3#64) (pcNext := base + 6#64)
    (bs := [0x48#8, 0x89#8, 0xe7#8]) (dst := .rdi) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hrsp1 rfl) (by sep_perm) ?_
  -- 6: lea rsi, _DYNAMIC(%rip) (ignored by `_start_c`)
  let dynVal := base + 6#64 + 7#64 + (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64
  let rb3 := rb2.writeReg64 .rsi dynVal
  have hs6 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0x48#8, 0x8d#8, 0x35#8, d0, d1, d2, d3] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 6#64) (dst := .rsi) (rb := rb2)
      (hext _) (by simp) (by simp) (decode_lea_rsi_rip d0 d1 d2 d3)
    dsimp only [List.length_cons, List.length_nil] at h
    simpa [rb3, dynVal, bv64_add_ofNat] using h
  refine step_bind hc6 hs6 (by sep_perm) ?_
  -- 13: and rsp, -16 (no-op since `sp % 16 = 0`)
  let rb4Base := (rb3.writeReg64 .rsp sp).setRFlags (computeLogicFlags .Q64 sp rb3.rflags.df).1
  refine step_bind_exists_pure hc13 (show X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [0x48#8, 0x83#8, 0xe4#8, 0xf0#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 17#64⌝ ∗
        ∃ₛ rb4 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb4Base rb4⌝ ∗ X86.regsOwn rb4) by
    have h := step_and_reg64_imm (cfg := cfg) (pc := base + 13#64) (bs := [0x48#8, 0x83#8, 0xe4#8, 0xf0#8])
      (imm := 0xfffffffffffffff0#64) (r := .rsp) (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    have hr3 : rb3.readReg64 .rsp = sp := hrsp1
    rw [hr3, bv64_and_neg16_of_mod16 hmod16] at h
    simpa [rb4Base, bv64_add_ofNat] using h) (by sep_perm) fun rb4 hag4 => ?_
  -- 17: call _start_c
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes sp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  have hrsp4 : rb4.readReg64 .rsp = sp := by rw [agreeExcept_af_regs hag4]; rfl
  let rb5 := rb4.writeReg64 .rsp (sp - 8#64)
  have hs17 : X86.Reaches cfg (base + 17#64)
      (X86.codeAt (base + 17#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit (sp - 8#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr start_cAtomId⌝ ∗ X86.regsOwn rb5 ∗ X86.retSlot (sp - 8#64) (base + 22#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 17#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb4) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hrsp4, hCW, bv64_add_ofNat, hStartCPc] at h
    simpa [rb5, X86.retSlot] using h
  refine step_bind hc17 hs17 (by sep_perm) ?_
  have hrsp5 : rb5.readReg64 .rsp = sp - 8#64 := rfl
  have hrdi5 : rb5.readReg64 .rdi = sp := by
    change rb4.readReg64 .rdi = sp; rw [agreeExcept_af_regs hag4]; rfl
  have hdf5 : rb5.rflags.df = false := by
    change rb4.rflags.df = false; rw [agreeExcept_af_df hag4]
    change rb1.rflags.df = false; rw [agreeExcept_af_df hag1]; rfl
  have hAlign5 : X86.rspAlignedEntry (rb5.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hmod16 (by omega)
  have hSc := start_c_terminates_with (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (initCtx := initCtx) (startInitCtx := startInitCtx) (startInitPre := startInitPre)
    (startInitPost := startInitPost) (startInitStackNeed := startInitStackNeed)
    (exitCtx := exitCtx) (exitPre := exitPre) (exitStackNeed := exitStackNeed)
    (mainCtx := mainCtx) (initSpec := initSpec) (mainSpec := mainSpec)
    (rb := rb5) (retAddr := base + 22#64) (argc64Val := argc64Val) (argv0 := argv0)
    (cap := cap - 8) (post := post) hpl hAlign5 hdf5 hcapSub8 hInitCc hMainCc hInit hStartInit hMain hExit
    (fun rbI rets h1 h2 => by simp only [hrdi5] at h1 h2 ⊢; exact hInitPost rbI rets h1 h2)
    (fun rbM rc h1 h2 h3 => by simp only [hrdi5] at h1 h2 h3; exact hMainPost rbM rc h1 h2 h3)
  dsimp only at hSc
  rw [hrsp5, hrdi5] at hSc
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded start_cAtom pl ∗ CodeAtomLoaded libc_start_mainAtom pl ∗
        GotSlotFrozen pl (.sym "_fini" true) ∗ GotSlotFrozen pl (.sym "_init" true) ∗
        GotSlotFrozen pl (.sym "main" false) ∗ stage2CoreCodeBundle pl ∗
        startInitCtx ∗ exitCtx ∗ initCtx ∗ mainCtx ∗
        tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn rb5 ∗ X86.retSlot (sp - 8#64) (base + 22#64) ∗ X86.stackBytes (sp - 8#64) (cap - 8) ∗
        X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit)) ∗ _)) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hSc

/-- `_start` (`crt1_text_s0Atom`) zeroes `rbp`, passes initial `rsp` in `rdi`, aligns `rsp`,
    and calls `_start_c`. -/
theorem start_terminates
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {initCtx mainCtx : X86.SepProp} {initSpec mainSpec : FnSpec}
    {sp argc64Val argv0 : BitVec 64} {cap : Nat} {post : BitVec 64 → X86.SepProp}
    (hpl : MuslRustX86CrtPlacement pl)
    (hmod16 : sp.toNat % 16 = 0)
    (hcap : Nat.max (Nat.max 96 (mainSpec.stackNeed + 48)) (initSpec.stackNeed + 32) + 8 ≤ cap)
    (hInitCc : initSpec.cc = sysv6Cc)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc") initCtx initSpec)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hInitPost : ∀ (rbInit : X86Regs) (rets : List Val),
      let argc32 := argc64Val.truncate 32
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      initSpec.spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 := argc64Val.truncate 32
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    let argc32 := argc64Val.truncate 32
    let argv := sp + 8#64
    let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr crt1_text_s0AtomId)
      (crtCodeBundle pl ∗ initCtx ∗ mainCtx ∗ tlsRes initSpec.tls ∗ x86V4Arch.ditInv initSpec.lm ∗
        X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
        X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 argv .discarded argv0 ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          initSpec.spec.pre (readCallConvArgs sysv6Cc rbInit))
      post := by
  have hS := start_terminates_with
    (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    (initCtx := initCtx) (startInitPre := X86.emp) (startInitPost := X86.emp) (startInitStackNeed := 40)
    (exitCtx := exitCodeBundle pl) (exitPre := X86.emp) (exitStackNeed := 48)
    (mainCtx := mainCtx) (initSpec := initSpec) (mainSpec := mainSpec)
    (sp := sp) (argc64Val := argc64Val) (argv0 := argv0) (cap := cap) (post := post)
    hpl.toCore hmod16
    (by
      have hSub : Nat.max (Nat.max 96 (mainSpec.stackNeed + 48)) (initSpec.stackNeed + 32) ≤ cap - 8 := by omega
      have hL1 := Nat.le_trans (Nat.le_max_left _ _) hSub
      have hR := Nat.le_trans (Nat.le_max_right _ _) hSub
      have h1 := Nat.le_trans (Nat.le_max_left _ _) hL1
      have h2 := Nat.le_trans (Nat.le_max_right _ _) hL1
      have h3 : Nat.max (Nat.max 40 mainSpec.stackNeed) 48 ≤ cap - 8 - 48 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩
      have h4 : Nat.max (48 + Nat.max (Nat.max 40 mainSpec.stackNeed) 48) (initSpec.stackNeed + 32) ≤ cap - 8 :=
        Nat.max_le.mpr ⟨by omega, hR⟩
      omega) hInitCc hMainCc hInit
    (libc_start_init_fnSpecAt rfl hpl) hMain
    (fun rbE retE capE o e qF ent pE hA hD hC hO =>
      X86.Reaches.mono_pre (by sep_perm)
        (exit_terminates hpl.toMuslRustX86ExitPlacement rbE retE capE o e qF ent pE hA hD hC hO))
    (fun rbI rets h1 h2 =>
      X86.Entails.trans (hInitPost rbI rets h1 h2)
        (X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
          (X86.sepConj_mono_right _ (X86.sepImp_intro (X86.Entails.of_eq (X86.sepConj_emp _))))))
    (fun rbM rc h1 h2 h3 =>
      X86.Entails.trans (hMainPost rbM rc h1 h2 h3)
        (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepExists_mono fun _ => X86.sepExists_mono fun _ => by sep_perm))
  exact X86.Reaches.mono_pre (by unfold crtCodeBundle crtCoreCodeBundle stage2CodeBundle stage2CoreCodeBundle; sep_perm) hS

/-! ## 4. Whole-Binary `ElfRunsTo` Adequacy (`crt_elfRunsTo_of_carve_static`) -/

private theorem execve_argv0_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ argv0 : BitVec 64, X86.ptsToU64 (sp + 8#64) .discarded argv0 := by
  by_cases h0 : inputs.argv.length = 0
  · refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0#64)
    have h := ExecveStackLayout.argv_null_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)
    simp only [h0, Nat.mul_zero, BitVec.add_zero] at h
    exact h
  · have hpos : 0 < inputs.argv.length := Nat.pos_of_ne_zero h0
    have h := ExecveStackLayout.argv_ptr_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hpos
    simp only [Nat.mul_zero, BitVec.add_zero] at h
    exact X86.Entails.trans h (X86.sepExists_intro _ _)

/-- End-to-end whole-binary `X86.Process.ElfRunsTo` adequacy for any statically linked Rust
    `x86_64-unknown-linux-musl` binary: combines `elfRunsTo_of_carve_static` with `start_terminates`
    so downstream case studies only supply a static ELF carve, an `__init_libc` contract, and a
    `main` `FnSpecAt` contract. -/
theorem crt_elfRunsTo_of_carve_static
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pl : LinkPlacement}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit initCtx mainCtx : X86.SepProp}
    {initSpec : ProcessInputs → BitVec 64 → FnSpec}
    {mainSpec : ProcessInputs → BitVec 64 → FnSpec}
    {phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hparse : parseElf elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr crt1_text_s0AtomId)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hpl : MuslRustX86CrtPlacement pl)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hCtxCrt : LoadedCtx ⊢ crtCodeBundle pl ∗ initCtx ∗ mainCtx)
    (hCapOk : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      let sp := s0.regs.get .rsp
      Nat.max (Nat.max 96 ((mainSpec inputs sp).stackNeed + 48))
        ((initSpec inputs sp).stackNeed + 32) + 8 ≤
      sp.toNat - execveStackBaseNat inputs)
    (hInitCc : ∀ inputs sp, (initSpec inputs sp).cc = sysv6Cc)
    (hMainCc : ∀ inputs sp, (mainSpec inputs sp).cc = sysv6Cc)
    (hInit : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__init_libc") initCtx (initSpec inputs sp))
    (hMain : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "main") mainCtx (mainSpec inputs sp))
    (hInitPre : ∀ inputs sp argv0, pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        WritableInit ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
        X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
        X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes (initSpec inputs sp).tls ∗ x86V4Arch.ditInv (initSpec inputs sp).lm ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = envp ∧ rbInit.readReg64 .rsi = argv0⌝ -∗
          (initSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbInit)))
    (hInitPost : ∀ inputs sp argv0 (rbInit : X86Regs) (rets : List Val), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbInit.readReg64 .rdi = envp →
      rbInit.readReg64 .rsi = argv0 →
      (initSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbInit) rets ⊢
        tlsRes (mainSpec inputs sp).tls ∗ x86V4Arch.ditInv (mainSpec inputs sp).lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          (mainSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbMain))
    (hMainPost : ∀ inputs sp (rbMain : X86Regs) (retCode : BitVec 64), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := argv + argc32.signExtend 64 * 8#64 + 8#64
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      (mainSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            post inputs { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                          signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries')
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom X86.Program.pureMem := by
  refine elfRunsTo_of_carve_static hparse hentry hphdr hphent hphnum hbrk hvalid hcarve ?_ (hOom := hOom)
  intro _ inputs s0 hpre hs0
  let sp := s0.regs.get .rsp
  let cap := sp.toNat - execveStackBaseNat inputs
  let argc64Val : BitVec 64 := BitVec.ofNat 64 inputs.argv.length
  have htr : argc64Val.truncate 32 = BitVec.ofNat 32 inputs.argv.length := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.ofNat 64 inputs.argv.length)).getLsbD i = _
    simp [hi]
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ ExecveStackLayout.valid_and_sp) ?_
  refine X86.reaches_pure_elim fun ⟨_, _, hmod16⟩ => ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  have hArgc : ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ⊢
      X86.ptsToU64 sp .discarded argc64Val := ExecveStackLayout.argc_ptsTo
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hArgc) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ execve_argv0_ptsTo) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun argv0 => ?_
  have hStack : StackBelow sp cap ⊢ X86.stackBytes sp cap := by
    dsimp only [StackBelow, ElfInitWorldCore.StackBelowCore, X86.stackBytes]
    exact X86.sepConj_elim_right _ _
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (StackBelow sp cap ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStack) ?_
  have hStart := start_terminates (onExit := post inputs)
    (oom := fun s => oom inputs (MtState.ofSingle s)) (onFault := fun _ => False)
    (pl := pl) (initCtx := initCtx) (mainCtx := mainCtx)
    (initSpec := initSpec inputs sp) (mainSpec := mainSpec inputs sp)
    (sp := sp) (argc64Val := argc64Val) (argv0 := argv0) (cap := cap) (post := fun _ => ⌜False⌝)
    hpl hmod16 (hCapOk inputs s0 hpre hs0) (hInitCc inputs sp) (hMainCc inputs sp)
    (hInit inputs sp hpre) (hMain inputs sp hpre)
    (fun rbI rets h1 h2 => by simp only [htr] at h1 h2 ⊢; exact hInitPost inputs sp argv0 rbI rets hpre h1 h2)
    (fun rbM rc h1 h2 h3 => by simp only [htr] at h1 h2 h3; exact hMainPost inputs sp rbM rc hpre h1 h2 h3)
  dsimp only at hStart
  rw [htr] at hStart
  refine X86.Reaches.mono_pre ?_ hStart
  refine X86.Entails.trans (by dsimp only [sp]; sep_perm :
      _ ⊢ (LoadedCtx ∗
        (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          WritableInit ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
          X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
          X86.fsOwn .full (initFsState inputs).entries) ∗
        (X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
          X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 (sp + 8#64) .discarded argv0))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxCrt) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _
    (X86.sepConj_mono_left _ (hInitPre inputs sp argv0 hpre))) ?_
  sep_perm

/-! ## 5. Batteries-Included Full CRT Startup (`crtFullCodeBundle`, `start_terminates_full`, `crt_elfRunsTo_of_carve_static_full`) -/

/-- Persistent code, `.rodata`, and GOT bundle required for the full Rust-sysroot musl CRT
    startup chain (`_start` → `__init_libc` → `__init_tls` → `main` → `exit`). -/
@[expose] def crtFullCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  crtCodeBundle pl ∗ initLibcCodeBundle pl

instance sepPersistent_crtFullCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (crtFullCodeBundle pl) := by
  unfold crtFullCodeBundle; infer_instance

private theorem execve_argv0_ptsTo_exact {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsToU64 (sp + 8#64) .discarded (execveArgv0 inputs) := by
  change _ ⊢ AtomSep.ptsToU64G (Prop_ := X86.SepProp) (sp + 8#64) .discarded (execveArgv0 inputs)
  unfold execveArgv0
  by_cases hpos : 0 < inputs.argv.length
  · simp only [hpos, ↓reduceDIte]
    have h := ExecveStackLayout.argv_ptr_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hpos
    simpa only [ElfInitCore.execveArgvPtr, Nat.mul_zero, BitVec.add_zero] using h
  · simp only [hpos, ↓reduceDIte]
    have h0 : inputs.argv.length = 0 := by omega
    have h := ExecveStackLayout.argv_null_ptsTo (sp := sp) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr)
    simpa only [ElfInitCore.execveArgvPtr, h0, Nat.mul_zero, BitVec.add_zero] using h

private theorem crt_envp_eq_execveEnvpPtr {sp : BitVec 64} {inputs : ProcessInputs}
    (hv : ProcessInputs.Valid inputs) :
    sp + 8#64 + (BitVec.ofNat 32 inputs.argv.length).signExtend 64 * 8#64 + 8#64 =
      execveEnvpPtr sp inputs := by
  have hlt : inputs.argv.length < 2 ^ 31 := (ElfInitCore.argv_envp_count_bounds_for hv).2.2.1
  have hse : (BitVec.ofNat 32 inputs.argv.length).signExtend 64 = BitVec.ofNat 64 inputs.argv.length := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv0 : inputs.argv.length / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
      have hdiv31 : inputs.argv.length / 2 ^ 31 = 0 := Nat.div_eq_of_lt hlt
      simp only [h32, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat,
        Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0, hdiv31]
      decide
  rw [hse, ElfInitCore.execveEnvpPtr_eq_argvPtr_add, ElfInitCore.execveArgvPtr, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- Batteries-included `_start` → `__init_libc` → `__init_tls` → `main` → `exit` termination theorem:
    discharges `__init_libc` via `init_libc_fnSpecAt`, frames an arbitrary `extraFrame` (e.g.,
    `physMemOwn`, `vaSlotsAt`, allocator pools, or program-owned globals) untouched across CRT
    startup, and delivers `fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8` to `hMainPre`. -/
theorem start_terminates_full
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {mainCtx MainWritableInit extraFrame : X86.SepProp}
    {mainSpec : FnSpec} {inputs : ProcessInputs} {sp phdrVaddr : BitVec 64}
    {ePhnum cap : Nat} {phdrBytes : List (BitVec 8)} {post : BitVec 64 → X86.SepProp}
    (hplCrt : MuslRustX86CrtPlacement pl)
    (hplTls : MuslRustX86TlsPlacement pl)
    (hphdrNum : ePhnum < 2 ^ 64)
    (hphdrLen : phdrBytes.length = 56 * ePhnum)
    (hphdrBound : phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64)
    (hnoTlsDyn : ∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                               X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)
    (hCapOk : Nat.max (Nat.max 96 (mainSpec.stackNeed + 48)) (480 + 32) + 8 ≤ cap)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hMainPre :
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        MainWritableInit ∗ extraFrame ∗
        X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr crt1_text_s0AtomId)
      (crtFullCodeBundle pl ∗ mainCtx ∗
        X86.regsOwn (initX86Regs sp) ∗
        ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        StackBelow sp cap ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗
        MuslRustX86CrtGlobalsInit pl ∗
        MainWritableInit ∗
        extraFrame ∗
        X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
        X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries)
      post := by
  let argc64Val : BitVec 64 := BitVec.ofNat 64 inputs.argv.length
  let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
  have htr : argc64Val.truncate 32 = argc32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.ofNat 64 inputs.argv.length)).getLsbD i = _
    simp [argc32, hi]
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ ExecveStackLayout.valid_and_sp) ?_
  refine X86.reaches_pure_elim fun ⟨hv, _, hmod16⟩ => ?_
  have henvp : sp + 8#64 + argc32.signExtend 64 * 8#64 + 8#64 = execveEnvpPtr sp inputs :=
    crt_envp_eq_execveEnvpPtr hv
  let F : X86.SepProp :=
    ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
    MainWritableInit ∗ extraFrame ∗ X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗
    X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries
  let initS :=
    (initLibcFnSpec pl sp inputs phdrVaddr ePhnum (pl.atomAddr crt1_text_s0AtomId) phdrBytes 0#64).withFrame F
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  have hArgc : ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ⊢
      X86.ptsToU64 sp .discarded argc64Val := ExecveStackLayout.argc_ptsTo
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hArgc) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ execve_argv0_ptsTo_exact) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  have hStack : StackBelow sp cap ⊢ X86.stackBytes sp cap := by
    dsimp only [StackBelow, ElfInitWorldCore.StackBelowCore, X86.stackBytes]
    exact X86.sepConj_elim_right _ _
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (StackBelow sp cap ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStack) ?_
  have hInitFn : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc")
      (initLibcCodeBundle pl) initS :=
    FnSpec.frame F (init_libc_fnSpecAt hplTls sp inputs phdrVaddr ePhnum
      (pl.atomAddr crt1_text_s0AtomId) phdrBytes 0#64)
  have hStart := start_terminates (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (initCtx := initLibcCodeBundle pl) (mainCtx := mainCtx)
    (initSpec := initS) (mainSpec := mainSpec)
    (sp := sp) (argc64Val := argc64Val) (argv0 := execveArgv0 inputs) (cap := cap) (post := post)
    hplCrt hmod16 hCapOk rfl hMainCc hInitFn hMain
    (fun rbInit rets _ _ => by
      dsimp only [initS, FnSpec.withFrame, initLibcFnSpec, F]
      refine X86.Entails.trans (by sep_perm : _ ⊢
          ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          MainWritableInit ∗ extraFrame ∗
          X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
          LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
          X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
          X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ?_
      rw [htr, henvp]
      exact hMainPre)
    (fun rbMain retCode h1 h2 h3 => by
      rw [htr] at h1 h3
      exact hMainPost rbMain retCode h1 h2 (h3.trans henvp))
  dsimp only at hStart
  rw [htr] at hStart
  refine X86.Reaches.mono_pre ?_ hStart
  have hInitPreEnt :
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗ MuslRustX86CrtGlobalsInit pl ∗
        MainWritableInit ∗ extraFrame ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
        X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
        X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes initS.tls ∗ x86V4Arch.ditInv initS.lm ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = sp + 8#64 + argc32.signExtend 64 * 8#64 + 8#64 ∧
           rbInit.readReg64 .rsi = execveArgv0 inputs⌝ -∗
          initS.spec.pre (readCallConvArgs sysv6Cc rbInit)) := by
    dsimp only [initS, FnSpec.withFrame, initLibcFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
    rw [X86.emp_sepConj, X86.emp_sepConj]
    refine X86.sepForall_intro fun rbInit => X86.sepImp_intro ?_
    refine X86.pure_sepConj_elim_right fun ⟨hrdi, hrsi⟩ => ?_
    dsimp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, F]
    have hP : rbInit.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rbInit.readReg64 .rsi = execveArgv0 inputs ∧
        ePhnum < 2 ^ 64 ∧ phdrBytes.length = 56 * ePhnum ∧ phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64 ∧
        (∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                       X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32) :=
      ⟨hrdi.trans henvp, hrsi, hphdrNum, hphdrLen, hphdrBound, hnoTlsDyn⟩
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP)) (by sep_perm))
  refine X86.Entails.trans (by unfold crtFullCodeBundle; sep_perm :
      _ ⊢ ((crtCodeBundle pl ∗ initLibcCodeBundle pl ∗ mainCtx) ∗
        (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          X86.ptsTo phdrVaddr .discarded phdrBytes ∗ MuslRustX86CrtGlobalsInit pl ∗
          MainWritableInit ∗ extraFrame ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
          X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
          X86.fsOwn .full (initFsState inputs).entries) ∗
        (X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
          X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 (sp + 8#64) .discarded (execveArgv0 inputs)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hInitPreEnt)) ?_
  sep_perm

/-- Batteries-included whole-binary `X86.Process.ElfRunsTo` adequacy for any statically linked
    Rust `x86_64-unknown-linux-musl` binary without `PT_TLS` or `PT_DYNAMIC`: discharges
    `__init_libc` automatically via `init_libc_fnSpecAt`, supports framing an arbitrary
    `extraFrame : X86.SepProp` (e.g., `physMemOwn` / `vaSlotsAt` / allocator state) via `hExtra`,
    and delivers `fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8` to `main`. -/
theorem crt_elfRunsTo_of_carve_static_full
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pl : LinkPlacement}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit MainWritableInit mainCtx : X86.SepProp}
    {extraFrame : ProcessInputs → X86.SepProp}
    {mainSpec : ProcessInputs → BitVec 64 → FnSpec}
    {phdrVaddr : BitVec 64} {ePhnum : Nat} {phdrBytes : List (BitVec 8)}
    (hparse : parseElf elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr crt1_text_s0AtomId)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hplCrt : MuslRustX86CrtPlacement pl)
    (hplTls : MuslRustX86TlsPlacement pl)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hphdrNum : ePhnum < 2 ^ 64)
    (hphdrLen : phdrBytes.length = 56 * ePhnum)
    (hphdrBound : phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64)
    (hnoTlsDyn : ∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                               X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hCtxCrt : LoadedCtx ⊢ crtFullCodeBundle pl ∗ mainCtx)
    (hWritable : ∀ inputs, pre inputs → WritableInit ⊢
      X86.ptsTo phdrVaddr .discarded phdrBytes ∗ MuslRustX86CrtGlobalsInit pl ∗
        MainWritableInit ∗ extraFrame inputs)
    (hCapOk : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      let sp := s0.regs.get .rsp
      Nat.max (Nat.max 96 ((mainSpec inputs sp).stackNeed + 48)) (480 + 32) + 8 ≤
        sp.toNat - execveStackBaseNat inputs)
    (hMainCc : ∀ inputs sp, (mainSpec inputs sp).cc = sysv6Cc)
    (hMain : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "main") mainCtx (mainSpec inputs sp))
    (hMainPre : ∀ inputs sp, pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        MainWritableInit ∗ extraFrame inputs ∗
        X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes (mainSpec inputs sp).tls ∗ x86V4Arch.ditInv (mainSpec inputs sp).lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          (mainSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ inputs sp (rbMain : X86Regs) (retCode : BitVec 64), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      (mainSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            post inputs { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                          signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries')
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom X86.Program.pureMem := by
  refine elfRunsTo_of_carve_static hparse hentry hphdr hphent hphnum hbrk hvalid hcarve ?_ (hOom := hOom)
  intro _ inputs s0 hpre hs0
  let sp := s0.regs.get .rsp
  let cap := sp.toNat - execveStackBaseNat inputs
  have hStart := start_terminates_full (onExit := post inputs)
    (oom := fun s => oom inputs (MtState.ofSingle s))
    (onFault := fun _ => False) (pl := pl) (mainCtx := mainCtx)
    (MainWritableInit := MainWritableInit) (extraFrame := extraFrame inputs)
    (mainSpec := mainSpec inputs sp) (inputs := inputs) (sp := sp)
    (phdrVaddr := phdrVaddr) (ePhnum := ePhnum) (cap := cap) (phdrBytes := phdrBytes)
    (post := fun _ => ⌜False⌝)
    hplCrt hplTls hphdrNum hphdrLen hphdrBound hnoTlsDyn
    (hCapOk inputs s0 hpre hs0) (hMainCc inputs sp) (hMain inputs sp hpre)
    (hMainPre inputs sp hpre) (fun rbM rc h1 h2 h3 => hMainPost inputs sp rbM rc hpre h1 h2 h3)
  refine X86.Reaches.mono_pre ?_ hStart
  refine X86.Entails.trans (by dsimp only [sp]; sep_perm :
      _ ⊢ (LoadedCtx ∗ WritableInit ∗
        (X86.regsOwn (initX86Regs sp) ∗
         ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
         StackBelow sp cap ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries))) ?_
  refine X86.Entails.trans (X86.sepConj_mono hCtxCrt (X86.sepConj_mono_left _ (hWritable inputs hpre))) ?_
  sep_perm

/-! ## 6. Parameterized CRT Startup (`__stdio_exit`, `.init_array`/`.fini_array`, & `PT_TLS`) -/

/-- Core persistent code and GOT bundle for no-`PT_TLS` CRT startup parameterized over
    `__libc_start_init`, `__libc_exit_fini`, and `__stdio_exit`. -/
@[expose] def crtFullCoreCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  crtCoreCodeBundle pl ∗ exitCoreCodeBundle pl ∗ initLibcCodeBundle pl

instance sepPersistent_crtFullCoreCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (crtFullCoreCodeBundle pl) := by
  unfold crtFullCoreCodeBundle; infer_instance

/-- Batteries-included `_start` → `__init_libc` → `__init_tls` (no `PT_TLS`) → `__libc_start_init`
    → `main` → `exit` parameterized over arbitrary `__libc_start_init`, `__libc_exit_fini`, and
    `__stdio_exit` contracts (supporting both weak 1-byte `__stdio_exit` and 65-byte
    `SysconfStdio.stdio_exit_empty_fnSpecAt`, and both empty and 1-entry `.init_array`/`.fini_array`). -/
theorem start_terminates_full_with
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement}
    {startInitCtx startInitPre startInitPost finiCtx finiPre stdioCtx stdioPre : X86.SepProp}
    {mainCtx MainWritableInit extraFrame : X86.SepProp}
    {startInitStackNeed : Nat}
    {finiSpec stdioSpec mainSpec : FnSpec}
    {inputs : ProcessInputs} {sp phdrVaddr : BitVec 64}
    {ePhnum cap : Nat} {phdrBytes : List (BitVec 8)} {post : BitVec 64 → X86.SepProp}
    (hplCrt : MuslRustX86CrtPlacementCore pl)
    (hplTls : MuslRustX86TlsPlacement pl)
    (hphdrNum : ePhnum < 2 ^ 64)
    (hphdrLen : phdrBytes.length = 56 * ePhnum)
    (hphdrBound : phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64)
    (hnoTlsDyn : ∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                               X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)
    (hCapOk : Nat.max (48 + Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed)
                (16 + Nat.max finiSpec.stackNeed stdioSpec.stackNeed)) (480 + 32) + 8 ≤ cap)
    (hStartInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_initAtomId)
      startInitCtx (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hFiniCc : finiSpec.cc = sysv6Cc)
    (hFiniTls : finiSpec.tls = none)
    (hFiniLm : finiSpec.lm = .erased)
    (hFini : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_exit_fini") finiCtx finiSpec)
    (hFiniPre : ∀ args, finiPre ⊢ finiSpec.spec.pre args)
    (hStdioCc : stdioSpec.cc = sysv6Cc)
    (hStdioTls : stdioSpec.tls = none)
    (hStdioLm : stdioSpec.lm = .erased)
    (hStdio : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__stdio_exit") stdioCtx stdioSpec)
    (hStdioPre : ∀ args, stdioPre ⊢ stdioSpec.spec.pre args)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hMainPre :
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        MainWritableInit ∗ extraFrame ∗ startInitPost ∗
        X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          finiPre ∗ stdioPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr crt1_text_s0AtomId)
      (crtFullCoreCodeBundle pl ∗ startInitCtx ∗ finiCtx ∗ stdioCtx ∗ mainCtx ∗
        X86.regsOwn (initX86Regs sp) ∗
        ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        StackBelow sp cap ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗
        MuslRustX86CrtGlobalsInit pl ∗
        startInitPre ∗
        MainWritableInit ∗
        extraFrame ∗
        X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
        X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries)
      post := by
  let argc64Val : BitVec 64 := BitVec.ofNat 64 inputs.argv.length
  let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
  have htr : argc64Val.truncate 32 = argc32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.ofNat 64 inputs.argv.length)).getLsbD i = _
    simp [argc32, hi]
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ ExecveStackLayout.valid_and_sp) ?_
  refine X86.reaches_pure_elim fun ⟨hv, _, hmod16⟩ => ?_
  have henvp : sp + 8#64 + argc32.signExtend 64 * 8#64 + 8#64 = execveEnvpPtr sp inputs :=
    crt_envp_eq_execveEnvpPtr hv
  let F : X86.SepProp :=
    ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
    startInitPre ∗ MainWritableInit ∗ extraFrame ∗ X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗
    X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries
  let initS :=
    (initLibcFnSpec pl sp inputs phdrVaddr ePhnum (pl.atomAddr crt1_text_s0AtomId) phdrBytes 0#64).withFrame F
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  have hArgc : ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ⊢
      X86.ptsToU64 sp .discarded argc64Val := ExecveStackLayout.argc_ptsTo
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hArgc) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ execve_argv0_ptsTo_exact) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  have hStack : StackBelow sp cap ⊢ X86.stackBytes sp cap := by
    dsimp only [StackBelow, ElfInitWorldCore.StackBelowCore, X86.stackBytes]
    exact X86.sepConj_elim_right _ _
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (StackBelow sp cap ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStack) ?_
  have hInitFn : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc")
      (initLibcCodeBundle pl) initS :=
    FnSpec.frame F (init_libc_fnSpecAt hplTls sp inputs phdrVaddr ePhnum
      (pl.atomAddr crt1_text_s0AtomId) phdrBytes 0#64)
  have hExit := exit_terminates_with (onExit := onExit) (oom := oom) (onFault := onFault)
    hplCrt.toMuslRustX86ExitPlacementCore hFiniCc hFiniTls hFiniLm hFini hFiniPre
    hStdioCc hStdioTls hStdioLm hStdio hStdioPre
  have hStart := start_terminates_with (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (initCtx := initLibcCodeBundle pl) (startInitCtx := startInitCtx)
    (startInitPre := startInitPre) (startInitPost := startInitPost)
    (startInitStackNeed := startInitStackNeed)
    (exitCtx := exitCoreCodeBundle pl ∗ finiCtx ∗ stdioCtx)
    (exitPre := finiPre ∗ stdioPre)
    (exitStackNeed := 16 + Nat.max finiSpec.stackNeed stdioSpec.stackNeed)
    (mainCtx := mainCtx) (initSpec := initS) (mainSpec := mainSpec)
    (sp := sp) (argc64Val := argc64Val) (argv0 := execveArgv0 inputs) (cap := cap) (post := post)
    hplCrt hmod16 hCapOk rfl hMainCc hInitFn hStartInit hMain hExit
    (fun rbInit rets _ _ => by
      dsimp only [initS, FnSpec.withFrame, initLibcFnSpec, F]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (startInitPre ∗ _)) ?_
      refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
      refine X86.Entails.trans (by sep_perm : _ ⊢
          ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          MainWritableInit ∗ extraFrame ∗ startInitPost ∗
          X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
          LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
          X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
          X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ?_
      rw [htr, henvp]; exact hMainPre)
    (fun rbMain retCode h1 h2 h3 => by
      rw [htr] at h1 h3
      exact X86.Entails.trans (hMainPost rbMain retCode h1 h2 (h3.trans henvp))
        (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepExists_mono fun _ => X86.sepExists_mono fun _ => by sep_perm))
  dsimp only at hStart
  rw [htr] at hStart
  refine X86.Reaches.mono_pre ?_ hStart
  have hInitPreEnt :
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗ MuslRustX86CrtGlobalsInit pl ∗
        startInitPre ∗ MainWritableInit ∗ extraFrame ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
        X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
        X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes initS.tls ∗ x86V4Arch.ditInv initS.lm ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = sp + 8#64 + argc32.signExtend 64 * 8#64 + 8#64 ∧
           rbInit.readReg64 .rsi = execveArgv0 inputs⌝ -∗
          initS.spec.pre (readCallConvArgs sysv6Cc rbInit)) := by
    dsimp only [initS, FnSpec.withFrame, initLibcFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
    rw [X86.emp_sepConj, X86.emp_sepConj]
    refine X86.sepForall_intro fun rbInit => X86.sepImp_intro ?_
    refine X86.pure_sepConj_elim_right fun ⟨hrdi, hrsi⟩ => ?_
    dsimp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, F]
    have hP : rbInit.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rbInit.readReg64 .rsi = execveArgv0 inputs ∧
        ePhnum < 2 ^ 64 ∧ phdrBytes.length = 56 * ePhnum ∧ phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64 ∧
        (∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                       X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32) :=
      ⟨hrdi.trans henvp, hrsi, hphdrNum, hphdrLen, hphdrBound, hnoTlsDyn⟩
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP)) (by sep_perm))
  refine X86.Entails.trans (by unfold crtFullCoreCodeBundle; sep_perm :
      _ ⊢ ((crtCoreCodeBundle pl ∗ startInitCtx ∗ (exitCoreCodeBundle pl ∗ finiCtx ∗ stdioCtx) ∗
        initLibcCodeBundle pl ∗ mainCtx) ∗
        (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          X86.ptsTo phdrVaddr .discarded phdrBytes ∗ MuslRustX86CrtGlobalsInit pl ∗
          startInitPre ∗ MainWritableInit ∗ extraFrame ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
          X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
          X86.fsOwn .full (initFsState inputs).entries) ∗
        (X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
          X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 (sp + 8#64) .discarded (execveArgv0 inputs)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hInitPreEnt)) ?_
  sep_perm

/-- Whole-binary `X86.Process.ElfRunsTo` adequacy for static binaries without `PT_TLS`,
    parameterized over arbitrary `__libc_start_init`, `__libc_exit_fini`, and `__stdio_exit`
    contracts (including 65-byte `SysconfStdio.stdio_exit_empty_fnSpecAt` and 1-entry
    `.init_array`/`.fini_array`). -/
theorem crt_elfRunsTo_of_carve_static_full_with
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pl : LinkPlacement}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit MainWritableInit : X86.SepProp}
    {startInitCtx startInitPre startInitPost finiCtx finiPre stdioCtx stdioPre mainCtx : X86.SepProp}
    {startInitStackNeed : Nat}
    {extraFrame : ProcessInputs → X86.SepProp}
    {finiSpec stdioSpec : ProcessInputs → FnSpec}
    {mainSpec : ProcessInputs → BitVec 64 → FnSpec}
    {phdrVaddr : BitVec 64} {ePhnum : Nat} {phdrBytes : List (BitVec 8)}
    (hparse : parseElf elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr crt1_text_s0AtomId)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hplCrt : MuslRustX86CrtPlacementCore pl)
    (hplTls : MuslRustX86TlsPlacement pl)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hphdrNum : ePhnum < 2 ^ 64)
    (hphdrLen : phdrBytes.length = 56 * ePhnum)
    (hphdrBound : phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64)
    (hnoTlsDyn : ∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                               X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hCarveSplit : ∀ inputs, pre inputs →
      (LoadedCtx ∗ WritableInit) ⊢ |==> (
        crtFullCoreCodeBundle pl ∗ startInitCtx ∗ finiCtx ∗ stdioCtx ∗ mainCtx ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗ MuslRustX86CrtGlobalsInit pl ∗
        startInitPre ∗ MainWritableInit ∗ extraFrame inputs))
    (hCapOk : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      let sp := s0.regs.get .rsp
      Nat.max (48 + Nat.max (Nat.max startInitStackNeed (mainSpec inputs sp).stackNeed)
                (16 + Nat.max (finiSpec inputs).stackNeed (stdioSpec inputs).stackNeed))
              (480 + 32) + 8 ≤
        sp.toNat - execveStackBaseNat inputs)
    (hStartInit : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.atomAddr libc_start_initAtomId) startInitCtx
        (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hFiniCc : ∀ inputs, (finiSpec inputs).cc = sysv6Cc)
    (hFiniTls : ∀ inputs, (finiSpec inputs).tls = none)
    (hFiniLm : ∀ inputs, (finiSpec inputs).lm = .erased)
    (hFini : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__libc_exit_fini") finiCtx (finiSpec inputs))
    (hFiniPre : ∀ inputs args, finiPre ⊢ (finiSpec inputs).spec.pre args)
    (hStdioCc : ∀ inputs, (stdioSpec inputs).cc = sysv6Cc)
    (hStdioTls : ∀ inputs, (stdioSpec inputs).tls = none)
    (hStdioLm : ∀ inputs, (stdioSpec inputs).lm = .erased)
    (hStdio : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__stdio_exit") stdioCtx (stdioSpec inputs))
    (hStdioPre : ∀ inputs args, stdioPre ⊢ (stdioSpec inputs).spec.pre args)
    (hMainCc : ∀ inputs sp, (mainSpec inputs sp).cc = sysv6Cc)
    (hMain : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "main") mainCtx (mainSpec inputs sp))
    (hMainPre : ∀ inputs sp, pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        MainWritableInit ∗ extraFrame inputs ∗ startInitPost ∗
        X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes (mainSpec inputs sp).tls ∗ x86V4Arch.ditInv (mainSpec inputs sp).lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          (mainSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ inputs sp (rbMain : X86Regs) (retCode : BitVec 64), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      (mainSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            post inputs { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                          signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          finiPre ∗ stdioPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries')
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom X86.Program.pureMem := by
  refine elfRunsTo_of_carve_static hparse hentry hphdr hphent hphnum hbrk hvalid hcarve ?_ (hOom := hOom)
  intro _ inputs s0 hpre hs0
  let sp := s0.regs.get .rsp
  let cap := sp.toNat - execveStackBaseNat inputs
  have hStart := start_terminates_full_with (onExit := post inputs)
    (oom := fun s => oom inputs (MtState.ofSingle s))
    (onFault := fun _ => False) (pl := pl)
    (startInitCtx := startInitCtx) (startInitPre := startInitPre) (startInitPost := startInitPost)
    (startInitStackNeed := startInitStackNeed)
    (finiCtx := finiCtx) (finiPre := finiPre) (finiSpec := finiSpec inputs)
    (stdioCtx := stdioCtx) (stdioPre := stdioPre) (stdioSpec := stdioSpec inputs)
    (mainCtx := mainCtx) (MainWritableInit := MainWritableInit) (extraFrame := extraFrame inputs)
    (mainSpec := mainSpec inputs sp) (inputs := inputs) (sp := sp)
    (phdrVaddr := phdrVaddr) (ePhnum := ePhnum) (cap := cap) (phdrBytes := phdrBytes)
    (post := fun _ => ⌜False⌝)
    hplCrt hplTls hphdrNum hphdrLen hphdrBound hnoTlsDyn
    (hCapOk inputs s0 hpre hs0) (hStartInit inputs hpre)
    (hFiniCc inputs) (hFiniTls inputs) (hFiniLm inputs) (hFini inputs hpre) (hFiniPre inputs)
    (hStdioCc inputs) (hStdioTls inputs) (hStdioLm inputs) (hStdio inputs hpre) (hStdioPre inputs)
    (hMainCc inputs sp) (hMain inputs sp hpre)
    (hMainPre inputs sp hpre) (fun rbM rc h1 h2 h3 => hMainPost inputs sp rbM rc hpre h1 h2 h3)
  refine X86.Reaches.mono_pre (by dsimp only [sp]; sep_perm :
      _ ⊢ ((LoadedCtx ∗ WritableInit) ∗
        (X86.regsOwn (initX86Regs sp) ∗
         ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
         StackBelow sp cap ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries))) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (hCarveSplit inputs hpre)) (X86.bupd_frame_r _ _)) ?_
  exact X86.Reaches.mono_pre (by sep_perm) hStart

/-- Persistent code and GOT bundle for static Rust-sysroot musl binaries carrying a single
    `PT_TLS` segment fitting in `builtin_tls`. -/
@[expose] def crtWithTlsCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  crtCoreCodeBundle pl ∗ exitCoreCodeBundle pl ∗ initLibcWithTlsCodeBundle pl

instance sepPersistent_crtWithTlsCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (crtWithTlsCodeBundle pl) := by
  unfold crtWithTlsCodeBundle; infer_instance

/-- Batteries-included `_start` → `__init_libc` → `__init_tls` (with `PT_TLS`) → `__libc_start_init`
    → `main` → `exit` for static Rust-sysroot musl binaries carrying a single `PT_TLS` segment
    fitting in `builtin_tls`. Supports 1-entry `.init_array`/`.fini_array`
    (`libc_start_init_fnSpecAt_one` / `libc_exit_fini_fnSpecAt_one`), 65-byte `__stdio_exit`
    (`SysconfStdio.stdio_exit_empty_fnSpecAt`), and arbitrary `extraFrame` (e.g., VM/signal
    ownership from `elfRunsTo_of_carve_static_with_vm`). -/
theorem start_terminates_with_tls
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement}
    {startInitCtx startInitPre startInitPost finiCtx finiPre stdioCtx stdioPre : X86.SepProp}
    {mainCtx MainWritableInit extraFrame : X86.SepProp}
    {startInitStackNeed : Nat}
    {finiSpec stdioSpec mainSpec : FnSpec}
    {inputs : ProcessInputs} {sp phdrVaddr tdataVaddr : BitVec 64}
    {ePhnum tlsIdx memsz cap : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {post : BitVec 64 → X86.SepProp}
    (hplCrt : MuslRustX86CrtPlacementCore pl)
    (hplTls : MuslRustX86PtTlsPlacement pl)
    (hPtTls : HasPtTls phdrBytes ePhnum phdrVaddr tlsIdx tdataVaddr tdataBytes.length memsz)
    (hTdataLim : tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64)
    (hCapOk : Nat.max (48 + Nat.max (Nat.max startInitStackNeed mainSpec.stackNeed)
                (16 + Nat.max finiSpec.stackNeed stdioSpec.stackNeed)) (480 + 32) + 8 ≤ cap)
    (hStartInit : FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr libc_start_initAtomId)
      startInitCtx (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hFiniCc : finiSpec.cc = sysv6Cc)
    (hFiniTls : finiSpec.tls = none)
    (hFiniLm : finiSpec.lm = .erased)
    (hFini : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_exit_fini") finiCtx finiSpec)
    (hFiniPre : ∀ args, finiPre ⊢ finiSpec.spec.pre args)
    (hStdioCc : stdioSpec.cc = sysv6Cc)
    (hStdioTls : stdioSpec.tls = none)
    (hStdioLm : stdioSpec.lm = .erased)
    (hStdio : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__stdio_exit") stdioCtx stdioSpec)
    (hStdioPre : ∀ args, stdioPre ⊢ stdioSpec.spec.pre args)
    (hMainCc : mainSpec.cc = sysv6Cc)
    (hMain : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "main") mainCtx mainSpec)
    (hMainPre :
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      let tp := staticTpWithTls pl memsz
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        MainWritableInit ∗ extraFrame ∗ startInitPost ∗
        X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
        X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
          (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes mainSpec.tls ∗ x86V4Arch.ditInv mainSpec.lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          mainSpec.spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ (rbMain : X86Regs) (retCode : BitVec 64),
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      mainSpec.spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            onExit { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                     signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          finiPre ∗ stdioPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries') :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr crt1_text_s0AtomId)
      (crtWithTlsCodeBundle pl ∗ startInitCtx ∗ finiCtx ∗ stdioCtx ∗ mainCtx ∗
        X86.regsOwn (initX86Regs sp) ∗
        ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        StackBelow sp cap ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗
        X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustX86CrtGlobalsInit pl ∗
        startInitPre ∗
        MainWritableInit ∗
        extraFrame ∗
        X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
        X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries)
      post := by
  let argc64Val : BitVec 64 := BitVec.ofNat 64 inputs.argv.length
  let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
  have htr : argc64Val.truncate 32 = argc32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (BitVec.setWidth 32 (BitVec.ofNat 64 inputs.argv.length)).getLsbD i = _
    simp [argc32, hi]
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ ExecveStackLayout.valid_and_sp) ?_
  refine X86.reaches_pure_elim fun ⟨hv, _, hmod16⟩ => ?_
  have henvp : sp + 8#64 + argc32.signExtend 64 * 8#64 + 8#64 = execveEnvpPtr sp inputs :=
    crt_envp_eq_execveEnvpPtr hv
  let F : X86.SepProp :=
    ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
    startInitPre ∗ MainWritableInit ∗ extraFrame ∗ X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗
    X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries
  let initS :=
    (initLibcWithTlsFnSpec pl sp inputs phdrVaddr ePhnum (pl.atomAddr crt1_text_s0AtomId)
      phdrBytes tlsIdx tdataVaddr tdataBytes memsz 0#64).withFrame F
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  have hArgc : ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ⊢
      X86.ptsToU64 sp .discarded argc64Val := ExecveStackLayout.argc_ptsTo
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hArgc) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ execve_argv0_ptsTo_exact) ?_
  refine dup_pers_pre (Q := ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId))
    (by sep_perm) ?_
  have hStack : StackBelow sp cap ⊢ X86.stackBytes sp cap := by
    dsimp only [StackBelow, ElfInitWorldCore.StackBelowCore, X86.stackBytes]
    exact X86.sepConj_elim_right _ _
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (StackBelow sp cap ∗ _)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStack) ?_
  have hInitFn : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__init_libc")
      (initLibcWithTlsCodeBundle pl) initS :=
    FnSpec.frame F (init_libc_fnSpecAt_with_tls hplTls sp inputs phdrVaddr ePhnum
      (pl.atomAddr crt1_text_s0AtomId) phdrBytes tlsIdx tdataVaddr tdataBytes memsz 0#64)
  have hExit := exit_terminates_with (onExit := onExit) (oom := oom) (onFault := onFault)
    hplCrt.toMuslRustX86ExitPlacementCore hFiniCc hFiniTls hFiniLm hFini hFiniPre
    hStdioCc hStdioTls hStdioLm hStdio hStdioPre
  have hStart := start_terminates_with (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (initCtx := initLibcWithTlsCodeBundle pl) (startInitCtx := startInitCtx)
    (startInitPre := startInitPre) (startInitPost := startInitPost)
    (startInitStackNeed := startInitStackNeed)
    (exitCtx := exitCoreCodeBundle pl ∗ finiCtx ∗ stdioCtx)
    (exitPre := finiPre ∗ stdioPre)
    (exitStackNeed := 16 + Nat.max finiSpec.stackNeed stdioSpec.stackNeed)
    (mainCtx := mainCtx) (initSpec := initS) (mainSpec := mainSpec)
    (sp := sp) (argc64Val := argc64Val) (argv0 := execveArgv0 inputs) (cap := cap) (post := post)
    hplCrt hmod16 hCapOk rfl hMainCc hInitFn hStartInit hMain hExit
    (fun rbInit rets _ _ => by
      dsimp only [initS, FnSpec.withFrame, initLibcWithTlsFnSpec, F]
      refine X86.Entails.trans (by sep_perm : _ ⊢ (startInitPre ∗ _)) ?_
      refine X86.sepConj_mono_right _ (X86.sepImp_intro ?_)
      let tp := staticTpWithTls pl memsz
      refine X86.Entails.trans (by dsimp only [tp]; sep_perm : _ ⊢
          ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          MainWritableInit ∗ extraFrame ∗ startInitPost ∗
          X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
          X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
            (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8) ∗
          LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
          X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗
          X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
          X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ?_
      rw [htr, henvp]; exact hMainPre)
    (fun rbMain retCode h1 h2 h3 => by
      rw [htr] at h1 h3
      exact X86.Entails.trans (hMainPost rbMain retCode h1 h2 (h3.trans henvp))
        (X86.sepExists_mono fun _ => X86.sepExists_mono fun _ =>
          X86.sepExists_mono fun _ => X86.sepExists_mono fun _ => by sep_perm))
  dsimp only at hStart
  rw [htr] at hStart
  refine X86.Reaches.mono_pre ?_ hStart
  have hInitPreEnt :
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗ X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustX86CrtGlobalsInit pl ∗ startInitPre ∗ MainWritableInit ∗ extraFrame ∗
        X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗
        X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes initS.tls ∗ x86V4Arch.ditInv initS.lm ∗
        ∀ₛ rbInit : X86Regs,
          ⌜rbInit.readReg64 .rdi = sp + 8#64 + argc32.signExtend 64 * 8#64 + 8#64 ∧
           rbInit.readReg64 .rsi = execveArgv0 inputs⌝ -∗
          initS.spec.pre (readCallConvArgs sysv6Cc rbInit)) := by
    dsimp only [initS, FnSpec.withFrame, initLibcWithTlsFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
    rw [X86.emp_sepConj, X86.emp_sepConj]
    refine X86.sepForall_intro fun rbInit => X86.sepImp_intro ?_
    refine X86.pure_sepConj_elim_right fun ⟨hrdi, hrsi⟩ => ?_
    dsimp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, F]
    have hP : rbInit.readReg64 .rdi = execveEnvpPtr sp inputs ∧ rbInit.readReg64 .rsi = execveArgv0 inputs ∧
        HasPtTls phdrBytes ePhnum phdrVaddr tlsIdx tdataVaddr tdataBytes.length memsz ∧
        tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64 :=
      ⟨hrdi.trans henvp, hrsi, hPtTls, hTdataLim⟩
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hP)) (by sep_perm))
  refine X86.Entails.trans (by unfold crtWithTlsCodeBundle; sep_perm :
      _ ⊢ ((crtCoreCodeBundle pl ∗ startInitCtx ∗ (exitCoreCodeBundle pl ∗ finiCtx ∗ stdioCtx) ∗
        initLibcWithTlsCodeBundle pl ∗ mainCtx) ∗
        (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
          X86.ptsTo phdrVaddr .discarded phdrBytes ∗ X86.ptsTo tdataVaddr .discarded tdataBytes ∗
          MuslRustX86CrtGlobalsInit pl ∗ startInitPre ∗ MainWritableInit ∗ extraFrame ∗
          X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗
          X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ∗
        (X86.regsOwn (initX86Regs sp) ∗ X86.stackBytes sp cap ∗
          X86.ptsToU64 sp .discarded argc64Val ∗ X86.ptsToU64 (sp + 8#64) .discarded (execveArgv0 inputs)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hInitPreEnt)) ?_
  sep_perm

/-- Whole-binary `X86.Process.ElfRunsTo` adequacy for static Rust-sysroot musl binaries carrying a
    single `PT_TLS` segment fitting in `builtin_tls`, parameterized over `.init_array`,
    `.fini_array`, and `__stdio_exit` contracts. -/
theorem crt_elfRunsTo_of_carve_static_with_tls
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pl : LinkPlacement}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit MainWritableInit : X86.SepProp}
    {startInitCtx startInitPre startInitPost finiCtx finiPre stdioCtx stdioPre mainCtx : X86.SepProp}
    {startInitStackNeed : Nat}
    {extraFrame : ProcessInputs → X86.SepProp}
    {finiSpec stdioSpec : ProcessInputs → FnSpec}
    {mainSpec : ProcessInputs → BitVec 64 → FnSpec}
    {phdrVaddr tdataVaddr : BitVec 64} {ePhnum tlsIdx memsz : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hparse : parseElf elfBytes = .ok img)
    (hentry : img.entry = pl.atomAddr crt1_text_s0AtomId)
    (hphdr : img.phdrVaddr = phdrVaddr)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hplCrt : MuslRustX86CrtPlacementCore pl)
    (hplTls : MuslRustX86PtTlsPlacement pl)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hPtTls : HasPtTls phdrBytes ePhnum phdrVaddr tlsIdx tdataVaddr tdataBytes.length memsz)
    (hTdataLim : tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hCarveSplit : ∀ inputs, pre inputs →
      (LoadedCtx ∗ WritableInit) ⊢ |==> (
        crtWithTlsCodeBundle pl ∗ startInitCtx ∗ finiCtx ∗ stdioCtx ∗ mainCtx ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗ X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustX86CrtGlobalsInit pl ∗ startInitPre ∗ MainWritableInit ∗ extraFrame inputs))
    (hCapOk : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      let sp := s0.regs.get .rsp
      Nat.max (48 + Nat.max (Nat.max startInitStackNeed (mainSpec inputs sp).stackNeed)
                (16 + Nat.max (finiSpec inputs).stackNeed (stdioSpec inputs).stackNeed))
              (480 + 32) + 8 ≤
        sp.toNat - execveStackBaseNat inputs)
    (hStartInit : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.atomAddr libc_start_initAtomId) startInitCtx
        (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hFiniCc : ∀ inputs, (finiSpec inputs).cc = sysv6Cc)
    (hFiniTls : ∀ inputs, (finiSpec inputs).tls = none)
    (hFiniLm : ∀ inputs, (finiSpec inputs).lm = .erased)
    (hFini : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__libc_exit_fini") finiCtx (finiSpec inputs))
    (hFiniPre : ∀ inputs args, finiPre ⊢ (finiSpec inputs).spec.pre args)
    (hStdioCc : ∀ inputs, (stdioSpec inputs).cc = sysv6Cc)
    (hStdioTls : ∀ inputs, (stdioSpec inputs).tls = none)
    (hStdioLm : ∀ inputs, (stdioSpec inputs).lm = .erased)
    (hStdio : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__stdio_exit") stdioCtx (stdioSpec inputs))
    (hStdioPre : ∀ inputs args, stdioPre ⊢ (stdioSpec inputs).spec.pre args)
    (hMainCc : ∀ inputs sp, (mainSpec inputs sp).cc = sysv6Cc)
    (hMain : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "main") mainCtx (mainSpec inputs sp))
    (hMainPre : ∀ inputs sp, pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      let tp := staticTpWithTls pl memsz
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        MainWritableInit ∗ extraFrame inputs ∗ startInitPost ∗
        X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
        X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
          (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes (mainSpec inputs sp).tls ∗ x86V4Arch.ditInv (mainSpec inputs sp).lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧
           rbMain.readReg64 .rdx = envp⌝ -∗
          (mainSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ inputs sp (rbMain : X86Regs) (retCode : BitVec 64), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 →
      rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      (mainSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            post inputs { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                          signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          finiPre ∗ stdioPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries')
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom X86.Program.pureMem := by
  refine elfRunsTo_of_carve_static hparse hentry hphdr hphent hphnum hbrk hvalid hcarve ?_ (hOom := hOom)
  intro _ inputs s0 hpre hs0
  let sp := s0.regs.get .rsp
  let cap := sp.toNat - execveStackBaseNat inputs
  have hStart := start_terminates_with_tls (onExit := post inputs)
    (oom := fun s => oom inputs (MtState.ofSingle s))
    (onFault := fun _ => False) (pl := pl)
    (startInitCtx := startInitCtx) (startInitPre := startInitPre) (startInitPost := startInitPost)
    (startInitStackNeed := startInitStackNeed)
    (finiCtx := finiCtx) (finiPre := finiPre) (finiSpec := finiSpec inputs)
    (stdioCtx := stdioCtx) (stdioPre := stdioPre) (stdioSpec := stdioSpec inputs)
    (mainCtx := mainCtx) (MainWritableInit := MainWritableInit) (extraFrame := extraFrame inputs)
    (mainSpec := mainSpec inputs sp) (inputs := inputs) (sp := sp)
    (phdrVaddr := phdrVaddr) (tdataVaddr := tdataVaddr) (ePhnum := ePhnum)
    (tlsIdx := tlsIdx) (memsz := memsz) (cap := cap) (phdrBytes := phdrBytes)
    (tdataBytes := tdataBytes) (post := fun _ => ⌜False⌝)
    hplCrt hplTls hPtTls hTdataLim
    (hCapOk inputs s0 hpre hs0) (hStartInit inputs hpre)
    (hFiniCc inputs) (hFiniTls inputs) (hFiniLm inputs) (hFini inputs hpre) (hFiniPre inputs)
    (hStdioCc inputs) (hStdioTls inputs) (hStdioLm inputs) (hStdio inputs hpre) (hStdioPre inputs)
    (hMainCc inputs sp) (hMain inputs sp hpre)
    (hMainPre inputs sp hpre) (fun rbM rc h1 h2 h3 => hMainPost inputs sp rbM rc hpre h1 h2 h3)
  refine X86.Reaches.mono_pre (by dsimp only [sp]; sep_perm :
      _ ⊢ ((LoadedCtx ∗ WritableInit) ∗
        (X86.regsOwn (initX86Regs sp) ∗
         ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
         StackBelow sp cap ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries))) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (hCarveSplit inputs hpre)) (X86.bupd_frame_r _ _)) ?_
  exact X86.Reaches.mono_pre (by sep_perm) hStart

/-- Whole-binary `ElfRunsTo` adequacy for static Rust-sysroot musl binaries without `PT_TLS`,
    threading `brkOwn`, `physMemOwn`, `fdCredit`, `vaSlotsAt g`, and `sigStateOwn` into `main`. -/
theorem crt_elfRunsTo_of_carve_static_full_with_vm (g : AtomSep.VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pl : LinkPlacement}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit MainWritableInit : X86.SepProp}
    {startInitCtx startInitPre startInitPost finiCtx finiPre stdioCtx stdioPre mainCtx : X86.SepProp}
    {startInitStackNeed : Nat} {extraFrame : ProcessInputs → X86.SepProp}
    {finiSpec stdioSpec : ProcessInputs → FnSpec} {mainSpec : ProcessInputs → BitVec 64 → FnSpec}
    {phdrVaddr : BitVec 64} {ePhnum : Nat} {phdrBytes : List (BitVec 8)}
    (hparse : parseElf elfBytes = .ok img) (hentry : img.entry = pl.atomAddr crt1_text_s0AtomId)
    (hphdr : img.phdrVaddr = phdrVaddr) (hphent : img.phent = 56) (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hplCrt : MuslRustX86CrtPlacementCore pl) (hplTls : MuslRustX86TlsPlacement pl)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hphdrNum : ePhnum < 2 ^ 64) (hphdrLen : phdrBytes.length = 56 * ePhnum)
    (hphdrBound : phdrVaddr.toNat + 56 * ePhnum ≤ 2 ^ 64)
    (hnoTlsDyn : ∀ i < ePhnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                               X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hCarveSplit : ∀ inputs, pre inputs →
      (LoadedCtx ∗ WritableInit) ⊢ |==> (
        crtFullCoreCodeBundle pl ∗ startInitCtx ∗ finiCtx ∗ stdioCtx ∗ mainCtx ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗ MuslRustX86CrtGlobalsInit pl ∗
        startInitPre ∗ MainWritableInit ∗ extraFrame inputs))
    (hCapOk : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      let sp := s0.regs.get .rsp
      Nat.max (48 + Nat.max (Nat.max startInitStackNeed (mainSpec inputs sp).stackNeed)
                (16 + Nat.max (finiSpec inputs).stackNeed (stdioSpec inputs).stackNeed))
              (480 + 32) + 8 ≤ sp.toNat - execveStackBaseNat inputs)
    (hStartInit : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.atomAddr libc_start_initAtomId) startInitCtx
        (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hFiniCc : ∀ inputs, (finiSpec inputs).cc = sysv6Cc)
    (hFiniTls : ∀ inputs, (finiSpec inputs).tls = none) (hFiniLm : ∀ inputs, (finiSpec inputs).lm = .erased)
    (hFini : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__libc_exit_fini") finiCtx (finiSpec inputs))
    (hFiniPre : ∀ inputs args, finiPre ⊢ (finiSpec inputs).spec.pre args)
    (hStdioCc : ∀ inputs, (stdioSpec inputs).cc = sysv6Cc)
    (hStdioTls : ∀ inputs, (stdioSpec inputs).tls = none) (hStdioLm : ∀ inputs, (stdioSpec inputs).lm = .erased)
    (hStdio : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__stdio_exit") stdioCtx (stdioSpec inputs))
    (hStdioPre : ∀ inputs args, stdioPre ⊢ (stdioSpec inputs).spec.pre args)
    (hMainCc : ∀ inputs sp, (mainSpec inputs sp).cc = sysv6Cc)
    (hMain : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "main") mainCtx (mainSpec inputs sp))
    (hMainPre : ∀ inputs sp, pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        MainWritableInit ∗
        (extraFrame inputs ∗ X86.brkOwn img.brkStart img.brkStart ∗
          X86.physMemOwn inputs.init.physMemAvail ∗ X86.fdCredit (AsmCore.FsState.maxOpenFds - 3) ∗
          X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗ X86.sigStateOwn (fun _ => {}) {} 0#64 0#64) ∗
        startInitPost ∗ X86.fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes (mainSpec inputs sp).tls ∗ x86V4Arch.ditInv (mainSpec inputs sp).lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧ rbMain.readReg64 .rdx = envp⌝ -∗
          (mainSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ inputs sp (rbMain : X86Regs) (retCode : BitVec 64), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 → rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      (mainSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            post inputs { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                          signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          finiPre ∗ stdioPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries')
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom X86.Program.pureMem := by
  refine elfRunsTo_of_carve_static_with_vm g hparse hentry hphdr hphent hphnum hbrk hvalid hcarve ?_ (hOom := hOom)
  intro _ inputs s0 hpre hs0
  let sp := s0.regs.get .rsp
  let cap := sp.toNat - execveStackBaseNat inputs
  let vmFrame : X86.SepProp :=
    extraFrame inputs ∗ X86.brkOwn img.brkStart img.brkStart ∗
    X86.physMemOwn inputs.init.physMemAvail ∗ X86.fdCredit (AsmCore.FsState.maxOpenFds - 3) ∗
    X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗ X86.sigStateOwn (fun _ => {}) {} 0#64 0#64
  have hStart := start_terminates_full_with (onExit := post inputs)
    (oom := fun s => oom inputs (MtState.ofSingle s))
    (onFault := fun _ => False) (pl := pl) (startInitCtx := startInitCtx)
    (startInitPre := startInitPre) (startInitPost := startInitPost)
    (startInitStackNeed := startInitStackNeed) (finiCtx := finiCtx) (finiPre := finiPre)
    (finiSpec := finiSpec inputs) (stdioCtx := stdioCtx) (stdioPre := stdioPre)
    (stdioSpec := stdioSpec inputs) (mainCtx := mainCtx) (MainWritableInit := MainWritableInit)
    (extraFrame := vmFrame) (mainSpec := mainSpec inputs sp) (inputs := inputs) (sp := sp)
    (phdrVaddr := phdrVaddr) (ePhnum := ePhnum) (cap := cap) (phdrBytes := phdrBytes)
    (post := fun _ => ⌜False⌝) hplCrt hplTls hphdrNum hphdrLen hphdrBound hnoTlsDyn
    (hCapOk inputs s0 hpre hs0) (hStartInit inputs hpre)
    (hFiniCc inputs) (hFiniTls inputs) (hFiniLm inputs) (hFini inputs hpre) (hFiniPre inputs)
    (hStdioCc inputs) (hStdioTls inputs) (hStdioLm inputs) (hStdio inputs hpre) (hStdioPre inputs)
    (hMainCc inputs sp) (hMain inputs sp hpre)
    (hMainPre inputs sp hpre) (fun rbM rc h1 h2 h3 => hMainPost inputs sp rbM rc hpre h1 h2 h3)
  refine X86.Reaches.mono_pre (by dsimp only [sp]; sep_perm :
      _ ⊢ ((LoadedCtx ∗ WritableInit) ∗
        (X86.regsOwn (initX86Regs sp) ∗
         ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
         StackBelow sp cap ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries ∗
         X86.brkOwn img.brkStart img.brkStart ∗ X86.physMemOwn inputs.init.physMemAvail ∗
         X86.fdCredit (AsmCore.FsState.maxOpenFds - 3) ∗ X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗
         X86.sigStateOwn (fun _ => {}) {} 0#64 0#64))) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (hCarveSplit inputs hpre)) (X86.bupd_frame_r _ _)) ?_
  exact X86.Reaches.mono_pre (by dsimp only [vmFrame]; sep_perm) hStart

/-- Whole-binary `ElfRunsTo` adequacy for static Rust-sysroot musl binaries carrying a single
    `PT_TLS` segment, threading `brkOwn`, `physMemOwn`, `fdCredit`, `vaSlotsAt g`, and `sigStateOwn`. -/
theorem crt_elfRunsTo_of_carve_static_with_tls_vm (g : AtomSep.VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage} {pl : LinkPlacement}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {LoadedCtx WritableInit MainWritableInit : X86.SepProp}
    {startInitCtx startInitPre startInitPost finiCtx finiPre stdioCtx stdioPre mainCtx : X86.SepProp}
    {startInitStackNeed : Nat} {extraFrame : ProcessInputs → X86.SepProp}
    {finiSpec stdioSpec : ProcessInputs → FnSpec} {mainSpec : ProcessInputs → BitVec 64 → FnSpec}
    {phdrVaddr tdataVaddr : BitVec 64} {ePhnum tlsIdx memsz : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hparse : parseElf elfBytes = .ok img) (hentry : img.entry = pl.atomAddr crt1_text_s0AtomId)
    (hphdr : img.phdrVaddr = phdrVaddr) (hphent : img.phent = 56) (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hplCrt : MuslRustX86CrtPlacementCore pl) (hplTls : MuslRustX86PtTlsPlacement pl)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hPtTls : HasPtTls phdrBytes ePhnum phdrVaddr tlsIdx tdataVaddr tdataBytes.length memsz)
    (hTdataLim : tdataVaddr.toNat + tdataBytes.length ≤ 2 ^ 64)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hCarveSplit : ∀ inputs, pre inputs →
      (LoadedCtx ∗ WritableInit) ⊢ |==> (
        crtWithTlsCodeBundle pl ∗ startInitCtx ∗ finiCtx ∗ stdioCtx ∗ mainCtx ∗
        X86.ptsTo phdrVaddr .discarded phdrBytes ∗ X86.ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustX86CrtGlobalsInit pl ∗ startInitPre ∗ MainWritableInit ∗ extraFrame inputs))
    (hCapOk : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      let sp := s0.regs.get .rsp
      Nat.max (48 + Nat.max (Nat.max startInitStackNeed (mainSpec inputs sp).stackNeed)
                (16 + Nat.max (finiSpec inputs).stackNeed (stdioSpec inputs).stackNeed))
              (480 + 32) + 8 ≤ sp.toNat - execveStackBaseNat inputs)
    (hStartInit : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.atomAddr libc_start_initAtomId) startInitCtx
        (voidTransformFnSpec startInitPre startInitPost startInitStackNeed))
    (hFiniCc : ∀ inputs, (finiSpec inputs).cc = sysv6Cc)
    (hFiniTls : ∀ inputs, (finiSpec inputs).tls = none) (hFiniLm : ∀ inputs, (finiSpec inputs).lm = .erased)
    (hFini : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__libc_exit_fini") finiCtx (finiSpec inputs))
    (hFiniPre : ∀ inputs args, finiPre ⊢ (finiSpec inputs).spec.pre args)
    (hStdioCc : ∀ inputs, (stdioSpec inputs).cc = sysv6Cc)
    (hStdioTls : ∀ inputs, (stdioSpec inputs).tls = none) (hStdioLm : ∀ inputs, (stdioSpec inputs).lm = .erased)
    (hStdio : ∀ inputs, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "__stdio_exit") stdioCtx (stdioSpec inputs))
    (hStdioPre : ∀ inputs args, stdioPre ⊢ (stdioSpec inputs).spec.pre args)
    (hMainCc : ∀ inputs sp, (mainSpec inputs sp).cc = sysv6Cc)
    (hMain : ∀ inputs sp, pre inputs →
      FnSpecAt (pureMemCfg (post inputs) (fun s => oom inputs (MtState.ofSingle s)) (fun _ => False))
        (pl.symAddr "main") mainCtx (mainSpec inputs sp))
    (hMainPre : ∀ inputs sp, pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      let tp := staticTpWithTls pl memsz
      (ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
        MainWritableInit ∗
        (extraFrame inputs ∗ X86.brkOwn img.brkStart img.brkStart ∗
          X86.physMemOwn inputs.init.physMemAvail ∗ X86.fdCredit (AsmCore.FsState.maxOpenFds - 3) ∗
          X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗ X86.sigStateOwn (fun _ => {}) {} 0#64 0#64) ∗
        startInitPost ∗ X86.fsBaseOwn tp ∗ ErrnoOwn tp ∗
        X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
          (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 ∗
        X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗
        X86.gsBaseOwn 0#64 ∗ X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗
        X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries) ⊢
      (tlsRes (mainSpec inputs sp).tls ∗ x86V4Arch.ditInv (mainSpec inputs sp).lm ∗
        ∀ₛ rbMain : X86Regs,
          ⌜rbMain.readReg64 .rdi = argc32.zeroExtend 64 ∧
           rbMain.readReg64 .rsi = argv ∧ rbMain.readReg64 .rdx = envp⌝ -∗
          (mainSpec inputs sp).spec.pre (readCallConvArgs sysv6Cc rbMain)))
    (hMainPost : ∀ inputs sp (rbMain : X86Regs) (retCode : BitVec 64), pre inputs →
      let argc32 : BitVec 32 := BitVec.ofNat 32 inputs.argv.length
      let argv := sp + 8#64
      let envp := execveEnvpPtr sp inputs
      rbMain.readReg64 .rdi = argc32.zeroExtend 64 → rbMain.readReg64 .rsi = argv →
      rbMain.readReg64 .rdx = envp →
      (mainSpec inputs sp).spec.post (readCallConvArgs sysv6Cc rbMain) [.int .w64 retCode] ⊢
        ∃ₛ (out' err' : List (BitVec 8)) (qFs' : Dfrac)
           (entries' : AsmCore.FsPath → Option AsmCore.FsEntry),
          ⌜∀ fs : AsmCore.FsState, fs.entries = entries' →
            post inputs { exitCode := (retCode.truncate 32).signExtend 64 &&& 0xff#64
                          signal := none, stdout := out', stderr := err', fs := fs }⌝ ∗
          finiPre ∗ stdioPre ∗ X86.stdoutOwn out' ∗ X86.stderrOwn err' ∗ X86.fsOwn qFs' entries')
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom X86.Program.pureMem := by
  refine elfRunsTo_of_carve_static_with_vm g hparse hentry hphdr hphent hphnum hbrk hvalid hcarve ?_ (hOom := hOom)
  intro _ inputs s0 hpre hs0
  let sp := s0.regs.get .rsp
  let cap := sp.toNat - execveStackBaseNat inputs
  let vmFrame : X86.SepProp :=
    extraFrame inputs ∗ X86.brkOwn img.brkStart img.brkStart ∗
    X86.physMemOwn inputs.init.physMemAvail ∗ X86.fdCredit (AsmCore.FsState.maxOpenFds - 3) ∗
    X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗ X86.sigStateOwn (fun _ => {}) {} 0#64 0#64
  have hStart := start_terminates_with_tls (onExit := post inputs)
    (oom := fun s => oom inputs (MtState.ofSingle s))
    (onFault := fun _ => False) (pl := pl) (startInitCtx := startInitCtx)
    (startInitPre := startInitPre) (startInitPost := startInitPost)
    (startInitStackNeed := startInitStackNeed) (finiCtx := finiCtx) (finiPre := finiPre)
    (finiSpec := finiSpec inputs) (stdioCtx := stdioCtx) (stdioPre := stdioPre)
    (stdioSpec := stdioSpec inputs) (mainCtx := mainCtx) (MainWritableInit := MainWritableInit)
    (extraFrame := vmFrame) (mainSpec := mainSpec inputs sp) (inputs := inputs) (sp := sp)
    (phdrVaddr := phdrVaddr) (tdataVaddr := tdataVaddr) (ePhnum := ePhnum)
    (tlsIdx := tlsIdx) (memsz := memsz) (cap := cap) (phdrBytes := phdrBytes)
    (tdataBytes := tdataBytes) (post := fun _ => ⌜False⌝) hplCrt hplTls hPtTls hTdataLim
    (hCapOk inputs s0 hpre hs0) (hStartInit inputs hpre)
    (hFiniCc inputs) (hFiniTls inputs) (hFiniLm inputs) (hFini inputs hpre) (hFiniPre inputs)
    (hStdioCc inputs) (hStdioTls inputs) (hStdioLm inputs) (hStdio inputs hpre) (hStdioPre inputs)
    (hMainCc inputs sp) (hMain inputs sp hpre)
    (hMainPre inputs sp hpre) (fun rbM rc h1 h2 h3 => hMainPost inputs sp rbM rc hpre h1 h2 h3)
  refine X86.Reaches.mono_pre (by dsimp only [sp]; sep_perm :
      _ ⊢ ((LoadedCtx ∗ WritableInit) ∗
        (X86.regsOwn (initX86Regs sp) ∗
         ExecveStackLayout sp inputs phdrVaddr 56 ePhnum (pl.atomAddr crt1_text_s0AtomId) ∗
         StackBelow sp cap ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries ∗
         X86.brkOwn img.brkStart img.brkStart ∗ X86.physMemOwn inputs.init.physMemAvail ∗
         X86.fdCredit (AsmCore.FsState.maxOpenFds - 3) ∗ X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗
         X86.sigStateOwn (fun _ => {}) {} 0#64 0#64))) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (hCarveSplit inputs hpre)) (X86.bupd_frame_r _ _)) ?_
  exact X86.Reaches.mono_pre (by dsimp only [vmFrame]; sep_perm) hStart

end VerifiedLibraries.MuslRustX86

end
