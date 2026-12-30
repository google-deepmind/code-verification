/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.Exit
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import VerifiedLibraries.MuslRustX86.Proofs.SyscallCp
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl `read` / `write` & Runtime Bundle (`VerifiedLibraries.MuslRustX86.Proofs.ReadWrite`)

Proves canonical `ProofLib.X86.ABI.FnSpecAt` contracts for `write(1/2, buf, len)` (`writeAtom`)
and `read(0, buf, len)` (`readAtom`, both uninitialized and initialized buffers) by composing
`SyscallCp.syscall_cp_generic` with the sealed Linux x86-64 syscall rules and `syscall_ret_ok_fnSpecAt`,
and packages the complete `MuslRustX86Iface` bundle (`muslRustX86Iface_of_atoms`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-- Persistent code bundle for the `read` / `write` / `__syscall_cp` / `__syscall_ret` /
    `__errno_location` cluster. -/
@[expose] def ioCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl

instance sepPersistent_ioCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (ioCodeBundle pl) := by
  unfold ioCodeBundle; infer_instance

/-- Persistent code bundle backing the full `MuslRustX86Iface` runtime contract. -/
@[expose] def muslRustX86IfaceCode (pl : LinkPlacement) : X86.SepProp :=
  ioCodeBundle pl ∗
  exitCodeBundle pl ∗
  CodeAtomLoaded lockAtom pl ∗
  CodeAtomLoaded unlockAtom pl

instance sepPersistent_muslRustX86IfaceCode (pl : LinkPlacement) :
    X86.SepPersistent (muslRustX86IfaceCode pl) := by
  unfold muslRustX86IfaceCode; infer_instance

/-! ## 1. Helper Lemmas -/

private theorem bv64_ofNat_lt_syscallErrThreshold {n : Nat} (hn : n ≤ AsmCore.MAX_RW_COUNT) :
    BitVec.ofNat 64 n < syscallErrThreshold := by
  rw [BitVec.lt_def]
  change (BitVec.ofNat 64 n).toNat < (0xfffffffffffff001#64).toNat
  simp only [BitVec.toNat_ofNat]
  have hmax : AsmCore.MAX_RW_COUNT = 0x7ffff000 := rfl
  omega

private theorem truncate32_signExtend64 (v : BitVec 32) :
    (v.signExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.setWidth 32 (v.signExtend 64)).getLsbD i = v.getLsbD i
  simp [BitVec.getLsbD_signExtend, hi]
  intro _; omega

private theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeAdd sz a b c df).2.df = df := by
  simp [computeAdd]

private theorem afterSyscallRegs_df (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).rflags.df = rb.rflags.df := rfl

private theorem afterSyscallRegs_callee (rb : X86Regs) (rcx' r11' ret : BitVec 64)
    (r : Reg64) (hne1 : r ≠ .rax) (hne2 : r ≠ .rcx) (hne3 : r ≠ .r11) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 r = rb.readReg64 r := by
  cases r <;> first | exact absurd rfl hne1 | exact absurd rfl hne2 | exact absurd rfl hne3 | rfl

private theorem sccpSyscallRegs_callee (rb : X86Regs) (arg7 : BitVec 64)
    (r : Reg64) (hmem : r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15]) :
    (sccpSyscallRegs rb arg7).readReg64 r = rb.readReg64 r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem readReg64_setRFlags (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

private theorem bv64_sub_add (x a b : BitVec 64) : (x - a) + b = x - (a - b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.neg_sub, ← BitVec.sub_eq_add_neg]

private theorem rw_callee_ne_caller (rCal t : Reg64)
    (hmem : rCal ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64))
    (ht : t ∈ ([.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11] : List Reg64)) :
    t ≠ rCal := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ht
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## 2. Generic `write` Wrapper (`writeAtom`) -/

/-- Stage 1 of `write(fd, buf, len)`: straight-line bytes `0..29` up through `call __syscall_cp`,
    with minimal footprint so callers frame the rest and see an opaque post-prologue register file. -/
private theorem write_prologue {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice writeAtom pl slice = true)
    (hpl : MuslRustX86IoPlacement pl) :
    let base := pl.atomAddr writeAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗
        ∃ₛ rb10 : X86Regs,
          ⌜rb10.readReg64 .rdi = X86.__NR_write ∧
           (rb10.readReg64 .rsi).truncate 32 = (rb.readReg64 .rdi).truncate 32 ∧
           rb10.readReg64 .rdx = rb.readReg64 .rsi ∧
           rb10.readReg64 .rcx = rb.readReg64 .rdx ∧
           rb10.readReg64 .rsp = rsp - 32#64 ∧
           rb10.rflags.df = rb.rflags.df ∧
           ∀ rCal ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
             rb10.readReg64 rCal = rb.readReg64 rCal⌝ ∗
          X86.regsOwn rb10 ∗
          X86.codeAt base slice ∗
          X86.ptsToU64 (rsp - 24#64) .full 0#64 ∗
          X86.retSlot (rsp - 32#64) (base + 34#64)) := by
  intro base rsp
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 46 := hb.1
  have hTgtCp : (base + BitVec.ofNat 64 34) + (X86.Obj.word32OfBytesLE slice 30).signExtend 64 =
      pl.atomAddr syscall_cpAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1e, kind := .plt32, target := .sym "__syscall_cp" false, addend := -4 })
      (by simp [writeAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [writeAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_cp_def 34
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_cp" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_cp_addr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 30) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x10#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 4)
      (sub := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x49#8, 0x89#8, 0xf2#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 3) rfl (by decide) rfl
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x48#8, 0x89#8, 0xd1#8] :=
    codeAt_atom_noReloc_eq hreal (off := 7) (len := 3) rfl (by decide) rfl
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [0x48#8, 0x63#8, 0xf7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 10) (len := 3) rfl (by decide) rfl
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [0x6a#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 13) (len := 2) rfl (by decide) rfl
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 15) (len := 5) rfl (by decide) rfl
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0x45#8, 0x31#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq hreal (off := 20) (len := 3) rfl (by decide) rfl
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x45#8, 0x31#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 23) (len := 3) rfl (by decide) rfl
  have hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0x4c#8, 0x89#8, 0xd2#8] :=
    codeAt_atom_noReloc_eq hreal (off := 26) (len := 3) rfl (by decide) rfl
  have hc29 : X86.codeAt base slice ⊢ X86.codeAt (base + 29#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 29) (len := 5) (by decide)
    have hsplit : (slice.drop 29).take 5 = (slice.drop 29).take 1 ++ (slice.drop 30).take 4 := list_take_split slice 29 1 4
    have hop : (slice.drop 29).take 1 = [0xe8#8] := by
      simpa [writeAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 29) (len := 1) rfl
    rw [hsplit, hop, hCBs] at h; exact h
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  -- 0: sub rsp, 0x10
  let rf1 := (computeSub .Q64 rsp 0x10#64 false rb.rflags.df).2
  let rb1 := (rb.writeReg64 .rsp rsp2).setRFlags rf1
  have hs0 : X86.Reaches cfg base (X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x10#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 0x10#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp) (rb := rb) (hext _) (by decide) (by decide) rfl
    simpa [rb1, rf1, rsp2, rsp] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 4: mov r10, rsi; 7: mov rcx, rdx; 10: movslq edi, rsi
  let rb2 := rb1.writeReg64 .r10 (rb.readReg64 .rsi)
  refine step_bind hc4 (step_mov64_eq (cfg := cfg) (pc := base + 4#64) (pcNext := base + 7#64)
    (bs := [0x49#8, 0x89#8, 0xf2#8]) (dst := .r10) (src := .rsi) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rcx (rb.readReg64 .rdx)
  refine step_bind hc7 (step_mov64_eq (cfg := cfg) (pc := base + 7#64) (pcNext := base + 10#64)
    (bs := [0x48#8, 0x89#8, 0xd1#8]) (dst := .rcx) (src := .rdx) (rb := rb2) (rb' := rb3)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let fd64 := ((rb.readReg64 .rdi).truncate 32).signExtend 64
  let rb4 := rb3.writeReg64 .rsi fd64
  have hs3 : X86.Reaches cfg (base + 10#64)
      (X86.codeAt (base + 10#64) [0x48#8, 0x63#8, 0xf7#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 10#64)
      (bs := [0x48#8, 0x63#8, 0xf7#8]) (dst := .rsi) (src := .rdi) (rb := rb3)
      (hext _) (by decide) (by decide) rfl
    have hr3' : rb3.readReg64 .rdi = rb.readReg64 .rdi := rfl
    rw [hr3'] at h; simpa [rb4, fd64, bv64_add_ofNat] using h
  refine step_bind hc10 hs3 (by sep_perm) ?_
  -- 13: push 0
  let rb5 := rb4.writeReg64 .rsp rsp3
  have hs4 : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [0x6a#8, 0x00#8] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 15#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 rsp3 .full 0#64) := by
    have h := step_push_imm (cfg := cfg) (pc := base + 13#64) (imm := 0#64)
      (bs := [0x6a#8, 0x00#8]) (rb := rb4) (hext _) (by decide) (by decide) rfl
    have hsp : rb4.readReg64 .rsp - 8#64 = rsp3 := hr3
    dsimp only at h; rw [hsp] at h; simpa [rb5, bv64_add_ofNat] using h
  refine step_bind hc13 hs4 (by sep_perm) ?_
  -- 15: mov edi, 1
  let rb6 := rb5.writeReg64 .rdi 1#64
  have hs5 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 15#64) (imm := 1#64)
      (bs := [0xbf#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb5)
      (hext _) (by decide) (by decide) rfl
    simpa [rb6, bv64_add_ofNat] using h
  refine step_bind hc15 hs5 (by sep_perm) ?_
  -- 20: xor r9d, r9d
  refine step_bind_exists_pure hc20 (step_xor_reg32_self (cfg := cfg) (pc := base + 20#64)
    (bs := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9) (rb := rb6) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb7 hag7 => ?_
  -- 23: xor r8d, r8d
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind_exists_pure hc23 (step_xor_reg32_self (cfg := cfg) (pc := base + 23#64)
    (bs := [0x45#8, 0x31#8, 0xc0#8]) (r := .r8) (rb := rb7) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb8 hag8 => ?_
  -- 26: mov rdx, r10
  have hr8_r10 : rb8.readReg64 .r10 = rb.readReg64 .rsi := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .r10 = _; rw [agreeExcept_af_regs hag7]; rfl
  have hr8_rsp : rb8.readReg64 .rsp = rsp3 := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .rsp = _; rw [agreeExcept_af_regs hag7]; rfl
  have hr8_rdi : rb8.readReg64 .rdi = 1#64 := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .rdi = _; rw [agreeExcept_af_regs hag7]; rfl
  have hr8_rsi : rb8.readReg64 .rsi = fd64 := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .rsi = _; rw [agreeExcept_af_regs hag7]; rfl
  have hr8_rcx : rb8.readReg64 .rcx = rb.readReg64 .rdx := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .rcx = _; rw [agreeExcept_af_regs hag7]; rfl
  have hdf8 : rb8.rflags.df = rb.rflags.df := by
    rw [agreeExcept_af_df hag8]; exact (agreeExcept_af_df hag7).trans rfl
  let rb9 := rb8.writeReg64 .rdx (rb.readReg64 .rsi)
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind hc26 (step_mov64_eq (cfg := cfg) (pc := base + 26#64) (pcNext := base + 29#64)
    (bs := [0x4c#8, 0x89#8, 0xd2#8]) (dst := .rdx) (src := .r10) (rb := rb8) (rb' := rb9)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hr8_r10 rfl) (by sep_perm) ?_
  -- 29: call __syscall_cp
  let rb10 := rb9.writeReg64 .rsp rsp4
  have hCall : X86.Reaches cfg (base + 29#64)
      (X86.codeAt (base + 29#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb9 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp4 (base + 34#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 29#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb9) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb9.readReg64 .rsp - 8#64 = rsp4 := by change rb8.readReg64 .rsp - 8#64 = rsp4; rw [hr8_rsp]; exact hr4
    rw [hsp, hCW, bv64_add_ofNat, hTgtCp] at h; simpa [rb10, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.ptsToU64 rsp3 .full 0#64) (step_with_code hc29 hCall))
  have hcal10 : ∀ rCal ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb10.readReg64 rCal = rb.readReg64 rCal := by
    intro rCal hmem
    have hne := fun t ht => rw_callee_ne_caller rCal t hmem ht
    dsimp only [rb10, rb9]
    rw [readReg64_writeReg64_of_ne _ (hne .rsp (by simp)),
        readReg64_writeReg64_of_ne _ (hne .rdx (by simp)),
        agreeExcept_af_regs hag8, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (hne .r8 (by simp)),
        agreeExcept_af_regs hag7, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (hne .r9 (by simp))]
    dsimp only [rb6, rb5, rb4, rb3, rb2, rb1]
    rw [readReg64_writeReg64_of_ne _ (hne .rdi (by simp)),
        readReg64_writeReg64_of_ne _ (hne .rsp (by simp)),
        readReg64_writeReg64_of_ne _ (hne .rsi (by simp)),
        readReg64_writeReg64_of_ne _ (hne .rcx (by simp)),
        readReg64_writeReg64_of_ne _ (hne .r10 (by simp)),
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ (hne .rsp (by simp))]
  have hfacts :
      rb10.readReg64 .rdi = X86.__NR_write ∧
      (rb10.readReg64 .rsi).truncate 32 = (rb.readReg64 .rdi).truncate 32 ∧
      rb10.readReg64 .rdx = rb.readReg64 .rsi ∧
      rb10.readReg64 .rcx = rb.readReg64 .rdx ∧
      rb10.readReg64 .rsp = rsp4 ∧
      rb10.rflags.df = rb.rflags.df ∧
      ∀ rCal ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
        rb10.readReg64 rCal = rb.readReg64 rCal :=
    ⟨hr8_rdi, by change (rb8.readReg64 .rsi).truncate 32 = _; rw [hr8_rsi]; exact truncate32_signExtend64 _,
     rfl, hr8_rcx, rfl, hdf8, hcal10⟩
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗ X86.regsOwn rb10 ∗ X86.codeAt base slice ∗
        X86.ptsToU64 rsp3 .full 0#64 ∗ X86.retSlot rsp4 (base + 34#64))) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb10)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hfacts)

/-- Generic proof for `write(fd, buf, len)` parameterized by a sealed `write` syscall step `hsys`
    returning `n ≤ AsmCore.MAX_RW_COUNT`. -/
private theorem write_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr : BitVec 64} {cap n : Nat} {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86IoPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 48 ≤ cap)
    (hnMax : n ≤ AsmCore.MAX_RW_COUNT)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.regs.get .rax = X86.__NR_write →
      (rbSys.regs.get .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.regs.get .rsi = rb.readReg64 .rsi →
      rbSys.regs.get .rdx = rb.readReg64 .rdx →
      X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 23#64)
        (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 23#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 25#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys (BitVec.ofNat 64 n) ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr writeAtomId)
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr writeAtomId
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded writeAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 46 := hb.1
  have hTgtRet : (base + BitVec.ofNat 64 46) + (X86.Obj.word32OfBytesLE slice 42).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x2a, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [writeAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [writeAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_ret_def 46
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_ret_addr]
  obtain ⟨j0, j1, j2, j3, hJBs, hJW⟩ := slice_word32_take4 (slice := slice) (off := 42) (by omega)
  have hc34 : X86.codeAt base slice ⊢ X86.codeAt (base + 34#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] :=
    codeAt_atom_noReloc_eq hreal (off := 34) (len := 4) rfl (by decide) rfl
  have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 38#64) [0x48#8, 0x89#8, 0xc7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 38) (len := 3) rfl (by decide) rfl
  have hc41 : X86.codeAt base slice ⊢ X86.codeAt (base + 41#64) [0xe9#8, j0, j1, j2, j3] := by
    have h := codeAt_atom_subslice hreal (off := 41) (len := 5) (by decide)
    have hsplit : (slice.drop 41).take 5 = (slice.drop 41).take 1 ++ (slice.drop 42).take 4 := list_take_split slice 41 1 4
    have hop : (slice.drop 41).take 1 = [0xe9#8] := by
      simpa [writeAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 41) (len := 1) rfl
    rw [hsplit, hop, hJBs] at h; exact h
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
  -- Stage 1: prologue 0..29 up through `call __syscall_cp`
  have hPro := write_prologue (cfg := cfg) (pl := pl) (slice := slice) (rb := rb) hext hreal hpl
  dsimp only at hPro
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm)
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗
        X86.ptsToUninit rsp1 8 ∗ X86.ptsToUninit rsp2 8 ∗ P) hPro)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb10 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hr10_rdi, hr10_rsi, hr10_rdx, hr10_rcx, hrsp10_eq, hdf10, hcal10⟩ => ?_
  -- Execute __syscall_cp via syscall_cp_generic
  let rbSys := sccpSyscallRegs rb10 0#64
  have hsysInst : X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 23#64)
      (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 23#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rbSys ∗ P)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 25#64⌝ ∗ X86.Reaches.afterSyscallRegsOwn rbSys (BitVec.ofNat 64 n) ∗ Q) :=
    hsys rbSys hr10_rdi hr10_rsi hr10_rdx hr10_rcx
  have hrsp43 : rsp4 + 8#64 = rsp3 := bv64_sub_add rsp 32#64 8#64
  have hCpRun := syscall_cp_generic (cfg := cfg) (pl := pl) (rb := rb10) (retVal := BitVec.ofNat 64 n)
    (retAddr := base + 34#64) (arg7 := 0#64) (qRet := .full) (qArg := .full) (P := P) (Q := Q)
    hprog hpl.syscall_cp_c_addr hpl.syscall_cp_c_def hsysInst
  rw [hrsp10_eq, hrsp43] at hCpRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm)
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
      tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.retSlot rsp retAddr ∗
      X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗ X86.ptsToUninit rsp1 8 ∗ X86.ptsToUninit rsp2 8) hCpRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rcx' r11' : BitVec 64,
        X86.regsOwn ((X86.Reaches.afterSyscallRegs rbSys rcx' r11' (BitVec.ofNat 64 n)).writeReg64 .rsp rsp3)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rbAfter := X86.Reaches.afterSyscallRegs rbSys rcx' r11' (BitVec.ofNat 64 n)
  let rb11 := rbAfter.writeReg64 .rsp rsp3
  -- 34: add rsp, 0x18
  have hrsp30 : rsp3 + 0x18#64 = rsp := BitVec.sub_add_cancel rsp 24#64
  let rf12 := (computeAdd .Q64 rsp3 0x18#64 false rb11.rflags.df).2
  let rb12 := (rb11.writeReg64 .rsp rsp).setRFlags rf12
  have hs11 : X86.Reaches cfg (base + 34#64)
      (X86.codeAt (base + 34#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 38#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 34#64) (imm := 0x18#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x18#8]) (r := .rsp) (rb := rb11) (hext _) (by decide) (by decide) rfl
    have hr11 : rb11.readReg64 .rsp = rsp3 := rfl
    dsimp only at h; rw [hr11, hrsp30] at h; simpa [rb12, rf12, bv64_add_ofNat] using h
  refine step_bind hc34 hs11 (by sep_perm) ?_
  -- 38: mov rdi, rax
  have hrax12 : rb12.readReg64 .rax = BitVec.ofNat 64 n := rfl
  let rb13 := rb12.writeReg64 .rdi (BitVec.ofNat 64 n)
  refine step_bind hc38 (step_mov64_eq (cfg := cfg) (pc := base + 38#64) (pcNext := base + 41#64)
    (bs := [0x48#8, 0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (rb := rb12) (rb' := rb13)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hrax12 rfl) (by sep_perm) ?_
  -- Reclaim 32 bytes of stack slots
  refine reclaim_pushed_slot (rsp := rsp3) (v := base + 34#64) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by rw [hr4]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp2) (v := 0#64) (cap := cap - 8 - 8)
    (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  refine join_uninit_slot (rsp := rsp1) (cap := cap - 8) (by omega) (by omega) (by rw [hr2]; sep_perm) ?_
  refine join_uninit_slot (rsp := rsp) (cap := cap) (by omega) h264 (by sep_perm) ?_
  -- 41: jmp __syscall_ret
  have hs13 : X86.Reaches cfg (base + 41#64)
      (X86.codeAt (base + 41#64) [0xe9#8, j0, j1, j2, j3] ∗ X86.regsOwn rb13)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rb13) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 41#64)
      (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
      (bs := [0xe9#8, j0, j1, j2, j3]) (rb := rb13) (hext _) (by simp) (by simp) (decode_jmpRel_5 j0 j1 j2 j3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hJW, bv64_add_ofNat, hTgtRet] at h; exact h
  refine step_bind hc41 hs13 (by sep_perm) ?_
  have hdf13 : rb13.rflags.df = false := by
    dsimp only [rb13, rb12, rf12, rb11, X86Regs.writeReg64, X86Regs.setRFlags]
    rw [computeAdd_df]
    dsimp only [rbAfter]
    rw [afterSyscallRegs_df]
    exact hdf10.trans hdf
  have hRetRun := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := BitVec.ofNat 64 n) hprog
    rb13 retAddr cap halign hdf13 (Nat.zero_le _)
  have hrsp13_eq : rb13.readReg64 .rsp = rsp := rfl
  rw [hrsp13_eq] at hRetRun
  dsimp only [syscallRetOkFnSpec] at hRetRun
  rw [readCallConvArgs_sysv6] at hRetRun
  dsimp only [] at hRetRun
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) (X86.Reaches.frame Q hRetRun)
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded syscall_retAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ Q) ∗ X86.codeAt base slice)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    have hrdi13 : rb13.readReg64 .rdi = BitVec.ofNat 64 n := rfl
    refine X86.Entails.trans (X86.sepConj_mono_left _
      (X86.pure_intro (And.intro hrdi13 (bv64_ofNat_lt_syscallErrThreshold hnMax)))) ?_
    sep_perm
  · refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rb14 => X86.Entails.trans ?_ (X86.sepExists_intro _ rb14)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb13 rb14⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun hpres14 => ?_
    have hcal13 : ∀ rCal : Reg64, rCal ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
        rb13.readReg64 rCal = rb.readReg64 rCal := by
      intro rCal hmem
      have hne := fun t ht => rw_callee_ne_caller rCal t hmem ht
      dsimp only [rb13, rb12, rb11]
      rw [readReg64_writeReg64_of_ne _ (hne .rdi (by simp)), readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (hne .rsp (by simp)),
          readReg64_writeReg64_of_ne _ (hne .rsp (by simp))]
      dsimp only [rbAfter]
      rw [afterSyscallRegs_callee _ _ _ _ rCal (hne .rax (by simp)).symm (hne .rcx (by simp)).symm (hne .r11 (by simp)).symm]
      dsimp only [rbSys]
      rw [sccpSyscallRegs_callee _ _ rCal hmem]
      exact hcal10 rCal hmem
    have hpres : SysvPreserved sysv6Cc rb rb14 := by
      refine sysvPreserved_of_same_calleeSaved hpres14.1 (hpres14.2.1.trans (hdf13.trans hdf.symm)) ?_ ?_ ?_ ?_ ?_ ?_
      · have h := hpres14.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .rbx = rb13.readReg64 .rbx := by injection h
        rw [h', hcal13 .rbx (by simp)]
      · have h := hpres14.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .rbp = rb13.readReg64 .rbp := by injection h
        rw [h', hcal13 .rbp (by simp)]
      · have h := hpres14.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .r12 = rb13.readReg64 .r12 := by injection h
        rw [h', hcal13 .r12 (by simp)]
      · have h := hpres14.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .r13 = rb13.readReg64 .r13 := by injection h
        rw [h', hcal13 .r13 (by simp)]
      · have h := hpres14.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .r14 = rb13.readReg64 .r14 := by injection h
        rw [h', hcal13 .r14 (by simp)]
      · have h := hpres14.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .r15 = rb13.readReg64 .r15 := by injection h
        rw [h', hcal13 .r15 (by simp)]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hpres)) ?_
    dsimp only [rsp]; sep_perm

/-- `write(1, buf, len)` appends `bufBs` to `stdoutOwn` and returns `bufBs.length`. -/
theorem write_stdout_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {buf : BitVec 64} {q : Dfrac} {bufBs oldOut : List (BitVec 8)}
    (hpl : MuslRustX86IoPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr writeAtomId)
      (ioCodeBundle pl) (writeStdoutFnSpec buf q bufBs oldOut) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [writeStdoutFnSpec, ioCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 1#32 ∧ rb.readReg64 .rsi = buf ∧
        (rb.readReg64 .rdx).toNat = bufBs.length ∧ bufBs.length ≤ AsmCore.MAX_RW_COUNT ∧
        buf.toNat + bufBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hfd, hptr, hcnt, hmax, hva⟩ => ?_
  have hRun := write_generic (cfg := pureMemCfg onExit oom onFault) (pl := pl) (rb := rb)
    (retAddr := retAddr) (cap := cap) (n := bufBs.length)
    (P := X86.ptsTo buf q bufBs ∗ X86.stdoutOwn oldOut)
    (Q := X86.ptsTo buf q bufBs ∗ X86.stdoutOwn (oldOut ++ bufBs))
    rfl hpl halign hdf hcap hmax
    (fun rbSys hnr hfd' hrsi hrdx => by
      have h := X86.Reaches.step_syscall_write_stdout (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys) (q := q)
        (bufBs := bufBs) (oldOut := oldOut) hnr (hfd'.trans hfd) (by rw [hrdx]; exact hcnt) hmax
        (by rw [hrsi, hptr]; exact hva)
      rw [hrsi, hptr] at h; simpa [pureMemCfg, bv64_add_ofNat] using h)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsTo buf q bufBs ∗ X86.stdoutOwn oldOut) ∗
        (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hRun

/-- Clamped `write(1, buf, bufBs.length)` contract: appends `bufBs.take (min bufBs.length MAX_RW_COUNT)`
    to `stdoutOwn` and returns the clamped byte count for arbitrary non-empty `bufBs`. -/
@[expose] def writeStdoutClampedFnSpec (buf : BitVec 64) (q : Dfrac)
    (bufBs oldOut : List (BitVec 8)) : FnSpec :=
  let n := Nat.min bufBs.length AsmCore.MAX_RW_COUNT
  { cc := sysv6Cc
    stackNeed := 48
    spec :=
      { cc := ccSysv6
        pre := fun args =>
          match args with
          | .int .w64 fd :: .int .w64 ptr :: .int .w64 cnt :: _ =>
            ⌜fd.truncate 32 = 1#32 ∧ ptr = buf ∧ cnt.toNat = bufBs.length ∧
              (bufBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat)⌝ ∗
            X86.ptsTo buf q bufBs ∗ X86.stdoutOwn oldOut
          | _ => ⌜False⌝
        post := fun _ rets =>
          ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
          X86.ptsTo buf q bufBs ∗ X86.stdoutOwn (oldOut ++ bufBs.take n) } }

/-- Clamped `write(1, buf, len)` writes `n = min bufBs.length AsmCore.MAX_RW_COUNT` bytes to
    `stdoutOwn` and returns `n` for arbitrary `bufBs` without requiring `bufBs.length ≤ MAX_RW_COUNT`. -/
theorem write_stdout_clamped_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {buf : BitVec 64} {q : Dfrac} {bufBs oldOut : List (BitVec 8)}
    (hpl : MuslRustX86IoPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr writeAtomId)
      (ioCodeBundle pl) (writeStdoutClampedFnSpec buf q bufBs oldOut) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [writeStdoutClampedFnSpec, ioCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 1#32 ∧ rb.readReg64 .rsi = buf ∧
        (rb.readReg64 .rdx).toNat = bufBs.length ∧
        (bufBs = [] → buf.toNat ≤ X86_USER_VA_LIMIT.toNat)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hfd, hptr, hcnt, hzero⟩ => ?_
  let n := Nat.min bufBs.length AsmCore.MAX_RW_COUNT
  have hRun := write_generic (cfg := pureMemCfg onExit oom onFault) (pl := pl) (rb := rb)
    (retAddr := retAddr) (cap := cap) (n := n)
    (P := X86.ptsTo buf q bufBs ∗ X86.stdoutOwn oldOut)
    (Q := X86.ptsTo buf q bufBs ∗ X86.stdoutOwn (oldOut ++ bufBs.take n))
    rfl hpl halign hdf hcap (Nat.min_le_right _ _)
    (fun rbSys hnr hfd' hrsi hrdx => by
      have h := X86.Reaches.step_syscall_write_stdout_clamped
        (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys) (q := q)
        (bufBs := bufBs) (oldOut := oldOut) hnr (hfd'.trans hfd) (by rw [hrdx]; exact hcnt)
        (by rw [hrsi, hptr]; exact hzero)
      rw [hrsi, hptr] at h; simpa [pureMemCfg, bv64_add_ofNat, n] using h)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsTo buf q bufBs ∗ X86.stdoutOwn oldOut) ∗
        (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hRun

/-- `write(2, buf, len)` appends `bufBs` to `stderrOwn` and returns `bufBs.length`. -/
theorem write_stderr_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {buf : BitVec 64} {q : Dfrac} {bufBs oldErr : List (BitVec 8)}
    (hpl : MuslRustX86IoPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr writeAtomId)
      (ioCodeBundle pl) (writeStderrFnSpec buf q bufBs oldErr) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [writeStderrFnSpec, ioCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 2#32 ∧ rb.readReg64 .rsi = buf ∧
        (rb.readReg64 .rdx).toNat = bufBs.length ∧ bufBs.length ≤ AsmCore.MAX_RW_COUNT ∧
        buf.toNat + bufBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hfd, hptr, hcnt, hmax, hva⟩ => ?_
  have hRun := write_generic (cfg := pureMemCfg onExit oom onFault) (pl := pl) (rb := rb)
    (retAddr := retAddr) (cap := cap) (n := bufBs.length)
    (P := X86.ptsTo buf q bufBs ∗ X86.stderrOwn oldErr)
    (Q := X86.ptsTo buf q bufBs ∗ X86.stderrOwn (oldErr ++ bufBs))
    rfl hpl halign hdf hcap hmax
    (fun rbSys hnr hfd' hrsi hrdx => by
      have h := X86.Reaches.step_syscall_write_stderr (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys) (q := q)
        (bufBs := bufBs) (oldErr := oldErr) hnr (hfd'.trans hfd) (by rw [hrdx]; exact hcnt) hmax
        (by rw [hrsi, hptr]; exact hva)
      rw [hrsi, hptr] at h; simpa [pureMemCfg, bv64_add_ofNat] using h)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsTo buf q bufBs ∗ X86.stderrOwn oldErr) ∗
        (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hRun

/-! ## 3. Generic `read` Wrapper (`readAtom`) -/

/-- Stage 1 of `read(fd, buf, len)`: straight-line bytes `0..26` up through `call __syscall_cp`,
    with minimal footprint so callers frame the rest and see an opaque post-prologue register file. -/
private theorem read_prologue {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice readAtom pl slice = true)
    (hpl : MuslRustX86IoPlacement pl) :
    let base := pl.atomAddr readAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗
        ∃ₛ rb10 : X86Regs,
          ⌜rb10.readReg64 .rdi = X86.__NR_read ∧
           (rb10.readReg64 .rsi).truncate 32 = (rb.readReg64 .rdi).truncate 32 ∧
           rb10.readReg64 .rdx = rb.readReg64 .rsi ∧
           rb10.readReg64 .rcx = rb.readReg64 .rdx ∧
           rb10.readReg64 .rsp = rsp - 32#64 ∧
           rb10.rflags.df = rb.rflags.df ∧
           ∀ rCal ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
             rb10.readReg64 rCal = rb.readReg64 rCal⌝ ∗
          X86.regsOwn rb10 ∗
          X86.codeAt base slice ∗
          X86.ptsToU64 (rsp - 24#64) .full 0#64 ∗
          X86.retSlot (rsp - 32#64) (base + 31#64)) := by
  intro base rsp
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 43 := hb.1
  have hTgtCp : (base + BitVec.ofNat 64 31) + (X86.Obj.word32OfBytesLE slice 27).signExtend 64 =
      pl.atomAddr syscall_cpAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1b, kind := .plt32, target := .sym "__syscall_cp" false, addend := -4 })
      (by simp [readAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [readAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_cp_def 31
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_cp" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_cp_addr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 27) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x10#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0) (len := 4)
      (sub := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) rfl (by decide) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x49#8, 0x89#8, 0xf2#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 3) rfl (by decide) rfl
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x48#8, 0x89#8, 0xd1#8] :=
    codeAt_atom_noReloc_eq hreal (off := 7) (len := 3) rfl (by decide) rfl
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 10#64) [0x48#8, 0x63#8, 0xf7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 10) (len := 3) rfl (by decide) rfl
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [0x6a#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 13) (len := 2) rfl (by decide) rfl
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 15#64) [0x31#8, 0xff#8] :=
    codeAt_atom_noReloc_eq hreal (off := 15) (len := 2) rfl (by decide) rfl
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64) [0x45#8, 0x31#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq hreal (off := 17) (len := 3) rfl (by decide) rfl
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0x45#8, 0x31#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 20) (len := 3) rfl (by decide) rfl
  have hc23 : X86.codeAt base slice ⊢ X86.codeAt (base + 23#64) [0x4c#8, 0x89#8, 0xd2#8] :=
    codeAt_atom_noReloc_eq hreal (off := 23) (len := 3) rfl (by decide) rfl
  have hc26 : X86.codeAt base slice ⊢ X86.codeAt (base + 26#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 26) (len := 5) (by decide)
    have hsplit : (slice.drop 26).take 5 = (slice.drop 26).take 1 ++ (slice.drop 27).take 4 := list_take_split slice 26 1 4
    have hop : (slice.drop 26).take 1 = [0xe8#8] := by
      simpa [readAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 26) (len := 1) rfl
    rw [hsplit, hop, hCBs] at h; exact h
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  have hr3 : rsp2 - 8#64 = rsp3 := bv64_sub_sub_8 rsp 16
  have hr4 : rsp3 - 8#64 = rsp4 := bv64_sub_sub_8 rsp 24
  -- 0: sub rsp, 0x10
  let rf1 := (computeSub .Q64 rsp 0x10#64 false rb.rflags.df).2
  let rb1 := (rb.writeReg64 .rsp rsp2).setRFlags rf1
  have hs0 : X86.Reaches cfg base (X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x10#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb1) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 0x10#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp) (rb := rb) (hext _) (by decide) (by decide) rfl
    simpa [rb1, rf1, rsp2, rsp] using h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 4: mov r10, rsi; 7: mov rcx, rdx; 10: movslq edi, rsi
  let rb2 := rb1.writeReg64 .r10 (rb.readReg64 .rsi)
  refine step_bind hc4 (step_mov64_eq (cfg := cfg) (pc := base + 4#64) (pcNext := base + 7#64)
    (bs := [0x49#8, 0x89#8, 0xf2#8]) (dst := .r10) (src := .rsi) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rcx (rb.readReg64 .rdx)
  refine step_bind hc7 (step_mov64_eq (cfg := cfg) (pc := base + 7#64) (pcNext := base + 10#64)
    (bs := [0x48#8, 0x89#8, 0xd1#8]) (dst := .rcx) (src := .rdx) (rb := rb2) (rb' := rb3)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let fd64 := ((rb.readReg64 .rdi).truncate 32).signExtend 64
  let rb4 := rb3.writeReg64 .rsi fd64
  have hs3 : X86.Reaches cfg (base + 10#64)
      (X86.codeAt (base + 10#64) [0x48#8, 0x63#8, 0xf7#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 10#64)
      (bs := [0x48#8, 0x63#8, 0xf7#8]) (dst := .rsi) (src := .rdi) (rb := rb3)
      (hext _) (by decide) (by decide) rfl
    have hr3' : rb3.readReg64 .rdi = rb.readReg64 .rdi := rfl
    rw [hr3'] at h; simpa [rb4, fd64, bv64_add_ofNat] using h
  refine step_bind hc10 hs3 (by sep_perm) ?_
  -- 13: push 0
  let rb5 := rb4.writeReg64 .rsp rsp3
  have hs4 : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [0x6a#8, 0x00#8] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 15#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 rsp3 .full 0#64) := by
    have h := step_push_imm (cfg := cfg) (pc := base + 13#64) (imm := 0#64)
      (bs := [0x6a#8, 0x00#8]) (rb := rb4) (hext _) (by decide) (by decide) rfl
    have hsp : rb4.readReg64 .rsp - 8#64 = rsp3 := hr3
    dsimp only at h; rw [hsp] at h; simpa [rb5, bv64_add_ofNat] using h
  refine step_bind hc13 hs4 (by sep_perm) ?_
  -- 15: xor edi, edi
  refine step_bind_exists_pure hc15 (step_xor_reg32_self (cfg := cfg) (pc := base + 15#64)
    (bs := [0x31#8, 0xff#8]) (r := .rdi) (rb := rb5) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb6 hag6 => ?_
  -- 17: xor r9d, r9d
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind_exists_pure hc17 (step_xor_reg32_self (cfg := cfg) (pc := base + 17#64)
    (bs := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9) (rb := rb6) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb7 hag7 => ?_
  -- 20: xor r8d, r8d
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind_exists_pure hc20 (step_xor_reg32_self (cfg := cfg) (pc := base + 20#64)
    (bs := [0x45#8, 0x31#8, 0xc0#8]) (r := .r8) (rb := rb7) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb8 hag8 => ?_
  -- 23: mov rdx, r10
  have hr8_r10 : rb8.readReg64 .r10 = rb.readReg64 .rsi := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .r10 = _
    rw [agreeExcept_af_regs hag7]; change rb6.readReg64 .r10 = _
    rw [agreeExcept_af_regs hag6]; rfl
  have hr8_rsp : rb8.readReg64 .rsp = rsp3 := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .rsp = _
    rw [agreeExcept_af_regs hag7]; change rb6.readReg64 .rsp = _
    rw [agreeExcept_af_regs hag6]; rfl
  have hr8_rdi : rb8.readReg64 .rdi = 0#64 := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .rdi = _
    rw [agreeExcept_af_regs hag7]; change rb6.readReg64 .rdi = _
    rw [agreeExcept_af_regs hag6]; rfl
  have hr8_rsi : rb8.readReg64 .rsi = fd64 := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .rsi = _
    rw [agreeExcept_af_regs hag7]; change rb6.readReg64 .rsi = _
    rw [agreeExcept_af_regs hag6]; rfl
  have hr8_rcx : rb8.readReg64 .rcx = rb.readReg64 .rdx := by
    rw [agreeExcept_af_regs hag8]; change rb7.readReg64 .rcx = _
    rw [agreeExcept_af_regs hag7]; change rb6.readReg64 .rcx = _
    rw [agreeExcept_af_regs hag6]; rfl
  have hdf8 : rb8.rflags.df = rb.rflags.df := by
    rw [agreeExcept_af_df hag8]; exact (agreeExcept_af_df hag7).trans ((agreeExcept_af_df hag6).trans rfl)
  let rb9 := rb8.writeReg64 .rdx (rb.readReg64 .rsi)
  dsimp only [List.length_cons, List.length_nil]
  rw [bv64_add_ofNat]
  refine step_bind hc23 (step_mov64_eq (cfg := cfg) (pc := base + 23#64) (pcNext := base + 26#64)
    (bs := [0x4c#8, 0x89#8, 0xd2#8]) (dst := .rdx) (src := .r10) (rb := rb8) (rb' := rb9)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hr8_r10 rfl) (by sep_perm) ?_
  -- 26: call __syscall_cp
  let rb10 := rb9.writeReg64 .rsp rsp4
  have hCall : X86.Reaches cfg (base + 26#64)
      (X86.codeAt (base + 26#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb9 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp4 (base + 31#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 26#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb9) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb9.readReg64 .rsp - 8#64 = rsp4 := by change rb8.readReg64 .rsp - 8#64 = rsp4; rw [hr8_rsp]; exact hr4
    rw [hsp, hCW, bv64_add_ofNat, hTgtCp] at h; simpa [rb10, X86.retSlot] using h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.ptsToU64 rsp3 .full 0#64) (step_with_code hc26 hCall))
  have hcal10 : ∀ rCal ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb10.readReg64 rCal = rb.readReg64 rCal := by
    intro rCal hmem
    have hne := fun t ht => rw_callee_ne_caller rCal t hmem ht
    dsimp only [rb10, rb9]
    rw [readReg64_writeReg64_of_ne _ (hne .rsp (by simp)),
        readReg64_writeReg64_of_ne _ (hne .rdx (by simp)),
        agreeExcept_af_regs hag8, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (hne .r8 (by simp)),
        agreeExcept_af_regs hag7, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (hne .r9 (by simp)),
        agreeExcept_af_regs hag6, readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (hne .rdi (by simp))]
    dsimp only [rb5, rb4, rb3, rb2, rb1]
    rw [readReg64_writeReg64_of_ne _ (hne .rsp (by simp)),
        readReg64_writeReg64_of_ne _ (hne .rsi (by simp)),
        readReg64_writeReg64_of_ne _ (hne .rcx (by simp)),
        readReg64_writeReg64_of_ne _ (hne .r10 (by simp)),
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ (hne .rsp (by simp))]
  have hfacts :
      rb10.readReg64 .rdi = X86.__NR_read ∧
      (rb10.readReg64 .rsi).truncate 32 = (rb.readReg64 .rdi).truncate 32 ∧
      rb10.readReg64 .rdx = rb.readReg64 .rsi ∧
      rb10.readReg64 .rcx = rb.readReg64 .rdx ∧
      rb10.readReg64 .rsp = rsp4 ∧
      rb10.rflags.df = rb.rflags.df ∧
      ∀ rCal ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
        rb10.readReg64 rCal = rb.readReg64 rCal :=
    ⟨hr8_rdi, by change (rb8.readReg64 .rsi).truncate 32 = _; rw [hr8_rsi]; exact truncate32_signExtend64 _,
     rfl, hr8_rcx, rfl, hdf8, hcal10⟩
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗ X86.regsOwn rb10 ∗ X86.codeAt base slice ∗
        X86.ptsToU64 rsp3 .full 0#64 ∗ X86.retSlot rsp4 (base + 31#64))) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb10)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hfacts)

/-- Generic proof for `read(fd, buf, len)` parameterized by a sealed `read` syscall step `hsys`
    returning `n ≤ AsmCore.MAX_RW_COUNT`. -/
private theorem read_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr : BitVec 64} {cap n : Nat} {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86IoPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 48 ≤ cap)
    (hnMax : n ≤ AsmCore.MAX_RW_COUNT)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.regs.get .rax = X86.__NR_read →
      (rbSys.regs.get .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.regs.get .rsi = rb.readReg64 .rsi →
      rbSys.regs.get .rdx = rb.readReg64 .rdx →
      X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 23#64)
        (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 23#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 25#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys (BitVec.ofNat 64 n) ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr readAtomId)
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr readAtomId
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded readAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 43 := hb.1
  have hTgtRet : (base + BitVec.ofNat 64 43) + (X86.Obj.word32OfBytesLE slice 39).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x27, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [readAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [readAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_ret_def 43
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_ret_addr]
  obtain ⟨j0, j1, j2, j3, hJBs, hJW⟩ := slice_word32_take4 (slice := slice) (off := 39) (by omega)
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 31#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] :=
    codeAt_atom_noReloc_eq hreal (off := 31) (len := 4) rfl (by decide) rfl
  have hc35 : X86.codeAt base slice ⊢ X86.codeAt (base + 35#64) [0x48#8, 0x89#8, 0xc7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 35) (len := 3) rfl (by decide) rfl
  have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 38#64) [0xe9#8, j0, j1, j2, j3] := by
    have h := codeAt_atom_subslice hreal (off := 38) (len := 5) (by decide)
    have hsplit : (slice.drop 38).take 5 = (slice.drop 38).take 1 ++ (slice.drop 39).take 4 := list_take_split slice 38 1 4
    have hop : (slice.drop 38).take 1 = [0xe9#8] := by
      simpa [readAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 38) (len := 1) rfl
    rw [hsplit, hop, hJBs] at h; exact h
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
  -- Stage 1: prologue 0..26 up through `call __syscall_cp`
  have hPro := read_prologue (cfg := cfg) (pl := pl) (slice := slice) (rb := rb) hext hreal hpl
  dsimp only at hPro
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by sep_perm)
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗
        X86.ptsToUninit rsp1 8 ∗ X86.ptsToUninit rsp2 8 ∗ P) hPro)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb10 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hr10_rdi, hr10_rsi, hr10_rdx, hr10_rcx, hrsp10_eq, hdf10, hcal10⟩ => ?_
  let rbSys := sccpSyscallRegs rb10 0#64
  have hsysInst : X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 23#64)
      (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 23#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rbSys ∗ P)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 25#64⌝ ∗ X86.Reaches.afterSyscallRegsOwn rbSys (BitVec.ofNat 64 n) ∗ Q) :=
    hsys rbSys hr10_rdi hr10_rsi hr10_rdx hr10_rcx
  have hrsp43 : rsp4 + 8#64 = rsp3 := bv64_sub_add rsp 32#64 8#64
  have hCpRun := syscall_cp_generic (cfg := cfg) (pl := pl) (rb := rb10) (retVal := BitVec.ofNat 64 n)
    (retAddr := base + 31#64) (arg7 := 0#64) (qRet := .full) (qArg := .full) (P := P) (Q := Q)
    hprog hpl.syscall_cp_c_addr hpl.syscall_cp_c_def hsysInst
  rw [hrsp10_eq, hrsp43] at hCpRun
  refine X86.Reaches.bind_at (X86.Reaches.conseq (by dsimp only [X86.retSlot]; sep_perm)
    (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
      tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.retSlot rsp retAddr ∗
      X86.stackBytes rsp4 (cap - 8 - 8 - 8 - 8) ∗ X86.ptsToUninit rsp1 8 ∗ X86.ptsToUninit rsp2 8) hCpRun)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rcx' r11' : BitVec 64,
        X86.regsOwn ((X86.Reaches.afterSyscallRegs rbSys rcx' r11' (BitVec.ofNat 64 n)).writeReg64 .rsp rsp3)) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rbAfter := X86.Reaches.afterSyscallRegs rbSys rcx' r11' (BitVec.ofNat 64 n)
  let rb11 := rbAfter.writeReg64 .rsp rsp3
  -- 31: add rsp, 0x18
  have hrsp30 : rsp3 + 0x18#64 = rsp := BitVec.sub_add_cancel rsp 24#64
  let rf12 := (computeAdd .Q64 rsp3 0x18#64 false rb11.rflags.df).2
  let rb12 := (rb11.writeReg64 .rsp rsp).setRFlags rf12
  have hs11 : X86.Reaches cfg (base + 31#64)
      (X86.codeAt (base + 31#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] ∗ X86.regsOwn rb11)
      (fun pc' => ⌜pc' = base + 35#64⌝ ∗ X86.regsOwn rb12) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 31#64) (imm := 0x18#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x18#8]) (r := .rsp) (rb := rb11) (hext _) (by decide) (by decide) rfl
    have hr11 : rb11.readReg64 .rsp = rsp3 := rfl
    dsimp only at h; rw [hr11, hrsp30] at h; simpa [rb12, rf12, bv64_add_ofNat] using h
  refine step_bind hc31 hs11 (by sep_perm) ?_
  -- 35: mov rdi, rax
  have hrax12 : rb12.readReg64 .rax = BitVec.ofNat 64 n := rfl
  let rb13 := rb12.writeReg64 .rdi (BitVec.ofNat 64 n)
  refine step_bind hc35 (step_mov64_eq (cfg := cfg) (pc := base + 35#64) (pcNext := base + 38#64)
    (bs := [0x48#8, 0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (rb := rb12) (rb' := rb13)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hrax12 rfl) (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp3) (v := base + 31#64) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by rw [hr4]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp2) (v := 0#64) (cap := cap - 8 - 8)
    (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  refine join_uninit_slot (rsp := rsp1) (cap := cap - 8) (by omega) (by omega) (by rw [hr2]; sep_perm) ?_
  refine join_uninit_slot (rsp := rsp) (cap := cap) (by omega) h264 (by sep_perm) ?_
  -- 38: jmp __syscall_ret
  have hs13 : X86.Reaches cfg (base + 38#64)
      (X86.codeAt (base + 38#64) [0xe9#8, j0, j1, j2, j3] ∗ X86.regsOwn rb13)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rb13) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 38#64)
      (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
      (bs := [0xe9#8, j0, j1, j2, j3]) (rb := rb13) (hext _) (by simp) (by simp) (decode_jmpRel_5 j0 j1 j2 j3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hJW, bv64_add_ofNat, hTgtRet] at h; exact h
  refine step_bind hc38 hs13 (by sep_perm) ?_
  have hdf13 : rb13.rflags.df = false := by
    dsimp only [rb13, rb12, rf12, rb11, X86Regs.writeReg64, X86Regs.setRFlags]
    rw [computeAdd_df]
    dsimp only [rbAfter]
    rw [afterSyscallRegs_df]
    exact hdf10.trans hdf
  have hRetRun := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := BitVec.ofNat 64 n) hprog
    rb13 retAddr cap halign hdf13 (Nat.zero_le _)
  have hrsp13_eq : rb13.readReg64 .rsp = rsp := rfl
  rw [hrsp13_eq] at hRetRun
  dsimp only [syscallRetOkFnSpec] at hRetRun
  rw [readCallConvArgs_sysv6] at hRetRun
  dsimp only [] at hRetRun
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) (X86.Reaches.frame Q hRetRun)
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded syscall_retAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ Q) ∗ X86.codeAt base slice)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    have hrdi13 : rb13.readReg64 .rdi = BitVec.ofNat 64 n := rfl
    refine X86.Entails.trans (X86.sepConj_mono_left _
      (X86.pure_intro (And.intro hrdi13 (bv64_ofNat_lt_syscallErrThreshold hnMax)))) ?_
    sep_perm
  · refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun rb14 => X86.Entails.trans ?_ (X86.sepExists_intro _ rb14)
    refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb13 rb14⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun hpres14 => ?_
    have hcal13 : ∀ rCal : Reg64, rCal ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
        rb13.readReg64 rCal = rb.readReg64 rCal := by
      intro rCal hmem
      have hne := fun t ht => rw_callee_ne_caller rCal t hmem ht
      dsimp only [rb13, rb12, rb11]
      rw [readReg64_writeReg64_of_ne _ (hne .rdi (by simp)), readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (hne .rsp (by simp)),
          readReg64_writeReg64_of_ne _ (hne .rsp (by simp))]
      dsimp only [rbAfter]
      rw [afterSyscallRegs_callee _ _ _ _ rCal (hne .rax (by simp)).symm (hne .rcx (by simp)).symm (hne .r11 (by simp)).symm]
      dsimp only [rbSys]
      rw [sccpSyscallRegs_callee _ _ rCal hmem]
      exact hcal10 rCal hmem
    have hpres : SysvPreserved sysv6Cc rb rb14 := by
      refine sysvPreserved_of_same_calleeSaved hpres14.1 (hpres14.2.1.trans (hdf13.trans hdf.symm)) ?_ ?_ ?_ ?_ ?_ ?_
      · have h := hpres14.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .rbx = rb13.readReg64 .rbx := by injection h
        rw [h', hcal13 .rbx (by simp)]
      · have h := hpres14.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .rbp = rb13.readReg64 .rbp := by injection h
        rw [h', hcal13 .rbp (by simp)]
      · have h := hpres14.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .r12 = rb13.readReg64 .r12 := by injection h
        rw [h', hcal13 .r12 (by simp)]
      · have h := hpres14.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .r13 = rb13.readReg64 .r13 := by injection h
        rw [h', hcal13 .r13 (by simp)]
      · have h := hpres14.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .r14 = rb13.readReg64 .r14 := by injection h
        rw [h', hcal13 .r14 (by simp)]
      · have h := hpres14.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h' : rb14.readReg64 .r15 = rb13.readReg64 .r15 := by injection h
        rw [h', hcal13 .r15 (by simp)]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_intro hpres)) ?_
    dsimp only [rsp]; sep_perm

/-- `read(0, buf, bufLen)` reads up to `bufLen` bytes from `stdinOwn rem` into an uninitialized
    buffer and returns `n = min bufLen rem.length`. -/
theorem read_stdin_uninit_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {buf : BitVec 64} {bufLen : Nat} {rem : List (BitVec 8)}
    (hpl : MuslRustX86IoPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr readAtomId)
      (ioCodeBundle pl) (readStdinUninitFnSpec buf bufLen rem) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [readStdinUninitFnSpec, ioCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 0#32 ∧ rb.readReg64 .rsi = buf ∧
        (rb.readReg64 .rdx).toNat = bufLen ∧ bufLen ≤ AsmCore.MAX_RW_COUNT ∧
        buf.toNat + bufLen ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hfd, hptr, hcnt, hmax, hva⟩ => ?_
  let n := Nat.min bufLen rem.length
  have hnLen : (rem.take bufLen).length = n := List.length_take
  have htakeEq : rem.take bufLen = rem.take n := by
    by_cases hle : bufLen ≤ rem.length
    · simp [n, Nat.min_eq_left hle]
    · have hgt : rem.length ≤ bufLen := Nat.le_of_not_le hle
      rw [List.take_of_length_le hgt, show n = rem.length from Nat.min_eq_right hgt,
          List.take_of_length_le (Nat.le_refl _)]
  have hRun := read_generic (cfg := pureMemCfg onExit oom onFault) (pl := pl) (rb := rb)
    (retAddr := retAddr) (cap := cap) (n := n)
    (P := X86.ptsToUninit buf bufLen ∗ X86.stdinOwn rem)
    (Q := X86.ptsTo buf .full (rem.take n) ∗
      X86.ptsToUninit (buf + BitVec.ofNat 64 n) (bufLen - n) ∗ X86.stdinOwn (rem.drop n))
    rfl hpl halign hdf hcap (Nat.le_trans (Nat.min_le_left _ _) hmax)
    (fun rbSys hnr hfd' hrsi hrdx => by
      have h := X86.Reaches.step_syscall_read_stdin_uninit (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys) (bufLen := bufLen) (rem := rem)
        hnr (hfd'.trans hfd) (by rw [hrdx]; exact hcnt) hmax (by rw [hrsi, hptr]; exact hva)
      dsimp only at h
      rw [hrsi, hptr, hnLen, htakeEq] at h
      simpa [pureMemCfg, bv64_add_ofNat] using h)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToUninit buf bufLen ∗ X86.stdinOwn rem) ∗
        (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hRun

/-- Clamped `read(0, buf, count)` reading `chunk := rem.take (min bufLen AsmCore.MAX_RW_COUNT)`
    bytes from `stdinOwn rem` into an uninitialized buffer for arbitrary `count : BitVec 64`
    (`bufLen = count.toNat`), handling both `rem ≠ []` and `rem = []` uniformly. -/
theorem read_stdin_uninit_clamped_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {buf : BitVec 64} {bufLen : Nat} {rem : List (BitVec 8)}
    (hpl : MuslRustX86IoPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr readAtomId)
      (ioCodeBundle pl) (readStdinUninitClampedFnSpec buf bufLen rem) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [readStdinUninitClampedFnSpec, ioCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 0#32 ∧ rb.readReg64 .rsi = buf ∧
        (rb.readReg64 .rdx).toNat = bufLen ∧
        (bufLen = 0 → buf.toNat ≤ X86_USER_VA_LIMIT.toNat)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hfd, hptr, hcnt, hzero⟩ => ?_
  let chunk := rem.take (min bufLen AsmCore.MAX_RW_COUNT)
  have hlenMax : chunk.length ≤ AsmCore.MAX_RW_COUNT := by
    simp only [chunk, List.length_take]; omega
  have hRun := read_generic (cfg := pureMemCfg onExit oom onFault) (pl := pl) (rb := rb)
    (retAddr := retAddr) (cap := cap) (n := chunk.length)
    (P := X86.ptsToUninit buf bufLen ∗ X86.stdinOwn rem)
    (Q := X86.ptsTo buf .full chunk ∗
      X86.ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length) ∗
      X86.stdinOwn (rem.drop chunk.length))
    rfl hpl halign hdf hcap hlenMax
    (fun rbSys hnr hfd' hrsi hrdx => by
      have h := X86.Reaches.step_syscall_read_stdin_uninit_clamped
        (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys) (bufLen := bufLen) (rem := rem)
        hnr (hfd'.trans hfd) (by rw [hrdx]; exact hcnt) (by rw [hrsi, hptr]; exact hzero)
      dsimp only at h
      rw [hrsi, hptr] at h
      simpa [pureMemCfg, bv64_add_ofNat, chunk] using h)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsToUninit buf bufLen ∗ X86.stdinOwn rem) ∗
        (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hRun

/-- `read(0, buf, oldBs.length)` overwrites the leading `n = min oldBs.length rem.length` bytes
    of an initialized buffer from `stdinOwn rem` and returns `n`. -/
theorem read_stdin_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {buf : BitVec 64} {oldBs rem : List (BitVec 8)}
    (hpl : MuslRustX86IoPlacement pl) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr readAtomId)
      (ioCodeBundle pl) (readStdinFnSpec buf oldBs rem) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [readStdinFnSpec, ioCodeBundle] at hcap ⊢
  rw [readCallConvArgs_sysv6]; dsimp only []
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 0#32 ∧ rb.readReg64 .rsi = buf ∧
        (rb.readReg64 .rdx).toNat = oldBs.length ∧ oldBs.length ≤ AsmCore.MAX_RW_COUNT ∧
        buf.toNat + oldBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hfd, hptr, hcnt, hmax, hva⟩ => ?_
  let n := Nat.min oldBs.length rem.length
  have hnLen : (rem.take oldBs.length).length = n := List.length_take
  have htakeEq : rem.take oldBs.length = rem.take n := by
    by_cases hle : oldBs.length ≤ rem.length
    · simp [n, Nat.min_eq_left hle]
    · have hgt : rem.length ≤ oldBs.length := Nat.le_of_not_le hle
      rw [List.take_of_length_le hgt, show n = rem.length from Nat.min_eq_right hgt,
          List.take_of_length_le (Nat.le_refl _)]
  have hRun := read_generic (cfg := pureMemCfg onExit oom onFault) (pl := pl) (rb := rb)
    (retAddr := retAddr) (cap := cap) (n := n)
    (P := X86.ptsTo buf .full oldBs ∗ X86.stdinOwn rem)
    (Q := X86.ptsTo buf .full (rem.take n ++ oldBs.drop n) ∗ X86.stdinOwn (rem.drop n))
    rfl hpl halign hdf hcap (Nat.le_trans (Nat.min_le_left _ _) hmax)
    (fun rbSys hnr hfd' hrsi hrdx => by
      have h := X86.Reaches.step_syscall_read_stdin (onExit := onExit) (oom := oom) (onFault := onFault)
        (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys) (oldBs := oldBs) (rem := rem)
        hnr (hfd'.trans hfd) (by rw [hrdx, hcnt]; exact Nat.le_refl _) (by rw [hrdx, hcnt]; exact hmax)
        (by rw [hrsi, hptr, hrdx, hcnt]; exact hva)
      dsimp only at h
      rw [hrsi, hptr, hrdx, hcnt, hnLen, htakeEq] at h
      simpa [pureMemCfg, bv64_add_ofNat] using h)
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsTo buf .full oldBs ∗ X86.stdinOwn rem) ∗
        (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) hRun

/-! ## 4. Top-Level `MuslRustX86Iface` Constructor -/

private theorem fnSpecAt_weaken_ctx {cfg : RunCfg} {addr : BitVec 64} {ctx1 ctx2 Drop : X86.SepProp}
    {fs : FnSpec} (hdrop : ctx2 ⊢ ctx1 ∗ Drop) (h : FnSpecAt cfg addr ctx1 fs) :
    FnSpecAt cfg addr ctx2 fs := by
  intro rb retAddr cap halign hdf hcap
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hdrop) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((ctx1 ∗ tlsRes fs.tls ∗ x86V4Arch.ditInv fs.lm ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fs.spec.pre (readCallConvArgs fs.cc rb)) ∗ Drop)) ?_
  exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) (h rb retAddr cap halign hdf hcap)

/-- Constructs the existential `MuslRustX86Iface` contract bundle from the verified Rust-sysroot
    musl atoms under `ioPl`, `exitPl`, and `rtPl`. -/
theorem muslRustX86Iface_of_atoms {pl : LinkPlacement}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop}
    (ioPl : MuslRustX86IoPlacement pl)
    (exitPl : MuslRustX86ExitPlacement pl)
    (rtPl : MuslRustX86RuntimePlacement pl) :
    MuslRustX86Iface pl (muslRustX86IfaceCode pl) onExit oom onFault where
  write_stdout buf q bufBs oldOut := by
    rw [ioPl.write_addr]
    exact fnSpecAt_weaken_ctx (by unfold muslRustX86IfaceCode; sep_perm) (write_stdout_fnSpecAt ioPl)
  write_stderr buf q bufBs oldErr := by
    rw [ioPl.write_addr]
    exact fnSpecAt_weaken_ctx (by unfold muslRustX86IfaceCode; sep_perm) (write_stderr_fnSpecAt ioPl)
  read_stdin_uninit buf bufLen rem := by
    rw [ioPl.read_addr]
    exact fnSpecAt_weaken_ctx (by unfold muslRustX86IfaceCode; sep_perm) (read_stdin_uninit_fnSpecAt ioPl)
  read_stdin buf oldBs rem := by
    rw [ioPl.read_addr]
    exact fnSpecAt_weaken_ctx (by unfold muslRustX86IfaceCode; sep_perm) (read_stdin_fnSpecAt ioPl)
  errno_location tp := by
    rw [ioPl.errno_loc_pub_addr]
    exact fnSpecAt_weaken_ctx (by unfold muslRustX86IfaceCode ioCodeBundle; sep_perm)
      (errno_location_fnSpecAt rfl)
  syscall_ret tp r := by
    rw [ioPl.syscall_ret_addr]
    exact fnSpecAt_weaken_ctx (by unfold muslRustX86IfaceCode ioCodeBundle; sep_perm)
      (syscall_ret_fnSpecAt rfl ioPl.errno_loc_addr ioPl.errno_loc_def)
  lock_noop := by
    rw [rtPl.lock_addr]
    exact fnSpecAt_weaken_ctx (by unfold muslRustX86IfaceCode; sep_perm)
      (lock_noop_fnSpecAt rfl rtPl.libc_def)
  unlock_noop l q v := by
    rw [rtPl.unlock_addr]
    exact fnSpecAt_weaken_ctx (by unfold muslRustX86IfaceCode; sep_perm)
      (unlock_noop_fnSpecAt rfl)
  exit_exit_terminates := by
    rw [exitPl.exit_exit_addr]
    intro rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit
    refine X86.Reaches.mono_pre (by
        unfold muslRustX86IfaceCode exitCodeBundle
        sep_perm :
        _ ⊢ ((CodeAtomLoaded exitAtom pl ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗ _)) ?_
    exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _)
      (exit_exit_terminates rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit)
  exit_terminates := by
    rw [exitPl.exit_addr]
    intro rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit
    refine X86.Reaches.mono_pre (by
        unfold muslRustX86IfaceCode
        sep_perm :
        _ ⊢ ((exitCodeBundle pl ∗ X86.regsOwn rb ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗ _)) ?_
    exact X86.Reaches.mono_pre (X86.sepConj_elim_left _ _)
      (exit_terminates exitPl rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit)

end VerifiedLibraries.MuslRustX86

end
