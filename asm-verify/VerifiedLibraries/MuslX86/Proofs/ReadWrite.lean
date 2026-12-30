/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.Spec
public import VerifiedLibraries.MuslX86.Proofs.Exit
public import VerifiedLibraries.MuslX86.Proofs.SyscallCp
public import VerifiedLibraries.MuslX86.Proofs.Write
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Leaves

/-!
# Musl x86-64 `read` & `MuslX86Iface` Proofs (`VerifiedLibraries.MuslX86.Proofs.ReadWrite`)

Proves `FnSpecAt` contracts for stock x86-64 musl `read(0, buf, len)` (both uninitialized and
initialized buffer variants) via `readAtom` → `__syscall_cp` → `__syscall_ret`, and assembles
`muslX86Iface_of_atoms : MuslX86Iface`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

private theorem codeAt_atom_noReloc_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} (hreal : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

/-- Generic stepping proof for `readAtom` (`read(fd, buf, cnt)`) parameterized by the
    underlying `__NR_read` syscall step (`uninit`, initialized, or EOF). -/
private theorem read_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr retVal : BitVec 64} {cap : Nat} {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslX86IoPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 64 ≤ cap)
    (hretOk : retVal < 0xfffffffffffff001#64)
    (hsys : ∀ rbSys : X86Regs,
      rbSys.regs.get .rax = X86.__NR_read →
      (rbSys.regs.get .rdi).truncate 32 = (rb.readReg64 .rdi).truncate 32 →
      rbSys.regs.get .rsi = rb.readReg64 .rsi →
      rbSys.regs.get .rdx = rb.readReg64 .rdx →
      X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 29#64)
        (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 29#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 31#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys retVal ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr readAtomId)
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rb' ∧ readCallConvRets sysv6Cc rb' = [.int .w64 retVal]⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr readAtom.id
  let rsp := rb.readReg64 .rsp
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have h51 : slice.length = 51 := hb.1
  have hTgtCp : (base + BitVec.ofNat 64 38) + (X86.Obj.word32OfBytesLE slice 34).signExtend 64 =
      pl.atomAddr syscall_cpAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x22, kind := .plt32, target := .sym "__syscall_cp" false, addend := -4 })
      (by simp [readAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [readAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_cp_def 38
    simpa [base, LinkPlacement.targetBase, hpl.syscall_cp_addr] using h
  have hTgtRet : (base + BitVec.ofNat 64 51) + (X86.Obj.word32OfBytesLE slice 47).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x2f, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [readAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [readAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_ret_def 51
    simpa [base, LinkPlacement.targetBase, hpl.syscall_ret_addr] using h
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 34) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 47) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x83#8, 0xec#8, 0x10#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 4) (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0x48#8, 0x89#8, 0xd1#8] :=
    codeAt_atom_noReloc_eq hreal (off := 8) (len := 3) (by decide) (by decide) (by decide)
  have hc11 : X86.codeAt base slice ⊢ X86.codeAt (base + 11#64) [0x48#8, 0x89#8, 0xf2#8] :=
    codeAt_atom_noReloc_eq hreal (off := 11) (len := 3) (by decide) (by decide) (by decide)
  have hc14 : X86.codeAt base slice ⊢ X86.codeAt (base + 14#64) [0x48#8, 0x63#8, 0xf7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 14) (len := 3) (by decide) (by decide) (by decide)
  have hc17 : X86.codeAt base slice ⊢ X86.codeAt (base + 17#64)
      [0x48#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 17) (len := 8) (by decide) (by decide) (by decide)
  have hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 25#64) [0x31#8, 0xff#8] :=
    codeAt_atom_noReloc_eq hreal (off := 25) (len := 2) (by decide) (by decide) (by decide)
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0x45#8, 0x31#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 27) (len := 3) (by decide) (by decide) (by decide)
  have hc30 : X86.codeAt base slice ⊢ X86.codeAt (base + 30#64) [0x45#8, 0x31#8, 0xc9#8] :=
    codeAt_atom_noReloc_eq hreal (off := 30) (len := 3) (by decide) (by decide) (by decide)
  have hc33 : X86.codeAt base slice ⊢ X86.codeAt (base + 33#64) [0xe8#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 33) (len := 5) (by decide)
    have hsplit : (slice.drop 33).take 5 = (slice.drop 33).take 1 ++ (slice.drop 34).take 4 := list_take_split slice 33 1 4
    have hop : (slice.drop 33).take 1 = [0xe8#8] := by
      simpa [readAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 33) (len := 1) (by decide)
    rw [hsplit, hop, hABs] at h; simpa [base] using h
  have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 38#64) [0x48#8, 0x89#8, 0xc7#8] :=
    codeAt_atom_noReloc_eq hreal (off := 38) (len := 3) (by decide) (by decide) (by decide)
  have hc41 : X86.codeAt base slice ⊢ X86.codeAt (base + 41#64) [0x48#8, 0x83#8, 0xc4#8, 0x10#8] :=
    codeAt_atom_noReloc_eq hreal (off := 41) (len := 4) (by decide) (by decide) (by decide)
  have hc45 : X86.codeAt base slice ⊢ X86.codeAt (base + 45#64) [0x5d#8] :=
    codeAt_atom_noReloc_eq hreal (off := 45) (len := 1) (by decide) (by decide) (by decide)
  have hc46 : X86.codeAt base slice ⊢ X86.codeAt (base + 46#64) [0xe9#8, b0, b1, b2, b3] := by
    have h := codeAt_atom_subslice hreal (off := 46) (len := 5) (by decide)
    have hsplit : (slice.drop 46).take 5 = (slice.drop 46).take 1 ++ (slice.drop 47).take 4 := list_take_split slice 46 1 4
    have hop : (slice.drop 46).take 1 = [0xe9#8] := by
      simpa [readAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 46) (len := 1) (by decide)
    rw [hsplit, hop, hBBs] at h; simpa [base] using h
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  let rsp4 := rsp - 32#64
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_cap fun h264 => ?_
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
  -- 0: push rbp; 1: mov rbp, rsp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp rsp1
  refine step_bind hc1 (step_mov64_eq (cfg := cfg) (pc := base + 1#64) (pcNext := base + 4#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 4: sub rsp, 0x10
  let rb3 := (rb2.writeReg64 .rsp rsp3).setRFlags (computeSub .Q64 rsp1 0x10#64 false rb2.rflags.df).2
  have hsub16 : rsp1 - 0x10#64 = rsp3 := by
    apply BitVec.eq_of_toNat_eq; simp only [rsp1, rsp3, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hs4 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x48#8, 0x83#8, 0xec#8, 0x10#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 4#64) (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8])
      (imm := 0x10#64) (r := .rsp) (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    have hr : rb2.readReg64 .rsp = rsp1 := rfl
    rw [hr, hsub16] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc4 hs4 (by sep_perm) ?_
  -- 8: mov rcx, rdx; 11: mov rdx, rsi
  let rb4 := rb3.writeReg64 .rcx (rb.readReg64 .rdx)
  refine step_bind hc8 (step_mov64_eq (cfg := cfg) (pc := base + 8#64) (pcNext := base + 11#64)
    (bs := [0x48#8, 0x89#8, 0xd1#8]) (dst := .rcx) (src := .rdx) (rb := rb3) (rb' := rb4)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rdx (rb.readReg64 .rsi)
  refine step_bind hc11 (step_mov64_eq (cfg := cfg) (pc := base + 11#64) (pcNext := base + 14#64)
    (bs := [0x48#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .rsi) (rb := rb4) (rb' := rb5)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 14: movsxd rsi, edi
  let fdExt := ((rb.readReg64 .rdi).truncate 32).signExtend 64
  let rb6 := rb5.writeReg64 .rsi fdExt
  have hs14 : X86.Reaches cfg (base + 14#64)
      (X86.codeAt (base + 14#64) [0x48#8, 0x63#8, 0xf7#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 17#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 14#64) (bs := [0x48#8, 0x63#8, 0xf7#8])
      (dst := .rsi) (src := .rdi) (rb := rb5) (hext _) (by decide) (by decide) (by decide)
    have hr : rb5.readReg64 .rdi = rb.readReg64 .rdi := rfl
    rw [hr] at h; simpa [rb6, fdExt, bv64_add_ofNat] using h
  refine step_bind hc14 hs14 (by sep_perm) ?_
  -- 17: mov qword [rsp], 0
  have hs17 : X86.Reaches cfg (base + 17#64)
      (X86.codeAt (base + 17#64) [0x48#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb6 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 25#64⌝ ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 rsp3 .full 0#64) := by
    have h := step_mov_mem64_imm_uninit (cfg := cfg) (pc := base + 17#64) (disp := 0#64) (imm := 0#64)
      (bs := [0x48#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rsp)
      (rb := rb6) (hext _) (by decide) (by decide) (by decide)
    have haddr : rb6.readReg64 .rsp + 0#64 = rsp3 := by
      change rsp3 + 0#64 = rsp3; exact BitVec.add_zero _
    dsimp only at h; rw [haddr] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc17 hs17 (by sep_perm) ?_
  -- 25: xor edi, edi; 27: xor r8d, r8d; 30: xor r9d, r9d
  let rb7Base := (rb6.writeReg64 .rdi 0#64).setRFlags (computeLogicFlags .D32 0#64 rb6.rflags.df).1
  refine step_bind_exists_pure hc25 (show X86.Reaches cfg (base + 25#64)
      (X86.codeAt (base + 25#64) [0x31#8, 0xff#8] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 27#64⌝ ∗
        ∃ₛ rb7 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb7Base rb7⌝ ∗ X86.regsOwn rb7) by
    have h := step_xor_reg32_self (cfg := cfg) (pc := base + 25#64) (bs := [0x31#8, 0xff#8])
      (r := .rdi) (rb := rb6) (hext _) (by decide) (by decide) (by decide)
    simpa [rb7Base, bv64_add_ofNat] using h) (by sep_perm) fun rb7 hag7 => ?_
  let rb8Base := (rb7.writeReg64 .r8 0#64).setRFlags (computeLogicFlags .D32 0#64 rb7.rflags.df).1
  refine step_bind_exists_pure hc27 (show X86.Reaches cfg (base + 27#64)
      (X86.codeAt (base + 27#64) [0x45#8, 0x31#8, 0xc0#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 30#64⌝ ∗
        ∃ₛ rb8 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb8Base rb8⌝ ∗ X86.regsOwn rb8) by
    have h := step_xor_reg32_self (cfg := cfg) (pc := base + 27#64) (bs := [0x45#8, 0x31#8, 0xc0#8])
      (r := .r8) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
    simpa [rb8Base, bv64_add_ofNat] using h) (by sep_perm) fun rb8 hag8 => ?_
  let rb9Base := (rb8.writeReg64 .r9 0#64).setRFlags (computeLogicFlags .D32 0#64 rb8.rflags.df).1
  refine step_bind_exists_pure hc30 (show X86.Reaches cfg (base + 30#64)
      (X86.codeAt (base + 30#64) [0x45#8, 0x31#8, 0xc9#8] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 33#64⌝ ∗
        ∃ₛ rb9 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb9Base rb9⌝ ∗ X86.regsOwn rb9) by
    have h := step_xor_reg32_self (cfg := cfg) (pc := base + 30#64) (bs := [0x45#8, 0x31#8, 0xc9#8])
      (r := .r9) (rb := rb8) (hext _) (by decide) (by decide) (by decide)
    simpa [rb9Base, bv64_add_ofNat] using h) (by sep_perm) fun rb9 hag9 => ?_
  have hrsp9 : rb9.readReg64 .rsp = rsp3 := by
    rw [agreeExcept_af_regs hag9 .rsp]; change rb8.readReg64 .rsp = rsp3
    rw [agreeExcept_af_regs hag8 .rsp]; change rb7.readReg64 .rsp = rsp3
    rw [agreeExcept_af_regs hag7 .rsp]; rfl
  have hrdi9 : rb9.readReg64 .rdi = 0#64 := by
    rw [agreeExcept_af_regs hag9 .rdi]; change rb8.readReg64 .rdi = 0#64
    rw [agreeExcept_af_regs hag8 .rdi]; change rb7.readReg64 .rdi = 0#64
    rw [agreeExcept_af_regs hag7 .rdi]; rfl
  have hrsi9 : rb9.readReg64 .rsi = fdExt := by
    rw [agreeExcept_af_regs hag9 .rsi]; change rb8.readReg64 .rsi = fdExt
    rw [agreeExcept_af_regs hag8 .rsi]; change rb7.readReg64 .rsi = fdExt
    rw [agreeExcept_af_regs hag7 .rsi]; rfl
  have hrdx9 : rb9.readReg64 .rdx = rb.readReg64 .rsi := by
    rw [agreeExcept_af_regs hag9 .rdx]; change rb8.readReg64 .rdx = rb.readReg64 .rsi
    rw [agreeExcept_af_regs hag8 .rdx]; change rb7.readReg64 .rdx = rb.readReg64 .rsi
    rw [agreeExcept_af_regs hag7 .rdx]; rfl
  have hrcx9 : rb9.readReg64 .rcx = rb.readReg64 .rdx := by
    rw [agreeExcept_af_regs hag9 .rcx]; change rb8.readReg64 .rcx = rb.readReg64 .rdx
    rw [agreeExcept_af_regs hag8 .rcx]; change rb7.readReg64 .rcx = rb.readReg64 .rdx
    rw [agreeExcept_af_regs hag7 .rcx]; rfl
  -- 33: call __syscall_cp
  let rb10 := rb9.writeReg64 .rsp rsp4
  have hsCall : X86.Reaches cfg (base + 33#64)
      (X86.codeAt (base + 33#64) [0xe8#8, a0, a1, a2, a3] ∗ X86.regsOwn rb9 ∗ X86.ptsToUninit rsp4 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗ X86.regsOwn rb10 ∗ X86.retSlot rsp4 (base + 38#64)) := by
    have h := X86.step_call_rel (cfg := cfg) (pc := base + 33#64)
      (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
      (bs := [0xe8#8, a0, a1, a2, a3]) (rb := rb9)
      (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
    rw [hrsp9, hr4] at h
    have htgt : base + 33#64 + BitVec.ofNat 64 [0xe8#8, a0, a1, a2, a3].length +
        (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64 = pl.atomAddr syscall_cpAtomId := by
      simp only [List.length_cons, List.length_nil, hAW, bv64_add_ofNat]; exact hTgtCp
    have hret : base + 33#64 + BitVec.ofNat 64 [0xe8#8, a0, a1, a2, a3].length = base + 38#64 := by
      simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
    dsimp only at h; rw [htgt, hret] at h; simpa [rb10, X86.retSlot] using h
  refine step_bind hc33 hsCall (by sep_perm) ?_
  -- Invoke `syscall_cp_generic`
  have hCp := syscall_cp_generic (cfg := cfg) (pl := pl) (rb := rb10) (retAddr := base + 38#64)
    (arg7 := 0#64) (retVal := retVal) (cap := cap - 8 - 8 - 8 - 8) (q7 := .full) (P := P) (Q := Q)
    hprog hpl (by omega) (fun rbSys hrax hrdi hrsi hrdx _ _ _ => by
      refine hsys rbSys ?_ ?_ ?_ ?_
      · rw [hrax]; exact hrdi9
      · rw [hrdi]; change (rb9.readReg64 .rsi).truncate 32 = _; rw [hrsi9]; exact truncate32_signExtend64 _
      · rw [hrsi]; exact hrdx9
      · rw [hrdx]; exact hrcx9)
  have hrsp10 : rb10.readReg64 .rsp = rsp4 := rfl
  have hrsp10_8 : rb10.readReg64 .rsp + 8#64 = rsp3 := by rw [hrsp10]; exact bv64_sub32_add8 rsp
  rw [hrsp10_8, hrsp10] at hCp
  refine step_bind_exists_pure (X86.Entails.rfl : CodeAtomLoaded syscall_cpAtom pl ⊢ CodeAtomLoaded syscall_cpAtom pl)
    hCp (by sep_perm) fun rb11 ⟨hrax11, hpres11⟩ => ?_
  refine reclaim_pushed_slot (rsp := rsp3) (v := base + 38#64) (cap := cap - 8 - 8 - 8)
    (by omega) (by omega) (by rw [hr4]; dsimp only [X86.retSlot]; sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp2) (v := 0#64) (cap := cap - 8 - 8)
    (by omega) (by omega) (by rw [hr3]; sep_perm) ?_
  refine join_uninit_slot (rsp := rsp1) (cap := cap - 8)
    (by omega) (by omega) (by rw [hr2]; sep_perm) ?_
  -- 38: mov rdi, rax
  let rb12 := rb11.writeReg64 .rdi retVal
  refine step_bind hc38 (step_mov64_eq (cfg := cfg) (pc := base + 38#64) (pcNext := base + 41#64)
    (bs := [0x48#8, 0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (rb := rb11) (rb' := rb12)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) hrax11 rfl) (by sep_perm) ?_
  -- 41: add rsp, 0x10
  have hrsp11 : rb11.readReg64 .rsp = rsp3 := by
    have hr := hpres11.1; rw [hrsp10] at hr; rw [hr]; exact bv64_sub32_add8 rsp
  let rb13 := (rb12.writeReg64 .rsp rsp1).setRFlags (computeAdd .Q64 rsp3 0x10#64 false rb12.rflags.df).2
  have hs41 : X86.Reaches cfg (base + 41#64)
      (X86.codeAt (base + 41#64) [0x48#8, 0x83#8, 0xc4#8, 0x10#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 45#64⌝ ∗ X86.regsOwn rb13) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 41#64) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8])
      (imm := 0x10#64) (r := .rsp) (rb := rb12) (hext _) (by decide) (by decide) (by decide)
    have hr : rb12.readReg64 .rsp = rsp3 := hrsp11
    rw [hr, bv64_sub24_add16] at h; simpa [rb13, bv64_add_ofNat] using h
  refine step_bind hc41 hs41 (by sep_perm) ?_
  -- 45: pop rbp
  let rb14 := (rb13.writeReg64 .rsp (rsp1 + 8#64)).writeReg64 .rbp (rb.readReg64 .rbp)
  have hrsp_back : rsp1 + 8#64 = rsp := by dsimp only [rsp1]; rw [BitVec.sub_add_cancel]
  have hs45 : X86.Reaches cfg (base + 45#64)
      (X86.codeAt (base + 45#64) [0x5d#8] ∗ X86.regsOwn rb13 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 46#64⌝ ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbp)) := by
    have hr13 : rb13.readReg64 .rsp = rsp1 := rfl
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 45#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb13) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) (by decide)
    rw [hr13] at h; simpa [rb14, bv64_add_ofNat] using h
  refine step_bind hc45 hs45 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbp) (cap := cap)
    (by omega) h264 (by sep_perm) ?_
  -- 46: jmp __syscall_ret
  have hs46 : X86.Reaches cfg (base + 46#64)
      (X86.codeAt (base + 46#64) [0xe9#8, b0, b1, b2, b3] ∗ X86.regsOwn rb14)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗ X86.regsOwn rb14) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base + 46#64) (rb := rb14)
      (hext _) (by simp) (by simp) (decode_jmpRel_5 b0 b1 b2 b3)
    have htgt : base + 46#64 + BitVec.ofNat 64 [0xe9#8, b0, b1, b2, b3].length +
        (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr syscall_retAtomId := by
      simp only [List.length_cons, List.length_nil, hBW, bv64_add_ofNat]; exact hTgtRet
    rw [htgt] at h; exact h
  refine step_bind hc46 hs46 (by sep_perm) ?_
  have hrsp14 : rb14.readReg64 .rsp = rsp := by
    simp [rb14, hrsp_back, X86Regs.readReg64, X86Regs.writeReg64, RegFile.get, RegFile.set]
  have hdf14 : rb14.rflags.df = false := by
    have h11 : rb11.rflags.df = false := by
      rw [hpres11.2.1]; change rb9.rflags.df = false
      rw [agreeExcept_af_df hag9]; change rb8.rflags.df = false
      rw [agreeExcept_af_df hag8]; change rb7.rflags.df = false
      rw [agreeExcept_af_df hag7]; exact hdf
    simpa [rb14, rb13, rb12, computeAdd, X86Regs.writeReg64, X86Regs.setRFlags] using h11
  have hRetSpec := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := retVal) hprog
    rb14 retAddr cap (hrsp14 ▸ halign) hdf14 (Nat.zero_le _)
  rw [hrsp14] at hRetSpec
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) (X86.Reaches.frame Q hRetSpec)
  · dsimp only [syscallRetOkFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]
    have hargs : readCallConvArgs sysv6Cc rb14 =
        [.int .w64 retVal, .int .w64 (rb14.readReg64 .rsi), .int .w64 (rb14.readReg64 .rdx),
         .int .w64 (rb14.readReg64 .rcx), .int .w64 (rb14.readReg64 .r8), .int .w64 (rb14.readReg64 .r9)] :=
      readCallConvArgs_sysv6 rb14
    rw [hargs]; dsimp only [X86.retSlot]
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb14 ∗ X86.ptsToU64 rsp .full retAddr ∗
          X86.stackBytes rsp cap ∗ Q) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded syscall_retAtom pl ∗ X86.emp ∗ X86.emp ∗ X86.regsOwn rb14 ∗
          X86.ptsToU64 rsp .full retAddr ∗ X86.stackBytes rsp cap ∗ X86.emp) ∗ Q)) ?_
    exact X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.pure_intro ⟨rfl, hretOk⟩)))))))
  · dsimp only [syscallRetOkFnSpec]
    rw [X86.sepConj_assoc]
    refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.sepExists_mono fun rb' => ?_
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (⌜SysvPreserved sysv6Cc rb14 rb'⌝ ∗ ⌜readCallConvRets sysv6Cc rb' = [.int .w64 retVal]⌝ ∗
          (X86.regsOwn rb' ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ Q))) ?_
    refine X86.pure_sepConj_elim_left fun hpres14 => X86.pure_sepConj_elim_left fun hret' => ?_
    have hloc14 := hpres14.sysv_gprs lookup_sysv6Cc
    have hloc11 := hpres11.sysv_gprs lookup_sysv6Cc
    have hpres : SysvPreserved sysv6Cc rb rb' := by
      refine sysvPreserved_of_same_calleeSaved
        (by rw [hpres14.1, hrsp14])
        (by rw [hpres14.2.1, hdf14, hdf])
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hloc14.1]; change rb11.readReg64 .rbx = rb.readReg64 .rbx
        rw [hloc11.1]; change rb9.readReg64 .rbx = rb.readReg64 .rbx
        rw [agreeExcept_af_regs hag9 .rbx]; change rb8.readReg64 .rbx = rb.readReg64 .rbx
        rw [agreeExcept_af_regs hag8 .rbx]; change rb7.readReg64 .rbx = rb.readReg64 .rbx
        rw [agreeExcept_af_regs hag7 .rbx]; rfl
      · rw [hloc14.2.1]; rfl
      · rw [hloc14.2.2.1]; change rb11.readReg64 .r12 = rb.readReg64 .r12
        rw [hloc11.2.2.1]; change rb9.readReg64 .r12 = rb.readReg64 .r12
        rw [agreeExcept_af_regs hag9 .r12]; change rb8.readReg64 .r12 = rb.readReg64 .r12
        rw [agreeExcept_af_regs hag8 .r12]; change rb7.readReg64 .r12 = rb.readReg64 .r12
        rw [agreeExcept_af_regs hag7 .r12]; rfl
      · rw [hloc14.2.2.2.1]; change rb11.readReg64 .r13 = rb.readReg64 .r13
        rw [hloc11.2.2.2.1]; change rb9.readReg64 .r13 = rb.readReg64 .r13
        rw [agreeExcept_af_regs hag9 .r13]; change rb8.readReg64 .r13 = rb.readReg64 .r13
        rw [agreeExcept_af_regs hag8 .r13]; change rb7.readReg64 .r13 = rb.readReg64 .r13
        rw [agreeExcept_af_regs hag7 .r13]; rfl
      · rw [hloc14.2.2.2.2.1]; change rb11.readReg64 .r14 = rb.readReg64 .r14
        rw [hloc11.2.2.2.2.1]; change rb9.readReg64 .r14 = rb.readReg64 .r14
        rw [agreeExcept_af_regs hag9 .r14]; change rb8.readReg64 .r14 = rb.readReg64 .r14
        rw [agreeExcept_af_regs hag8 .r14]; change rb7.readReg64 .r14 = rb.readReg64 .r14
        rw [agreeExcept_af_regs hag7 .r14]; rfl
      · rw [hloc14.2.2.2.2.2]; change rb11.readReg64 .r15 = rb.readReg64 .r15
        rw [hloc11.2.2.2.2.2]; change rb9.readReg64 .r15 = rb.readReg64 .r15
        rw [agreeExcept_af_regs hag9 .r15]; change rb8.readReg64 .r15 = rb.readReg64 .r15
        rw [agreeExcept_af_regs hag8 .r15]; change rb7.readReg64 .r15 = rb.readReg64 .r15
        rw [agreeExcept_af_regs hag7 .r15]; rfl
    exact X86.pure_sepConj_intro_left ⟨hpres, hret'⟩ X86.Entails.rfl

/-- `read(0, buf, bufLen)` into uninitialized `ptsToUninit buf bufLen`. -/
theorem read_stdin_uninit_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslX86IoPlacement pl)
    (buf : BitVec 64) (bufLen : Nat) (rem : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr readAtomId) (ioCodeBundle pl)
      (readStdinUninitFnSpec buf bufLen rem) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [readStdinUninitFnSpec, tlsRes, ioCodeBundle]
  have hargs : readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi), .int .w64 (rb.readReg64 .rdx),
       .int .w64 (rb.readReg64 .rcx), .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] :=
    readCallConvArgs_sysv6 rb
  rw [hargs]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 0#32 ∧ rb.readReg64 .rsi = buf ∧
          (rb.readReg64 .rdx).toNat = bufLen ∧ bufLen ≤ AsmCore.MAX_RW_COUNT ∧
          buf.toNat + bufLen ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hfd, hptr, hcnt, hmax, hva⟩ => ?_
  let chunk := rem.take bufLen
  have hclen : chunk.length = Nat.min bufLen rem.length := by simp [chunk]
  have hCore := read_generic (cfg := pureMemCfg onExit oom onFault) (pl := pl) (rb := rb)
    (retAddr := retAddr) (retVal := BitVec.ofNat 64 chunk.length) (cap := cap)
    (P := X86.ptsToUninit buf bufLen ∗ X86.stdinOwn rem)
    (Q := X86.ptsTo buf .full chunk ∗
      X86.ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length) ∗
      X86.stdinOwn (rem.drop chunk.length))
    rfl hpl halign hdf hcap (ofNat64_lt_errThreshold (Nat.le_trans (hclen ▸ Nat.min_le_left _ _) hmax))
    (fun rbSys hnr hfd' hptr' hcnt' => by
      have hStep := X86.Reaches.step_syscall_read_stdin_uninit (onExit := onExit) (oom := oom)
        (onFault := onFault) (pc := pl.atomAddr syscall_cp_cAtomId + 29#64) (rb := rbSys)
        (bufLen := bufLen) (rem := rem) hnr (by rw [hfd', hfd]) (by rw [hcnt', hcnt]) hmax
        (by rw [hptr', hptr]; exact hva)
      rw [hptr', hptr] at hStep
      simpa [pureMemCfg, chunk, bv64_add_ofNat] using hStep)
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hCore
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
          CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToUninit buf bufLen ∗ X86.stdinOwn rem) ∗ _)) ?_
    exact X86.sepConj_elim_left _ _
  · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.pure_sepConj_elim_left fun ⟨hpres, hret⟩ => ?_
    refine X86.pure_sepConj_intro_left hpres ?_
    have htake : rem.take (Nat.min bufLen rem.length) = chunk := by
      dsimp only [chunk, Nat.min]
      by_cases hle : bufLen ≤ rem.length
      · rw [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle), List.take_length,
          List.take_of_length_le (Nat.le_of_not_le hle)]
    rw [hclen] at hret
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.ptsTo buf .full chunk ∗
            X86.ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length) ∗
            X86.stdinOwn (rem.drop chunk.length)))) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    rw [htake, hclen]
    exact X86.pure_sepConj_intro_left hret X86.Entails.rfl

/-- `read(0, buf, oldBs.length)` into initialized `ptsTo buf .full oldBs`. -/
theorem read_stdin_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslX86IoPlacement pl)
    (buf : BitVec 64) (oldBs rem : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr readAtomId) (ioCodeBundle pl)
      (readStdinFnSpec buf oldBs rem) := by
  intro rb retAddr cap halign hdf hcap
  dsimp only [readStdinFnSpec, tlsRes, ioCodeBundle]
  have hargs : readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi), .int .w64 (rb.readReg64 .rdx),
       .int .w64 (rb.readReg64 .rcx), .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] :=
    readCallConvArgs_sysv6 rb
  rw [hargs]; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜(rb.readReg64 .rdi).truncate 32 = 0#32 ∧ rb.readReg64 .rsi = buf ∧
          (rb.readReg64 .rdx).toNat = oldBs.length ∧ oldBs.length ≤ AsmCore.MAX_RW_COUNT ∧
          buf.toNat + oldBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hfd, hptr, hcnt, hmax, hva⟩ => ?_
  let chunk := rem.take oldBs.length
  have hclen : chunk.length = Nat.min oldBs.length rem.length := by simp [chunk]
  have hCore := read_generic (cfg := pureMemCfg onExit oom onFault) (pl := pl) (rb := rb)
    (retAddr := retAddr) (retVal := BitVec.ofNat 64 chunk.length) (cap := cap)
    (P := X86.ptsTo buf .full oldBs ∗ X86.stdinOwn rem)
    (Q := X86.ptsTo buf .full (chunk ++ oldBs.drop chunk.length) ∗
      X86.stdinOwn (rem.drop chunk.length))
    rfl hpl halign hdf hcap (ofNat64_lt_errThreshold (Nat.le_trans (hclen ▸ Nat.min_le_left _ _) hmax))
    (fun rbSys hnr hfd' hptr' hcnt' => by
      have hStep := X86.Reaches.step_syscall_read_stdin (onExit := onExit) (oom := oom)
        (onFault := onFault) (pc := pl.atomAddr syscall_cp_cAtomId + 29#64) (rb := rbSys)
        (oldBs := oldBs) (rem := rem) hnr (by rw [hfd', hfd]) (by rw [hcnt', hcnt]; exact Nat.le_refl _)
        (by rw [hcnt', hcnt]; exact hmax) (by rw [hptr', hptr, hcnt', hcnt]; exact hva)
      rw [hptr', hptr, hcnt', hcnt] at hStep
      simpa [pureMemCfg, chunk, bv64_add_ofNat] using hStep)
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hCore
  · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
          CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsTo buf .full oldBs ∗ X86.stdinOwn rem) ∗ _)) ?_
    exact X86.sepConj_elim_left _ _
  · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.pure_sepConj_elim_left fun ⟨hpres, hret⟩ => ?_
    refine X86.pure_sepConj_intro_left hpres ?_
    have htake : rem.take (Nat.min oldBs.length rem.length) = chunk := by
      dsimp only [chunk, Nat.min]
      by_cases hle : oldBs.length ≤ rem.length
      · rw [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle), List.take_length,
          List.take_of_length_le (Nat.le_of_not_le hle)]
    rw [hclen] at hret
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.ptsTo buf .full (chunk ++ oldBs.drop chunk.length) ∗
            X86.stdinOwn (rem.drop chunk.length)))) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    rw [htake, hclen]
    exact X86.pure_sepConj_intro_left hret X86.Entails.rfl

/-- Combined persistent code bundle for `MuslX86Iface` (`read`, `write`, `_Exit`, `exit`). -/
@[expose] def muslX86IfaceCode (pl : LinkPlacement) : X86.SepProp :=
  ioCodeBundle pl ∗ exitCodeBundle pl

instance sepPersistent_muslX86IfaceCode (pl : LinkPlacement) :
    X86.SepPersistent (muslX86IfaceCode pl) := by
  unfold muslX86IfaceCode; infer_instance

/-- Assemble the canonical `MuslX86Iface` bundle from loaded musl x86-64 atoms. -/
theorem muslX86Iface_of_atoms {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hio : MuslX86IoPlacement pl) (hex : MuslX86ExitPlacement pl) :
    MuslX86Iface pl (muslX86IfaceCode pl) onExit oom onFault where
  write_stdout buf q bufBs oldOut := by
    rw [hio.write_addr]
    exact FnSpecAt.mono_ctx (X86.sepConj_elim_left _ _) (write_stdout_fnSpecAt hio buf q bufBs oldOut)
  write_stderr buf q bufBs oldErr := by
    rw [hio.write_addr]
    exact FnSpecAt.mono_ctx (X86.sepConj_elim_left _ _) (write_stderr_fnSpecAt hio buf q bufBs oldErr)
  read_stdin_uninit buf bufLen rem := by
    rw [hio.read_addr]
    exact FnSpecAt.mono_ctx (X86.sepConj_elim_left _ _) (read_stdin_uninit_fnSpecAt hio buf bufLen rem)
  read_stdin buf oldBs rem := by
    rw [hio.read_addr]
    exact FnSpecAt.mono_ctx (X86.sepConj_elim_left _ _) (read_stdin_fnSpecAt hio buf oldBs rem)
  exit_exit_terminates := by
    intro rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit
    rw [hex.exit_exit_addr]
    refine X86.Reaches.mono_pre ?_ (exit_exit_terminates (pl := pl) rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit)
    dsimp only [muslX86IfaceCode, exitCodeBundle]
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((CodeAtomLoaded exit_exitAtom pl ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗
          X86.fsOwn qFs entries) ∗ _)) ?_
    exact X86.sepConj_elim_left _ _
  exit_terminates := by
    intro rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit
    rw [hex.exit_addr]
    refine X86.Reaches.mono_pre ?_ (exit_terminates (pl := pl) hex rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit)
    dsimp only [muslX86IfaceCode]
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((exitCodeBundle pl ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗
          X86.fsOwn qFs entries) ∗ _)) ?_
    exact X86.sepConj_elim_left _ _

end VerifiedLibraries.MuslX86

end
