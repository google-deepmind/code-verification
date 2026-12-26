/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl Syscall Dispatch (`VerifiedLibraries.MuslRustX86.Proofs.SyscallCp`)

Proves generic single-syscall continuation rules for musl's x86-64 cancellation-point wrappers:
1. `sccp` / `__syscall_cp_c` (`syscall_cp_cAtom`, 26 bytes, zero stack frame): shuffles the 7 C
   arguments `(nr=rdi, a1=rsi, a2=rdx, a3=rcx, a4=r8, a5=r9, a6=[rsp+8])` into the Linux x86-64
   syscall register convention `(rax=nr, rdi=a1, rsi=a2, rdx=a3, r10=a4, r8=a5, r9=a6)`, executes
   `syscall` at `base + 23`, and returns via `retq` at `base + 25`;
2. `__syscall_cp` (`syscall_cpAtom`, 5 bytes): tail-jumps to `__syscall_cp_c` (`sccp`).

Any syscall wrapper (`read`, `write`, `writev`, `mmap`, `munmap`, `mremap`, `mprotect`,
`madvise`, `ioctl`, `fcntl`, `poll`, `ppoll`, `rt_sigaction`, `rt_sigprocmask`, `clock_gettime`,
`getrandom`, `sched_getaffinity`, ...) instantiates `syscall_cp_generic` with its specific
sealed `Reaches.step_syscall_*` rule.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-- Register state immediately before the `syscall` instruction inside `sccp` (`syscall_cp_cAtom`),
    after shuffling `(rdi, rsi, rdx, rcx, r8, r9, arg7)` into `(rax, rdi, rsi, rdx, r10, r8, r9)`. -/
@[expose] def sccpSyscallRegs (rb : X86Regs) (arg7 : BitVec 64) : X86Regs :=
  let r1 := rb.writeReg64 .rax (rb.readReg64 .rdi)
  let r2 := r1.writeReg64 .r10 (rb.readReg64 .r8)
  let r3 := r2.writeReg64 .rdi (rb.readReg64 .rsi)
  let r4 := r3.writeReg64 .r8 (rb.readReg64 .r9)
  let r5 := r4.writeReg64 .rsi (rb.readReg64 .rdx)
  let r6 := r5.writeReg64 .r9 arg7
  r6.writeReg64 .rdx (rb.readReg64 .rcx)

theorem sccpSyscallRegs_rax (rb : X86Regs) (arg7 : BitVec 64) :
    (sccpSyscallRegs rb arg7).readReg64 .rax = rb.readReg64 .rdi := rfl
theorem sccpSyscallRegs_rdi (rb : X86Regs) (arg7 : BitVec 64) :
    (sccpSyscallRegs rb arg7).readReg64 .rdi = rb.readReg64 .rsi := rfl
theorem sccpSyscallRegs_rsi (rb : X86Regs) (arg7 : BitVec 64) :
    (sccpSyscallRegs rb arg7).readReg64 .rsi = rb.readReg64 .rdx := rfl
theorem sccpSyscallRegs_rdx (rb : X86Regs) (arg7 : BitVec 64) :
    (sccpSyscallRegs rb arg7).readReg64 .rdx = rb.readReg64 .rcx := rfl
theorem sccpSyscallRegs_r10 (rb : X86Regs) (arg7 : BitVec 64) :
    (sccpSyscallRegs rb arg7).readReg64 .r10 = rb.readReg64 .r8 := rfl
theorem sccpSyscallRegs_r8 (rb : X86Regs) (arg7 : BitVec 64) :
    (sccpSyscallRegs rb arg7).readReg64 .r8 = rb.readReg64 .r9 := rfl
theorem sccpSyscallRegs_r9 (rb : X86Regs) (arg7 : BitVec 64) :
    (sccpSyscallRegs rb arg7).readReg64 .r9 = arg7 := rfl
theorem sccpSyscallRegs_rsp (rb : X86Regs) (arg7 : BitVec 64) :
    (sccpSyscallRegs rb arg7).readReg64 .rsp = rb.readReg64 .rsp := rfl

/-- Generic execution theorem for `sccp` (`syscall_cp_cAtom`) parameterized by any `syscall` step
    `hsys` starting at `pl.atomAddr syscall_cp_cAtomId + 23#64`. -/
theorem syscall_cp_c_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr arg7 retVal : BitVec 64} {qRet qArg : Dfrac}
    {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hsys : X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 23#64)
      (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 23#64) X86.Reaches.syscallBytes ∗
        X86.regsOwn (sccpSyscallRegs rb arg7) ∗ P)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 25#64⌝ ∗
        X86.Reaches.afterSyscallRegsOwn (sccpSyscallRegs rb arg7) retVal ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId)
      (CodeAtomLoaded syscall_cp_cAtom pl ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (rb.readReg64 .rsp) qRet retAddr ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) qArg arg7 ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        (∃ₛ rcx' r11' : BitVec 64,
          X86.regsOwn ((X86.Reaches.afterSyscallRegs (sccpSyscallRegs rb arg7) rcx' r11' retVal).writeReg64
            .rsp (rb.readReg64 .rsp + 8#64))) ∗
        X86.ptsToU64 (rb.readReg64 .rsp) qRet retAddr ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) qArg arg7 ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr syscall_cp_cAtomId
  let rsp := rb.readReg64 .rsp
  have hcodeAll : CodeAtomLoaded syscall_cp_cAtom pl ⊢ X86.codeAt base syscall_cp_cAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xf8#8] := by
    have h := codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes)
      (off := 0) (len := 3) (sub := [0x48#8, 0x89#8, 0xf8#8]) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h; exact h
  have hc3 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 3#64) [0x4d#8, 0x89#8, 0xc2#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 3) (len := 3) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 6#64) [0x48#8, 0x89#8, 0xf7#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 6) (len := 3) (by decide) (by decide) (by decide)
  have hc9 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 9#64) [0x4d#8, 0x89#8, 0xc8#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 9) (len := 3) (by decide) (by decide) (by decide)
  have hc12 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 12#64) [0x48#8, 0x89#8, 0xd6#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 12) (len := 3) (by decide) (by decide) (by decide)
  have hc15 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 15#64) [0x4c#8, 0x8b#8, 0x4c#8, 0x24#8, 0x08#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 15) (len := 5) (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 20#64) [0x48#8, 0x89#8, 0xca#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 20) (len := 3) (by decide) (by decide) (by decide)
  have hc23 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 23#64) X86.Reaches.syscallBytes :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 23) (len := 2) (by decide) (by decide) (by decide)
  have hc25 : X86.codeAt base syscall_cp_cAtom.bytes ⊢ X86.codeAt (base + 25#64) [0xc3#8] :=
    codeAt_subslice_eq (base := base) (bs := syscall_cp_cAtom.bytes) (off := 25) (len := 1) (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  -- 0: mov rax, rdi
  let rb1 := rb.writeReg64 .rax (rb.readReg64 .rdi)
  refine step_bind hc0 (step_mov64_eq (cfg := cfg) (pc := base) (pcNext := base + 3#64)
    (bs := [0x48#8, 0x89#8, 0xf8#8]) (dst := .rax) (src := .rdi) (rb := rb) (rb' := rb1)
    (hext _) (by decide) (by decide) (by decide) rfl rfl rfl) (by sep_perm) ?_
  -- 3: mov r10, r8
  let rb2 := rb1.writeReg64 .r10 (rb.readReg64 .r8)
  refine step_bind hc3 (step_mov64_eq (cfg := cfg) (pc := base + 3#64) (pcNext := base + 6#64)
    (bs := [0x4d#8, 0x89#8, 0xc2#8]) (dst := .r10) (src := .r8) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 6: mov rdi, rsi
  let rb3 := rb2.writeReg64 .rdi (rb.readReg64 .rsi)
  refine step_bind hc6 (step_mov64_eq (cfg := cfg) (pc := base + 6#64) (pcNext := base + 9#64)
    (bs := [0x48#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .rsi) (rb := rb2) (rb' := rb3)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 9: mov r8, r9
  let rb4 := rb3.writeReg64 .r8 (rb.readReg64 .r9)
  refine step_bind hc9 (step_mov64_eq (cfg := cfg) (pc := base + 9#64) (pcNext := base + 12#64)
    (bs := [0x4d#8, 0x89#8, 0xc8#8]) (dst := .r8) (src := .r9) (rb := rb3) (rb' := rb4)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 12: mov rsi, rdx
  let rb5 := rb4.writeReg64 .rsi (rb.readReg64 .rdx)
  refine step_bind hc12 (step_mov64_eq (cfg := cfg) (pc := base + 12#64) (pcNext := base + 15#64)
    (bs := [0x48#8, 0x89#8, 0xd6#8]) (dst := .rsi) (src := .rdx) (rb := rb4) (rb' := rb5)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 15: mov r9, [rsp+8]
  let rb6 := rb5.writeReg64 .r9 arg7
  have hs5 : X86.Reaches cfg (base + 15#64)
      (X86.codeAt (base + 15#64) [0x4c#8, 0x8b#8, 0x4c#8, 0x24#8, 0x08#8] ∗
        X86.regsOwn rb5 ∗ X86.ptsToU64 (rsp + 8#64) qArg arg7)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗ X86.regsOwn rb6 ∗ X86.ptsToU64 (rsp + 8#64) qArg arg7) := by
    have h := step_mov_reg64_mem64 (cfg := cfg) (pc := base + 15#64) (disp := 8#64)
      (bs := [0x4c#8, 0x8b#8, 0x4c#8, 0x24#8, 0x08#8]) (dst := .r9) (base := .rsp) (rb := rb5)
      (q := qArg) (v := arg7) (hext _) (by decide) (by decide) (by decide)
    have hr5 : rb5.readReg64 .rsp = rsp := rfl
    dsimp only at h; rw [hr5] at h; simpa [rb6, bv64_add_ofNat] using h
  refine step_bind hc15 hs5 (by sep_perm) ?_
  -- 20: mov rdx, rcx
  let rb7 := rb6.writeReg64 .rdx (rb.readReg64 .rcx)
  refine step_bind hc20 (step_mov64_eq (cfg := cfg) (pc := base + 20#64) (pcNext := base + 23#64)
    (bs := [0x48#8, 0x89#8, 0xca#8]) (dst := .rdx) (src := .rcx) (rb := rb6) (rb' := rb7)
    (hext _) (by decide) (by decide) (by decide) (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 23: syscall
  refine step_bind hc23 hsys (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rbAfter := X86.Reaches.afterSyscallRegs (sccpSyscallRegs rb arg7) rcx' r11' retVal
  -- 25: ret
  have hsRet : X86.Reaches cfg (base + 25#64)
      (X86.codeAt (base + 25#64) [0xc3#8] ∗ X86.regsOwn rbAfter ∗ X86.ptsToU64 rsp qRet retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn (rbAfter.writeReg64 .rsp (rsp + 8#64)) ∗
        X86.ptsToU64 rsp qRet retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 25#64) (retAddr := retAddr) (rb := rbAfter) (q := qRet) (hext _)
    have hrspAfter : rbAfter.readReg64 .rsp = rsp := rfl
    rw [hrspAfter] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.ptsToU64 (rsp + 8#64) qArg arg7 ∗ Q)
      (step_with_code hc25 hsRet))
  refine X86.Entails.trans (by dsimp only [rsp]; sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rbAfter.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
        X86.ptsToU64 (rb.readReg64 .rsp) qRet retAddr ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) qArg arg7 ∗ Q) ∗
        X86.codeAt base syscall_cp_cAtom.bytes)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  dsimp only [rbAfter]
  refine X86.Entails.trans ?_ (X86.sepExists_intro (fun rcx'' => ∃ₛ r11'' : BitVec 64,
    X86.regsOwn ((X86.Reaches.afterSyscallRegs (sccpSyscallRegs rb arg7) rcx'' r11'' retVal).writeReg64
      .rsp (rb.readReg64 .rsp + 8#64))) rcx')
  exact X86.sepExists_intro (fun r11'' =>
    X86.regsOwn ((X86.Reaches.afterSyscallRegs (sccpSyscallRegs rb arg7) rcx' r11'' retVal).writeReg64
      .rsp (rb.readReg64 .rsp + 8#64))) r11'

/-- Generic execution theorem for `__syscall_cp` (`syscall_cpAtom`): tail-jumps to `sccp`
    (`syscall_cp_cAtom`) and delegates to `syscall_cp_c_generic`. -/
theorem syscall_cp_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr arg7 retVal : BitVec 64} {qRet qArg : Dfrac}
    {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hSccpAddr : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtomId)
    (hSccpDef : pl.isUndefWeakTarget (.sym "__syscall_cp_c" true) = false)
    (hsys : X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 23#64)
      (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 23#64) X86.Reaches.syscallBytes ∗
        X86.regsOwn (sccpSyscallRegs rb arg7) ∗ P)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 25#64⌝ ∗
        X86.Reaches.afterSyscallRegsOwn (sccpSyscallRegs rb arg7) retVal ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr syscall_cpAtomId)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (rb.readReg64 .rsp) qRet retAddr ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) qArg arg7 ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        (∃ₛ rcx' r11' : BitVec 64,
          X86.regsOwn ((X86.Reaches.afterSyscallRegs (sccpSyscallRegs rb arg7) rcx' r11' retVal).writeReg64
            .rsp (rb.readReg64 .rsp + 8#64))) ∗
        X86.ptsToU64 (rb.readReg64 .rsp) qRet retAddr ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) qArg arg7 ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr syscall_cpAtomId
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 5 := hb.1
  have hTgtSccp : (base + BitVec.ofNat 64 5) + (X86.Obj.word32OfBytesLE slice 1).signExtend 64 =
      pl.atomAddr syscall_cp_cAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1, kind := .plt32, target := .sym "__syscall_cp_c" true, addend := -4 })
      (by simp [syscall_cpAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [syscall_cpAtom] at hr1; subst hr1; decide)
      hSccpDef 5
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_cp_c" + 0#64 = _
    rw [BitVec.add_zero, hSccpAddr]
  obtain ⟨j0, j1, j2, j3, hJBs, hJW⟩ := slice_word32_take4 (slice := slice) (off := 1) (by omega)
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0xe9#8, j0, j1, j2, j3] := by
    have h := codeAt_atom_subslice hreal (off := 0) (len := 5) (by decide)
    have hsplit : (slice.drop 0).take 5 = (slice.drop 0).take 1 ++ (slice.drop 1).take 4 := list_take_split slice 0 1 4
    have hop : (slice.drop 0).take 1 = [0xe9#8] := by
      simpa [syscall_cpAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0) (len := 1) (by decide)
    rw [hsplit, hop, hJBs, BitVec.add_zero] at h; exact h
  have hs0 : X86.Reaches cfg base
      (X86.codeAt base [0xe9#8, j0, j1, j2, j3] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId⌝ ∗ X86.regsOwn rb) := by
    have h := step_jmp_rel (cfg := cfg) (pc := base)
      (disp := (X86.Obj.word32OfBytesLE [j0, j1, j2, j3] 0).signExtend 64)
      (bs := [0xe9#8, j0, j1, j2, j3]) (rb := rb) (hext _) (by simp) (by simp) (decode_jmpRel_5 j0 j1 j2 j3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hJW, hTgtSccp] at h; exact h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((CodeAtomLoaded syscall_cp_cAtom pl ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (rb.readReg64 .rsp) qRet retAddr ∗
        X86.ptsToU64 (rb.readReg64 .rsp + 8#64) qArg arg7 ∗ P) ∗
        X86.codeAt base slice)) ?_
  refine X86.Reaches.mono_pre (X86.sepConj_elim_left _ _) ?_
  exact syscall_cp_c_generic hprog hsys

end VerifiedLibraries.MuslRustX86

end
