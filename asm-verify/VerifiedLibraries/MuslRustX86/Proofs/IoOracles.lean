/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import VerifiedLibraries.MuslRustX86.Proofs.SyscallCp
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl `poll` & Variadic `syscall` Oracles (`VerifiedLibraries.MuslRustX86.Proofs.IoOracles`)

Proves canonical `ProofLib.X86.ABI.FnSpecAt` contracts for:
1. `poll(ufds, nfds, 0)` (`pollAtom`, both zero-`nfds` and stdio-clearing paths via
   `SyscallCp.syscall_cp_generic`);
2. Variadic `syscall(nr, a0, a1, a2, a3, a4, a5)` (`syscallAtom`) parameterized by any sealed
   Linux x86-64 syscall rule, plus turnkey instantiations for `getrandom`, `clock_gettime`,
   `ioctl`, `fcntl`, `madvise`, `brk`, `sched_getaffinity`, and `ppoll`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Placement, Code Bundle, & Contracts -/

/-- Link-placement obligations for `poll` and variadic `syscall`. -/
structure MuslRustX86PollSyscallPlacement (pl : LinkPlacement) extends MuslRustX86IoPlacement pl where
  poll_addr : pl.symAddr "poll" = pl.atomAddr pollAtomId
  syscall_addr : pl.symAddr "syscall" = pl.atomAddr syscallAtomId

/-- Persistent code bundle for `poll` and `syscall` (including `__syscall_cp`, `__syscall_cp_c`,
    `__syscall_ret`, and `__errno_location`). -/
@[expose] def pollSyscallCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded pollAtom pl ∗
  CodeAtomLoaded syscallAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl

instance sepPersistent_pollSyscallCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (pollSyscallCodeBundle pl) := by
  unfold pollSyscallCodeBundle; infer_instance

/-- Contract for `poll(ufds, 0, 0)`: no-op returning `0`. -/
@[expose] def pollZeroFnSpec (ufds : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aUfds :: .int .w64 aNfds :: .int .w64 aTimeout :: _ =>
          ⌜aUfds = ufds ∧ (aNfds.truncate 32).toNat = 0 ∧
           aTimeout.truncate 32 = 0#32 ∧ ufds.toNat ≤ X86_USER_VA_LIMIT.toNat⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

/-- Contract for `poll(ufds, nfds, 0)` on stdio descriptors (`events = 0`): clears `revents`
    and returns `0`. -/
@[expose] def pollStdioFnSpec (ufds : BitVec 64) (nfds : Nat) (ufdsBs rem : List (BitVec 8))
    (q1 q2 : Dfrac) (e1 e2 : AsmCore.FdEntry) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aUfds :: .int .w64 aNfds :: .int .w64 aTimeout :: _ =>
          ⌜aUfds = ufds ∧ (aNfds.truncate 32).toNat = nfds ∧
           0 < nfds ∧ nfds ≤ AsmCore.FsState.maxOpenFds ∧
           aTimeout.truncate 32 = 0#32 ∧
           AtomSep.ValidPpollStdioBuf nfds ufdsBs ∧
           (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
           (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
          X86.ptsTo ufds .full ufdsBs ∗ X86.stdinOwn rem ∗
          X86.fdOwn 1#64 q1 e1 ∗ X86.fdOwn 2#64 q2 e2
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsTo ufds .full (AtomSep.ppollClearRevents ufdsBs) ∗ X86.stdinOwn rem ∗
        X86.fdOwn 1#64 q1 e1 ∗ X86.fdOwn 2#64 q2 e2 }

/-- Contract for `poll(ufds, nfds, 0)` on stdio descriptors using `stdoutOwn`/`stderrOwn` directly. -/
@[expose] def pollStdioStreamsFnSpec (ufds : BitVec 64) (nfds : Nat)
    (ufdsBs rem outBs errBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aUfds :: .int .w64 aNfds :: .int .w64 aTimeout :: _ =>
          ⌜aUfds = ufds ∧ (aNfds.truncate 32).toNat = nfds ∧
           0 < nfds ∧ nfds ≤ AsmCore.FsState.maxOpenFds ∧
           aTimeout.truncate 32 = 0#32 ∧
           AtomSep.ValidPpollStdioBuf nfds ufdsBs⌝ ∗
          X86.ptsTo ufds .full ufdsBs ∗ X86.stdinOwn rem ∗
          X86.stdoutOwn outBs ∗ X86.stderrOwn errBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        X86.ptsTo ufds .full (AtomSep.ppollClearRevents ufdsBs) ∗ X86.stdinOwn rem ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs }

/-! ## 2. Generic `poll` (`pollAtom`) -/

private theorem io_afterSyscall_callee (rb : X86Regs) (rcx' r11' ret : BitVec 64)
    (r : Reg64) (h1 : r ≠ .rax) (h2 : r ≠ .rcx) (h3 : r ≠ .r11) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 r = rb.readReg64 r := by
  cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl

private theorem io_sccp_callee (rb : X86Regs) (arg7 : BitVec 64)
    (r : Reg64) (hr : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64)) :
    (sccpSyscallRegs rb arg7).readReg64 r = rb.readReg64 r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bv64_sub_add (x a b : BitVec 64) : (x - a) + b = x - (a - b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.neg_sub, ← BitVec.sub_eq_add_neg]

private theorem io_callee_ne_caller (r t : Reg64)
    (hr : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64))
    (ht : t ∈ ([.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11] : List Reg64)) :
    t ≠ r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ht
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Stage 1 of `poll(ufds, nfds, timeout)`: straight-line bytes `0..0x1a` up through
    `call __syscall_cp`, parameterized with a minimal footprint so callers frame the rest. -/
private theorem poll_prologue {cfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hreal : codeAtomRealizesSlice pollAtom pl slice = true)
    (hpl : MuslRustX86PollSyscallPlacement pl) :
    let base := pl.atomAddr pollAtomId
    let rsp := rb.readReg64 .rsp
    X86.Reaches cfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗
        ∃ₛ rb9 : X86Regs,
          ⌜rb9.readReg64 .rdi = X86.__NR_poll ∧
           rb9.readReg64 .rsi = rb.readReg64 .rdi ∧
           rb9.readReg64 .rdx = rb.readReg64 .rsi ∧
           rb9.readReg64 .rcx = ((rb.readReg64 .rdx).truncate 32).signExtend 64 ∧
           rb9.readReg64 .r8 = 0#64 ∧
           rb9.readReg64 .r9 = 0#64 ∧
           rb9.readReg64 .rsp = rsp - 32#64 ∧
           rb9.rflags.df = rb.rflags.df ∧
           ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
             rb9.readReg64 r = rb.readReg64 r⌝ ∗
          X86.regsOwn rb9 ∗
          X86.codeAt base slice ∗
          X86.ptsToU64 (rsp - 32#64) .full (base + 0x1f#64) ∗
          X86.ptsToU64 (rsp - 24#64) .full 0#64) := by
  intro base rsp
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 44 := hb.1
  have hTgtCp : (base + BitVec.ofNat 64 0x1f) + (X86.Obj.word32OfBytesLE slice 0x1b).signExtend 64 =
      pl.atomAddr syscall_cpAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1b, kind := .plt32, target := .sym "__syscall_cp" false, addend := -4 })
      (by simp [pollAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [pollAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_cp_def 0x1f
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_cp" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_cp_addr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 0x1b) (by omega)
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 44 → sliceHasNoReloc pollAtom.relocs off len = true →
      (pollAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x10#8] := by
    have h := hno 0 4 [0x48#8, 0x83#8, 0xec#8, 0x10#8] (by decide) rfl rfl
    rw [BitVec.add_zero] at h; exact h
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x63#8, 0xca#8] :=
    hno 4 3 _ (by decide) rfl rfl
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0x45#8, 0x31#8, 0xc9#8] :=
    hno 7 3 _ (by decide) rfl rfl
  have hca : X86.codeAt base slice ⊢ X86.codeAt (base + 0xa#64) [0x48#8, 0x89#8, 0xf2#8] :=
    hno 0xa 3 _ (by decide) rfl rfl
  have hcd : X86.codeAt base slice ⊢ X86.codeAt (base + 0xd#64) [0x6a#8, 0x00#8] :=
    hno 0xd 2 _ (by decide) rfl rfl
  have hcf : X86.codeAt base slice ⊢ X86.codeAt (base + 0xf#64) [0x48#8, 0x89#8, 0xfe#8] :=
    hno 0xf 3 _ (by decide) rfl rfl
  have hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12#64) [0x45#8, 0x31#8, 0xc0#8] :=
    hno 0x12 3 _ (by decide) rfl rfl
  have hc15 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x15#64) [0xbf#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8] :=
    hno 0x15 5 _ (by decide) rfl rfl
  have hc1a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1a#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 0x1a) (len := 5) (by decide)
    have hsp := list_take_split slice 0x1a 1 4
    have hop : (slice.drop 0x1a).take 1 = [0xe8#8] := by
      simpa [pollAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x1a) (len := 1) rfl
    rw [hsp, hop, hCBs] at h; exact h
  -- 0: sub rsp, 16
  let rb1 := (rb.writeReg64 .rsp (rsp - 16#64)).setRFlags (computeSub .Q64 rsp 16#64 false rb.rflags.df).2
  have hs0 : X86.Reaches cfg base (X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x10#8] ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb1) :=
    step_sub_reg64_imm (cfg := cfg) (pc := base) (imm := 16#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x10#8]) (r := .rsp) (rb := rb) (hext _) (by decide) (by decide) rfl
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 4: movsxd rcx, edx
  let rb2 := rb1.writeReg64 .rcx (((rb.readReg64 .rdx).truncate 32).signExtend 64)
  have hs4 : X86.Reaches cfg (base + 4#64) (X86.codeAt (base + 4#64) [0x48#8, 0x63#8, 0xca#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 4#64)
      (bs := [0x48#8, 0x63#8, 0xca#8]) (dst := .rcx) (src := .rdx) (rb := rb1)
      (hext _) (by decide) (by decide) rfl
    have hr1 : rb1.readReg64 .rdx = rb.readReg64 .rdx := rfl
    rw [hr1, bv64_add_ofNat] at h; exact h
  refine step_bind hc4 hs4 (by sep_perm) ?_
  -- 7: xor r9d, r9d
  have h7 := step_xor_reg32_self (cfg := cfg) (pc := base + 7#64)
    (bs := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9) (rb := rb2) (hext _) (by decide) (by decide) rfl
  rw [bv64_add_ofNat] at h7
  refine step_bind_exists_pure hc7 h7 (by sep_perm) fun rb3 hag3 => ?_
  have hrb3_reg : ∀ r', rb3.readReg64 r' = (rb2.writeReg64 .r9 0#64).readReg64 r' :=
    fun r' => (agreeExcept_af_regs hag3 r').trans (readReg64_setRFlags _ _ r')
  -- a: mov rdx, rsi
  let rb4 := rb3.writeReg64 .rdx (rb.readReg64 .rsi)
  refine step_bind hca (step_mov64_eq (cfg := cfg) (pc := base + 0xa#64) (pcNext := base + 0xd#64)
    (bs := [0x48#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .rsi) (rb := rb3) (rb' := rb4)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _)
    ((hrb3_reg .rsi).trans rfl) rfl) (by sep_perm) ?_
  -- d: push 0
  let rb5 := rb4.writeReg64 .rsp (rsp - 24#64)
  have hsd : X86.Reaches cfg (base + 0xd#64)
      (X86.codeAt (base + 0xd#64) [0x6a#8, 0x00#8] ∗ X86.regsOwn rb4 ∗ X86.ptsToUninit (rsp - 24#64) 8)
      (fun pc' => ⌜pc' = base + 0xf#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU64 (rsp - 24#64) .full 0#64) := by
    have h := step_push_imm (cfg := cfg) (pc := base + 0xd#64) (imm := 0#64)
      (bs := [0x6a#8, 0x00#8]) (rb := rb4) (hext _) (by decide) (by decide) rfl
    have hr4 : rb4.readReg64 .rsp = rsp - 16#64 := (show rb4.readReg64 .rsp = rb3.readReg64 .rsp from rfl).trans ((hrb3_reg .rsp).trans rfl)
    have hsub24 : (rsp - 16#64) - 8#64 = rsp - 24#64 := bv64_sub_sub_8 rsp 16
    dsimp only at h; rw [hr4, hsub24, bv64_add_ofNat] at h; exact h
  refine step_bind hcd hsd (by sep_perm) ?_
  -- f: mov rsi, rdi
  let rb6 := rb5.writeReg64 .rsi (rb.readReg64 .rdi)
  refine step_bind hcf (step_mov64_eq (cfg := cfg) (pc := base + 0xf#64) (pcNext := base + 0x12#64)
    (bs := [0x48#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .rdi) (rb := rb5) (rb' := rb6)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _)
    ((show rb5.readReg64 .rdi = rb3.readReg64 .rdi from rfl).trans ((hrb3_reg .rdi).trans rfl)) rfl) (by sep_perm) ?_
  -- 12: xor r8d, r8d
  have h12 := step_xor_reg32_self (cfg := cfg) (pc := base + 0x12#64)
    (bs := [0x45#8, 0x31#8, 0xc0#8]) (r := .r8) (rb := rb6) (hext _) (by decide) (by decide) rfl
  rw [bv64_add_ofNat] at h12
  refine step_bind_exists_pure hc12 h12 (by sep_perm) fun rb7 hag7 => ?_
  have hrb7_reg : ∀ r', rb7.readReg64 r' = (rb6.writeReg64 .r8 0#64).readReg64 r' :=
    fun r' => (agreeExcept_af_regs hag7 r').trans (readReg64_setRFlags _ _ r')
  -- 15: mov edi, 7 (__NR_poll)
  let rb8 := rb7.writeReg64 .rdi X86.__NR_poll
  have hs15 : X86.Reaches cfg (base + 0x15#64)
      (X86.codeAt (base + 0x15#64) [0xbf#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x1a#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x15#64) (imm := 7#64)
      (bs := [0xbf#8, 0x07#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rdi) (rb := rb7)
      (hext _) (by decide) (by decide) rfl
    rw [bv64_add_ofNat] at h; exact h
  refine step_bind hc15 hs15 (by sep_perm) ?_
  -- 1a: call __syscall_cp
  let rb9 := rb8.writeReg64 .rsp (rsp - 32#64)
  have hs1a : X86.Reaches cfg (base + 0x1a#64)
      (X86.codeAt (base + 0x1a#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb8 ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗
        X86.regsOwn rb9 ∗ X86.ptsToU64 (rsp - 32#64) .full (base + 0x1f#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x1a#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb8) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    have hr8 : rb8.readReg64 .rsp = rsp - 24#64 := (show rb8.readReg64 .rsp = rb7.readReg64 .rsp from rfl).trans ((hrb7_reg .rsp).trans rfl)
    have hsub32 : (rsp - 24#64) - 8#64 = rsp - 32#64 := bv64_sub_sub_8 rsp 24
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr8, hsub32, bv64_add_ofNat, hCW] at h
    have h1f : base + BitVec.ofNat 64 (0x1a + 5) = base + BitVec.ofNat 64 0x1f := rfl
    rw [h1f, hTgtCp] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.ptsToU64 (rsp - 24#64) .full 0#64) (step_with_code hc1a hs1a))
  have hdf9 : rb9.rflags.df = rb.rflags.df := by
    have h3 : rb3.rflags.df = rb2.rflags.df := by simpa [X86Regs.setRFlags, computeLogicFlags] using agreeExcept_af_df hag3
    have h7 : rb7.rflags.df = rb6.rflags.df := by simpa [X86Regs.setRFlags, computeLogicFlags] using agreeExcept_af_df hag7
    have h1 : rb1.rflags.df = rb.rflags.df := by unfold rb1 computeSub; rfl
    exact (show rb9.rflags.df = rb7.rflags.df from rfl).trans
      (h7.trans ((show rb6.rflags.df = rb3.rflags.df from rfl).trans
        (h3.trans ((show rb2.rflags.df = rb1.rflags.df from rfl).trans h1))))
  have hcal9 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb9.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hne := fun t ht => io_callee_ne_caller r t hr ht
    calc rb9.readReg64 r = rb8.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rsp (by simp)) _
      _ = rb7.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rdi (by simp)) _
      _ = (rb6.writeReg64 .r8 0#64).readReg64 r := hrb7_reg r
      _ = rb6.readReg64 r := readReg64_writeReg64_of_ne _ (hne .r8 (by simp)) _
      _ = rb5.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rsi (by simp)) _
      _ = rb4.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rsp (by simp)) _
      _ = rb3.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rdx (by simp)) _
      _ = (rb2.writeReg64 .r9 0#64).readReg64 r := hrb3_reg r
      _ = rb2.readReg64 r := readReg64_writeReg64_of_ne _ (hne .r9 (by simp)) _
      _ = rb1.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rcx (by simp)) _
      _ = rb.readReg64 r := (readReg64_setRFlags _ _ r).trans (readReg64_writeReg64_of_ne _ (hne .rsp (by simp)) _)
  have hfacts :
      rb9.readReg64 .rdi = X86.__NR_poll ∧
      rb9.readReg64 .rsi = rb.readReg64 .rdi ∧
      rb9.readReg64 .rdx = rb.readReg64 .rsi ∧
      rb9.readReg64 .rcx = ((rb.readReg64 .rdx).truncate 32).signExtend 64 ∧
      rb9.readReg64 .r8 = 0#64 ∧
      rb9.readReg64 .r9 = 0#64 ∧
      rb9.readReg64 .rsp = rsp - 32#64 ∧
      rb9.rflags.df = rb.rflags.df ∧
      ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
        rb9.readReg64 r = rb.readReg64 r :=
    ⟨rfl,
      (show rb9.readReg64 .rsi = rb7.readReg64 .rsi from rfl).trans ((hrb7_reg .rsi).trans rfl),
      (show rb9.readReg64 .rdx = rb7.readReg64 .rdx from rfl).trans ((hrb7_reg .rdx).trans rfl),
      (show rb9.readReg64 .rcx = rb7.readReg64 .rcx from rfl).trans
        ((hrb7_reg .rcx).trans ((show rb6.readReg64 .rcx = rb3.readReg64 .rcx from rfl).trans ((hrb3_reg .rcx).trans rfl))),
      (show rb9.readReg64 .r8 = rb7.readReg64 .r8 from rfl).trans ((hrb7_reg .r8).trans rfl),
      (show rb9.readReg64 .r9 = rb7.readReg64 .r9 from rfl).trans
        ((hrb7_reg .r9).trans ((show rb6.readReg64 .r9 = rb3.readReg64 .r9 from rfl).trans ((hrb3_reg .r9).trans rfl))),
      rfl, hdf9, hcal9⟩
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = pl.atomAddr syscall_cpAtomId⌝ ∗ X86.regsOwn rb9 ∗ X86.codeAt base slice ∗
        X86.ptsToU64 (rsp - 32#64) .full (base + 0x1f#64) ∗
        X86.ptsToU64 (rsp - 24#64) .full 0#64)) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb9)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro hfacts)

/-- Generic proof for `poll(ufds, nfds, timeout)` (`pollAtom`) parameterized by a sealed
    `__NR_poll` syscall step returning `0#64`. -/
private theorem poll_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86PollSyscallPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 32 ≤ cap)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = X86.__NR_poll →
      rbSys.readReg64 .rdi = rb.readReg64 .rdi →
      rbSys.readReg64 .rsi = rb.readReg64 .rsi →
      rbSys.readReg64 .rdx = ((rb.readReg64 .rdx).truncate 32).signExtend 64 →
      rbSys.readReg64 .r10 = 0#64 →
      rbSys.readReg64 .r8 = 0#64 →
      rbSys.readReg64 .r9 = 0#64 →
      X86.Reaches cfg (pl.atomAddr syscall_cp_cAtomId + 23#64)
        (X86.codeAt (pl.atomAddr syscall_cp_cAtomId + 23#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr syscall_cp_cAtomId + 25#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr pollAtomId)
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut ∧ rbOut.readReg64 .rax = 0#64⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr pollAtomId
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded pollAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 44 := hb.1
  have hTgtRet : (base + BitVec.ofNat 64 0x27) + (X86.Obj.word32OfBytesLE slice 0x23).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x23, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [pollAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [pollAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_ret_def 0x27
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_ret_addr]
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x23) (by omega)
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 44 → sliceHasNoReloc pollAtom.relocs off len = true →
      (pollAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  have hc1f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x1f#64) [0x48#8, 0x89#8, 0xc7#8] :=
    hno 0x1f 3 _ (by decide) rfl rfl
  have hc22 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x22#64) [0xe8#8, r0, r1, r2, r3] := by
    have h := codeAt_atom_subslice hreal (off := 0x22) (len := 5) (by decide)
    have hsp := list_take_split slice 0x22 1 4
    have hop : (slice.drop 0x22).take 1 = [0xe8#8] := by
      simpa [pollAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x22) (len := 1) rfl
    rw [hsp, hop, hRBs] at h; exact h
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x27#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] :=
    hno 0x27 4 _ (by decide) rfl rfl
  have hc2b : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2b#64) [0xc3#8] :=
    hno 0x2b 1 _ (by decide) rfl rfl
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapLe hcap264 => ?_
  have hsb32 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 32#64) (cap - 32) ∗ X86.ptsToUninit (rsp - 32#64) 32 :=
    X86.stackBytes_split_eq hcap hcap264
  have hsp32 : X86.ptsToUninit (rsp - 32#64) 32 =
      X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
      X86.ptsToUninit (rsp - 16#64) 16 := by
    have h1 := X86.ptsToUninit_add (addr := rsp - 32#64) (n := 8) (m := 24) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp - 24#64) (n := 8) (m := 16) (by decide)
    have ha1 : (rsp - 32#64) + BitVec.ofNat 64 8 = rsp - 24#64 := bv64_sub_add rsp 32#64 8#64
    have ha2 : (rsp - 24#64) + BitVec.ofNat 64 8 = rsp - 16#64 := bv64_sub_add rsp 24#64 8#64
    rw [ha1] at h1; rw [ha2] at h2; rw [h1, h2]
  refine X86.Reaches.mono_pre (by rw [hsb32, hsp32]; exact X86.Entails.rfl) ?_
  -- Stage 1: prologue bytes 0..0x1a up to `call __syscall_cp`
  have hPro := poll_prologue (cfg := cfg) (pl := pl) (slice := slice) (rb := rb) hext hreal hpl
  dsimp only at hPro
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by sep_perm)
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame
        (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
          CodeAtomLoaded syscall_retAtom pl ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes (rsp - 32#64) (cap - 32) ∗ X86.ptsToUninit (rsp - 16#64) 16 ∗ P)
        hPro)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb9 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hr9_rdi, hr9_rsi, hr9_rdx, hr9_rcx, hr9_r8, hr9_r9, hr9_rsp, hdf9, hcal9⟩ => ?_
  -- Invoke `syscall_cp_generic`
  let rbSys := sccpSyscallRegs rb9 0#64
  have hsys' := hsys rbSys hr9_rdi hr9_rsi hr9_rdx hr9_rcx hr9_r8 hr9_r9 rfl
  have hcp := syscall_cp_generic (cfg := cfg) (pl := pl) (rb := rb9) (retVal := 0#64)
    (retAddr := base + 0x1f#64) (arg7 := 0#64) (qRet := .full) (qArg := .full) (P := P) (Q := Q)
    hprog hpl.syscall_cp_c_addr hpl.syscall_cp_c_def hsys'
  have hr9_add : (rsp - 32#64) + 8#64 = rsp - 24#64 := bv64_sub_add rsp 32#64 8#64
  rw [hr9_rsp, hr9_add] at hcp
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
              X86.regsOwn rb9 ∗ X86.ptsToU64 (rsp - 32#64) .full (base + 0x1f#64) ∗
              X86.ptsToU64 (rsp - 24#64) .full 0#64 ∗ P) ∗
              (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
                X86.stackBytes (rsp - 32#64) (cap - 32) ∗ X86.ptsToUninit (rsp - 16#64) 16 ∗
                X86.retSlot rsp retAddr)) ∗ _) ?_
        exact X86.sepConj_elim_left _ _)
      (fun pc' => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.stackBytes (rsp - 32#64) (cap - 32) ∗ X86.ptsToUninit (rsp - 16#64) 16 ∗
        X86.retSlot rsp retAddr) hcp)) ?_
  -- Turn old return slot at rsp-32 back into uninit for `call __syscall_ret`
  refine X86.Reaches.bupd_left (by
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (rsp - 32#64) .full (AsmCore.leBytes64 (base + 0x1f#64)) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
      exact X86.bupd_frame_r _ _) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rcx' r11' : BitVec 64,
        X86.regsOwn ((X86.Reaches.afterSyscallRegs rbSys rcx' r11' 0#64).writeReg64 .rsp (rsp - 24#64))) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun rcx' => ?_
  rw [X86.sepExists_sepConj_left]; refine X86.Reaches.exists_left fun r11' => ?_
  let rbAfter := X86.Reaches.afterSyscallRegs rbSys rcx' r11' 0#64
  let rb10 := rbAfter.writeReg64 .rsp (rsp - 24#64)
  -- 1f: mov rdi, rax
  let rb11 := rb10.writeReg64 .rdi 0#64
  refine step_bind hc1f (step_mov64_eq (cfg := cfg) (pc := base + 0x1f#64) (pcNext := base + 0x22#64)
    (bs := [0x48#8, 0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (rb := rb10) (rb' := rb11)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 22: call __syscall_ret
  let rb12 := rb11.writeReg64 .rsp (rsp - 32#64)
  have hs22 : X86.Reaches cfg (base + 0x22#64)
      (X86.codeAt (base + 0x22#64) [0xe8#8, r0, r1, r2, r3] ∗ X86.regsOwn rb11 ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗
        X86.regsOwn rb12 ∗ X86.ptsToU64 (rsp - 32#64) .full (base + 0x27#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x22#64)
      (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
      (bs := [0xe8#8, r0, r1, r2, r3]) (rb := rb11) (hext _) (by simp) (by simp) (decode_callRel_5 r0 r1 r2 r3)
    have hr11 : rb11.readReg64 .rsp = rsp - 24#64 := rfl
    have hsub32 : (rsp - 24#64) - 8#64 = rsp - 32#64 := bv64_sub_sub_8 rsp 24
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr11, hsub32, bv64_add_ofNat, hRW] at h
    have h27 : base + BitVec.ofNat 64 (0x22 + 5) = base + BitVec.ofNat 64 0x27 := rfl
    rw [h27, hTgtRet] at h; exact h
  have hlen8 : (AsmCore.leBytes64 (base + 0x1f#64)).length = 8 := AtomSep.Pure.leBytes64_length _
  refine step_bind hc22 hs22 (by rw [hlen8]; sep_perm) ?_
  -- Invoke `syscall_ret_ok_fnSpecAt`
  have halign12 : X86.rspAlignedEntry (rb12.readReg64 .rsp) := by
    change X86.rspAlignedEntry (rsp - 32#64)
    unfold X86.rspAlignedEntry at halign ⊢
    have h32 : 32 ≤ rsp.toNat := Nat.le_trans hcap hcapLe
    have hsub : (rsp - 32#64).toNat = rsp.toNat - 32 := bv64_toNat_sub_of_le h32
    have hmod : (rsp - 32#64).toNat % 16 = rsp.toNat % 16 := by rw [hsub]; omega
    exact hmod.trans halign
  have hdf12 : rb12.rflags.df = false :=
    (show rb12.rflags.df = rb9.rflags.df from rfl).trans (hdf9.trans hdf)
  have hsr := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := 0#64) hprog rb12 (base + 0x27#64)
    (cap - 32) halign12 hdf12 (Nat.zero_le _)
  dsimp only [syscallRetOkFnSpec] at hsr
  rw [readCallConvArgs_sysv6] at hsr; dsimp only [] at hsr
  have hrdi12 : rb12.readReg64 .rdi = 0#64 := rfl
  have hrsp12 : rb12.readReg64 .rsp = rsp - 32#64 := rfl
  rw [hrsp12] at hsr
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
            _ ⊢ ((CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb12 ∗
              X86.retSlot (rsp - 32#64) (base + 0x27#64) ∗ X86.stackBytes (rsp - 32#64) (cap - 32)) ∗
              (X86.codeAt base slice ∗ X86.ptsToU64 (rsp - 24#64) .full 0#64 ∗
                X86.ptsToUninit (rsp - 16#64) 16 ∗ X86.retSlot rsp retAddr ∗ Q)) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
        refine X86.sepConj_mono_left _ ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (X86.pure_intro (And.intro hrdi12 (by decide : 0#64 < syscallErrThreshold)))) ?_
        have htls : X86.emp ⊢ tlsRes none := X86.Entails.rfl
        have hdit : X86.emp ⊢ x86V4Arch.ditInv .erased := X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.emp ∗ X86.emp ∗ _)) ?_
        exact X86.Entails.trans (X86.sepConj_mono htls (X86.sepConj_mono hdit X86.Entails.rfl)) (by sep_perm))
      (fun pc' => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame (X86.codeAt base slice ∗ X86.ptsToU64 (rsp - 24#64) .full 0#64 ∗
        X86.ptsToUninit (rsp - 16#64) 16 ∗ X86.retSlot rsp retAddr ∗ Q) hsr)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.reaches_exists_elim fun rb13 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb12 rb13⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres13 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜readCallConvRets sysv6Cc rb13 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hret13 => ?_
  rw [readCallConvRets_sysv6] at hret13
  have hrax13 : rb13.readReg64 .rax = 0#64 := by injection hret13 with h1; injection h1
  -- Reclaim stack slots back into `stackBytes rsp cap`
  refine X86.Reaches.bupd_left (by
      refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
          _ ⊢ (X86.ptsTo (rsp - 32#64) .full (AsmCore.leBytes64 (base + 0x27#64)) ∗
               X86.ptsTo (rsp - 24#64) .full (AsmCore.leBytes64 0#64) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
        (X86.sepConj_mono (X86.ptsTo_to_uninit _ _) (X86.bupd_intro _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
      exact X86.bupd_sepConj _ _) ?_
  have hl1 : (AsmCore.leBytes64 (base + 0x27#64)).length = 8 := AtomSep.Pure.leBytes64_length _
  have hl2 : (AsmCore.leBytes64 0#64).length = 8 := AtomSep.Pure.leBytes64_length _
  refine X86.Reaches.mono_pre (P' := X86.stackBytes rsp cap ∗ X86.codeAt base slice ∗
      X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr ∗ Q) (by
      rw [hl1, hl2, hsb32, hsp32]
      refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
          _ ⊢ (((X86.stackBytes (rsp - 32#64) (cap - 32) ∗
            (X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
             X86.ptsToUninit (rsp - 16#64) 16)) ∗
            X86.codeAt base slice ∗ X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr ∗ Q) ∗ _)) ?_
      exact X86.sepConj_elim_left _ _) ?_
  -- 27: add rsp, 0x18
  have hr13_rsp : rb13.readReg64 .rsp = rsp - 24#64 := by
    have h := hpres13.1; change rb13.readReg64 .rsp = (rsp - 32#64) + 8#64 at h
    exact h.trans (bv64_sub_add rsp 32#64 8#64)
  let rb14 := (rb13.writeReg64 .rsp rsp).setRFlags (computeAdd .Q64 (rsp - 24#64) 0x18#64 false rb13.rflags.df).2
  have hs27 : X86.Reaches cfg (base + 0x27#64)
      (X86.codeAt (base + 0x27#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] ∗ X86.regsOwn rb13)
      (fun pc' => ⌜pc' = base + 0x2b#64⌝ ∗ X86.regsOwn rb14) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x27#64) (imm := 0x18#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x18#8]) (r := .rsp) (rb := rb13)
      (hext _) (by decide) (by decide) rfl
    have hadd : (rsp - 24#64) + 0x18#64 = rsp := BitVec.sub_add_cancel rsp 24#64
    dsimp only at h; rw [hr13_rsp, hadd, bv64_add_ofNat] at h; exact h
  refine step_bind hc27 hs27 (by sep_perm) ?_
  -- 2b: ret
  let rb15 := rb14.writeReg64 .rsp (rsp + 8#64)
  have hsRet : X86.Reaches cfg (base + 0x2b#64)
      (X86.codeAt (base + 0x2b#64) [0xc3#8] ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb15 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x2b#64) (retAddr := retAddr) (rb := rb14) (q := .full) (hext _)
    have hr14_rsp : rb14.readReg64 .rsp = rsp := rfl
    dsimp only [X86.retSlot]; rw [hr14_rsp] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ Q) (step_with_code hc2b hsRet))
  have hcal13 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb13.readReg64 r = rb.readReg64 r := by
    intro r hr
    have h1 := hpres13.2.2 (.gpr r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h1' : rb13.readReg64 r = rb12.readReg64 r := by dsimp only [x86LocEnv] at h1; injection h1
    rw [h1']
    have hne := fun t ht => io_callee_ne_caller r t hr ht
    calc rb12.readReg64 r = rb11.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rsp (by simp)) _
      _ = rb10.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rdi (by simp)) _
      _ = rbAfter.readReg64 r := readReg64_writeReg64_of_ne _ (hne .rsp (by simp)) _
      _ = rbSys.readReg64 r := io_afterSyscall_callee _ _ _ _ r (hne .rax (by simp)).symm (hne .rcx (by simp)).symm (hne .r11 (by simp)).symm
      _ = rb9.readReg64 r := io_sccp_callee _ _ r hr
      _ = rb.readReg64 r := hcal9 r hr
  have hdf15 : rb15.rflags.df = rb.rflags.df := by
    have hadd_df : (computeAdd .Q64 (rsp - 24#64) 0x18#64 false rb13.rflags.df).2.df = rb13.rflags.df := by
      unfold computeAdd; rfl
    exact (show rb15.rflags.df = rb14.rflags.df from rfl).trans
      (hadd_df.trans (hpres13.2.1.trans (hdf12.trans hdf.symm)))
  have hpres15 : SysvPreserved sysv6Cc rb rb15 :=
    sysvPreserved_of_same_calleeSaved rfl hdf15
      ((show rb15.readReg64 .rbx = rb13.readReg64 .rbx from rfl).trans (hcal13 .rbx (by simp)))
      ((show rb15.readReg64 .rbp = rb13.readReg64 .rbp from rfl).trans (hcal13 .rbp (by simp)))
      ((show rb15.readReg64 .r12 = rb13.readReg64 .r12 from rfl).trans (hcal13 .r12 (by simp)))
      ((show rb15.readReg64 .r13 = rb13.readReg64 .r13 from rfl).trans (hcal13 .r13 (by simp)))
      ((show rb15.readReg64 .r14 = rb13.readReg64 .r14 from rfl).trans (hcal13 .r14 (by simp)))
      ((show rb15.readReg64 .r15 = rb13.readReg64 .r15 from rfl).trans (hcal13 .r15 (by simp)))
  have hrax15 : rb15.readReg64 .rax = 0#64 :=
    (show rb15.readReg64 .rax = rb13.readReg64 .rax from rfl).trans hrax13
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb15 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ Q) ∗ X86.codeAt base slice)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb15)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro ⟨hpres15, hrax15⟩)

private theorem io_reaches_pure_right {cfg : RunCfg} {pc : BitVec 64} {φ : Prop} {R : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hk : φ → X86.Reaches cfg pc R post) :
    X86.Reaches cfg pc (R ∗ ⌜φ⌝) post :=
  X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_comm _ _)) (X86.reaches_pure_elim hk)

private theorem io_reaches_pure_mid {cfg : RunCfg} {pc : BitVec 64} {φ : Prop} {R S : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hk : φ → X86.Reaches cfg pc (R ∗ S) post) :
    X86.Reaches cfg pc (R ∗ ⌜φ⌝ ∗ S) post :=
  X86.Reaches.mono_pre (by sep_perm) (X86.reaches_pure_elim hk)

/-- `poll(ufds, 0, 0)` returns `0` without touching memory. -/
theorem poll_zero_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PollSyscallPlacement pl) (ufds : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "poll") (pollSyscallCodeBundle pl)
      (pollZeroFnSpec ufds) := by
  intro rb retAddr cap halign hdf hcap
  rw [hpl.poll_addr]
  dsimp only [pollZeroFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  unfold pollSyscallCodeBundle
  repeat rw [← X86.sepConj_assoc]
  refine io_reaches_pure_right fun ⟨hufds, hnfds0, hto0, hva⟩ => ?_
  have hgen := poll_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.emp) (Q := X86.emp)
    rfl hpl halign hdf hcap fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame
        (CodeAtomLoaded syscallAtom pl ∗ CodeAtomLoaded errno_locationAtom pl ∗
          tlsRes none ∗ x86V4Arch.ditInv .erased) hgen)
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut =>
      X86.pure_sepConj_elim_left fun ⟨hpres, hrax⟩ => ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.sepConj_mono (X86.pure_intro hpres) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    exact X86.pure_intro (by rw [readCallConvRets_sysv6, hrax])
  · have hto' : (rbSys.regs.get .rdx).truncate 32 = 0#32 := by
      change (rbSys.readReg64 .rdx).truncate 32 = 0#32
      rw [hrdx, truncate32_signExtend64]; exact hto0
    have hstep := X86.Reaches.step_syscall_poll_zero
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys)
      hnr (show ((rbSys.readReg64 .rsi).truncate 32).toNat = 0 by rw [hrsi]; exact hnfds0)
      hto' (show (rbSys.readReg64 .rdi).toNat ≤ X86_USER_VA_LIMIT.toNat by rw [hrdi, hufds]; exact hva)
    have h25 : pl.atomAddr syscall_cp_cAtomId + 23#64 + 2#64 = pl.atomAddr syscall_cp_cAtomId + 25#64 := bv64_add_ofNat _ _ _
    rw [h25] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- `poll(ufds, nfds, 0)` on stdio descriptors clears `revents` and returns `0`. -/
theorem poll_stdio_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PollSyscallPlacement pl) (ufds : BitVec 64) (nfds : Nat)
    (ufdsBs rem : List (BitVec 8)) (q1 q2 : Dfrac) (e1 e2 : AsmCore.FdEntry) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "poll") (pollSyscallCodeBundle pl)
      (pollStdioFnSpec ufds nfds ufdsBs rem q1 q2 e1 e2) := by
  intro rb retAddr cap halign hdf hcap
  rw [hpl.poll_addr]
  dsimp only [pollStdioFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine io_reaches_pure_mid fun ⟨hufds, hnfds, hpos, hmax, hto0, hvalid, he1, he2⟩ => ?_
  unfold pollSyscallCodeBundle
  have hgen := poll_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.ptsTo ufds .full ufdsBs ∗ X86.stdinOwn rem ∗ X86.fdOwn 1#64 q1 e1 ∗ X86.fdOwn 2#64 q2 e2)
    (Q := X86.ptsTo ufds .full (AtomSep.ppollClearRevents ufdsBs) ∗ X86.stdinOwn rem ∗
      X86.fdOwn 1#64 q1 e1 ∗ X86.fdOwn 2#64 q2 e2)
    rfl hpl halign hdf hcap fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame
        (CodeAtomLoaded syscallAtom pl ∗ CodeAtomLoaded errno_locationAtom pl ∗
          tlsRes none ∗ x86V4Arch.ditInv .erased) hgen)
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut =>
      X86.pure_sepConj_elim_left fun ⟨hpres, hrax⟩ => ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.sepConj_mono (X86.pure_intro hpres) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    exact X86.sepConj_mono_left _ (X86.pure_intro (by rw [readCallConvRets_sysv6, hrax]))
  · have hto' : (rbSys.regs.get .rdx).truncate 32 = 0#32 := by
      change (rbSys.readReg64 .rdx).truncate 32 = 0#32
      rw [hrdx, truncate32_signExtend64]; exact hto0
    have hrdi_eq : rbSys.regs.get .rdi = ufds := hrdi.trans hufds
    have hrsi_eq : ((rbSys.regs.get .rsi).truncate 32).toNat = nfds := by
      change ((rbSys.readReg64 .rsi).truncate 32).toNat = nfds; rw [hrsi]; exact hnfds
    have hstep := X86.Reaches.step_syscall_poll_stdio
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys)
      (ufdsBs := ufdsBs) (rem := rem) (q1 := q1) (q2 := q2) (e1 := e1) (e2 := e2)
      hnr (by rw [hrsi_eq]; exact hpos) (by rw [hrsi_eq]; exact hmax)
      hto' (by rw [hrsi_eq]; exact hvalid) he1 he2
    have h25 : pl.atomAddr syscall_cp_cAtomId + 23#64 + 2#64 = pl.atomAddr syscall_cp_cAtomId + 25#64 := bv64_add_ofNat _ _ _
    rw [hrdi_eq, h25] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- `poll(ufds, nfds, 0)` on stdio descriptors using `stdoutOwn`/`stderrOwn` directly. -/
theorem poll_stdio_streams_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86PollSyscallPlacement pl) (ufds : BitVec 64) (nfds : Nat)
    (ufdsBs rem outBs errBs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "poll") (pollSyscallCodeBundle pl)
      (pollStdioStreamsFnSpec ufds nfds ufdsBs rem outBs errBs) := by
  intro rb retAddr cap halign hdf hcap
  rw [hpl.poll_addr]
  dsimp only [pollStdioStreamsFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine io_reaches_pure_mid fun ⟨hufds, hnfds, hpos, hmax, hto0, hvalid⟩ => ?_
  unfold pollSyscallCodeBundle
  have hgen := poll_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.ptsTo ufds .full ufdsBs ∗ X86.stdinOwn rem ∗ X86.stdoutOwn outBs ∗ X86.stderrOwn errBs)
    (Q := X86.ptsTo ufds .full (AtomSep.ppollClearRevents ufdsBs) ∗ X86.stdinOwn rem ∗
      X86.stdoutOwn outBs ∗ X86.stderrOwn errBs)
    rfl hpl halign hdf hcap fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
      (X86.Reaches.frame
        (CodeAtomLoaded syscallAtom pl ∗ CodeAtomLoaded errno_locationAtom pl ∗
          tlsRes none ∗ x86V4Arch.ditInv .erased) hgen)
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut =>
      X86.pure_sepConj_elim_left fun ⟨hpres, hrax⟩ => ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    refine X86.sepConj_mono (X86.pure_intro hpres) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    exact X86.sepConj_mono_left _ (X86.pure_intro (by rw [readCallConvRets_sysv6, hrax]))
  · have hto' : (rbSys.regs.get .rdx).truncate 32 = 0#32 := by
      change (rbSys.readReg64 .rdx).truncate 32 = 0#32
      rw [hrdx, truncate32_signExtend64]; exact hto0
    have hrdi_eq : rbSys.regs.get .rdi = ufds := hrdi.trans hufds
    have hrsi_eq : ((rbSys.regs.get .rsi).truncate 32).toNat = nfds := by
      change ((rbSys.readReg64 .rsi).truncate 32).toNat = nfds; rw [hrsi]; exact hnfds
    have hstep := X86.Reaches.step_syscall_poll_stdio_streams
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr syscall_cp_cAtomId + 23#64) (rb := rbSys)
      (ufdsBs := ufdsBs) (rem := rem) (outBs := outBs) (errBs := errBs)
      hnr (by rw [hrsi_eq]; exact hpos) (by rw [hrsi_eq]; exact hmax)
      hto' (by rw [hrsi_eq]; exact hvalid)
    have h25 : pl.atomAddr syscall_cp_cAtomId + 23#64 + 2#64 = pl.atomAddr syscall_cp_cAtomId + 25#64 := bv64_add_ofNat _ _ _
    rw [hrdi_eq, h25] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

end VerifiedLibraries.MuslRustX86

end
