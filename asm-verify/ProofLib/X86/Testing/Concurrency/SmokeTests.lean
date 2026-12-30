/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Process
public import ProofLib.X86.Concurrent.Adequacy
public import ProofLib.X86.Concurrent.Ghost
public import ProofLib.X86.Concurrent.SyscallSteps
import ProofLib.X86.Concurrent.Steps
import ProofLib.X86.Concurrent.Ipm
import ProofLib.X86.Concurrent.SeqLift

/-!
# Smoke & Integration Tests for `ProofLib.X86.Concurrent`

Exercises every layer of the sequentially-consistent (SC) multi-threaded x86-64 separation logic
(`Cameras`, `World`, `Invariants`, `Ghost`, `Wp`, `Adequacy`, `Steps`, `SyscallSteps`, `Ipm`,
`SeqLift`): cameras/namespaces/`GhostVarUR`/`SpinLockInv`, `xchg`/`mov` spinlock steps, `SYS_futex`
wait/wake/bitset/requeue/cmp_requeue/wake_op, `SeqLift` on `nop`, and an end-to-end 2-thread
`SYS_clone` + `LOCK XADD` + `SYS_exit` + `SYS_exit_group(0)` proof through
`mt_wp_adequacy_processPartialRunsTo`.
-/

set_option autoImplicit false
local stepindex Nat

namespace ProofLib.X86.Testing.Concurrency.SmokeTests

open AsmCore AsmCore.Process _root_.X86 _root_.X86.World _root_.X86.Process _root_.X86.Concurrent
open Iris Iris.BI

/-! ## 1. `Cameras`, `Ghost`, `Invariants`, `Steps`, `SyscallSteps`, & `Ipm` Unit Tests -/

/-- Exercises later credits, single-to-multi spawn transition, fractional halves, and namespaces. -/
public theorem cameras_and_namespaces_smoke (N : X86.Concurrent.Namespace) (m : Nat) :
    (lcAuth (m + 1) • lcFrag 1 ~~> lcAuth m) ∧ (spawnAuth false • spawnSingle (.own 1) ~~> spawnAuth true • spawnMulti) ∧
    ¬ ✓ (spawnSingle (.own 1) • spawnMulti) ∧ ((DFrac.own (Qp.half 1) : DFrac) • DFrac.own (Qp.half 1) = DFrac.own 1) ∧
    (nsLeft N).mask ## (nsRight N).mask :=
  ⟨lc_update_consume_one m, spawn_transition_update, spawnSingle_multi_invalid (.own 1), dfrac_half_op_half, nsDisjoint N⟩

/-- Exercises `GhostVarUR` allocation, half-splitting, `ghostHalf_update`, and `spinLock_alloc`. -/
public theorem ghostVar_and_spinLockAlloc_smoke (N : X86.Concurrent.Namespace) (E : CoPset) (lockAddr : BitVec 64) :
    ptsTo32 (Extra := singleExtra (GhostVarUR (BitVec 64))) lockAddr (.own 1) 0#32 ⊢
      |={E, E}=> iprop(∃ γ : Iris.GName, inv N (SpinLockInv lockAddr (ghostVar γ (.own 1) 42#64))) := by
  let Ex := singleExtra (GhostVarUR (BitVec 64))
  have hGv : (iprop(emp) : X86MtIPropFor Ex) ⊢ |={E, E}=> iprop(∃ γ : Iris.GName, ghostVar γ (.own 1) 42#64) :=
    (ghostVar_alloc_fupd (Extra := Ex) E 0#64).trans ((_root_.X86.Concurrent.fupd_mono (Iris.BI.exists_elim fun γ =>
      ((ghostHalf_split (Extra := Ex) γ 0#64).trans (((ghostHalf_update (Extra := Ex) γ 0#64 0#64 42#64).trans
        (Iris.BIUpdate.mono (ghostHalf_combine (Extra := Ex) γ 42#64))).trans _root_.X86.Concurrent.bupd_fupd)).trans
        (_root_.X86.Concurrent.fupd_mono (Iris.BI.exists_intro (Ψ := fun γ => ghostVar (Extra := Ex) γ (.own 1) 42#64) γ)))).trans
      _root_.X86.Concurrent.fupd_trans)
  refine (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl hGv)).trans
    ((_root_.X86.Concurrent.fupd_frame_l.trans (_root_.X86.Concurrent.fupd_mono ?_)).trans _root_.X86.Concurrent.fupd_trans)
  mt_start as ⟨hPts, hEx⟩; mt_cases hEx as ⟨%γ, hG⟩
  mt_apply ((spinLock_alloc (Extra := Ex) N E lockAddr (ghostVar γ (.own 1) 42#64)).trans
    (_root_.X86.Concurrent.fupd_mono (Iris.BI.exists_intro (Ψ := fun γ => inv N (SpinLockInv lockAddr (ghostVar (Extra := Ex) γ (.own 1) 42#64))) γ))); mt_frame

/-- Transparent spinlock invariant body for testing `wpStop_inv_xchgMem32` / `wpStop_inv_store32`. -/
@[expose] public def TestLockInv {Extra : ExtraGF} (lockAddr : BitVec 64) (R : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop(∃ b : Bool, ptsTo32 lockAddr (.own 1) (if b then 1#32 else 0#32) ∗ if b then emp else R)

/-- Spinlock try-acquire (`xchg [rdi], eax`) and release (`mov [rdi], edx`) over `TestLockInv`. -/
public theorem spinLock_tryAcquire_and_release_smoke
    {Extra : ExtraGF} {stop : MtState → List _root_.X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {pc lockAddr : BitVec 64} {R : X86MtIPropFor Extra} {rb : X86Regs}
    (hsub : N.mask ⊆ E) (hrdi : rb.readReg64 .rdi = lockAddr) (heax : rb.readReg32 .rax = 1#32) (hedx : rb.readReg32 .rdx = 0#32)
    (hAcq : ∀ oldV : BitVec 32, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.writeReg32 .rax oldV) ∗
        (if oldV == 0#32 then R else emp)) ⊢ wpStop Program.pureMem stop tid E (pc + 2#64) WorkerExitAlways cpuPre)
    (hRel : iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb) ⊢ wpStop Program.pureMem stop tid E (pc + 2#64) WorkerExitAlways cpuPre) :
    (iprop(inv N (TestLockInv lockAddr R) ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc [0x87#8, 0x07#8] ∗ regsOwnAt tid rb) ⊢
      wpStop Program.pureMem stop tid E pc WorkerExitAlways cpuPre) ∧
    (iprop(inv N (TestLockInv lockAddr R) ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc [0x89#8, 0x17#8] ∗ regsOwnAt tid rb ∗ R) ⊢
      wpStop Program.pureMem stop tid E pc WorkerExitAlways cpuPre) := by
  have hva : evalEffectiveOffsetRegs rb pc { base := some .rdi } 2 = lockAddr := by simp [evalEffectiveOffsetRegs, hrdi]
  constructor
  · have hStep : iprop(inv N (TestLockInv lockAddr R) ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes pc [0x87#8, 0x07#8] ∗ regsOwnAt tid rb ∗ emp) ⊢
        wpStop Program.pureMem stop tid E pc WorkerExitAlways cpuPre := by
      refine wpStop_inv_xchgMem32 (I := TestLockInv lockAddr R) (R := iprop(emp)) (Rest := fun oldV => if oldV == 0#32 then R else emp)
        hsub (program_pureMem_externAt_none pc) (by decide : _root_.X86.decode [0x87#8, 0x07#8] = some (.xchgMem .D32 { base := some .rdi } (.reg .rax), 2))
        (by decide) (by decide) (by decide) rfl hva ?_ ?_
      · unfold TestLockInv; mt_start as ⟨hB, _⟩; mt_cases hB as ⟨%b, ⟨hPts, hRes⟩⟩
        cases b
        · mt_mod_intro; mt_exists (0#32 : BitVec 32); simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; mt_frame
        · mt_mod_intro; mt_exists (1#32 : BitVec 32); simp only [↓reduceIte, show (1#32 == 0#32) = false by decide]; mt_frame
      · intro oldV; mt_start as ⟨hLc1, ⟨hRegs1, ⟨hPts1, hRest⟩⟩⟩; rw [heax]; mt_mod_intro
        mt_split_l [hPts1]; { unfold TestLockInv; mt_exists true; simp only [↓reduceIte]; mt_frame }; mt_apply (hAcq oldV); mt_frame
    mt_start as ⟨#hInv, ⟨hLc, ⟨#hCode, hRegs⟩⟩⟩; mt_apply hStep; mt_frame
  · refine wpStop_inv_store32 (I := TestLockInv lockAddr R) (R := R) (Rest := fun _ => R)
      hsub (program_pureMem_externAt_none pc) (by decide : _root_.X86.decode [0x89#8, 0x17#8] = some (.mov .D32 (.mem { base := some .rdi }) (.reg .rdx), 2))
      (by decide) (by decide) (by decide) rfl hva
      (by unfold TestLockInv; mt_start as ⟨hB, hR⟩; mt_cases hB as ⟨%b, ⟨hPts, _⟩⟩; mt_mod_intro; mt_exists (if b then 1#32 else 0#32); mt_frame)
      (fun _ => by
        mt_start as ⟨hLc, ⟨hRegs, ⟨hPts, hR⟩⟩⟩; rw [hedx]; mt_mod_intro
        mt_split_l [hPts, hR]; { unfold TestLockInv; mt_exists false; simp only [Bool.false_eq_true, ↓reduceIte]; mt_frame }; mt_apply hRel; mt_frame)

/-- Exercises `SYS_futex` (`FUTEX_WAIT_PRIVATE` over a timeless invariant and `FUTEX_WAKE_PRIVATE`). -/
public theorem futex_wait_and_wake_smoke
    {Extra : ExtraGF} {stop : MtState → List _root_.X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {N : X86.Concurrent.Namespace} {pc uaddr : BitVec 64} {rbW rbK : X86Regs}
    (halign : uaddr.toNat % 4 = 0) (hva : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hW : rbW.readReg64 .rax = __NR_futex ∧ rbW.readReg32 .rsi = FUTEX_WAIT_PRIVATE ∧ rbW.readReg64 .r10 = 0#64 ∧ rbW.readReg64 .rdi = uaddr)
    (hK : rbK.readReg64 .rax = __NR_futex ∧ rbK.readReg32 .rsi = FUTEX_WAKE_PRIVATE ∧ rbK.readReg64 .rdi = uaddr)
    (hContW : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rbW ret rcx' r11') ∗ emp) ⊢ wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre)
    (hContK : ∀ (n : Nat) (rcx' r11' : BitVec 64), n ≤ (if (rbK.readReg32 .rdx).toInt ≤ 0 then 1 else (rbK.readReg32 .rdx).toNat) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rbK (BitVec.ofNat 64 n) rcx' r11') ∗ emp) ⊢ wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre) :
    (iprop(inv N (∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v) ∗ codeBytes pc syscallBytes ∗ regsOwnAt tid rbW ∗ emp) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways cpuPre) ∧
    (iprop(codeBytes (Extra := Extra) pc syscallBytes ∗ regsOwnAt tid rbK ∗ emp) ⊢ wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways cpuPre) :=
  ⟨wpStop_futex_wait_private_inv_timeless (I := iprop(∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v))
      rfl (program_pureMem_externAt_none pc) hW.1 hW.2.1 hW.2.2.1 hW.2.2.2 halign N.sub_top
      (Iris.BI.exists_elim fun v => (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro
        (Iris.BI.emp_sep.mp.trans (Iris.BI.exists_intro (Ψ := fun a => ptsTo32 (Extra := Extra) uaddr (.own 1) a) v))))).trans
        (Iris.BI.exists_intro (Ψ := fun v => iprop(ptsTo32 (Extra := Extra) uaddr (.own 1) v ∗ (ptsTo32 uaddr (.own 1) v -∗ ∃ a, ptsTo32 uaddr (.own 1) a))) v)) hContW,
   wpStop_futex_wake_private rfl (program_pureMem_externAt_none pc) hK.1 hK.2.1 hK.2.2 halign hva hContK⟩

/-- Exercises `SYS_futex` `FUTEX_WAIT_BITSET_PRIVATE` (`R10 = 0`, `R9 = FUTEX_BITSET_MATCH_ANY`)
    over a timeless invariant. -/
public theorem futex_wait_bitset_smoke
    {Extra : ExtraGF} {stop : MtState → List _root_.X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {N : X86.Concurrent.Namespace} {pc uaddr : BitVec 64} {rbW : X86Regs}
    (halign : uaddr.toNat % 4 = 0)
    (hW : rbW.readReg64 .rax = __NR_futex ∧ rbW.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE ∧
      rbW.readReg64 .r10 = 0#64 ∧ rbW.readReg32 .r9 = FUTEX_BITSET_MATCH_ANY ∧
      rbW.readReg64 .rdi = uaddr)
    (hContW : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rbW ret rcx' r11') ∗ emp) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre) :
    iprop(inv N (∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v) ∗
          codeBytes pc syscallBytes ∗ regsOwnAt tid rbW ∗ emp) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways cpuPre :=
  wpStop_futex_wait_bitset_private_inv_timeless
    (I := iprop(∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v))
    rfl (program_pureMem_externAt_none pc) hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2 halign N.sub_top
    (Iris.BI.exists_elim fun v => (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro
      (Iris.BI.emp_sep.mp.trans (Iris.BI.exists_intro (Ψ := fun a => ptsTo32 (Extra := Extra) uaddr (.own 1) a) v))))).trans
      (Iris.BI.exists_intro (Ψ := fun v => iprop(ptsTo32 (Extra := Extra) uaddr (.own 1) v ∗ (ptsTo32 uaddr (.own 1) v -∗ ∃ a, ptsTo32 (Extra := Extra) uaddr (.own 1) a))) v))
    hContW

/-- Exercises `FUTEX_WAIT_BITSET_PRIVATE` and `FUTEX_WAKE_BITSET_PRIVATE` with a non-`MATCH_ANY`
    bitset mask (`0x5#32`). -/
public theorem futex_wait_and_wake_bitset_mask_smoke
    {Extra : ExtraGF} {stop : MtState → List _root_.X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {N : X86.Concurrent.Namespace} {pc uaddr : BitVec 64} {rbW rbK : X86Regs}
    (halign : uaddr.toNat % 4 = 0) (hva : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hW : rbW.readReg64 .rax = __NR_futex ∧ rbW.readReg32 .rsi = FUTEX_WAIT_BITSET_PRIVATE ∧
      rbW.readReg64 .r10 = 0#64 ∧ rbW.readReg32 .r9 = 0x5#32 ∧ rbW.readReg64 .rdi = uaddr)
    (hK : rbK.readReg64 .rax = __NR_futex ∧ rbK.readReg32 .rsi = FUTEX_WAKE_BITSET_PRIVATE ∧
      rbK.readReg32 .r9 = 0x5#32 ∧ rbK.readReg64 .rdi = uaddr)
    (hContW : ∀ ret rcx' r11' : BitVec 64, (ret = 0#64 ∨ ret = -EAGAIN) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rbW ret rcx' r11') ∗ emp) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre)
    (hContK : ∀ (n : Nat) (rcx' r11' : BitVec 64),
      n ≤ (if (rbK.readReg32 .rdx).toInt ≤ 0 then 1 else (rbK.readReg32 .rdx).toNat) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rbK (BitVec.ofNat 64 n) rcx' r11') ∗ emp) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre) :
    (iprop(inv N (∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v) ∗
           codeBytes pc syscallBytes ∗ regsOwnAt tid rbW ∗ emp) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways cpuPre) ∧
    (iprop(codeBytes (Extra := Extra) pc syscallBytes ∗ regsOwnAt tid rbK ∗ emp) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways cpuPre) :=
  ⟨wpStop_futex_wait_bitset_mask_private_inv_timeless
      (I := iprop(∃ v : BitVec 32, ptsTo32 (Extra := Extra) uaddr (.own 1) v))
      rfl (program_pureMem_externAt_none pc) hW.1 hW.2.1 hW.2.2.1 (by rw [hW.2.2.2.1]; decide)
      hW.2.2.2.2 halign N.sub_top
      (Iris.BI.exists_elim fun v => (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro
        (Iris.BI.emp_sep.mp.trans (Iris.BI.exists_intro (Ψ := fun a => ptsTo32 (Extra := Extra) uaddr (.own 1) a) v))))).trans
        (Iris.BI.exists_intro (Ψ := fun v => iprop(ptsTo32 (Extra := Extra) uaddr (.own 1) v ∗ (ptsTo32 uaddr (.own 1) v -∗ ∃ a, ptsTo32 uaddr (.own 1) a))) v))
      hContW,
   wpStop_futex_wake_bitset_private rfl (program_pureMem_externAt_none pc) hK.1 hK.2.1
      (by rw [hK.2.2.1]; decide) hK.2.2.2 halign hva hContK⟩

/-- Exercises `FUTEX_REQUEUE_PRIVATE` and `FUTEX_CMP_REQUEUE_PRIVATE` (both `-EAGAIN` mismatch and
    successful wake+requeue branches). -/
public theorem futex_requeue_and_cmp_requeue_smoke
    {Extra : ExtraGF} {stop : MtState → List _root_.X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {pc uaddr uaddr2 : BitVec 64} {dq : DFrac} {curVal : BitVec 32} {rbR rbC : X86Regs}
    (halign1 : uaddr.toNat % 4 = 0) (hva1 : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (halign2 : uaddr2.toNat % 4 = 0) (hva2 : uaddr2.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (hR : rbR.readReg64 .rax = __NR_futex ∧ rbR.readReg32 .rsi = FUTEX_REQUEUE_PRIVATE ∧
      rbR.readReg64 .rdi = uaddr ∧ rbR.readReg64 .r8 = uaddr2 ∧
      0 ≤ (rbR.readReg32 .rdx).toInt ∧ 0 ≤ (rbR.readReg32 .r10).toInt)
    (hC : rbC.readReg64 .rax = __NR_futex ∧ rbC.readReg32 .rsi = FUTEX_CMP_REQUEUE_PRIVATE ∧
      rbC.readReg64 .rdi = uaddr ∧ rbC.readReg64 .r8 = uaddr2 ∧
      0 ≤ (rbC.readReg32 .rdx).toInt ∧ 0 ≤ (rbC.readReg32 .r10).toInt)
    (hContR : ∀ (n : Nat) (rcx' r11' : BitVec 64),
      n ≤ (rbR.readReg32 .rdx).toNat + (rbR.readReg32 .r10).toNat →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (syscallRetRegs rbR (BitVec.ofNat 64 n) rcx' r11') ∗ emp) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre)
    (hContCMis : curVal ≠ rbC.readReg32 .r9 → ∀ rcx' r11' : BitVec 64,
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
        regsOwnAt tid (syscallRetRegs rbC (-EAGAIN) rcx' r11') ∗ emp) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre)
    (hContCMatch : curVal = rbC.readReg32 .r9 → ∀ (n : Nat) (rcx' r11' : BitVec 64),
      n ≤ (rbC.readReg32 .rdx).toNat + (rbC.readReg32 .r10).toNat →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr dq curVal ∗
        regsOwnAt tid (syscallRetRegs rbC (BitVec.ofNat 64 n) rcx' r11') ∗ emp) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre) :
    (iprop(codeBytes (Extra := Extra) pc syscallBytes ∗ regsOwnAt tid rbR ∗ emp) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways cpuPre) ∧
    (iprop(codeBytes (Extra := Extra) pc syscallBytes ∗ regsOwnAt tid rbC ∗ ptsTo32 uaddr dq curVal ∗ emp) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways cpuPre) :=
  ⟨wpStop_futex_requeue_private rfl (program_pureMem_externAt_none pc)
      hR.1 hR.2.1 hR.2.2.1 halign1 hva1 hR.2.2.2.1 halign2 hva2 hR.2.2.2.2.1 hR.2.2.2.2.2 hContR,
   wpStop_futex_cmp_requeue_private rfl (program_pureMem_externAt_none pc)
      hC.1 hC.2.1 hC.2.2.1 halign1 hC.2.2.2.1 halign2 hva2 hC.2.2.2.2.1 hC.2.2.2.2.2 hContCMis hContCMatch⟩

/-- Exercises `FUTEX_WAKE_OP_PRIVATE` (`FUTEX_OP_ADD` `+1` and `FUTEX_OP_CMP_EQ` `== 0`) updating
    `ptsTo32 uaddr2 (.own 1) 0#32` atomically to `1#32`. -/
public theorem futex_wake_op_smoke
    {Extra : ExtraGF} {stop : MtState → List _root_.X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {pc uaddr uaddr2 : BitVec 64} {rb : X86Regs}
    (halign1 : uaddr.toNat % 4 = 0) (hva1 : uaddr.toNat + 4 ≤ X86_USER_VA_LIMIT.toNat)
    (halign2 : uaddr2.toNat % 4 = 0)
    (hOp : rb.readReg64 .rax = __NR_futex ∧ rb.readReg32 .rsi = FUTEX_WAKE_OP_PRIVATE ∧
      rb.readReg64 .rdi = uaddr ∧ rb.readReg64 .r8 = uaddr2 ∧
      rb.readReg32 .r9 = 0x10001000#32)
    (hCont : ∀ (n : Nat) (rcx' r11' : BitVec 64),
      n ≤ (if (rb.readReg32 .rdx).toInt ≤ 0 then 1 else (rb.readReg32 .rdx).toNat) +
          (if !true then 0 else if (rb.readReg32 .r10).toInt ≤ 0 then 1 else (rb.readReg32 .r10).toNat) →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ ptsTo32 uaddr2 (.own 1) 1#32 ∗
        regsOwnAt tid (syscallRetRegs rb (BitVec.ofNat 64 n) rcx' r11') ∗ emp) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 2#64) WorkerExitAlways cpuPre) :
    iprop(codeBytes (Extra := Extra) pc syscallBytes ∗ regsOwnAt tid rb ∗
          ptsTo32 uaddr2 (.own 1) 0#32 ∗ emp) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways cpuPre :=
  wpStop_futex_wake_op_private rfl (program_pureMem_externAt_none pc)
    hOp.1 hOp.2.1 hOp.2.2.1 halign1 hva1 hOp.2.2.2.1 halign2
    (by rw [hOp.2.2.2.2]; decide) (by rw [hOp.2.2.2.2]; decide) hCont

/-! ## 2. `SeqLift` Unit Test (`nop` via `SeqReaches.to_wpStop`) -/

/-- Lifts a pure sequential x86-64 `nop` step into `wpStop` via `SeqReaches.step_pure_det`. -/
public theorem seqLift_nop_smoke
    {Extra : ExtraGF} {stop : MtState → List _root_.X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : X86Regs}
    (hCont : iprop(codeBytes (Extra := Extra) pc [0x90#8] ∗ regsOwnAt tid rb) ⊢ wpStop Program.pureMem stop tid E (pc + 1#64) (fun _ _ => True) cpuPre) :
    iprop(codeBytes (Extra := Extra) pc [0x90#8] ∗ regsOwnAt tid rb) ⊢ wpStop Program.pureMem stop tid E pc (fun _ _ => True) cpuPre := by
  have hdec : _root_.X86.decode [0x90#8] = some (.nop, 1) := by decide
  have hseq : SeqReaches (Extra := Extra) Program.pureMem tid pc iprop(codeBytes pc [0x90#8] ∗ regsOwnAt tid rb)
      (fun pc' => iprop(⌜pc' = pc + 1#64⌝ ∗ codeBytes pc [0x90#8] ∗ regsOwnAt tid rb)) :=
    SeqReaches.step_pure_det (pc := pc) (nextPc := pc + 1#64) (bs := [0x90#8]) (inst := .nop) (rb := rb) (rb' := rb)
      rfl (program_pureMem_externAt_none pc) (by decide) (by decide) hdec (by decide) (by decide) fun s hrun hrip hrb hvec hkm => by
        subst hrb; simp [execInstPure, execInstWithSvc, CpuState.setRip, EvalResult.pure, X86Regs.ofState, hrip, hrun, hvec, hkm]
  exact hseq.to_wpStop (alwaysPureStepPreserved_true Program.pureMem tid) fun pc' => by
    mt_start as ⟨%hpc', hRest⟩; subst hpc'; mt_apply hCont; mt_exact hRest

/-! ## 3. End-to-End 2-Thread x86-64 Integration Test through `mt_wp_adequacy_processPartialRunsTo` -/

/-- Contiguous 37-byte x86-64 program: `SYS_clone`, `cmp rax, 0; jz +17`, concurrent
    `lock xadd [rbx], rbp`, worker `SYS_exit`, and main `SYS_exit_group(0)`. -/
@[expose] public def twoThreadProgBytes : List (BitVec 8) :=
  [0x0f#8, 0x05#8, 0x48#8, 0x83#8, 0xf8#8, 0x00#8, 0x74#8, 0x11#8, -- [0..8)   clone; cmp rax,0; jz +17
   0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x2b#8, 0xb8#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8, -- [8..18)  parent: xadd; mov eax,231
   0xbf#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x0f#8, 0x05#8,         -- [18..25) mov edi,0; syscall
   0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x2b#8, 0xb8#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x0f#8, 0x05#8] -- [25..37) child: xadd; mov eax,60; syscall

private theorem wpStop_mov_imm32
    {stop : MtState → List _root_.X86.Effect → Prop} {tid : Tid} {pc : BitVec 64} {bs : List (BitVec 8)}
    {reg : Reg64} {imm : BitVec 64} {rb : X86Regs} {R : X86MtIPropFor emptyExtra}
    (hdec : _root_.X86.decode bs = some (.mov .D32 (.reg reg) (.imm imm), 5)) (hlen : bs.length = 5)
    (hCont : iprop((£ 1 : X86MtIPropFor emptyExtra) ∗ regsOwnAt tid (rb.writeReg32 reg (imm.truncate 32)) ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ (pc + 5#64) WorkerExitAlways CpuProfile.Valid) :
    iprop(codeBytes (Extra := emptyExtra) pc bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways CpuProfile.Valid := by
  refine wpStop_pure_step_eval_det (program_pureMem_externAt_none pc) hdec (by decide) (by omega) (by omega) (by intro h; cases h) rfl (fun s _ hrip hrb _ _ _ => ?_) hCont (hvecExec := fun h => h)
  have hmask : BitVec.setWidth 32 (imm &&& opSizeMask .D32) = BitVec.setWidth 32 imm := by
    rw [BitVec.setWidth_and, show BitVec.setWidth 32 (opSizeMask .D32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes]
  subst hrb; simp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.writeRegSize,
    CpuState.writeReg32, CpuState.setRip, X86Regs.writeReg32, X86Regs.withState, X86Regs.ofState, EvalResult.pure, hrip, BitVec.truncate, hmask]

private theorem wpStop_cmp_jz_split
    {stop : MtState → List _root_.X86.Effect → Prop} {tid : Tid} {pc : BitVec 64} {rb : X86Regs} {R : X86MtIPropFor emptyExtra}
    (hNext : ∀ rb', (∀ r, rb'.readReg64 r = rb.readReg64 r) → iprop((£ 1 : X86MtIPropFor emptyExtra) ∗ regsOwnAt tid rb' ∗ R) ⊢
        wpStop Program.pureMem stop tid ⊤ (if rb.readReg64 .rax == 0#64 then pc + 23#64 else pc + 6#64) WorkerExitAlways CpuProfile.Valid) :
    iprop(codeBytes (Extra := emptyExtra) pc [0x48#8, 0x83#8, 0xf8#8, 0x00#8] ∗ codeBytes (pc + 4#64) [0x74#8, 0x11#8] ∗ regsOwnAt tid rb ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways CpuProfile.Valid := by
  have hdecC : _root_.X86.decode [0x48#8, 0x83#8, 0xf8#8, 0x00#8] = some (.alu .cmp .Q64 (.reg .rax) (.imm 0#64), 4) := by decide
  have hdecJ : _root_.X86.decode [0x74#8, 0x11#8] = some (.jccRel .e 17#64, 2) := by decide
  let rb1 := rb.setRFlags (computeSub .Q64 (rb.readReg64 .rax) 0#64 false rb.rflags.df).2
  have hzf : rb1.rflags.zf = (rb.readReg64 .rax == 0#64) := computeSub_Q64_zf _ _ _
  have hCmp := wpStop_pure_step_eval_det (Extra := emptyExtra) (prog := Program.pureMem) (stop := stop) (always := WorkerExitAlways)
    (cpuPre := CpuProfile.Valid) (tid := tid) (E := ⊤) (rip := pc) (rip' := pc + 4#64) (rb := rb) (rb' := rb1)
    (R := iprop(codeBytes (pc + 4#64) [0x74#8, 0x11#8] ∗ R)) (program_pureMem_externAt_none pc) hdecC (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun s _ hrip hrb _ _ _ => by
      subst hrb; simp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand, CpuState.readRegSize, CpuState.readReg64,
        CpuState.setRFlags, CpuState.setRip, X86Regs.setRFlags, X86Regs.withState, X86Regs.readReg64, X86Regs.ofState, EvalResult.pure,
        hrip, Bool.false_eq_true, ↓reduceIte, opSizeMask, BitVec.zero_and, rb1])
    (by
      mt_start as ⟨_, ⟨hRegs1, ⟨#hCJ, hR1⟩⟩⟩
      have hJ := wpStop_pure_step_eval_det (Extra := emptyExtra) (prog := Program.pureMem) (stop := stop) (always := WorkerExitAlways)
        (cpuPre := CpuProfile.Valid) (tid := tid) (E := ⊤) (rip := pc + 4#64)
        (rip' := if rb.readReg64 .rax == 0#64 then pc + 23#64 else pc + 6#64) (rb := rb1) (rb' := rb1) (R := R)
        (program_pureMem_externAt_none (pc + 4#64)) hdecJ (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun s _ hrip hrb _ _ _ => by
          have hszf : s.rflags.zf = (rb.readReg64 .rax == 0#64) := by have := congrArg X86Regs.rflags hrb; simp [X86Regs.ofState] at this; rw [this, hzf]
          have hpc2 : pc + 4#64 + 2#64 = pc + 6#64 := by bv_omega
          have hpc1 : pc + 6#64 + 17#64 = pc + 23#64 := by bv_omega
          rw [← hrb]; simp only [execInstPure, execInstWithSvc, evalCond, CpuState.setRip, X86Regs.withState, X86Regs.ofState, EvalResult.pure, hrip, hszf, hpc2, hpc1])
        (hNext rb1 fun _ => rfl)
      mt_apply hJ; mt_frame) (hvecExec := fun h => h)
  mt_start as ⟨#hCC, ⟨#hCJ, ⟨hRegs, hR⟩⟩⟩; mt_apply hCmp; mt_frame

private theorem wpStop_lockXadd_inv
    {stop : MtState → List _root_.X86.Effect → Prop} {tid : Tid} {N : X86.Concurrent.Namespace} {pc counterAddr : BitVec 64} {rb : X86Regs} {R : X86MtIPropFor emptyExtra}
    (hrbx : rb.readReg64 .rbx = counterAddr)
    (hCont : ∀ rb' : X86Regs, iprop(regsOwnAt (Extra := emptyExtra) tid rb' ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ (pc + 5#64) WorkerExitAlways CpuProfile.Valid) :
    iprop(inv N (∃ v : BitVec 64, ptsTo64 counterAddr (.own 1) v) ∗ (£ 1 : X86MtIPropFor emptyExtra) ∗
          codeBytes pc [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x2b#8] ∗ regsOwnAt tid rb ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ pc WorkerExitAlways CpuProfile.Valid :=
  wpStop_inv_lockXadd64 (I := iprop(∃ v : BitVec 64, ptsTo64 counterAddr (.own 1) v)) (ea := counterAddr) (Rest := fun _ => R)
    N.sub_top (program_pureMem_externAt_none pc)
    (by decide : _root_.X86.decode [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x2b#8] = some (.lockXadd .Q64 { base := some .rbx } (.reg .rbp), 5))
    (by decide) (by decide) (by decide) rfl (by simp [evalEffectiveOffsetRegs, hrbx])
    (by mt_start as ⟨hI, hF⟩; mt_cases hI as ⟨%v, hP⟩; mt_mod_intro; mt_exists v; mt_frame)
    (fun oldV => by
      mt_start as ⟨_, ⟨hRegs1, ⟨hPts1, hR1⟩⟩⟩; mt_mod_intro
      mt_split_l [hPts1]; { mt_exists (oldV + rb.readReg64 .rbp); mt_exact hPts1 }; mt_apply (hCont _); mt_frame)

/-- End-to-end 2-thread x86-64 SC concurrent integration theorem proved through
    `mt_wp_adequacy_processPartialRunsTo` (`SYS_clone`, concurrent `LOCK XADD`, worker `SYS_exit`,
    and main `SYS_exit_group(0)`). -/
public theorem twoThread_clone_lockXadd_exit_adequacy
    {s0 : _root_.X86.State} {f0 : X86MtMachineFrag} {counterAddr : BitVec 64}
    (hrun : s0.status = .Running) (hcpu : CpuProfile.Valid s0.cpu) (hvec : s0.vecHi = VecHiFile.empty)
    (hkm : s0.kmasks = KMaskRegFile.empty) (hva : X86UserVaMapped s0.mem) (hsig : X86MtSigStateInv (GhostMtState.ofSingle s0))
    (hrel : X86MtMachineRelProp (GhostMtState.ofSingle s0) f0) (hrax : (X86Regs.ofState s0).readReg64 .rax = __NR_clone)
    (hrdi : (X86Regs.ofState s0).readReg64 .rdi = 0x50f00#64) (hrbx : (X86Regs.ofState s0).readReg64 .rbx = counterAddr)
    (hInit : ownMtFrag (Extra := emptyExtra) f0 ⊢
      iprop(regsOwnAt mainTid (X86Regs.ofState s0) ∗ codeBytes s0.rip twoThreadProgBytes ∗ ptsTo64 counterAddr (.own 1) 0#64 ∗ stdoutOwn [] ∗ stderrOwn [])) :
    _root_.X86.Process.ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0)
      (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ out.stderr = []) (fun _ => False) (fun _ _ => True) WorkerExitAlways := by
  let pc := s0.rip; let rb0 := X86Regs.ofState s0; let N_cnt := nsLeft nsRoot
  let stop := termStop (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ out.stderr = []) (fun _ => False) (fun _ _ => True)
  let I_cnt : X86MtIPropFor emptyExtra := iprop(∃ v : BitVec 64, ptsTo64 counterAddr (.own 1) v)
  have slice : ∀ (off len : Nat) (hb : off + len ≤ twoThreadProgBytes.length),
      codeBytes (Extra := emptyExtra) pc twoThreadProgBytes ⊢ codeBytes (pc + BitVec.ofNat 64 off) ((twoThreadProgBytes.drop off).take len) :=
    fun off len hb => codeBytes_subslice hb (by decide)
  refine mt_wp_adequacy_processPartialRunsTo (Extra := emptyExtra) (cpuPre := CpuProfile.Valid)
    hrun hcpu hvec hkm hva hsig hrel (workerExitAlways_ofSingle hrun) alwaysSpuriousWakePreserved_workerExitAlways ((Iris.BI.sep_mono .rfl hInit).trans ?_)
  have hAlloc : ptsTo64 (Extra := emptyExtra) counterAddr (.own 1) 0#64 ⊢ |={⊤, ⊤}=> inv N_cnt I_cnt :=
    (Iris.BI.exists_intro (0#64 : BitVec 64)).trans (inv_alloc_now N_cnt ⊤ I_cnt)
  have hPrep : iprop(singleThread (Extra := emptyExtra) (.own 1) ∗ (regsOwnAt mainTid rb0 ∗ codeBytes pc twoThreadProgBytes ∗
      ptsTo64 counterAddr (.own 1) 0#64 ∗ stdoutOwn [] ∗ stderrOwn [])) ⊢
      iprop((|={⊤, ⊤}=> inv N_cnt I_cnt) ∗ (singleThread (.own 1) ∗ regsOwnAt mainTid rb0 ∗ codeBytes pc twoThreadProgBytes ∗ stdoutOwn [] ∗ stderrOwn [])) := by
    mt_start as ⟨hS, ⟨hR0, ⟨#hP, ⟨hC, ⟨hO, hE⟩⟩⟩⟩⟩; mt_split_l [hC]; { mt_apply hAlloc; mt_exact hC }; mt_frame
  refine hPrep.trans (_root_.X86.Concurrent.fupd_frame_r.trans (_root_.X86.Concurrent.fupd_mono ?_))
  mt_start as ⟨#hInvCnt, ⟨hSingle, ⟨hRegs0, ⟨#hProg, ⟨hOut, hErr⟩⟩⟩⟩⟩
  mt_apply (wpStop_clone_first (prog := Program.pureMem) (stop := stop) (always := WorkerExitAlways) (cpuPre := CpuProfile.Valid)
    (tid := mainTid) (E := ⊤) (rip := pc) (rb := rb0) rfl (program_pureMem_externAt_none pc) hrax
    (by rw [hrdi]; decide) (by rw [hrdi]; decide) (by rw [hrdi]; decide) (by rw [hrdi]; decide) (by rw [hrdi]; decide))
  mt_split_l [hProg]; { mt_apply (by simpa [pc] using slice 0 2 (by decide)); mt_exact hProg }; mt_frame [hRegs0, hSingle]; mt_split_l []
  · mt_intro %childTid %rcxC %r11C %hChildGe2 ⟨_, hRegsC⟩; let rbC := cloneChildRegs rb0 rcxC r11C
    have hChildNeMain : childTid ≠ mainTid := by unfold Tid mainTid at *; omega
    have hChild := wpStop_cmp_jz_split (stop := stop) (tid := childTid) (pc := pc + 2#64) (rb := rbC)
      (R := iprop(codeBytes pc twoThreadProgBytes ∗ inv N_cnt I_cnt)) fun rbC1 hEqC => by
        have hraxC : (rbC.readReg64 .rax == 0#64) = true := rfl
        simp only [hraxC, ↓reduceIte]; rw [show pc + 2#64 + 23#64 = pc + 25#64 by bv_omega]; mt_start as ⟨hLcC, ⟨hRegsC1, ⟨#hP, #hIC⟩⟩⟩
        have hX := wpStop_lockXadd_inv (stop := stop) (tid := childTid) (N := N_cnt) (pc := pc + 25#64) (counterAddr := counterAddr) (rb := rbC1)
          (R := codeBytes pc twoThreadProgBytes) (by rw [hEqC .rbx]; dsimp only [rbC, cloneChildRegs]; split <;> exact hrbx) fun rbC2 => by
            rw [show pc + 25#64 + 5#64 = pc + 30#64 by bv_omega]; mt_start as ⟨hRegsC2, #hP2⟩
            have hM := wpStop_mov_imm32 (stop := stop) (tid := childTid) (pc := pc + 30#64) (bs := [0xb8#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8])
              (reg := .rax) (imm := 60#64) (rb := rbC2) (R := codeBytes pc twoThreadProgBytes) (by decide) rfl (by
                rw [show pc + 30#64 + 5#64 = pc + 35#64 by bv_omega]; mt_start as ⟨_, ⟨hRegsC3, #hP3⟩⟩
                mt_apply (wpStop_exit_worker (stop := stop) (cpuPre := CpuProfile.Valid) (tid := childTid) (rb := rbC2.writeReg32 .rax 60#32)
                  rfl (program_pureMem_externAt_none (pc + 35#64)) hChildNeMain rfl)
                mt_split_l [hP3]; { mt_apply (slice 35 2 (by decide)); mt_exact hP3 }; mt_exact hRegsC3)
            mt_apply hM; mt_split_l [hP2]; { mt_apply (slice 30 5 (by decide)); mt_exact hP2 }; mt_frame
        mt_apply hX; mt_frame [hIC, hLcC, hRegsC1]; mt_split_l [hP]; { mt_apply (slice 25 5 (by decide)); mt_exact hP }; mt_frame
    mt_apply hChild; mt_split_l [hProg]; { mt_apply (slice 2 4 (by decide)); mt_exact hProg }
    mt_split_l [hProg]; { rw [show pc + 2#64 + 4#64 = pc + 6#64 by bv_omega]; mt_apply (slice 6 2 (by decide)); mt_exact hProg }; mt_frame
  · have parentCont : ∀ (ret rcxP r11P : BitVec 64), ret ≠ 0#64 →
        iprop(codeBytes (Extra := emptyExtra) pc twoThreadProgBytes ∗ inv N_cnt I_cnt ∗
              regsOwnAt mainTid (syscallRetRegs rb0 ret rcxP r11P) ∗ stdoutOwn [] ∗ stderrOwn []) ⊢
          wpStop Program.pureMem stop mainTid ⊤ (pc + 2#64) WorkerExitAlways CpuProfile.Valid := by
      intro ret rcxP r11P hretNe; let rbP := syscallRetRegs rb0 ret rcxP r11P
      mt_start as ⟨#hProgP, ⟨#hIC, ⟨hRegsP, ⟨hOutP, hErrP⟩⟩⟩⟩
      have hPar := wpStop_cmp_jz_split (stop := stop) (tid := mainTid) (pc := pc + 2#64) (rb := rbP)
        (R := iprop(codeBytes pc twoThreadProgBytes ∗ inv N_cnt I_cnt ∗ stdoutOwn [] ∗ stderrOwn [])) fun rbP1 hEqP => by
          have hraxP : (rbP.readReg64 .rax == 0#64) = false := beq_false_of_ne hretNe
          simp only [hraxP, Bool.false_eq_true, ↓reduceIte]; rw [show pc + 2#64 + 6#64 = pc + 8#64 by bv_omega]
          mt_start as ⟨hLcP, ⟨hRegsP1, ⟨#hP, ⟨#hIC1, hIOP⟩⟩⟩⟩
          have hX := wpStop_lockXadd_inv (stop := stop) (tid := mainTid) (N := N_cnt) (pc := pc + 8#64) (counterAddr := counterAddr) (rb := rbP1)
            (R := iprop(codeBytes pc twoThreadProgBytes ∗ stdoutOwn [] ∗ stderrOwn [])) (by rw [hEqP .rbx]; exact hrbx) fun rbP2 => by
              rw [show pc + 8#64 + 5#64 = pc + 13#64 by bv_omega]; mt_start as ⟨hRegsP2, ⟨#hP2, hIO2⟩⟩
              have hM1 := wpStop_mov_imm32 (stop := stop) (tid := mainTid) (pc := pc + 13#64) (bs := [0xb8#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8])
                (reg := .rax) (imm := 231#64) (rb := rbP2) (R := iprop(codeBytes pc twoThreadProgBytes ∗ stdoutOwn [] ∗ stderrOwn [])) (by decide) rfl (by
                  rw [show pc + 13#64 + 5#64 = pc + 18#64 by bv_omega]; mt_start as ⟨_, ⟨hRegsP3, ⟨#hP3, hIO3⟩⟩⟩
                  have hM2 := wpStop_mov_imm32 (stop := stop) (tid := mainTid) (pc := pc + 18#64) (bs := [0xbf#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
                    (reg := .rdi) (imm := 0#64) (rb := rbP2.writeReg32 .rax 231#32) (R := iprop(codeBytes pc twoThreadProgBytes ∗ stdoutOwn [] ∗ stderrOwn [])) (by decide) rfl (by
                      rw [show pc + 18#64 + 5#64 = pc + 23#64 by bv_omega]; mt_start as ⟨_, ⟨hRegsP4, ⟨#hP4, ⟨hOutF, hErrF⟩⟩⟩⟩
                      mt_apply (wpStop_exit_group_stdio (stop := stop) (always := WorkerExitAlways) (cpuPre := CpuProfile.Valid) (tid := mainTid)
                        (rb := (rbP2.writeReg32 .rax 231#32).writeReg32 .rdi 0#32) (outBs := []) (errBs := []) rfl (program_pureMem_externAt_none (pc + 23#64)) rfl
                        (fun ms' _ hge hout herr => Or.inl ⟨⟨0#64, none, [], [], ms'.shared.fs⟩,
                          Or.inl ⟨0#64, by change ms'.procStatus = .Exited 0#64; simp only [MtState.procStatus, SharedLinuxState.procStatus, hge, show ((rbP2.writeReg32 .rax 231#32).writeReg32 .rdi 0#32).readReg64 .rdi = 0#64 from rfl]; decide,
                            by change (⟨0#64, none, [], [], ms'.shared.fs⟩ : ProcessOutcome) = ⟨0#64, none, ProcessOutcome.traceStreamBytes .stdout ms'.shared.trace, ProcessOutcome.traceStreamBytes .stderr ms'.shared.trace, ms'.shared.fs⟩; rw [hout, herr]⟩,
                          ⟨rfl, rfl, rfl⟩, trivial⟩))
                      mt_split_l [hP4]; { mt_apply (slice 23 2 (by decide)); mt_exact hP4 }; mt_frame)
                  mt_apply hM2; mt_split_l [hP3]; { mt_apply (slice 18 5 (by decide)); mt_exact hP3 }; mt_frame)
              mt_apply hM1; mt_split_l [hP2]; { mt_apply (slice 13 5 (by decide)); mt_exact hP2 }; mt_frame
          mt_apply hX; mt_frame [hIC1, hLcP, hRegsP1]; mt_split_l [hP]; { mt_apply (slice 8 5 (by decide)); mt_exact hP }; mt_frame
      mt_apply hPar; mt_split_l [hProgP]; { mt_apply (slice 2 4 (by decide)); mt_exact hProgP }
      mt_split_l [hProgP]; { rw [show pc + 2#64 + 4#64 = pc + 6#64 by bv_omega]; mt_apply (slice 6 2 (by decide)); mt_exact hProgP }; mt_frame
    mt_intro ⟨_, hBranch⟩; mt_cases hBranch as (hOk | hErrCl)
    · mt_cases hOk as ⟨%retTid, ⟨%rcxP, ⟨%r11P, ⟨%hret, ⟨_, hRegsP⟩⟩⟩⟩⟩
      have hretNe : BitVec.ofNat 64 retTid ≠ 0#64 := fun heq => by
        have h := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at h
        unfold Tid X86.Process.PID_MAX_LIMIT at hret; omega
      mt_apply (parentCont (BitVec.ofNat 64 retTid) rcxP r11P hretNe); mt_frame
    · mt_cases hErrCl as ⟨%err, ⟨%rcxP, ⟨%r11P, ⟨%herr, ⟨_, hRegsP⟩⟩⟩⟩⟩; mt_apply (parentCont err rcxP r11P (by rcases herr with rfl | rfl <;> decide)); mt_frame

end ProofLib.X86.Testing.Concurrency.SmokeTests
