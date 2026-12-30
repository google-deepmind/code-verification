/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Code-Independent Compiled-Binary Concurrency Protocols (`ProofLib.Arm64.Concurrent.Lib.CompiledProtocols`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Decouples reusable Iris synchronization protocols from hand-assembled `codeWords`
  lists so compiler-emitted C/Rust AArch64 instructions at arbitrary PCs and register allocations
  can invoke atomic step rules directly:
  1. **Compiled-C LSE & Syscall Step Helpers**:
     - `wpOneStep_swp32`, `wpOneStep_swpa32`, `wpOneStep_swpal32`, `wpModeStop_swp32`,
       `wpStop_swpa32` (32-bit LSE `SWP`/`SWPA`/`SWPL`/`SWPAL` step rules).
     - `wpModeStop_ldar32`, `wpStop_ldar32`, `wpModeStop_stlr32`, `wpStop_stlr32`.
     - `wpModeStop_futex_wake_private`, `wpStop_futex_wake_private`,
       `wpStop_futex_wake_private_lc`.
     - `cloneFlags_thread_sysvsem_eq`, `cloneFlags_0x50f00_valid`,
       `wpModeStop_clone_first_sysvsem`, `wpStop_clone_first_sysvsem`,
       `wpModeStop_clone_next_sysvsem`, `wpStop_clone_next_sysvsem`,
       `wpModeStop_clone_any_sysvsem`, `wpStop_clone_any_sysvsem`
       (`SYS_clone` with `CLONE_THREAD_REQUIRED | CLONE_SYSVSEM = 0x50f00`).
  2. **Code-Independent Spinlock (`CompiledSpinLockInv N l R`)**:
     - `compiledSpinLock_alloc`: allocate `CompiledSpinLockInv N l R` from `ptsTo32 l (.own 1) 0#32 ∗ R`.
     - `compiledSpinLock_swpa_step` (`[Timeless R]`, any `WpMode`, zero `£ 1`),
       `compiledSpinLock_swpa_step_lc` (arbitrary non-timeless `R` via `£ 1`), and
       `compiledSpinLock_swpa_step_lc_later` (stripping `▷ L` for Löb retry loops).
     - `compiledSpinLock_stlr_release_step` / `compiledSpinLock_stlr_release_step_div`
       (arbitrary non-timeless `R`, any `WpMode`, zero `£ 1`).
  3. **Code-Independent One-Shot Futex Latch (`CompiledLatchInv N flag γ R`)**:
     - `CompiledLatchHandle`, `LatchProducer`, `LatchConsumer`, `compiledLatch_alloc`.
     - `compiledLatch_stlr_signal_step` / `compiledLatch_stlr_signal_step_div`
       (arbitrary non-timeless `R`, any `WpMode`, zero `£ 1`).
     - `compiledLatch_ldar_poll_step` (`[Timeless R]`, any `WpMode`, zero `£ 1`),
       `compiledLatch_ldar_poll_step_lc` (arbitrary non-timeless `R` via `£ 1`), and
       `compiledLatch_ldar_poll_step_lc_later` (stripping `▷ L` for Löb wait loops).
     - `compiledLatch_futex_wait_step` and `compiledLatch_futex_wake_step` /
       `compiledLatch_futex_wake_step_div` / `compiledLatch_futex_wake_step_lc`.
-/

set_option autoImplicit false

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (MachineRegs fragSigAltStack fragSigMask fragSigPending)
open Iris Iris.BI

/-! ## 0. Private BI & Invariant Helpers -/

private theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by
  rw [h]

private theorem sep_dup_l {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} [Persistent P]
    (h : P ⊢ Q) : P ⊢ iprop(Q ∗ P) :=
  (persistent_sep_dup (P := P)).mp.trans (sep_mono h .rfl)

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  wand_elim (pure_elim' fun hφ => wand_intro (sep_elim_right.trans (h hφ)))

private theorem pure_intro_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P : MtIPropFor Extra} (h : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ x : α, iprop(Φ x ∗ P) ⊢ Q) : iprop((∃ x, Φ x) ∗ P) ⊢ Q :=
  wand_elim (exists_elim fun x => wand_intro (h x))

private theorem or_elim_sep_l {Extra : Nat → Iris.GFunctor} {A B P Q : MtIPropFor Extra}
    (h1 : iprop(A ∗ P) ⊢ Q) (h2 : iprop(B ∗ P) ⊢ Q) : iprop((A ∨ B) ∗ P) ⊢ Q :=
  wand_elim (or_elim (wand_intro h1) (wand_intro h2))

private theorem later_exists_inhabited {Extra : Nat → Iris.GFunctor} {α : Type} [Inhabited α]
    (Φ : α → MtIPropFor Extra) :
    iprop(▷ (∃ x : α, Φ x)) ⊢ iprop(∃ x : α, ▷ Φ x) :=
  later_exists.mpr

/-! ## 1. Compiled-C LSE & Syscall Step Rules -/

public section

/-- 32-bit LSE atomic swap (`SWP`/`SWPA`/`SWPL`/`SWPAL Ws, Wt, [Xn]`): atomically reads `old`
    into `Wt` (zero-extended) and writes `Ws[31:0]` to `[Xn]`. -/
theorem wpOneStep_swp32 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {acq rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .SWP .W32 acq rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
          ptsTo32 ea (.own 1) ((rb.readReg64 rs).truncate 32) ∗
          exclMonAt tid none)) := by
  simpa only [evalAtomicOp_swp32] using
    wpOneStep_atomicRmw32 (Extra := Extra) (prog := prog) (stop := stop) (W := W)
      (old := old) (op := .SWP) (acq := acq) (rel := rel) (rs := rs) (rn := rn) (rt := rt)
      (rb := rb) (r := r) halign hdec hrn hea hea_align

/-- 32-bit LSE acquire-only atomic swap (`SWPA Ws, Wt, [Xn]`). -/
theorem wpOneStep_swpa32 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .SWP .W32 true false rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
          ptsTo32 ea (.own 1) ((rb.readReg64 rs).truncate 32) ∗
          exclMonAt tid none)) :=
  wpOneStep_swp32 halign hdec hrn hea hea_align

/-- 32-bit LSE acquire-release atomic swap (`SWPAL Ws, Wt, [Xn]`). -/
theorem wpOneStep_swpal32 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .SWP .W32 true true rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
          ptsTo32 ea (.own 1) ((rb.readReg64 rs).truncate 32) ∗
          exclMonAt tid none)) :=
  wpOneStep_swp32 halign hdec hrn hea hea_align

/-- Mode-polymorphic CPS step rule for 32-bit `SWP`/`SWPA`/`SWPL`/`SWPAL`. -/
theorem wpModeStop_swp32 {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {acq rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .SWP .W32 acq rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0)
    (hsplit : P ⊢ iprop(mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
                        ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop(regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
                   ptsTo32 ea (.own 1) ((rb.readReg64 rs).truncate 32) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc :=
  wpModeStop_step_run (R := F) (wpOneStep_swp32 halign hdec hrn hea hea_align)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Partial-correctness CPS step rule for 32-bit `SWPA`, minting `£ 1`. -/
theorem wpStop_swpa32 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .SWP .W32 true false rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0)
    (hsplit : P ⊢ iprop(mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
                        ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗
                   regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
                   ptsTo32 ea (.own 1) ((rb.readReg64 rs).truncate 32) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := F) (wpOneStep_swpa32 halign hdec hrn hea hea_align)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Mode-polymorphic CPS step rule for 32-bit `LDAR Wt, [Xn]`. -/
theorem wpModeStop_ldar32 {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word v : BitVec 32} {rn rt : Reg} {dq : DFrac}
    {rb : MachineRegs} {P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0)
    (hsplit : P ⊢ iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ erasedTrace ∗ F))
    (hcont : iprop(regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗
                   ptsTo32 ea dq v ∗ F) ⊢
      wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc :=
  wpModeStop_step_run (R := F) (wpOneStep_ldar32 halign hdec hrn hea hea_align)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Mode-polymorphic CPS step rule for 32-bit `STLR Wt, [Xn]`. -/
theorem wpModeStop_stlr32 {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 false rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0)
    (hsplit : P ⊢ iprop(codeWord pc word ∗ regsOwnAt tid rb ∗
                        ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop(regsOwnAt tid rb ∗
                   ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc :=
  wpModeStop_step_run (R := F) (wpOneStep_stlr32 halign hdec hrn hea hea_align)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Mode-polymorphic CPS step rule for `FUTEX_WAKE_PRIVATE`. -/
theorem wpModeStop_futex_wake_private {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64} {rb : MachineRegs}
    {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ F))
    (hcont : ∀ n : Nat,
      n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat) →
      iprop(regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n } ∗ F) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_run (R := F)
    (wpOneStep_futex_wake_private hthreads halign hnr hop huaddr huaddr_align huaddr_va)
    (hsplit.trans (entails_of_eq (by ac_rfl))) ?_
  refine exists_elim_sep_l fun n => ?_
  exact sep_assoc.mp.trans (pure_elim_sep_l fun hn => hcont n hn)

/-- Partial-correctness CPS step rule for `FUTEX_WAKE_PRIVATE`, minting `£ 1`. -/
theorem wpStop_futex_wake_private_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc uaddr : BitVec 64} {rb : MachineRegs}
    {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (huaddr : rb.x0 = uaddr)
    (huaddr_align : uaddr.toNat % 4 = 0)
    (huaddr_va : uaddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ F))
    (hcont : ∀ n : Nat,
      n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat) →
      iprop((£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n } ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (R := F)
    (wpOneStep_futex_wake_private hthreads halign hnr hop huaddr huaddr_align huaddr_va)
    (hsplit.trans (entails_of_eq (by ac_rfl))) ?_
  refine (entails_of_eq (by ac_rfl :
    iprop((£ 1 : MtIPropFor Extra) ∗
          (∃ n : Nat,
            ⌜n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat)⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n }) ∗ F) =
    iprop((∃ n : Nat,
            ⌜n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat)⌝ ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n }) ∗
          ((£ 1 : MtIPropFor Extra) ∗ F)))).trans ?_
  refine exists_elim_sep_l fun n => ?_
  exact sep_assoc.mp.trans (pure_elim_sep_l fun hn =>
    (entails_of_eq (by ac_rfl)).trans (hcont n hn))

/-- `CLONE_THREAD_REQUIRED ||| CLONE_SYSVSEM = 0x50f00#64` (standard Linux pthread/thread
    `SYS_clone` flag combination without `SETTLS`/`PARENT_SETTID`/`CHILD_CLEARTID`). -/
theorem cloneFlags_thread_sysvsem_eq :
    (CLONE_THREAD_REQUIRED ||| CLONE_SYSVSEM) = 0x50f00#64 := by decide

/-- Bitmask validity bundle for `SYS_clone` with flags `0x50f00#64`
    (`CLONE_THREAD_REQUIRED | CLONE_SYSVSEM`). -/
theorem cloneFlags_0x50f00_valid :
    (0x50f00#64 &&& CLONE_THREAD_REQUIRED) = CLONE_THREAD_REQUIRED ∧
    (0x50f00#64 &&& ~~~CLONE_SUPPORTED_MASK) = 0#64 ∧
    (0x50f00#64 &&& CLONE_PARENT_SETTID) = 0#64 ∧
    (0x50f00#64 &&& CLONE_CHILD_CLEARTID) = 0#64 ∧
    ((0x50f00#64 &&& CLONE_SETTLS) != 0#64) = false := by
  decide

/-- Mode-polymorphic first-worker `SYS_clone` rule specialized to standard thread-spawn flags
    `rb.x0 = 0x50f00#64` (`CLONE_THREAD_REQUIRED | CLONE_SYSVSEM`). -/
theorem wpModeStop_clone_first_sysvsem {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : rb.x0 = 0x50f00#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard tp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpModeStop m prog stop tid E (pc + 4#64))) ⊢
      wpModeStop m prog stop tid E pc := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cloneFlags_0x50f00_valid
  have hcl := wpModeStop_clone_first (Extra := Extra) (m := m) (prog := prog) (stop := stop)
    (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp) (sas := sas) (sm := sm)
    hthreads halign hnr (hflags ▸ h1) (hflags ▸ h2) (hflags ▸ h3) (hflags ▸ h4)
  simpa only [hflags, h5, Bool.false_eq_true, ↓reduceIte] using hcl

/-- Partial-correctness first-worker `SYS_clone` rule specialized to `rb.x0 = 0x50f00#64`. -/
theorem wpStop_clone_first_sysvsem {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : rb.x0 = 0x50f00#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          singleThread (.own 1) ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard tp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpStop prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_clone_first_sysvsem (m := .div) hthreads halign hnr hflags

/-- Mode-polymorphic subsequent-worker `SYS_clone` rule specialized to standard thread-spawn flags
    `rb.x0 = 0x50f00#64` (`CLONE_THREAD_REQUIRED | CLONE_SYSVSEM`). -/
theorem wpModeStop_clone_next_sysvsem {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : rb.x0 = 0x50f00#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 < childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard tp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpModeStop m prog stop tid E (pc + 4#64))) ⊢
      wpModeStop m prog stop tid E pc := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cloneFlags_0x50f00_valid
  have hcl := wpModeStop_clone_next (Extra := Extra) (m := m) (prog := prog) (stop := stop)
    (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp) (sas := sas) (sm := sm)
    hthreads halign hnr (hflags ▸ h1) (hflags ▸ h2) (hflags ▸ h3) (hflags ▸ h4)
  simpa only [hflags, h5, Bool.false_eq_true, ↓reduceIte] using hcl

/-- Partial-correctness subsequent-worker `SYS_clone` rule specialized to `rb.x0 = 0x50f00#64`. -/
theorem wpStop_clone_next_sysvsem {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : rb.x0 = 0x50f00#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          multiThreaded ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 < childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard tp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpStop prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_clone_next_sysvsem (m := .div) hthreads halign hnr hflags

/-- Mode-polymorphic arbitrary-count `SYS_clone` rule specialized to standard thread-spawn flags
    `rb.x0 = 0x50f00#64` (`CLONE_THREAD_REQUIRED | CLONE_SYSVSEM`). -/
theorem wpModeStop_clone_any_sysvsem {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : rb.x0 = 0x50f00#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard tp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpModeStop m prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpModeStop m prog stop tid E (pc + 4#64))) ⊢
      wpModeStop m prog stop tid E pc := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cloneFlags_0x50f00_valid
  have hcl := wpModeStop_clone_any (Extra := Extra) (m := m) (prog := prog) (stop := stop)
    (tid := tid) (E := E) (pc := pc) (rb := rb) (dq := dq) (tp := tp) (sas := sas) (sm := sm)
    hthreads halign hnr (hflags ▸ h1) (hflags ▸ h2) (hflags ▸ h3) (hflags ▸ h4)
  simpa only [hflags, h5, Bool.false_eq_true, ↓reduceIte] using hcl

/-- Partial-correctness arbitrary-count `SYS_clone` rule specialized to `rb.x0 = 0x50f00#64`. -/
theorem wpStop_clone_any_sysvsem {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {dq : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLONE)
    (hflags : rb.x0 = 0x50f00#64) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗
          regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tp ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          (singleThread (.own 1) ∨ multiThreaded) ∗
          erasedTrace ∗
          (∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗
             regsOwnAt childTid { rb with x0 := 0#64, sp := if rb.x1 == 0#64 then rb.sp else rb.x1 } ∗
             tpidrOwnAt childTid .discard tp ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
             ownMtFrag (atTid childTid (fragSigMask sm)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗
             exclMonAt childTid none) -∗ wpStop prog stop childTid ⊤ (pc + 4#64)) ∗
          ((tpidrOwnAt tid dq tp ∗
            ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
            ownMtFrag (atTid tid (fragSigMask sm)) ∗
            erasedTrace ∗
            ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt tid { rb with x0 := BitVec.ofNat 64 retTid }) ∨
             (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
                (singleThread (.own 1) ∨ multiThreaded) ∗ regsOwnAt tid { rb with x0 := err }))) -∗
           wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  simpa only [wpModeStop_div] using
    wpModeStop_clone_any_sysvsem (m := .div) hthreads halign hnr hflags

/-! ## 2. Code-Independent Compiled Spinlock (`CompiledSpinLockInv`) -/

/-- Underlying Iris invariant body of a code-independent 32-bit spinlock at address `l`
    protecting resource `R`: when the lock word is `0#32`, the invariant holds `R`; when nonzero,
    the lock is held by a thread and the invariant holds `emp`. -/
def compiledSpinLockBody {Extra : Nat → Iris.GFunctor}
    (l : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ v : BitVec 32, ptsTo32 l (.own 1) v ∗ if v = 0#32 then R else emp)

/-- Code-independent spinlock invariant handle (zero `codeWords` coupling): persistent Iris
    invariant in namespace `N` witnessing 4-byte alignment of `l` and `compiledSpinLockBody l R`. -/
def CompiledSpinLockInv {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (l : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜l.toNat % 4 = 0⌝ ∗ inv N.mask (compiledSpinLockBody l R))

instance instPersistentCompiledSpinLockInv {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (l : BitVec 64) (R : MtIPropFor Extra) :
    Persistent (CompiledSpinLockInv (Extra := Extra) N l R) := by
  unfold CompiledSpinLockInv
  infer_instance

/-- Allocate a code-independent spinlock invariant `CompiledSpinLockInv N l R` from an unlocked
    32-bit word `ptsTo32 l (.own 1) 0#32` and the initial protected resource `R`. -/
theorem compiledSpinLock_alloc {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {l : BitVec 64} (R : MtIPropFor Extra)
    (hl : l.toNat % 4 = 0) :
    iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗ R) ⊢
      |={E, E}=> CompiledSpinLockInv N l R := by
  have hbody : iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗ R) ⊢
      ▷ compiledSpinLockBody l R := by
    refine (exists_intro_trans (0#32 : BitVec 32) ?_).trans later_intro
    simp only [↓reduceIte]
    exact .rfl
  refine (hbody.trans (inv_alloc_ns N E (compiledSpinLockBody l R))).trans
    (AtomSep.MtIris.fupd_mono ?_)
  unfold CompiledSpinLockInv
  exact pure_intro_sep_l hl

/-- Atomic 1-step acquire rule for ANY compiled `SWP`/`SWPA`/`SWPL`/`SWPAL` instruction on
    `CompiledSpinLockInv N l R` when `R` is `Timeless` (works in both `.tot` and `.div`, requires
    no later credit `£ 1`):
    - if the observed old lock word `v = 0#32`, yields `R`;
    - if `v ≠ 0#32`, yields `emp` (so any compiler-emitted retry loop closes directly). -/
theorem compiledSpinLock_swpa_step {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc l : BitVec 64}
    {word : BitVec 32} {acq rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {R P F : MtIPropFor Extra} [Timeless R]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .SWP .W32 acq rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = l)
    (hswap_nz : (rb.readReg64 rs).truncate 32 ≠ 0#32)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(mtCpuLse ∗ CompiledSpinLockInv N l R ∗ codeWord pc word ∗
                        regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : ∀ old : BitVec 32,
      iprop(regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
            exclMonAt tid none ∗
            (if old = 0#32 then R else emp) ∗ F) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledSpinLockInv
  refine (entails_of_eq (by ac_rfl : _ =
    iprop(⌜l.toNat % 4 = 0⌝ ∗ inv N.mask (compiledSpinLockBody l R) ∗
          mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ erasedTrace ∗ F))).trans (pure_elim_sep_l fun hl => ?_)
  refine wpModeStop_step_inv (I := compiledSpinLockBody l R)
    (R := iprop(mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ F))
    hsub .rfl ?_
  unfold compiledSpinLockBody
  refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun old => ?_)
  haveI : Timeless (if old = 0#32 then R else (iprop(emp) : MtIPropFor Extra)) := by
    split <;> infer_instance
  refine wpOneStepModeStop_timeless_step
    (A := iprop(ptsTo32 l (.own 1) old ∗ if old = 0#32 then R else emp))
    (R := iprop(mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ F))
    .rfl ?_
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_swp32 halign hdec hrn hea hl)
    (R := iprop((if old = 0#32 then R else emp) ∗ F))
    (entails_of_eq (by ac_rfl)) ?_
  rw [threadContOf_runnable]
  refine Entails.trans ?_ Iris.fupd_intro
  have hclose : ptsTo32 (Extra := Extra) l (.own 1) ((rb.readReg64 rs).truncate 32) ⊢
      ▷ compiledSpinLockBody l R := by
    unfold compiledSpinLockBody
    refine (exists_intro_trans ((rb.readReg64 rs).truncate 32) ?_).trans later_intro
    simp only [hswap_nz, ↓reduceIte]
    exact sep_emp.mpr
  refine (entails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
           ptsTo32 l (.own 1) ((rb.readReg64 rs).truncate 32) ∗
           exclMonAt tid none) ∗
          (if old = 0#32 then R else emp) ∗ F) =
    iprop(ptsTo32 l (.own 1) ((rb.readReg64 rs).truncate 32) ∗
          (regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
           exclMonAt tid none ∗ (if old = 0#32 then R else emp) ∗ F)))).trans ?_
  exact sep_mono hclose (hcont old)

/-- Atomic 1-step acquire rule for ANY compiled `SWP`/`SWPA`/`SWPL`/`SWPAL` instruction on
    `CompiledSpinLockInv N l R` supporting **arbitrary (possibly non-timeless) `R`** via `£ 1`,
    minting a fresh `£ 1` for the continuation. -/
theorem compiledSpinLock_swpa_step_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc l : BitVec 64}
    {word : BitVec 32} {acq rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {R P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .SWP .W32 acq rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = l)
    (hswap_nz : (rb.readReg64 rs).truncate 32 ≠ 0#32)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(mtCpuLse ∗ CompiledSpinLockInv N l R ∗ (£ 1 : MtIPropFor Extra) ∗
                        codeWord pc word ∗ regsOwnAt tid rb ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : ∀ old : BitVec 32,
      iprop((£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
            exclMonAt tid none ∗
            (if old = 0#32 then R else emp) ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledSpinLockInv
  refine (entails_of_eq (by ac_rfl : _ =
    iprop(⌜l.toNat % 4 = 0⌝ ∗ inv N.mask (compiledSpinLockBody l R) ∗
          (£ 1 : MtIPropFor Extra) ∗ mtCpuLse ∗ codeWord pc word ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ F))).trans (pure_elim_sep_l fun hl => ?_)
  refine wpStop_step_inv_lc (I := compiledSpinLockBody l R)
    (R := iprop(mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ F))
    hsub .rfl ?_
  unfold compiledSpinLockBody
  refine exists_elim_sep_l fun old => ?_
  refine wpOneStepModeStop_div_run_of_tot
    (wpOneStep_swp32 halign hdec hrn hea hl)
    (R := iprop((if old = 0#32 then R else emp) ∗ F))
    (entails_of_eq (by ac_rfl)) ?_
  rw [threadContOf_runnable]
  refine Entails.trans ?_ Iris.fupd_intro
  have hclose : ptsTo32 (Extra := Extra) l (.own 1) ((rb.readReg64 rs).truncate 32) ⊢
      compiledSpinLockBody l R := by
    unfold compiledSpinLockBody
    refine exists_intro_trans ((rb.readReg64 rs).truncate 32) ?_
    simp only [hswap_nz, ↓reduceIte]
    exact sep_emp.mpr
  refine (entails_of_eq (by ac_rfl :
    iprop((£ 1 : MtIPropFor Extra) ∗
          (regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
           ptsTo32 l (.own 1) ((rb.readReg64 rs).truncate 32) ∗
           exclMonAt tid none) ∗
          (if old = 0#32 then R else emp) ∗ F) =
    iprop(ptsTo32 l (.own 1) ((rb.readReg64 rs).truncate 32) ∗
          ((£ 1 : MtIPropFor Extra) ∗
           regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
           exclMonAt tid none ∗ (if old = 0#32 then R else emp) ∗ F)))).trans ?_
  exact sep_mono hclose (hcont old)

/-- Atomic 1-step acquire rule for ANY compiled `SWP`/`SWPA`/`SWPL`/`SWPAL` instruction on
    `CompiledSpinLockInv N l R` supporting arbitrary non-timeless `R` via `£ 1`, minting a fresh
    `£ 1`, AND stripping one `▷ L` (ideal for closing compiler-emitted retry loops by Löb). -/
theorem compiledSpinLock_swpa_step_lc_later {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc l : BitVec 64}
    {word : BitVec 32} {acq rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {R P L F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw .SWP .W32 acq rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = l)
    (hswap_nz : (rb.readReg64 rs).truncate 32 ≠ 0#32)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(mtCpuLse ∗ CompiledSpinLockInv N l R ∗ (£ 1 : MtIPropFor Extra) ∗
                        codeWord pc word ∗ regsOwnAt tid rb ∗
                        exclMonAt tid r ∗ erasedTrace ∗ ▷ L ∗ F))
    (hcont : ∀ old : BitVec 32,
      iprop((£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
            exclMonAt tid none ∗
            (if old = 0#32 then R else emp) ∗ L ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledSpinLockInv
  refine (entails_of_eq (by ac_rfl : _ =
    iprop(⌜l.toNat % 4 = 0⌝ ∗ inv N.mask (compiledSpinLockBody l R) ∗
          (£ 1 : MtIPropFor Extra) ∗ mtCpuLse ∗ codeWord pc word ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ ▷ L ∗ F))).trans
    (pure_elim_sep_l fun hl => ?_)
  refine wpStop_step_inv_lc (I := compiledSpinLockBody l R)
    (R := iprop(mtCpuLse ∗ codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ ▷ L ∗ F))
    hsub .rfl ?_
  unfold compiledSpinLockBody
  refine exists_elim_sep_l fun old => ?_
  refine wpOneStepModeStop_div_run_later_of_tot (L := L)
    (wpOneStep_swp32 halign hdec hrn hea hl)
    (R := iprop((if old = 0#32 then R else emp) ∗ F))
    (entails_of_eq (by ac_rfl)) ?_
  rw [threadContOf_runnable]
  refine Entails.trans ?_ Iris.fupd_intro
  have hclose : ptsTo32 (Extra := Extra) l (.own 1) ((rb.readReg64 rs).truncate 32) ⊢
      compiledSpinLockBody l R := by
    unfold compiledSpinLockBody
    refine exists_intro_trans ((rb.readReg64 rs).truncate 32) ?_
    simp only [hswap_nz, ↓reduceIte]
    exact sep_emp.mpr
  refine (entails_of_eq (by ac_rfl :
    iprop((£ 1 : MtIPropFor Extra) ∗
          (regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
           ptsTo32 l (.own 1) ((rb.readReg64 rs).truncate 32) ∗
           exclMonAt tid none) ∗
          L ∗ (if old = 0#32 then R else emp) ∗ F) =
    iprop(ptsTo32 l (.own 1) ((rb.readReg64 rs).truncate 32) ∗
          ((£ 1 : MtIPropFor Extra) ∗
           regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
           exclMonAt tid none ∗ (if old = 0#32 then R else emp) ∗ L ∗ F)))).trans ?_
  exact sep_mono hclose (hcont old)

/-- Atomic 1-step release rule for ANY compiled 32-bit `STLR` storing `0#32` to `l`, transferring
    **arbitrary (possibly non-timeless) `R`** back into `CompiledSpinLockInv N l R`. Works in both
    `.tot` and `.div` (`wpModeStop`) with zero later credits `£ 1`. -/
theorem compiledSpinLock_stlr_release_step {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc l : BitVec 64}
    {word : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {R P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 false rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = l)
    (hzero : (rb.readReg64 rt).truncate 32 = 0#32)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledSpinLockInv N l R ∗ codeWord pc word ∗
                        regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ R ∗ F))
    (hcont : iprop(regsOwnAt tid rb ∗ exclMonAt tid none ∗ F) ⊢
      wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledSpinLockInv
  refine sep_assoc.mp.trans (pure_elim_sep_l fun hl => ?_)
  refine wpModeStop_step_inv (I := compiledSpinLockBody l R)
    (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ R ∗ F))
    hsub .rfl ?_
  unfold compiledSpinLockBody
  refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun old => ?_)
  refine (sep_mono (later_sep.mp.trans sep_elim_left) .rfl).trans ?_
  refine wpOneStepModeStop_timeless_step (A := ptsTo32 l (.own 1) old)
    (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ R ∗ F))
    .rfl ?_
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_stlr32 halign hdec hrn hea hl)
    (R := iprop(R ∗ F))
    (entails_of_eq (by ac_rfl)) ?_
  rw [threadContOf_runnable, hzero]
  refine Entails.trans ?_ Iris.fupd_intro
  have hclose : iprop(ptsTo32 (Extra := Extra) l (.own 1) 0#32 ∗ R) ⊢
      ▷ compiledSpinLockBody l R := by
    unfold compiledSpinLockBody
    refine (exists_intro_trans (0#32 : BitVec 32) ?_).trans later_intro
    simp only [↓reduceIte]
    exact .rfl
  refine (entails_of_eq (by ac_rfl :
    iprop((regsOwnAt tid rb ∗ ptsTo32 l (.own 1) 0#32 ∗ exclMonAt tid none) ∗ R ∗ F) =
    iprop((ptsTo32 l (.own 1) 0#32 ∗ R) ∗
          (regsOwnAt tid rb ∗ exclMonAt tid none ∗ F)))).trans ?_
  exact sep_mono hclose hcont

/-- Partial-correctness (`wpStop`) specialization of `compiledSpinLock_stlr_release_step`. -/
theorem compiledSpinLock_stlr_release_step_div {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc l : BitVec 64}
    {word : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {R P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 false rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = l)
    (hzero : (rb.readReg64 rt).truncate 32 = 0#32)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledSpinLockInv N l R ∗ codeWord pc word ∗
                        regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗ R ∗ F))
    (hcont : iprop(regsOwnAt tid rb ∗ exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  have h := compiledSpinLock_stlr_release_step (m := .div) (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := pc) (l := l) (word := word) (rn := rn) (rt := rt)
    (rb := rb) (r := r) (R := R) (P := P) (F := F) halign hdec hrn hea hzero hsub hsplit
    (by simpa only [wpModeStop_div] using hcont)
  simpa only [wpModeStop_div] using h

/-! ## 3. Code-Independent One-Shot Futex Latch (`CompiledLatchInv`) -/

/-- Ghost-name pair backing a code-independent one-shot release/acquire futex latch:
    - `os`: `OneShotUR Unit` ghost variable preventing duplicate signals (`pending` → `shot ()`);
    - `claim`: `ExclTokUR` exclusive consumer token exchanged for the payload `R` once signaled. -/
structure CompiledLatchHandle where
  os : GName
  claim : GName

/-- Exclusive one-shot producer token permitting the owner to signal the latch once and
    transfer `R` into the invariant. -/
def LatchProducer {Extra : Nat → Iris.GFunctor} [InConstG Extra (OneShotUR Unit)]
    (γ : CompiledLatchHandle) : MtIPropFor Extra :=
  pending (α := Unit) γ.os

/-- Exclusive one-shot consumer token permitting the owner to claim `R` once the latch flag
    becomes nonzero. -/
def LatchConsumer {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : CompiledLatchHandle) : MtIPropFor Extra :=
  exclTok γ.claim

instance instTimelessLatchProducer {Extra : Nat → Iris.GFunctor} [InConstG Extra (OneShotUR Unit)]
    (γ : CompiledLatchHandle) : Timeless (LatchProducer (Extra := Extra) γ) := by
  unfold LatchProducer; infer_instance

instance instTimelessLatchConsumer {Extra : Nat → Iris.GFunctor} [InConstG Extra ExclTokUR]
    (γ : CompiledLatchHandle) : Timeless (LatchConsumer (Extra := Extra) γ) := by
  unfold LatchConsumer; infer_instance

/-- Underlying Iris invariant body of a code-independent one-shot futex latch at `flag`:
    - Unsignaled: `ptsTo32 flag (.own 1) 0#32`.
    - Signaled: `∃ v, ⌜v ≠ 0#32⌝ ∗ ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ (R ∨ exclTok γ.claim)`. -/
def compiledLatchBody {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (γ : CompiledLatchHandle) (flag : BitVec 64) (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(ptsTo32 flag (.own 1) 0#32 ∨
        (∃ v : BitVec 32, ⌜v ≠ 0#32⌝ ∗ ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗
          (R ∨ exclTok γ.claim)))

/-- Code-independent one-shot futex latch invariant handle (zero `codeWords` coupling):
    persistent Iris invariant witnessing 4-byte alignment and user-VA bounds of `flag` alongside
    `compiledLatchBody γ flag R`. -/
def CompiledLatchInv {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (flag : BitVec 64) (γ : CompiledLatchHandle)
    (R : MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜flag.toNat % 4 = 0 ∧ flag.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗
        inv N.mask (compiledLatchBody γ flag R))

instance instPersistentCompiledLatchInv {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (flag : BitVec 64) (γ : CompiledLatchHandle) (R : MtIPropFor Extra) :
    Persistent (CompiledLatchInv (Extra := Extra) N flag γ R) := by
  unfold CompiledLatchInv; infer_instance

/-- Allocate a code-independent one-shot futex latch `CompiledLatchInv N flag γ R` alongside
    exclusive `LatchProducer γ` and `LatchConsumer γ` tokens from `ptsTo32 flag (.own 1) 0#32`. -/
theorem compiledLatch_alloc {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {flag : BitVec 64} (R : MtIPropFor Extra)
    (hl : flag.toNat % 4 = 0)
    (hva : flag.toNat + 4 ≤ USER_VA_LIMIT) :
    ptsTo32 (Extra := Extra) flag (.own 1) 0#32 ⊢
      |={E, E}=> ∃ γ : CompiledLatchHandle,
        CompiledLatchInv N flag γ R ∗ LatchProducer γ ∗ LatchConsumer γ := by
  refine fupd_bupd_step (pending_alloc (Extra := Extra) (α := Unit))
    (R := ptsTo32 flag (.own 1) 0#32)
    (emp_sep.mpr) ?_
  refine exists_elim_sep_l fun γ_os => ?_
  refine fupd_bupd_step (exclTok_alloc (Extra := Extra))
    (R := iprop(pending (α := Unit) γ_os ∗ ptsTo32 flag (.own 1) 0#32))
    (emp_sep.mpr) ?_
  refine exists_elim_sep_l fun γ_claim => ?_
  let γ : CompiledLatchHandle := ⟨γ_os, γ_claim⟩
  have hbody : ptsTo32 (Extra := Extra) flag (.own 1) 0#32 ⊢ ▷ compiledLatchBody γ flag R :=
    (or_intro_l (Q := iprop(∃ v : BitVec 32, ⌜v ≠ 0#32⌝ ∗ ptsTo32 flag (.own 1) v ∗
      shot γ.os () ∗ (R ∨ exclTok γ.claim)))).trans later_intro
  refine fupd_step (hbody.trans (inv_alloc_ns N E (compiledLatchBody γ flag R)))
    (R := iprop(LatchProducer γ ∗ LatchConsumer γ))
    (by unfold LatchProducer LatchConsumer; exact entails_of_eq (by ac_rfl)) ?_
  refine Entails.trans ?_ Iris.fupd_intro
  refine exists_intro_trans γ ?_
  unfold CompiledLatchInv
  exact sep_mono (pure_intro_sep_l ⟨hl, hva⟩) .rfl

/-- Atomic 1-step signal rule for ANY compiled 32-bit `STLR` storing any nonzero value (e.g., `1#32`)
    into `flag`: consumes `LatchProducer γ ∗ R`, transitions `OneShot` to persistent `shot γ.os ()`,
    and transfers `R` into `CompiledLatchInv N flag γ R`.
    Works for **arbitrary (possibly non-timeless) `R`** in BOTH `.tot` and `.div` (`wpModeStop`),
    requiring zero later credits `£ 1`. -/
theorem compiledLatch_stlr_signal_step {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc flag : BitVec 64}
    {γ : CompiledLatchHandle} {word : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {R P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 false rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = flag)
    (hnz : (rb.readReg64 rt).truncate 32 ≠ 0#32)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledLatchInv N flag γ R ∗ codeWord pc word ∗
                        regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗
                        LatchProducer γ ∗ R ∗ F))
    (hcont : iprop(regsOwnAt tid rb ∗ exclMonAt tid none ∗ shot γ.os () ∗ F) ⊢
      wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledLatchInv LatchProducer
  refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hl, _⟩ => ?_)
  refine wpModeStop_step_inv (I := compiledLatchBody γ flag R)
    (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗
                pending (α := Unit) γ.os ∗ R ∗ F))
    hsub .rfl ?_
  unfold compiledLatchBody
  refine (sep_mono later_or.mp .rfl).trans (or_elim_sep_l ?_ ?_)
  · -- Unsignaled (`0`): step `STLR`, shoot `γ.os`, deposit `R`, duplicate persistent `shot γ.os ()`.
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 flag (.own 1) 0#32)
      (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗
                  pending (α := Unit) γ.os ∗ R ∗ F))
      .rfl ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_stlr32 halign hdec hrn hea hl)
      (R := iprop(pending (α := Unit) γ.os ∗ R ∗ F))
      (entails_of_eq (by ac_rfl)) ?_
    rw [threadContOf_runnable]
    refine fupd_bupd_step (pending_shoot (Extra := Extra) γ.os ())
      (R := iprop(regsOwnAt tid rb ∗ ptsTo32 flag (.own 1) ((rb.readReg64 rt).truncate 32) ∗
                  exclMonAt tid none ∗ R ∗ F))
      (entails_of_eq (by ac_rfl)) ?_
    refine (sep_mono (sep_dup_l (P := shot γ.os ()) .rfl) .rfl).trans ?_
    refine Entails.trans ?_ Iris.fupd_intro
    have hclose :
        iprop(ptsTo32 (Extra := Extra) flag (.own 1) ((rb.readReg64 rt).truncate 32) ∗
              shot γ.os () ∗ R) ⊢
          ▷ compiledLatchBody γ flag R := by
      unfold compiledLatchBody
      refine (Entails.trans ?_ or_intro_r).trans later_intro
      refine exists_intro_trans ((rb.readReg64 rt).truncate 32) ?_
      refine pure_intro_sep_l hnz |>.trans ?_
      exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl or_intro_l))
    refine (entails_of_eq (by ac_rfl :
      iprop((shot γ.os () ∗ shot γ.os ()) ∗
            regsOwnAt tid rb ∗ ptsTo32 flag (.own 1) ((rb.readReg64 rt).truncate 32) ∗
            exclMonAt tid none ∗ R ∗ F) =
      iprop((ptsTo32 flag (.own 1) ((rb.readReg64 rt).truncate 32) ∗ shot γ.os () ∗ R) ∗
            (regsOwnAt tid rb ∗ exclMonAt tid none ∗ shot γ.os () ∗ F)))).trans ?_
    exact sep_mono hclose hcont
  · -- Already signaled: `pending γ.os ∗ shot γ.os () ⊢ False`!
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun v => ?_)
    refine (sep_mono (later_sep.mp.trans (sep_mono .rfl (later_sep.mp.trans
      (sep_mono .rfl later_sep.mp)))) .rfl).trans ?_
    refine wpOneStepModeStop_timeless_step (A := shot (Extra := Extra) γ.os ())
      (R := iprop(▷ (⌜v ≠ 0#32⌝ : MtIPropFor Extra) ∗ ▷ ptsTo32 flag (.own 1) v ∗
                  ▷ (R ∨ exclTok γ.claim) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
                  exclMonAt tid r ∗ erasedTrace ∗ pending (α := Unit) γ.os ∗ R ∗ F))
      (entails_of_eq (by ac_rfl)) ?_
    refine (entails_of_eq (by ac_rfl : _ =
      iprop((pending (α := Unit) γ.os ∗ shot γ.os ()) ∗
            (▷ (⌜v ≠ 0#32⌝ : MtIPropFor Extra) ∗ ▷ ptsTo32 flag (.own 1) v ∗
             ▷ (R ∨ exclTok γ.claim) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
             exclMonAt tid r ∗ erasedTrace ∗ R ∗ F)))).trans ?_
    exact (sep_mono (pending_shot_false (Extra := Extra) γ.os ()) .rfl).trans
      (pure_elim_sep_l False.elim)

/-- Partial-correctness (`wpStop`) specialization of `compiledLatch_stlr_signal_step`. -/
theorem compiledLatch_stlr_signal_step_div {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc flag : BitVec 64}
    {γ : CompiledLatchHandle} {word : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {R P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 false rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = flag)
    (hnz : (rb.readReg64 rt).truncate 32 ≠ 0#32)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledLatchInv N flag γ R ∗ codeWord pc word ∗
                        regsOwnAt tid rb ∗ exclMonAt tid r ∗ erasedTrace ∗
                        LatchProducer γ ∗ R ∗ F))
    (hcont : iprop(regsOwnAt tid rb ∗ exclMonAt tid none ∗ shot γ.os () ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  have h := compiledLatch_stlr_signal_step (m := .div) (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (pc := pc) (flag := flag) (γ := γ) (word := word)
    (rn := rn) (rt := rt) (rb := rb) (r := r) (R := R) (P := P) (F := F)
    halign hdec hrn hea hnz hsub hsplit (by simpa only [wpModeStop_div] using hcont)
  simpa only [wpModeStop_div] using h

/-- Atomic 1-step poll rule for ANY compiled 32-bit `LDAR` reading `flag` on
    `CompiledLatchInv N flag γ R` when `R` is `Timeless` (works in both `.tot` and `.div`,
    requiring zero later credits `£ 1`):
    - Unsignaled (`v = 0#32`): keeps `LatchConsumer γ` and writes `0#64` to `rt`.
    - Signaled (`v ≠ 0#32`): exchanges `LatchConsumer γ` for `R ∗ shot γ.os ()` and writes
      `v.zeroExtend 64` to `rt`. -/
theorem compiledLatch_ldar_poll_step {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc flag : BitVec 64}
    {γ : CompiledLatchHandle} {word : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {R P F : MtIPropFor Extra} [Timeless R]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = flag)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledLatchInv N flag γ R ∗ codeWord pc word ∗
                        regsOwnAt tid rb ∗ erasedTrace ∗ LatchConsumer γ ∗ F))
    (hzero : iprop(regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ LatchConsumer γ ∗ F) ⊢
      wpModeStop m prog stop tid E (pc + 4#64))
    (hready : ∀ v : BitVec 32, v ≠ 0#32 →
      iprop(regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ shot γ.os () ∗ F) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledLatchInv LatchConsumer
  refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hl, _⟩ => ?_)
  refine wpModeStop_step_inv (I := compiledLatchBody γ flag R)
    (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ F))
    hsub .rfl ?_
  unfold compiledLatchBody
  refine (sep_mono later_or.mp .rfl).trans (or_elim_sep_l ?_ ?_)
  · -- Unsignaled (`0#32`)
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 flag (.own 1) 0#32)
      (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ F))
      .rfl ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_ldar32 halign hdec hrn hea hl)
      (R := iprop(exclTok γ.claim ∗ F))
      (entails_of_eq (by ac_rfl)) ?_
    rw [threadContOf_runnable, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
    refine Entails.trans ?_ Iris.fupd_intro
    have hclose : ptsTo32 (Extra := Extra) flag (.own 1) 0#32 ⊢ ▷ compiledLatchBody γ flag R := by
      unfold compiledLatchBody; exact or_intro_l.trans later_intro
    refine (entails_of_eq (by ac_rfl :
      iprop((regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ ptsTo32 flag (.own 1) 0#32) ∗
            exclTok γ.claim ∗ F) =
      iprop(ptsTo32 flag (.own 1) 0#32 ∗
            (regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ exclTok γ.claim ∗ F)))).trans ?_
    exact sep_mono hclose hzero
  · -- Signaled (`v ≠ 0#32`)
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun v => ?_)
    refine wpOneStepModeStop_timeless_step
      (A := iprop(⌜v ≠ 0#32⌝ ∗ ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ (R ∨ exclTok γ.claim)))
      (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ F))
      .rfl ?_
    refine sep_assoc.mp.trans (pure_elim_sep_l fun hvnz => ?_)
    refine (entails_of_eq (by ac_rfl :
      iprop((ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ (R ∨ exclTok γ.claim)) ∗
            codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ F) =
      iprop((R ∨ exclTok γ.claim) ∗
            ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
            erasedTrace ∗ exclTok γ.claim ∗ F))).trans (or_elim_sep_l ?_ ?_)
    · -- Unclaimed `R`: swap `exclTok γ.claim` into the invariant, return `R ∗ shot γ.os ()`.
      refine wpOneStepModeStop_mode_run_of_tot
        (wpOneStep_ldar32 halign hdec hrn hea hl)
        (R := iprop(shot γ.os () ∗ R ∗ exclTok γ.claim ∗ F))
        (entails_of_eq (by ac_rfl)) ?_
      rw [threadContOf_runnable]
      refine Entails.trans ?_ Iris.fupd_intro
      have hclose :
          iprop(ptsTo32 (Extra := Extra) flag (.own 1) v ∗ shot γ.os () ∗ exclTok γ.claim) ⊢
            ▷ compiledLatchBody γ flag R := by
        unfold compiledLatchBody
        refine (Entails.trans ?_ or_intro_r).trans later_intro
        refine exists_intro_trans v ?_
        refine (pure_intro_sep_l hvnz).trans ?_
        exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl or_intro_r))
      refine (entails_of_eq (by ac_rfl :
        iprop((regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 flag (.own 1) v) ∗
              shot γ.os () ∗ R ∗ exclTok γ.claim ∗ F) =
        iprop(shot γ.os () ∗
              (ptsTo32 flag (.own 1) v ∗ exclTok γ.claim) ∗
              (regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ F)))).trans ?_
      refine (sep_mono (sep_dup_l (P := shot γ.os ()) .rfl) .rfl).trans ?_
      refine (entails_of_eq (by ac_rfl :
        iprop((shot γ.os () ∗ shot γ.os ()) ∗
              (ptsTo32 flag (.own 1) v ∗ exclTok γ.claim) ∗
              (regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ F)) =
        iprop((ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ exclTok γ.claim) ∗
              (regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ shot γ.os () ∗ F)))).trans ?_
      exact sep_mono hclose (hready v hvnz)
    · -- Already claimed: `exclTok γ.claim ∗ exclTok γ.claim ⊢ False`.
      refine (entails_of_eq (by ac_rfl :
        iprop(exclTok γ.claim ∗ ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗
              regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ F) =
        iprop((exclTok γ.claim ∗ exclTok γ.claim) ∗
              (ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
               erasedTrace ∗ F)))).trans ?_
      exact (sep_mono (exclTok_exclusive (Extra := Extra) γ.claim) .rfl).trans
        (pure_elim_sep_l False.elim)

/-- Atomic 1-step poll rule for ANY compiled 32-bit `LDAR` reading `flag` on
    `CompiledLatchInv N flag γ R` supporting **arbitrary (possibly non-timeless) `R`** via `£ 1`,
    minting a fresh `£ 1` for the continuation. -/
theorem compiledLatch_ldar_poll_step_lc {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc flag : BitVec 64}
    {γ : CompiledLatchHandle} {word : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {R P F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = flag)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledLatchInv N flag γ R ∗ (£ 1 : MtIPropFor Extra) ∗
                        codeWord pc word ∗ regsOwnAt tid rb ∗
                        erasedTrace ∗ LatchConsumer γ ∗ F))
    (hzero : iprop((£ 1 : MtIPropFor Extra) ∗
                   regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ LatchConsumer γ ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64))
    (hready : ∀ v : BitVec 32, v ≠ 0#32 →
      iprop((£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ shot γ.os () ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledLatchInv LatchConsumer
  refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hl, _⟩ => ?_)
  refine wpStop_step_inv_lc (I := compiledLatchBody γ flag R)
    (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ F))
    hsub .rfl ?_
  unfold compiledLatchBody
  refine or_elim_sep_l ?_ ?_
  · refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_ldar32 halign hdec hrn hea hl)
      (R := iprop(exclTok γ.claim ∗ F))
      (entails_of_eq (by ac_rfl)) ?_
    rw [threadContOf_runnable, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
    refine Entails.trans ?_ Iris.fupd_intro
    have hclose : ptsTo32 (Extra := Extra) flag (.own 1) 0#32 ⊢ compiledLatchBody γ flag R := by
      unfold compiledLatchBody; exact or_intro_l
    refine (entails_of_eq (by ac_rfl :
      iprop((£ 1 : MtIPropFor Extra) ∗
            (regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ ptsTo32 flag (.own 1) 0#32) ∗
            exclTok γ.claim ∗ F) =
      iprop(ptsTo32 flag (.own 1) 0#32 ∗
            ((£ 1 : MtIPropFor Extra) ∗
             regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ exclTok γ.claim ∗ F)))).trans ?_
    exact sep_mono hclose hzero
  · refine exists_elim_sep_l fun v => ?_
    refine sep_assoc.mp.trans (pure_elim_sep_l fun hvnz => ?_)
    refine (entails_of_eq (by ac_rfl :
      iprop((ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ (R ∨ exclTok γ.claim)) ∗
            codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ F) =
      iprop((R ∨ exclTok γ.claim) ∗
            ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
            erasedTrace ∗ exclTok γ.claim ∗ F))).trans (or_elim_sep_l ?_ ?_)
    · refine wpOneStepModeStop_div_run_of_tot
        (wpOneStep_ldar32 halign hdec hrn hea hl)
        (R := iprop(shot γ.os () ∗ R ∗ exclTok γ.claim ∗ F))
        (entails_of_eq (by ac_rfl)) ?_
      rw [threadContOf_runnable]
      refine Entails.trans ?_ Iris.fupd_intro
      have hclose :
          iprop(ptsTo32 (Extra := Extra) flag (.own 1) v ∗ shot γ.os () ∗ exclTok γ.claim) ⊢
            compiledLatchBody γ flag R := by
        unfold compiledLatchBody
        refine Entails.trans ?_ or_intro_r
        refine exists_intro_trans v ?_
        refine (pure_intro_sep_l hvnz).trans ?_
        exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl or_intro_r))
      refine (entails_of_eq (by ac_rfl :
        iprop((£ 1 : MtIPropFor Extra) ∗
              (regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 flag (.own 1) v) ∗
              shot γ.os () ∗ R ∗ exclTok γ.claim ∗ F) =
        iprop(shot γ.os () ∗
              (ptsTo32 flag (.own 1) v ∗ exclTok γ.claim) ∗
              ((£ 1 : MtIPropFor Extra) ∗
               regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ F)))).trans ?_
      refine (sep_mono (sep_dup_l (P := shot γ.os ()) .rfl) .rfl).trans ?_
      refine (entails_of_eq (by ac_rfl :
        iprop((shot γ.os () ∗ shot γ.os ()) ∗
              (ptsTo32 flag (.own 1) v ∗ exclTok γ.claim) ∗
              ((£ 1 : MtIPropFor Extra) ∗
               regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ F)) =
        iprop((ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ exclTok γ.claim) ∗
              ((£ 1 : MtIPropFor Extra) ∗
               regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗
               R ∗ shot γ.os () ∗ F)))).trans ?_
      exact sep_mono hclose (hready v hvnz)
    · refine (entails_of_eq (by ac_rfl :
        iprop(exclTok γ.claim ∗ ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗
              regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ F) =
        iprop((exclTok γ.claim ∗ exclTok γ.claim) ∗
              (ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
               erasedTrace ∗ F)))).trans ?_
      exact (sep_mono (exclTok_exclusive (Extra := Extra) γ.claim) .rfl).trans
        (pure_elim_sep_l False.elim)

/-- Atomic 1-step poll rule for ANY compiled 32-bit `LDAR` reading `flag` on
    `CompiledLatchInv N flag γ R` supporting arbitrary non-timeless `R` via `£ 1`, minting a
    fresh `£ 1`, AND stripping one `▷ L` (ideal for closing compiler-emitted wait loops by Löb). -/
theorem compiledLatch_ldar_poll_step_lc_later {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc flag : BitVec 64}
    {γ : CompiledLatchHandle} {word : BitVec 32} {rn rt : Reg}
    {rb : MachineRegs} {R P L F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = flag)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledLatchInv N flag γ R ∗ (£ 1 : MtIPropFor Extra) ∗
                        codeWord pc word ∗ regsOwnAt tid rb ∗
                        erasedTrace ∗ LatchConsumer γ ∗ ▷ L ∗ F))
    (hzero : iprop((£ 1 : MtIPropFor Extra) ∗
                   regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ LatchConsumer γ ∗ L ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64))
    (hready : ∀ v : BitVec 32, v ≠ 0#32 →
      iprop((£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ shot γ.os () ∗ L ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledLatchInv LatchConsumer
  refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hl, _⟩ => ?_)
  refine wpStop_step_inv_lc (I := compiledLatchBody γ flag R)
    (R := iprop(codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ ▷ L ∗ F))
    hsub .rfl ?_
  unfold compiledLatchBody
  refine or_elim_sep_l ?_ ?_
  · refine wpOneStepModeStop_div_run_later_of_tot (L := L)
      (wpOneStep_ldar32 halign hdec hrn hea hl)
      (R := iprop(exclTok γ.claim ∗ F))
      (entails_of_eq (by ac_rfl)) ?_
    rw [threadContOf_runnable, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl]
    refine Entails.trans ?_ Iris.fupd_intro
    have hclose : ptsTo32 (Extra := Extra) flag (.own 1) 0#32 ⊢ compiledLatchBody γ flag R := by
      unfold compiledLatchBody; exact or_intro_l
    refine (entails_of_eq (by ac_rfl :
      iprop((£ 1 : MtIPropFor Extra) ∗
            (regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ ptsTo32 flag (.own 1) 0#32) ∗
            L ∗ exclTok γ.claim ∗ F) =
      iprop(ptsTo32 flag (.own 1) 0#32 ∗
            ((£ 1 : MtIPropFor Extra) ∗
             regsOwnAt tid (rb.writeReg .W32 rt 0#64) ∗ exclTok γ.claim ∗ L ∗ F)))).trans ?_
    exact sep_mono hclose hzero
  · refine exists_elim_sep_l fun v => ?_
    refine sep_assoc.mp.trans (pure_elim_sep_l fun hvnz => ?_)
    refine (entails_of_eq (by ac_rfl :
      iprop((ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ (R ∨ exclTok γ.claim)) ∗
            codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ ▷ L ∗ F) =
      iprop((R ∨ exclTok γ.claim) ∗
            ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
            erasedTrace ∗ exclTok γ.claim ∗ ▷ L ∗ F))).trans (or_elim_sep_l ?_ ?_)
    · refine wpOneStepModeStop_div_run_later_of_tot (L := L)
        (wpOneStep_ldar32 halign hdec hrn hea hl)
        (R := iprop(shot γ.os () ∗ R ∗ exclTok γ.claim ∗ F))
        (entails_of_eq (by ac_rfl)) ?_
      rw [threadContOf_runnable]
      refine Entails.trans ?_ Iris.fupd_intro
      have hclose :
          iprop(ptsTo32 (Extra := Extra) flag (.own 1) v ∗ shot γ.os () ∗ exclTok γ.claim) ⊢
            compiledLatchBody γ flag R := by
        unfold compiledLatchBody
        refine Entails.trans ?_ or_intro_r
        refine exists_intro_trans v ?_
        refine (pure_intro_sep_l hvnz).trans ?_
        exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl or_intro_r))
      refine (entails_of_eq (by ac_rfl :
        iprop((£ 1 : MtIPropFor Extra) ∗
              (regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 flag (.own 1) v) ∗
              L ∗ shot γ.os () ∗ R ∗ exclTok γ.claim ∗ F) =
        iprop(shot γ.os () ∗
              (ptsTo32 flag (.own 1) v ∗ exclTok γ.claim) ∗
              ((£ 1 : MtIPropFor Extra) ∗
               regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ L ∗ F)))).trans ?_
      refine (sep_mono (sep_dup_l (P := shot γ.os ()) .rfl) .rfl).trans ?_
      refine (entails_of_eq (by ac_rfl :
        iprop((shot γ.os () ∗ shot γ.os ()) ∗
              (ptsTo32 flag (.own 1) v ∗ exclTok γ.claim) ∗
              ((£ 1 : MtIPropFor Extra) ∗
               regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R ∗ L ∗ F)) =
        iprop((ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ exclTok γ.claim) ∗
              ((£ 1 : MtIPropFor Extra) ∗
               regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗
               R ∗ shot γ.os () ∗ L ∗ F)))).trans ?_
      exact sep_mono hclose (hready v hvnz)
    · refine (entails_of_eq (by ac_rfl :
        iprop(exclTok γ.claim ∗ ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗
              regsOwnAt tid rb ∗ erasedTrace ∗ exclTok γ.claim ∗ ▷ L ∗ F) =
        iprop((exclTok γ.claim ∗ exclTok γ.claim) ∗
              (ptsTo32 flag (.own 1) v ∗ shot γ.os () ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
               erasedTrace ∗ ▷ L ∗ F)))).trans ?_
      exact (sep_mono (exclTok_exclusive (Extra := Extra) γ.claim) .rfl).trans
        (pure_elim_sep_l False.elim)

/-- Atomic 1-step `FUTEX_WAIT[_PRIVATE]` rule preserving `CompiledLatchInv N flag γ R` (arbitrary
    non-timeless `R`, uses `£ 1`, mints fresh `£ 1`, unifies `-EAGAIN` and `0` wakeups at
    `pc + 4#64`). -/
theorem compiledLatch_futex_wait_step {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc flag : BitVec 64}
    {γ : CompiledLatchHandle} {rb : MachineRegs} {R P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT)
    (htimeout : rb.x3 = 0#64)
    (huaddr : rb.x0 = flag)
    (hsub : N.mask ⊆ E)
    (hsplit : P ⊢ iprop(CompiledLatchInv N flag γ R ∗ (£ 1 : MtIPropFor Extra) ∗
                        codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗ erasedTrace ∗ F))
    (hcont : ∀ ret : BitVec 64, (ret = 0#64 ∨ ret = -Arm64.EAGAIN) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledLatchInv
  refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hl, hva⟩ => ?_)
  refine wpStop_futex_wait_inv_lc (dq := .own 1) (I := compiledLatchBody γ flag R) (R := F)
    hthreads halign hnr hop htimeout huaddr hl hva hsub .rfl ?_ hcont
  unfold compiledLatchBody
  refine or_elim ?_ ?_
  · refine exists_intro_trans (0#32 : BitVec 32) ?_
    exact sep_emp.mpr.trans (sep_mono .rfl (wand_intro (sep_elim_right.trans or_intro_l)))
  · refine exists_elim fun v => pure_elim_sep_l fun hvnz => ?_
    refine exists_intro_trans v ?_
    refine sep_mono .rfl (wand_intro ?_)
    refine Entails.trans ?_ or_intro_r
    refine exists_intro_trans v ?_
    refine (pure_intro_sep_l hvnz).trans ?_
    exact entails_of_eq (by ac_rfl)

/-- Atomic 1-step `FUTEX_WAKE_PRIVATE` rule preserving `CompiledLatchInv N flag γ R`
    (mode-polymorphic, works in both `.tot` and `.div`, zero `£ 1` required). -/
theorem compiledLatch_futex_wake_step {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc flag : BitVec 64}
    {γ : CompiledLatchHandle} {rb : MachineRegs} {R P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (huaddr : rb.x0 = flag)
    (hsplit : P ⊢ iprop(CompiledLatchInv N flag γ R ∗ codeWord pc svc0WordU ∗
                        regsOwnAt tid rb ∗ erasedTrace ∗ F))
    (hcont : ∀ n : Nat,
      n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat) →
      iprop(regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n } ∗ F) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledLatchInv
  refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hl, hva⟩ => ?_)
  exact wpModeStop_futex_wake_private hthreads halign hnr hop huaddr hl hva
    (sep_elim_right.trans (entails_of_eq (by ac_rfl))) hcont

/-- Partial-correctness (`wpStop`) specialization of `compiledLatch_futex_wake_step`, minting `£ 1`. -/
theorem compiledLatch_futex_wake_step_lc {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {pc flag : BitVec 64}
    {γ : CompiledLatchHandle} {rb : MachineRegs} {R P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (huaddr : rb.x0 = flag)
    (hsplit : P ⊢ iprop(CompiledLatchInv N flag γ R ∗ codeWord pc svc0WordU ∗
                        regsOwnAt tid rb ∗ erasedTrace ∗ F))
    (hcont : ∀ n : Nat,
      n ≤ (if (rb.x2.truncate 32).toInt ≤ 0 then 1 else (rb.x2.truncate 32).toNat) →
      iprop((£ 1 : MtIPropFor Extra) ∗
            regsOwnAt tid { rb with x0 := BitVec.ofNat 64 n } ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine hsplit.trans ?_
  unfold CompiledLatchInv
  refine sep_assoc.mp.trans (pure_elim_sep_l fun ⟨hl, hva⟩ => ?_)
  exact wpStop_futex_wake_private_lc hthreads halign hnr hop huaddr hl hva
    (sep_elim_right.trans (entails_of_eq (by ac_rfl))) hcont

end

end ProofLib.Arm64.Concurrent.Lib
