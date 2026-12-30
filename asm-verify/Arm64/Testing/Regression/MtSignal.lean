/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Process

/-!
# Multi-Threaded POSIX Signals, `rt_sigreturn`, Monotonic Clock, & Reactive `EnvModel` Regressions

- **Layer / Role**: Untrusted semantics regression tests (`Role::Test`, `0` TCB edits).
- **Coverage**:
  1. `encodePstate` / `decodePstate?` universal round-trip over `PState × Bool` and rejection of
     privileged/AArch32/DAIF bits (`PSTATE_INVALID_USER_MASK = 0x3df`).
  2. `MtTgkillStep`: cross-thread & self-directed POSIX signal queuing (`SIGURG`, `SIGUSR1`),
     silent drop on default-ignore/ignored dispositions, `sig = 0` liveness probe, `-EINVAL`,
     and `-ESRCH`.
  3. `MtDeliverSigStep` → `MtSigReturnStep` full round-trip on `sigAltStack` (`SA_ONSTACK | SA_SIGINFO`)
     for `SIGURG`, `SIGUSR1`, and `SIGTERM`, verifying exact `uc_mcontext` offsets and restoration
     of `X0..X30`, `V0..V31`, `SP`, `PC`, `PSTATE`, `FPSR`, `FPCR`, `DIT`, `sigMask`, and
     `sigAltStack` via both `SYS_rt_sigreturn` and `MtStep.exec_rt_sigreturn_trampoline`, plus
     an E2E 4-step `ADD; RET; trampoline` round-trip.
  4. Negative `MtDeliverSigStep` / `MtSigReturnStep` checks: stack overflow (`SIGSEGV`), misaligned
     `SP` (`SIGSEGV`), invalid `pstate` (`SIGSEGV`), missing `FPSIMD_MAGIC` (`SIGSEGV`),
     unsupported `FPCR` extension bits (`.Exception`), `sigTrampolineDepth = 0` at
     `KERNEL_RT_SIGRETURN_PC` (`halt_unmapped`), and `MADV_FREE` lazy-free frame (`.Exception`).
  5. POSIX `1..31` default & unblockable dispositions (`SIGTERM`/`SIGINT` default termination,
     unblockable/uncatchable `SIGKILL`, default-ignore `SIGCHLD`/`SIGURG`/`SIGWINCH`, fail-closed
     `SIGSTOP`/`SIGTSTP`).
  6. `sharedSigPending` process-directed delivery (`MtEnvStep (.extSignal sig none)`) + bitmask
     coalescing vs thread-directed `ts.sigPending` (`MtEnvStep (.extSignal sig (some tid))`).
  7. `ProcessInit.initSigMask` (`ElfImage.loadState` preservation stripped of `SIGKILL`/`SIGSTOP`;
     `ProcessInputs.ValidWithSigMask` vs `ProcessInputs.Valid`).
  8. `SYS_rt_sigprocmask` unblocking pending signals & `SYS_rt_sigaction` `SIG_IGN` pending flush
     across `sharedSigPending` and all threads.
  9. `FUTEX_WAIT` `-EINTR` and `SA_RESTART` wakeup on `SIGTERM`/`SIGUSR1`/`SIGURG` plus deadlock
     stutter blocked when a deliverable signal exists.
  10. `monoNs` + `ExtEvent.extTick` + `clock_gettime(CLOCK_MONOTONIC)` deterministic monotonic read
      vs `monoNs = none` unconstrained fallback.
  11. `EnvModel.quiet`, `EnvModel.signalOnce`, `EnvModel.signalOnceAfter` (causal barrier on
      `"READY\n"`), and `EnvModel.signalSchedule` via `MtOpenStep` / `MtOpenSteps`.
  12. Trace-effect soundness (`mtStepEffects`) & `MtCloneStep` `sigTrampolineDepth` reset on child.
  13. Trusted batch audit regressions: strict `CLOCK_MONOTONIC`-only `isMonotonicClockId` (G2),
      `forceSigsegvState` custom-handler fail-closed vs `SIG_DFL`/`SIG_IGN`/blocked termination
      on frame-setup fault & `rt_sigreturn` badframe (G4), `MtRtSigprocmaskStep` partial-fault
      `oldset` trap (G6), external `SA_SIGINFO` arbitrary `(siPid, siUid)` (G7), `cpu.sve`
      custom-handler delivery fail-closed vs `SIG_DFL`/`SIG_IGN`/non-SVE profiles (D1.A), and
      `MtExitThreadStep` read-only `clearChildTid` shared-futex trap (D2.A).
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.MtSignal

open Arm64
open Arm64.Process
open AsmCore

/-! ## Helper Lemmas for Fast Kernel-Checked Memory & Serialization Reasoning -/

private theorem allPerm_of_forall (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) :
    ∀ (n : Nat), (∀ i < n, p (m.perm (addr + BitVec.ofNat 64 i)) = true) →
      m.allPerm p addr n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ n),
      allPerm_of_forall m p (addr + 1#64) n fun i hi => ?_⟩
    have hadd : addr + 1#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by bv_omega
    rw [hadd]
    exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem allMetaReadable_of_forall (m : Memory) (addr : BitVec 64) :
    ∀ (n : Nat), (∀ i < n, m.metaReadable (addr + BitVec.ofNat 64 i) = true) →
      m.allMetaReadable addr n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Mem.allMetaReadable, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ n),
      allMetaReadable_of_forall m (addr + 1#64) n fun i hi => ?_⟩
    have hadd : addr + 1#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by bv_omega
    rw [hadd]
    exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem perm_write8 (m : Memory) (addr : BitVec 64) (v : BitVec 8) (a : BitVec 64) :
    (m.write8 addr v).perm a = m.perm a := by
  by_cases h : a = addr
  · subst h
    simp only [Mem.perm, Mem.write8, ↓reduceIte]
    cases m.cells a with
    | none => rfl
    | some c =>
      rcases c with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some pv' => rfl
  · simp [Mem.perm, Mem.write8, h]

private theorem perm_writeBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    rw [ih, perm_write8]

private theorem metaReadable_write8 (m : Memory) (addr : BitVec 64) (v : BitVec 8) (a : BitVec 64)
    (hm : m.metaReadable a = true) :
    (m.write8 addr v).metaReadable a = true := by
  by_cases h : a = addr
  · subst h
    simp only [Mem.metaReadable, Mem.write8, ↓reduceIte] at hm ⊢
    cases hc : m.cells a with
    | none => simp [hc] at hm ⊢
    | some c =>
      rcases c with ⟨pv, b⟩
      cases pv with
      | none => simp [hc] at hm ⊢
      | some pv' =>
        rcases pv' with ⟨p, vm⟩
        simp [VmMeta.onWrite, VmMeta.readable]
  · simp only [Mem.metaReadable, Mem.write8, h, ↓reduceIte]
    exact hm

private theorem metaReadable_writeBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) (hm : m.metaReadable a = true) :
    (m.writeBytes base bs).metaReadable a = true := by
  induction bs generalizing m base with
  | nil => exact hm
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    exact ih _ _ (metaReadable_write8 m base b a hm)

private theorem canRead_writeBytes_of_canRead (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (addr : BitVec 64) (n : Nat) (h : m.canRead addr n = true) :
    (m.writeBytes base bs).canRead addr n = true := by
  unfold Mem.canRead at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨hp, hm⟩
  have hp' : ∀ k a, m.allPerm (·.r) a k = true → (m.writeBytes base bs).allPerm (·.r) a k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro a ha
      simp only [Mem.allPerm, Bool.and_eq_true] at ha ⊢
      exact ⟨by rw [perm_writeBytes]; exact ha.1, ih _ ha.2⟩
  have hm' : ∀ k a, m.allMetaReadable a k = true → (m.writeBytes base bs).allMetaReadable a k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro a ha
      simp only [Mem.allMetaReadable, Bool.and_eq_true] at ha ⊢
      exact ⟨metaReadable_writeBytes m base bs a ha.1, ih _ ha.2⟩
  exact ⟨hp' n addr hp, hm' n addr hm⟩

private theorem allPerm_r_of_canRead (m : Memory) (addr : BitVec 64) (n : Nat)
    (h : m.canRead addr n = true) :
    m.allPerm (·.r) addr n = true := by
  unfold Mem.canRead at h
  exact (Bool.and_eq_true _ _ |>.mp h).1

private theorem sigret_guards_of_canRead_ok (m : Memory) (sp : BitVec 64)
    (hok : ((sp &&& 15#64) != 0#64 ||
      !decide (sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
      !m.canRead sp RT_SIGFRAME_SIZE) = false) :
    ((sp &&& 15#64) != 0#64 ||
      !decide (sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
      !m.allPerm (·.r) sp RT_SIGFRAME_SIZE) = false ∧
    (!m.canRead sp RT_SIGFRAME_SIZE) = false := by
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hok
  have hperm : m.allPerm (·.r) sp RT_SIGFRAME_SIZE = true :=
    allPerm_r_of_canRead m sp RT_SIGFRAME_SIZE hok.2
  simp [hok.1.1, hok.1.2, hok.2, hperm]

private theorem perm_madvFreeNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.madvFreeNonFrozen base len).perm a = m.perm a := by
  unfold Mem.perm Mem.madvFreeNonFrozen
  dsimp only
  cases hc : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [↓reduceIte]
    cases h : m.perm a with
    | none => simp [Option.map, Mem.perm] at h ⊢; rw [h]
    | some p => simp [Option.map, Mem.perm] at h ⊢; rw [h]

private theorem allMetaReadable_false_of_head (m : Memory) (addr : BitVec 64) (n : Nat)
    (h : m.metaReadable addr = false) :
    m.allMetaReadable addr (n + 1) = false := by
  simp [Mem.allMetaReadable, h]

private theorem allPerm_eq_of_perm_eq (m1 m2 : Memory) (p : Option Perm → Bool)
    (h : ∀ a, m1.perm a = m2.perm a) (addr : BitVec 64) :
    ∀ n, m1.allPerm p addr n = m2.allPerm p addr n
  | 0 => rfl
  | n + 1 => by simp [Mem.allPerm, h, allPerm_eq_of_perm_eq m1 m2 p h (addr + 1#64) n]

private theorem read8_write8_eq (m : Memory) (addr : BitVec 64) (v : BitVec 8) :
    (m.write8 addr v).read8 addr = v := by
  simp [Mem.read8, Mem.write8]

private theorem read8_write8_ne (m : Memory) (addr a : BitVec 64) (v : BitVec 8) (h : a ≠ addr) :
    (m.write8 addr v).read8 a = m.read8 a := by
  simp [Mem.read8, Mem.write8, h]

private theorem writeBytes_append (m : Memory) (base : BitVec 64) (xs ys : List (BitVec 8)) :
    m.writeBytes base (xs ++ ys) = (m.writeBytes base xs).writeBytes (base + BitVec.ofNat 64 xs.length) ys := by
  induction xs generalizing m base with
  | nil => simp [Mem.writeBytes]
  | cons x rest ih =>
    simp only [List.cons_append, Mem.writeBytes, List.length_cons]
    rw [ih]
    congr 1
    bv_omega

private theorem read8_writeBytes_outside (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) (hout : bs.length ≤ (a - base).toNat) :
    (m.writeBytes base bs).read8 a = m.read8 a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    have hlen : rest.length + 1 ≤ (a - base).toNat := by simpa using hout
    have hne : a ≠ base := by
      intro heq
      subst heq
      simp at hlen
    have hout' : rest.length ≤ (a - (base + 1#64)).toNat := by bv_omega
    rw [ih _ _ hout', read8_write8_ne m base a b hne]

private theorem read8_writeBytes_of_lt (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hnoWrap : bs.length ≤ 2 ^ 64) (i : Nat) (hi : i < bs.length) :
    (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 i) = bs[i] := by
  induction bs generalizing m base i with
  | nil => cases hi
  | cons b rest ih =>
    simp only [List.length_cons] at hnoWrap hi
    cases i with
    | zero =>
      simp only [BitVec.add_zero, List.getElem_cons_zero, Mem.writeBytes]
      have hout : rest.length ≤ (base - (base + 1#64)).toNat := by
        have hwrap : (base - (base + 1#64)).toNat = 2 ^ 64 - 1 := by bv_omega
        omega
      rw [read8_writeBytes_outside _ _ _ _ hout, read8_write8_eq]
    | succ j =>
      simp only [List.getElem_cons_succ, Mem.writeBytes]
      have hadd : base + BitVec.ofNat 64 (j + 1) = base + 1#64 + BitVec.ofNat 64 j := by bv_omega
      rw [hadd]
      exact ih _ _ (by omega) j (by omega)

private theorem reassemble_leBytes32 (x : BitVec 32) :
    (x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp only [show i < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
  · split
    · simp only [show i - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
    · split
      · simp only [show i - 8 - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
      · simp only [show i - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega

private theorem reassemble_leBytes64 (x : BitVec 64) :
    (x.extractLsb' 56 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 32 8 ++
     x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp only [show i < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
  · split
    · simp only [show i - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
    · split
      · simp only [show i - 8 - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
      · split
        · simp only [show i - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
        · split
          · simp only [show i - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
          · split
            · simp only [show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
            · split
              · simp only [show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
              · simp only [show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega

private theorem reassemble_leBytes128 (x : BitVec 128) :
    x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp only [show i < 64 by omega, decide_true, Bool.true_and]; congr 1; omega
  · simp only [show i - 64 < 64 by omega, decide_true, Bool.true_and]; congr 1; omega

private theorem read32_writeBytes_leBytes32 (m : Memory) (base : BitVec 64) (v : BitVec 32) :
    (m.writeBytes base (leBytes32 v)).read32 base = v := by
  unfold Mem.read32
  have hlen : (leBytes32 v).length = 4 := rfl
  have h0 := read8_writeBytes_of_lt m base (leBytes32 v) (by rw [hlen]; omega) 0 (by rw [hlen]; omega)
  have h1 := read8_writeBytes_of_lt m base (leBytes32 v) (by rw [hlen]; omega) 1 (by rw [hlen]; omega)
  have h2 := read8_writeBytes_of_lt m base (leBytes32 v) (by rw [hlen]; omega) 2 (by rw [hlen]; omega)
  have h3 := read8_writeBytes_of_lt m base (leBytes32 v) (by rw [hlen]; omega) 3 (by rw [hlen]; omega)
  rw [h0, h1, h2, h3]
  exact reassemble_leBytes32 v

private theorem read64_writeBytes_leBytes64 (m : Memory) (base : BitVec 64) (v : BitVec 64) :
    (m.writeBytes base (leBytes64 v)).read64 base = v := by
  unfold Mem.read64
  have hlen : (leBytes64 v).length = 8 := rfl
  have h0 := read8_writeBytes_of_lt m base (leBytes64 v) (by rw [hlen]; omega) 0 (by rw [hlen]; omega)
  have h1 := read8_writeBytes_of_lt m base (leBytes64 v) (by rw [hlen]; omega) 1 (by rw [hlen]; omega)
  have h2 := read8_writeBytes_of_lt m base (leBytes64 v) (by rw [hlen]; omega) 2 (by rw [hlen]; omega)
  have h3 := read8_writeBytes_of_lt m base (leBytes64 v) (by rw [hlen]; omega) 3 (by rw [hlen]; omega)
  have h4 := read8_writeBytes_of_lt m base (leBytes64 v) (by rw [hlen]; omega) 4 (by rw [hlen]; omega)
  have h5 := read8_writeBytes_of_lt m base (leBytes64 v) (by rw [hlen]; omega) 5 (by rw [hlen]; omega)
  have h6 := read8_writeBytes_of_lt m base (leBytes64 v) (by rw [hlen]; omega) 6 (by rw [hlen]; omega)
  have h7 := read8_writeBytes_of_lt m base (leBytes64 v) (by rw [hlen]; omega) 7 (by rw [hlen]; omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact reassemble_leBytes64 v

private theorem read32_writeBytes_outside (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) (hout : ∀ k < 4, bs.length ≤ (a + BitVec.ofNat 64 k - base).toNat) :
    (m.writeBytes base bs).read32 a = m.read32 a := by
  unfold Mem.read32
  rw [read8_writeBytes_outside m base bs (a + 0#64) (hout 0 (by omega)),
      read8_writeBytes_outside m base bs (a + 1#64) (hout 1 (by omega)),
      read8_writeBytes_outside m base bs (a + 2#64) (hout 2 (by omega)),
      read8_writeBytes_outside m base bs (a + 3#64) (hout 3 (by omega))]

private theorem read64_writeBytes_outside (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) (hout : ∀ k < 8, bs.length ≤ (a + BitVec.ofNat 64 k - base).toNat) :
    (m.writeBytes base bs).read64 a = m.read64 a := by
  unfold Mem.read64
  rw [read8_writeBytes_outside m base bs (a + 0#64) (hout 0 (by omega)),
      read8_writeBytes_outside m base bs (a + 1#64) (hout 1 (by omega)),
      read8_writeBytes_outside m base bs (a + 2#64) (hout 2 (by omega)),
      read8_writeBytes_outside m base bs (a + 3#64) (hout 3 (by omega)),
      read8_writeBytes_outside m base bs (a + 4#64) (hout 4 (by omega)),
      read8_writeBytes_outside m base bs (a + 5#64) (hout 5 (by omega)),
      read8_writeBytes_outside m base bs (a + 6#64) (hout 6 (by omega)),
      read8_writeBytes_outside m base bs (a + 7#64) (hout 7 (by omega))]

private theorem read128_writeBytes_outside (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (a : BitVec 64) (hout : ∀ k < 16, bs.length ≤ (a + BitVec.ofNat 64 k - base).toNat) :
    (m.writeBytes base bs).read128 a = m.read128 a := by
  unfold Mem.read128
  rw [read64_writeBytes_outside m base bs a (fun k hk => hout k (by omega)),
      read64_writeBytes_outside m base bs (a + 8#64) (fun k hk => by
        have hadd : a + 8#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 8) := by bv_omega
        rw [hadd]; exact hout (k + 8) (by omega))]

private theorem read128_writeBytes_leBytes128 (m : Memory) (base : BitVec 64) (v : BitVec 128) :
    (m.writeBytes base (leBytes128 v)).read128 base = v := by
  unfold Mem.read128 leBytes128
  rw [writeBytes_append]
  have hlen : (leBytes64 (v.extractLsb' 0 64)).length = 8 := rfl
  rw [hlen]
  rw [read64_writeBytes_leBytes64]
  rw [read64_writeBytes_outside _ _ _ base (fun k hk => by
    have : (base + BitVec.ofNat 64 k - (base + 8#64)).toNat = 2 ^ 64 - 8 + k := by bv_omega
    rw [this]; show 8 ≤ _; omega)]
  rw [read64_writeBytes_leBytes64]
  exact reassemble_leBytes128 v

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x ∈ l, (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem a hx)),
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem length_encodeRegs31 (regs : RegFile) :
    (encodeRegs31 regs).length = 248 := by
  unfold encodeRegs31
  rw [length_flatMap_const _ _ 8 (fun _ _ => rfl), List.length_range]

private theorem length_encodeVRegs32 (vregs : VRegFile) :
    (encodeVRegs32 vregs).length = 512 := by
  unfold encodeVRegs32
  rw [length_flatMap_const _ _ 16 (fun _ _ => rfl), List.length_range]

private theorem length_encodeFpsimdContext (ts : ThreadState) :
    (encodeFpsimdContext ts).length = 528 := by
  unfold encodeFpsimdContext
  simp [length_encodeVRegs32, leBytes32]

private theorem read64_writeBytes_encodeRegs31 (m : Memory) (base : BitVec 64) (regs : RegFile)
    (i : Nat) (hi : i < 31) :
    (m.writeBytes base (encodeRegs31 regs)).read64 (base + BitVec.ofNat 64 (8 * i)) =
      regs.read (BitVec.ofNat 5 i) := by
  have hgen : ∀ (n : Nat) (hn : n ≤ 31) (m : Memory) (i : Nat) (hi : i < n),
      (m.writeBytes base ((List.range n).flatMap fun j => leBytes64 (regs.read (BitVec.ofNat 5 j)))).read64
        (base + BitVec.ofNat 64 (8 * i)) = regs.read (BitVec.ofNat 5 i) := by
    intro n
    induction n with
    | zero => intro _ _ _ hi; cases hi
    | succ n ih =>
      intro hn m i hi
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, writeBytes_append]
      have hlen : ((List.range n).flatMap fun j => leBytes64 (regs.read (BitVec.ofNat 5 j))).length = n * 8 := by
        rw [length_flatMap_const _ _ 8 (fun _ _ => rfl), List.length_range]
      rw [hlen]
      by_cases heq : i = n
      · subst heq
        have hcomm : base + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (i * 8) := by
          congr 1; congr 1; omega
        rw [hcomm, read64_writeBytes_leBytes64]
      · have hlt : i < n := by omega
        rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
        exact ih (by omega) m i hlt
  exact hgen 31 (Nat.le_refl _) m i hi

private theorem read128_writeBytes_encodeVRegs32 (m : Memory) (base : BitVec 64) (vregs : VRegFile)
    (i : Nat) (hi : i < 32) :
    (m.writeBytes base (encodeVRegs32 vregs)).read128 (base + BitVec.ofNat 64 (16 * i)) =
      vregs.read (BitVec.ofNat 5 i) := by
  have hgen : ∀ (n : Nat) (hn : n ≤ 32) (m : Memory) (i : Nat) (hi : i < n),
      (m.writeBytes base ((List.range n).flatMap fun j => leBytes128 (vregs.read (BitVec.ofNat 5 j)))).read128
        (base + BitVec.ofNat 64 (16 * i)) = vregs.read (BitVec.ofNat 5 i) := by
    intro n
    induction n with
    | zero => intro _ _ _ hi; cases hi
    | succ n ih =>
      intro hn m i hi
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, writeBytes_append]
      have hlen : ((List.range n).flatMap fun j => leBytes128 (vregs.read (BitVec.ofNat 5 j))).length = n * 16 := by
        rw [length_flatMap_const _ _ 16 (fun _ _ => rfl), List.length_range]
      rw [hlen]
      by_cases heq : i = n
      · subst heq
        have hcomm : base + BitVec.ofNat 64 (16 * i) = base + BitVec.ofNat 64 (i * 16) := by
          congr 1; congr 1; omega
        rw [hcomm, read128_writeBytes_leBytes128]
      · have hlt : i < n := by omega
        rw [read128_writeBytes_outside _ _ _ _ (fun k hk => by show 16 ≤ _; bv_omega)]
        exact ih (by omega) m i hlt
  exact hgen 32 (Nat.le_refl _) m i hi

private theorem read_foldl_reg (rf0 : RegFile) (f : Nat → BitVec 64) (n : Nat) (hn : n ≤ 31)
    (r : BitVec 5) :
    ((List.range n).foldl (fun rf i => rf.write (BitVec.ofNat 5 i) (f i)) rf0).read r =
      if r.toNat < n then f r.toNat else rf0.read r := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hEq : r = BitVec.ofNat 5 k
    · subst hEq
      have hlt : (BitVec.ofNat 5 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
      simp [RegFile.read, RegFile.write, hlt]
    · have hneNat : r.toNat ≠ k := by
        intro h; apply hEq; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h
      have hread : ∀ (rf : RegFile), (rf.write (BitVec.ofNat 5 k) (f k)).read r = rf.read r := by
        intro rf; simp [RegFile.read, RegFile.write, hEq]
      rw [hread, ih (by omega)]
      by_cases hlt : r.toNat < k
      · simp [hlt, show r.toNat < k + 1 by omega]
      · simp [hlt, show ¬ r.toNat < k + 1 by omega]

private theorem read_foldl_vreg (vf0 : VRegFile) (f : Nat → BitVec 128) (n : Nat) (hn : n ≤ 32)
    (r : BitVec 5) :
    ((List.range n).foldl (fun vf i => vf.write (BitVec.ofNat 5 i) (f i)) vf0).read r =
      if r.toNat < n then f r.toNat else vf0.read r := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hEq : r = BitVec.ofNat 5 k
    · subst hEq
      have hlt : (BitVec.ofNat 5 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
      simp [VRegFile.read, VRegFile.write, hlt]
    · have hneNat : r.toNat ≠ k := by
        intro h; apply hEq; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h
      have hread : ∀ (vf : VRegFile), (vf.write (BitVec.ofNat 5 k) (f k)).read r = vf.read r := by
        intro vf; simp [VRegFile.read, VRegFile.write, hEq]
      rw [hread, ih (by omega)]
      by_cases hlt : r.toNat < k
      · simp [hlt, show r.toNat < k + 1 by omega]
      · simp [hlt, show ¬ r.toNat < k + 1 by omega]

private theorem regFile_ext {a b : RegFile} (h : ∀ r, a.read r = b.read r) : a = b := by
  cases a; cases b; congr; funext r; exact h r

private theorem vregFile_ext {a b : VRegFile} (h : ∀ r, a.read r = b.read r) : a = b := by
  cases a; cases b; congr; funext r; exact h r

private theorem readRegs31_read (m : Memory) (base : BitVec 64) (r : BitVec 5) :
    (readRegs31 m base).read r =
      if r.toNat < 31 then m.read64 (base + BitVec.ofNat 64 (8 * r.toNat)) else 0#64 :=
  read_foldl_reg RegFile.empty (fun i => m.read64 (base + BitVec.ofNat 64 (8 * i))) 31 (Nat.le_refl _) r

private theorem readVRegs32_read (m : Memory) (base : BitVec 64) (r : BitVec 5) :
    (readVRegs32 m base).read r = m.read128 (base + BitVec.ofNat 64 (16 * r.toNat)) := by
  have h := read_foldl_vreg VRegFile.empty
    (fun i => m.read128 (base + BitVec.ofNat 64 (16 * i))) 32 (Nat.le_refl _) r
  have hlt : r.toNat < 32 := r.isLt
  simpa [readVRegs32, hlt] using h

/-! ## 1. `encodePstate` / `decodePstate?` Round-Trip & Invalid-Bit Rejection -/

/-- 1a. Positive universal round-trip: `decodePstate? (encodePstate ps dit) = some (ps, dit)`
    for every `PState` (`NZCV`) and `DIT` flag. -/
theorem encode_decode_pstate_roundtrip (ps : PState) (dit : Bool) :
    decodePstate? (encodePstate ps dit) = some (ps, dit) := by
  cases ps with
  | mk n z c v =>
    cases n <;> cases z <;> cases c <;> cases v <;> cases dit <;> decide

/-- 1b. Negative rejection: any word with a privileged, AArch32, or DAIF bit set
    (`PSTATE_INVALID_USER_MASK = 0x3df`) is rejected (`none`) by `decodePstate?`. -/
theorem decode_pstate_rejects_invalid_mask (v : BitVec 64)
    (hbad : (v &&& PSTATE_INVALID_USER_MASK) ≠ 0#64) :
    decodePstate? v = none := by
  unfold decodePstate?
  have hne : ((v &&& PSTATE_INVALID_USER_MASK) != 0#64) = true := bne_iff_ne.mpr hbad
  simp [hne]

/-- 1c. Concrete negative checks across each individual forbidden `PSTATE` bit. -/
theorem decode_pstate_rejects_each_privileged_bit :
    let base := encodePstate { n := true, z := false, c := true, v := true } true
    decodePstate? (base ||| 0x001#64) = none ∧
    decodePstate? (base ||| 0x004#64) = none ∧
    decodePstate? (base ||| 0x008#64) = none ∧
    decodePstate? (base ||| 0x010#64) = none ∧
    decodePstate? (base ||| 0x040#64) = none ∧
    decodePstate? (base ||| 0x080#64) = none ∧
    decodePstate? (base ||| 0x100#64) = none ∧
    decodePstate? (base ||| 0x200#64) = none := by
  decide

/-! ## 2. `MtTgkillStep` Positive & Negative Regression Tests -/

private def customSigAction : SigAction :=
  { handler := 0x401000#64, flags := SA_ONSTACK ||| SA_SIGINFO, restorer := 0#64, mask := 0#64 }

private def mkTgkillState (tgid targetTid sig : BitVec 64)
    (sigAct : BitVec 32 → SigAction) (t2Status : Option ExecStatus) : MtState × ThreadState :=
  let ts1 : ThreadState := {
    regs := (((RegFile.empty.write 8#5 SYS_TGKILL).write 0#5 tgid).write 1#5 targetTid).write 2#5 sig
    pc := 0x400000#64
  }
  let ts2? : Option ThreadState := t2Status.map fun st => { pc := 0x400100#64, status := st }
  let ms : MtState := {
    shared := { sigActions := sigAct }
    threads := fun t => if t == 1 then some ts1 else if t == 2 then ts2? else none
  }
  (ms, ts1)

/-- 2a. Multi-threaded `tgkill(tgid=1, tid=2, SIGURG)` and `tgkill(tgid=1, tid=2, SIGUSR1)` queue
    the target signal onto `tid=2` while leaving `tid=1`'s `sigPending = 0`. -/
theorem tgkill_cross_thread_queues_target :
    let saAll := fun s => if s == LINUX_SIGURG || s == LINUX_SIGUSR1 then customSigAction else {}
    let (msUrg, tsUrg) := mkTgkillState 1#64 2#64 (LINUX_SIGURG.zeroExtend 64) saAll (some .Running)
    let (msUsr, tsUsr) := mkTgkillState 1#64 2#64 (LINUX_SIGUSR1.zeroExtend 64) saAll (some .Running)
    (∃ ms', MtTgkillStep Program.pureMem msUrg 1 tsUrg ms' ∧
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.sigPending)) = some (0#64, 0x400004#64, 0#64) ∧
      (ms'.threads 2).map (fun t => (t.sigPending, isDeliverableSig ms' t LINUX_SIGURG)) = some (SIGURG_MASK, true)) ∧
    (∀ ms', MtTgkillStep Program.pureMem msUrg 1 tsUrg ms' →
      (ms'.threads 2).map (fun t => (t.sigPending, isDeliverableSig ms' t LINUX_SIGURG)) = some (SIGURG_MASK, true)) ∧
    (∃ ms', MtTgkillStep Program.pureMem msUsr 1 tsUsr ms' ∧
      (ms'.threads 2).map (fun t => (t.sigPending, isDeliverableSig ms' t LINUX_SIGUSR1)) =
        some (sigMaskBit LINUX_SIGUSR1, true)) := by
  intro saAll
  dsimp only [mkTgkillState]
  let tsUrg : ThreadState := {
    regs := (((RegFile.empty.write 8#5 SYS_TGKILL).write 0#5 1#64).write 1#5 2#64).write 2#5 (LINUX_SIGURG.zeroExtend 64)
    pc := 0x400000#64
  }
  let msUrg : MtState := {
    shared := { sigActions := saAll }
    threads := fun t => if t == 1 then some tsUrg else if t == 2 then Option.map (fun st => { pc := 0x400100#64, status := st }) (some .Running) else none
  }
  let tsUsr : ThreadState := {
    regs := (((RegFile.empty.write 8#5 SYS_TGKILL).write 0#5 1#64).write 1#5 2#64).write 2#5 (LINUX_SIGUSR1.zeroExtend 64)
    pc := 0x400000#64
  }
  let msUsr : MtState := {
    shared := { sigActions := saAll }
    threads := fun t => if t == 1 then some tsUsr else if t == 2 then Option.map (fun st => { pc := 0x400100#64, status := st }) (some .Running) else none
  }
  refine ⟨?_, ?_, ?_⟩
  · let ts1' : ThreadState :=
      { tsUrg with regs := tsUrg.regs.write 0#5 0#64, pc := tsUrg.pc + 4#64, exclMon := none, sve := {} }
    let ts2' : ThreadState := { pc := 0x400100#64, status := .Running, sigPending := 0#64 ||| sigMaskBit LINUX_SIGURG }
    let msUrg' := (msUrg.setThread 1 ts1').setThread 2 ts2'
    refine ⟨msUrg', ?_,
      by simp [msUrg', ts1', MtState.setThread, RegFile.read, RegFile.write, tsUrg],
      by simp [msUrg', msUrg, ts2', MtState.setThread, isDeliverableSig, deliverableStdSigs, effectiveSigMask,
        isStdSig, sigMaskBit, SIGURG_MASK, LINUX_SIGURG, POSIX_STD_SIG_MASK, SIG_UNBLOCKABLE_MASK]⟩
    change MtTgkillStep Program.pureMem msUrg 1 tsUrg msUrg'
    unfold MtTgkillStep
    simp only [msUrg, tsUrg, saAll, RegFile.read, RegFile.write, isSigIgnoredByAction, isStdSig,
      defaultSigDisposition, customSigAction, SIG_IGN, SIG_DFL, LINUX_SIGURG, LINUX_SIGUSR1,
      LINUX_SIGABRT, LINUX_SIGKILL, LINUX_SIGSTOP, mainTid, beq_self_eq_true, ↓reduceIte]
    exact ⟨({} : SveState), rfl, rfl, rfl⟩
  · intro ms' h
    unfold MtTgkillStep at h
    simp only [saAll, RegFile.read, RegFile.write, isSigIgnoredByAction, isStdSig, defaultSigDisposition,
      customSigAction, SIG_IGN, SIG_DFL, LINUX_SIGURG, LINUX_SIGUSR1, LINUX_SIGABRT, LINUX_SIGKILL,
      LINUX_SIGSTOP, mainTid, beq_self_eq_true, ↓reduceIte] at h
    rcases h with ⟨sve', _, _, rfl⟩
    simp [MtState.setThread, isDeliverableSig, deliverableStdSigs, effectiveSigMask,
      isStdSig, sigMaskBit, SIGURG_MASK, LINUX_SIGURG, POSIX_STD_SIG_MASK, SIG_UNBLOCKABLE_MASK]
  · let ts1' : ThreadState :=
      { tsUsr with regs := tsUsr.regs.write 0#5 0#64, pc := tsUsr.pc + 4#64, exclMon := none, sve := {} }
    let ts2' : ThreadState := { pc := 0x400100#64, status := .Running, sigPending := 0#64 ||| sigMaskBit LINUX_SIGUSR1 }
    let msUsr' := (msUsr.setThread 1 ts1').setThread 2 ts2'
    refine ⟨msUsr', ?_,
      by simp [msUsr', msUsr, ts2', MtState.setThread, isDeliverableSig, deliverableStdSigs, effectiveSigMask,
        isStdSig, sigMaskBit, LINUX_SIGUSR1, POSIX_STD_SIG_MASK, SIG_UNBLOCKABLE_MASK]⟩
    change MtTgkillStep Program.pureMem msUsr 1 tsUsr msUsr'
    unfold MtTgkillStep
    simp only [msUsr, tsUsr, saAll, RegFile.read, RegFile.write, isSigIgnoredByAction, isStdSig,
      defaultSigDisposition, customSigAction, SIG_IGN, SIG_DFL, LINUX_SIGURG, LINUX_SIGUSR1,
      LINUX_SIGABRT, LINUX_SIGKILL, LINUX_SIGSTOP, mainTid, beq_self_eq_true, ↓reduceIte]
    exact ⟨({} : SveState), rfl, rfl, rfl⟩

/-- 2b. Self-signaling `tgkill(tgid=1, tid=1, SIGURG)` queues `SIGURG_MASK` on `tid=1` itself. -/
theorem tgkill_sigurg_self_queues_caller :
    let saUrg := fun s => if s == LINUX_SIGURG then customSigAction else {}
    let (ms, ts1) := mkTgkillState 1#64 1#64 (LINUX_SIGURG.zeroExtend 64) saUrg (some .Running)
    (∃ ms', MtTgkillStep Program.pureMem ms 1 ts1 ms' ∧
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.sigPending, hasDeliverableSigUrg t)) =
        some (0#64, 0x400004#64, SIGURG_MASK, true)) ∧
    (∀ ms', MtTgkillStep Program.pureMem ms 1 ts1 ms' →
      (ms'.threads 1).map (fun t => (t.regs.read 0#5, t.pc, t.sigPending, hasDeliverableSigUrg t)) =
        some (0#64, 0x400004#64, SIGURG_MASK, true)) := by
  dsimp only [mkTgkillState]
  refine ⟨⟨_, by unfold MtTgkillStep; exact ⟨({} : SveState), rfl, rfl, rfl⟩,
    by simp [MtState.setThread, RegFile.read, RegFile.write, hasDeliverableSigUrg, SIGURG_MASK, sigMaskBit, LINUX_SIGURG]⟩, ?_⟩
  intro ms' h
  unfold MtTgkillStep at h
  rcases h with ⟨sve', _, _, rfl⟩
  simp [MtState.setThread, RegFile.read, RegFile.write, hasDeliverableSigUrg, SIGURG_MASK, sigMaskBit, LINUX_SIGURG]

/-- 2c. `SIGURG` is silently dropped on `SIG_DFL` and `SIG_IGN`; `sig = 0` probe succeeds;
    invalid `tid` / `sig > 64` return `-EINVAL`; missing / exited threads return `-ESRCH`. -/
theorem tgkill_drop_probe_and_errors :
    let saDfl : BitVec 32 → SigAction := fun _ => { handler := SIG_DFL }
    let saIgn : BitVec 32 → SigAction := fun _ => { handler := SIG_IGN }
    let saCust : BitVec 32 → SigAction := fun s => if s == LINUX_SIGURG then customSigAction else {}
    let (msDfl, tsDfl)     := mkTgkillState 1#64 2#64 (LINUX_SIGURG.zeroExtend 64) saDfl (some .Running)
    let (msIgn, tsIgn)     := mkTgkillState 1#64 2#64 (LINUX_SIGURG.zeroExtend 64) saIgn (some .Running)
    let (msProbe, tsProbe) := mkTgkillState 1#64 2#64 0#64 saCust (some .Running)
    let (msTid0, tsTid0)   := mkTgkillState 1#64 0#64 (LINUX_SIGURG.zeroExtend 64) saCust (some .Running)
    let (msTidNeg, tsNeg)  := mkTgkillState 1#64 (-1#64) (LINUX_SIGURG.zeroExtend 64) saCust (some .Running)
    let (msSig65, tsSig65) := mkTgkillState 1#64 2#64 65#64 saCust (some .Running)
    let (msNoTid, tsNoTid) := mkTgkillState 1#64 99#64 (LINUX_SIGURG.zeroExtend 64) saCust (some .Running)
    let (msExit, tsExit)   := mkTgkillState 1#64 2#64 (LINUX_SIGURG.zeroExtend 64) saCust (some (.Exited 0#64))
    (∀ ms', MtTgkillStep Program.pureMem msDfl 1 tsDfl ms' →
      (ms'.threads 1).map (·.regs.read 0#5) = some 0#64 ∧ (ms'.threads 2).map (·.sigPending) = some 0#64) ∧
    (∀ ms', MtTgkillStep Program.pureMem msIgn 1 tsIgn ms' →
      (ms'.threads 1).map (·.regs.read 0#5) = some 0#64 ∧ (ms'.threads 2).map (·.sigPending) = some 0#64) ∧
    (∀ ms', MtTgkillStep Program.pureMem msProbe 1 tsProbe ms' →
      (ms'.threads 1).map (·.regs.read 0#5) = some 0#64 ∧ (ms'.threads 2).map (·.sigPending) = some 0#64) ∧
    (∀ ms', MtTgkillStep Program.pureMem msTid0 1 tsTid0 ms' →
      (ms'.threads 1).map (·.regs.read 0#5) = some (-EINVAL)) ∧
    (∀ ms', MtTgkillStep Program.pureMem msTidNeg 1 tsNeg ms' →
      (ms'.threads 1).map (·.regs.read 0#5) = some (-EINVAL)) ∧
    (∀ ms', MtTgkillStep Program.pureMem msSig65 1 tsSig65 ms' →
      (ms'.threads 1).map (·.regs.read 0#5) = some (-EINVAL)) ∧
    (∀ ms', MtTgkillStep Program.pureMem msNoTid 1 tsNoTid ms' →
      (ms'.threads 1).map (·.regs.read 0#5) = some (-ESRCH)) ∧
    (∀ ms', MtTgkillStep Program.pureMem msExit 1 tsExit ms' →
      (ms'.threads 1).map (·.regs.read 0#5) = some (-ESRCH)) := by
  dsimp only [mkTgkillState]
  refine ⟨fun ms' h => ?_, fun ms' h => ?_, fun ms' h => ?_, fun ms' h => ?_,
          fun ms' h => ?_, fun ms' h => ?_, fun ms' h => ?_, fun ms' h => ?_⟩
  · unfold MtTgkillStep mtRetVal at h; rcases h with ⟨_, _, _, rfl⟩
    exact ⟨by simp [MtState.setThread, RegFile.read, RegFile.write], by simp [MtState.setThread]⟩
  · unfold MtTgkillStep mtRetVal at h; rcases h with ⟨_, _, _, rfl⟩
    exact ⟨by simp [MtState.setThread, RegFile.read, RegFile.write], by simp [MtState.setThread]⟩
  · unfold MtTgkillStep mtRetVal at h; rcases h with ⟨_, _, _, rfl⟩
    exact ⟨by simp [MtState.setThread, RegFile.read, RegFile.write], by simp [MtState.setThread]⟩
  all_goals
    unfold MtTgkillStep mtRetVal at h; rcases h with ⟨_, _, _, rfl⟩
    simp [MtState.setThread, RegFile.read, RegFile.write]

/-! ## 3. Modular `writeRtSigFrame` Readbacks & Full Round-Trip (incl. `FPCR` & Trampoline) -/

private def ucHeaderBytesOf (ts : ThreadState) : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 0#64 ++ ts.sigAltStack.toBytes ts.sp ++ leBytes64 ts.sigMask

private def scCoreBytesOf (ts : ThreadState) : List (BitVec 8) :=
  leBytes64 0#64 ++ encodeRegs31 ts.regs ++ leBytes64 ts.sp ++
  leBytes64 ts.pc ++ leBytes64 (encodePstate ts.pstate ts.dit)

private def fpBlockBytesOf (ts : ThreadState) : List (BitVec 8) :=
  encodeFpsimdContext ts ++ leBytes32 0#32 ++ leBytes32 0#32

private def nextFrameBytesOf (ts : ThreadState) : List (BitVec 8) :=
  leBytes64 (ts.regs.read 29#5) ++ leBytes64 (ts.regs.read 30#5)

private theorem length_ucHeaderBytesOf (ts : ThreadState) : (ucHeaderBytesOf ts).length = 48 := by
  simp [ucHeaderBytesOf, SigAltStack.toBytes, leBytes64, leBytes32]

private theorem length_scCoreBytesOf (ts : ThreadState) : (scCoreBytesOf ts).length = 280 := by
  simp [scCoreBytesOf, length_encodeRegs31, leBytes64]

private theorem length_fpBlockBytesOf (ts : ThreadState) : (fpBlockBytesOf ts).length = 536 := by
  simp [fpBlockBytesOf, length_encodeFpsimdContext, leBytes32]

private theorem length_nextFrameBytesOf (ts : ThreadState) : (nextFrameBytesOf ts).length = 16 := by
  simp [nextFrameBytesOf, leBytes64]

private theorem read_ucHeader (m0 : Memory) (frameAddr : BitVec 64) (ts : ThreadState) :
    let m1 := m0.writeBytes (frameAddr + OFF_SF_UC) (ucHeaderBytesOf ts)
    m1.read64 (frameAddr + OFF_SF_UC_SIGMASK) = ts.sigMask ∧
    m1.read64 (frameAddr + OFF_SF_UC_STACK) = ts.sigAltStack.sp ∧
    m1.read32 (frameAddr + OFF_SF_UC_STACK + 8#64) = ts.sigAltStack.flags ts.sp ∧
    m1.read64 (frameAddr + OFF_SF_UC_STACK + 16#64) = ts.sigAltStack.size := by
  dsimp only
  unfold ucHeaderBytesOf SigAltStack.toBytes
  simp only [List.append_assoc, writeBytes_append]
  have h1 : (leBytes64 0#64).length = 8 := rfl
  have h2 : (leBytes64 ts.sigAltStack.sp).length = 8 := rfl
  have h3 : (leBytes32 (ts.sigAltStack.flags ts.sp)).length = 4 := rfl
  have h4 : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 := rfl
  have h5 : (leBytes64 ts.sigAltStack.size).length = 8 := rfl
  rw [h1, h2, h3, h4, h5]
  have a_mask : frameAddr + OFF_SF_UC_SIGMASK =
      frameAddr + OFF_SF_UC + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 + 8#64 := by
    unfold OFF_SF_UC_SIGMASK OFF_SF_UC; bv_omega
  have a_sp : frameAddr + OFF_SF_UC_STACK = frameAddr + OFF_SF_UC + 8#64 + 8#64 := by
    unfold OFF_SF_UC_STACK OFF_SF_UC; bv_omega
  have a_fl : frameAddr + OFF_SF_UC_STACK + 8#64 = frameAddr + OFF_SF_UC + 8#64 + 8#64 + 8#64 := by
    unfold OFF_SF_UC_STACK OFF_SF_UC; bv_omega
  have a_sz : frameAddr + OFF_SF_UC_STACK + 16#64 =
      frameAddr + OFF_SF_UC + 8#64 + 8#64 + 8#64 + 4#64 + 4#64 := by
    unfold OFF_SF_UC_STACK OFF_SF_UC; bv_omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a_mask]; exact read64_writeBytes_leBytes64 _ _ _
  · rw [a_sp]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read64_writeBytes_leBytes64 _ _ _
  · rw [a_fl]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · rw [a_sz]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    exact read64_writeBytes_leBytes64 _ _ _

private theorem read_scCore (m1 : Memory) (frameAddr : BitVec 64) (ts : ThreadState) :
    let m2 := m1.writeBytes (frameAddr + OFF_SF_MC_FAULT_ADDR) (scCoreBytesOf ts)
    (∀ i < 31, m2.read64 (frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * i)) = ts.regs.read (BitVec.ofNat 5 i)) ∧
    m2.read64 (frameAddr + 0x230#64) = ts.sp ∧
    m2.read64 (frameAddr + 0x238#64) = ts.pc ∧
    m2.read64 (frameAddr + 0x240#64) = encodePstate ts.pstate ts.dit := by
  dsimp only
  unfold scCoreBytesOf
  simp only [List.append_assoc, writeBytes_append]
  have h0 : (leBytes64 0#64).length = 8 := rfl
  have h1 : (encodeRegs31 ts.regs).length = 248 := length_encodeRegs31 ts.regs
  have h2 : (leBytes64 ts.sp).length = 8 := rfl
  have h3 : (leBytes64 ts.pc).length = 8 := rfl
  rw [h0, h1, h2, h3]
  have a_regs : frameAddr + OFF_SF_MC_REGS = frameAddr + OFF_SF_MC_FAULT_ADDR + 8#64 := by
    unfold OFF_SF_MC_REGS OFF_SF_MC_FAULT_ADDR; bv_omega
  have a_sp : frameAddr + 0x230#64 = frameAddr + OFF_SF_MC_FAULT_ADDR + 8#64 + 248#64 := by
    unfold OFF_SF_MC_FAULT_ADDR; bv_omega
  have a_pc : frameAddr + 0x238#64 = frameAddr + OFF_SF_MC_FAULT_ADDR + 8#64 + 248#64 + 8#64 := by
    unfold OFF_SF_MC_FAULT_ADDR; bv_omega
  have a_ps : frameAddr + 0x240#64 = frameAddr + OFF_SF_MC_FAULT_ADDR + 8#64 + 248#64 + 8#64 + 8#64 := by
    unfold OFF_SF_MC_FAULT_ADDR; bv_omega
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [a_regs]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    exact read64_writeBytes_encodeRegs31 _ _ ts.regs i hi
  · rw [a_sp]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    exact read64_writeBytes_leBytes64 _ _ _
  · rw [a_pc]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    exact read64_writeBytes_leBytes64 _ _ _
  · rw [a_ps]
    exact read64_writeBytes_leBytes64 _ _ _

private theorem read_fpBlock (m2 : Memory) (frameAddr : BitVec 64) (ts : ThreadState) :
    let m3 := m2.writeBytes (frameAddr + OFF_SF_FPSIMD) (fpBlockBytesOf ts)
    m3.read32 (frameAddr + 0x250#64) = FPSIMD_MAGIC ∧
    m3.read32 (frameAddr + 0x254#64) = FPSIMD_CONTEXT_SIZE ∧
    m3.read32 (frameAddr + 0x258#64) = ts.fpsr ∧
    m3.read32 (frameAddr + 0x25c#64) = ts.fpcr ∧
    readVRegs32 m3 (frameAddr + 0x260#64) = ts.vregs ∧
    m3.read32 (frameAddr + 0x460#64) = 0#32 ∧
    m3.read32 (frameAddr + 0x464#64) = 0#32 := by
  dsimp only
  let vbs := encodeVRegs32 ts.vregs
  have hvlen : vbs.length = 512 := length_encodeVRegs32 ts.vregs
  have hm3 : m2.writeBytes (frameAddr + OFF_SF_FPSIMD) (fpBlockBytesOf ts) =
      (((((((m2.writeBytes (frameAddr + 0x250#64) (leBytes32 FPSIMD_MAGIC)).writeBytes
        (frameAddr + 0x254#64) (leBytes32 FPSIMD_CONTEXT_SIZE)).writeBytes
        (frameAddr + 0x258#64) (leBytes32 ts.fpsr)).writeBytes
        (frameAddr + 0x25c#64) (leBytes32 ts.fpcr)).writeBytes
        (frameAddr + 0x260#64) vbs).writeBytes
        (frameAddr + 0x460#64) (leBytes32 0#32)).writeBytes
        (frameAddr + 0x464#64) (leBytes32 0#32)) := by
    unfold fpBlockBytesOf encodeFpsimdContext
    change m2.writeBytes (frameAddr + OFF_SF_FPSIMD)
      (((((leBytes32 FPSIMD_MAGIC ++ leBytes32 FPSIMD_CONTEXT_SIZE) ++ leBytes32 ts.fpsr) ++
        leBytes32 ts.fpcr) ++ vbs) ++ leBytes32 0#32 ++ leBytes32 0#32) = _
    simp only [writeBytes_append, List.length_append, hvlen,
      show (leBytes32 FPSIMD_MAGIC).length = 4 from rfl,
      show (leBytes32 FPSIMD_CONTEXT_SIZE).length = 4 from rfl,
      show (leBytes32 ts.fpsr).length = 4 from rfl,
      show (leBytes32 ts.fpcr).length = 4 from rfl,
      show (leBytes32 0#32).length = 4 from rfl]
    rw [show frameAddr + OFF_SF_FPSIMD = frameAddr + 0x250#64 by unfold OFF_SF_FPSIMD; bv_omega,
        show frameAddr + 0x250#64 + BitVec.ofNat 64 4 = frameAddr + 0x254#64 by bv_omega,
        show frameAddr + 0x250#64 + BitVec.ofNat 64 (4 + 4) = frameAddr + 0x258#64 by bv_omega,
        show frameAddr + 0x250#64 + BitVec.ofNat 64 (4 + 4 + 4) = frameAddr + 0x25c#64 by bv_omega,
        show frameAddr + 0x250#64 + BitVec.ofNat 64 (4 + 4 + 4 + 4) = frameAddr + 0x260#64 by bv_omega,
        show frameAddr + 0x250#64 + BitVec.ofNat 64 (4 + 4 + 4 + 4 + 512) = frameAddr + 0x460#64 by bv_omega,
        show frameAddr + 0x250#64 + BitVec.ofNat 64 (4 + 4 + 4 + 4 + 512 + 4) = frameAddr + 0x464#64 by bv_omega]
  rw [hm3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by rw [hvlen]; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by rw [hvlen]; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by rw [hvlen]; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by rw [hvlen]; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · apply vregFile_ext; intro r
    rw [readVRegs32_read]
    have hlt : r.toNat < 32 := r.isLt
    rw [read128_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read128_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read128_writeBytes_encodeVRegs32 _ _ ts.vregs r.toNat hlt]
    have hreq : BitVec.ofNat 5 r.toNat = r :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt)
    rw [hreq]
  · rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · exact read32_writeBytes_leBytes32 _ _ _

private theorem parseReservedRecs_of_fields (m : Memory) (cpu : CpuProfile) (frameAddr : BitVec 64)
    (fpsr fpcr : BitVec 32) (vregs : VRegFile) (fuel : Nat)
    (hmagic : m.read32 (frameAddr + 0x250#64) = FPSIMD_MAGIC)
    (hsz    : m.read32 (frameAddr + 0x254#64) = FPSIMD_CONTEXT_SIZE)
    (hfpsr  : m.read32 (frameAddr + 0x258#64) = fpsr)
    (hfpcr  : m.read32 (frameAddr + 0x25c#64) = fpcr)
    (hfpcrOk : (fpcr &&& fpcrUnsupportedExtMask) = 0#32)
    (hvregs : readVRegs32 m (frameAddr + 0x260#64) = vregs)
    (hend0  : m.read32 (frameAddr + 0x460#64) = 0#32)
    (hend1  : m.read32 (frameAddr + 0x464#64) = 0#32) :
    parseReservedRecs m cpu (frameAddr + OFF_SF_MC_RESERVED) (fuel + 2) 0 none =
      .ok (fpsr &&& fpsrMask) (fpcr &&& cpu.fpcrWriteMask) vregs := by
  rw [parseReservedRecs]
  have hgt0 : (0 + 8 > SIGCONTEXT_RESERVED_SIZE) = false := by decide
  have ha0 : frameAddr + OFF_SF_MC_RESERVED + BitVec.ofNat 64 0 = frameAddr + 0x250#64 := by
    unfold OFF_SF_MC_RESERVED; bv_omega
  have ha4 : frameAddr + 0x250#64 + 4#64 = frameAddr + 0x254#64 := by bv_omega
  have ha8 : frameAddr + 0x250#64 + 8#64 = frameAddr + 0x258#64 := by bv_omega
  have ha12 : frameAddr + 0x250#64 + 12#64 = frameAddr + 0x25c#64 := by bv_omega
  have ha16 : frameAddr + 0x250#64 + 16#64 = frameAddr + 0x260#64 := by bv_omega
  simp only [hgt0, Bool.false_eq_true, ↓reduceIte, ha0, hmagic, ha4, hsz, ha8, hfpsr, ha12, hfpcr,
    hfpcrOk, ha16, hvregs]
  simp only [show (FPSIMD_MAGIC == 0#32 && FPSIMD_CONTEXT_SIZE == 0#32) = false by decide,
    show (FPSIMD_CONTEXT_SIZE.toNat < 8 || FPSIMD_CONTEXT_SIZE.toNat % 16 != 0 ||
      0 + FPSIMD_CONTEXT_SIZE.toNat > SIGCONTEXT_RESERVED_SIZE) = false by decide,
    beq_self_eq_true, Option.isSome_none, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  rw [parseReservedRecs]
  have hszNat : 0 + FPSIMD_CONTEXT_SIZE.toNat = 0x210 := by decide
  have hgt1 : (0x210 + 8 > SIGCONTEXT_RESERVED_SIZE) = false := by decide
  have hb0 : frameAddr + OFF_SF_MC_RESERVED + BitVec.ofNat 64 0x210 = frameAddr + 0x460#64 := by
    unfold OFF_SF_MC_RESERVED; bv_omega
  have hb4 : frameAddr + 0x460#64 + 4#64 = frameAddr + 0x464#64 := by bv_omega
  simp only [hszNat, hgt1, Bool.false_eq_true, ↓reduceIte, hb0, hend0, hb4, hend1,
    beq_self_eq_true, Bool.and_self]

/-- Structural readback theorem for `writeRtSigFrame`: exact offsets and full register restoration
    (including non-zero valid `FPCR`, `FPSR`, `V0..V31`, `X0..X30`, `PSTATE`, `DIT`, `sigMask`,
    `sigAltStack`). -/
private theorem writeRtSigFrame_readbacks (m : Memory) (cpu : CpuProfile) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (fromShared : Bool := false)
    (hfpcrOk : (ts.fpcr &&& fpcrUnsupportedExtMask) = 0#32) :
    let m' := writeRtSigFrame m frameAddr sig sa ts fromShared
    m'.read64 (frameAddr + 0x220#64) = ts.regs.read 29#5 ∧
    m'.read64 (frameAddr + 0x228#64) = ts.regs.read 30#5 ∧
    m'.read64 (frameAddr + 0x230#64) = ts.sp ∧
    m'.read64 (frameAddr + 0x238#64) = ts.pc ∧
    m'.read64 (frameAddr + 0x240#64) = encodePstate ts.pstate ts.dit ∧
    m'.read32 (frameAddr + 0x250#64) = FPSIMD_MAGIC ∧
    m'.read32 (frameAddr + 0x254#64) = FPSIMD_CONTEXT_SIZE ∧
    (∀ r : BitVec 5, r ≠ 31#5 → (readRegs31 m' (frameAddr + OFF_SF_MC_REGS)).read r = ts.regs.read r) ∧
    parseReservedRecs m' cpu (frameAddr + OFF_SF_MC_RESERVED) 256 0 none =
      .ok (ts.fpsr &&& fpsrMask) (ts.fpcr &&& cpu.fpcrWriteMask) ts.vregs ∧
    m'.read64 (frameAddr + OFF_SF_UC_SIGMASK) = ts.sigMask ∧
    m'.read64 (frameAddr + OFF_SF_UC_STACK) = ts.sigAltStack.sp ∧
    m'.read32 (frameAddr + OFF_SF_UC_STACK + 8#64) = ts.sigAltStack.flags ts.sp ∧
    m'.read64 (frameAddr + OFF_SF_UC_STACK + 16#64) = ts.sigAltStack.size := by
  have hstep : ∀ (m0 : Memory),
      let m1 := m0.writeBytes (frameAddr + OFF_SF_UC) (ucHeaderBytesOf ts)
      let m2 := m1.writeBytes (frameAddr + OFF_SF_MC_FAULT_ADDR) (scCoreBytesOf ts)
      let m3 := m2.writeBytes (frameAddr + OFF_SF_FPSIMD) (fpBlockBytesOf ts)
      let m4 := m3.writeBytes (frameAddr + OFF_SF_NEXT_FRAME) (nextFrameBytesOf ts)
      m4.read64 (frameAddr + 0x220#64) = ts.regs.read 29#5 ∧
      m4.read64 (frameAddr + 0x228#64) = ts.regs.read 30#5 ∧
      m4.read64 (frameAddr + 0x230#64) = ts.sp ∧
      m4.read64 (frameAddr + 0x238#64) = ts.pc ∧
      m4.read64 (frameAddr + 0x240#64) = encodePstate ts.pstate ts.dit ∧
      m4.read32 (frameAddr + 0x250#64) = FPSIMD_MAGIC ∧
      m4.read32 (frameAddr + 0x254#64) = FPSIMD_CONTEXT_SIZE ∧
      (∀ r : BitVec 5, r ≠ 31#5 → (readRegs31 m4 (frameAddr + OFF_SF_MC_REGS)).read r = ts.regs.read r) ∧
      parseReservedRecs m4 cpu (frameAddr + OFF_SF_MC_RESERVED) 256 0 none =
        .ok (ts.fpsr &&& fpsrMask) (ts.fpcr &&& cpu.fpcrWriteMask) ts.vregs ∧
      m4.read64 (frameAddr + OFF_SF_UC_SIGMASK) = ts.sigMask ∧
      m4.read64 (frameAddr + OFF_SF_UC_STACK) = ts.sigAltStack.sp ∧
      m4.read32 (frameAddr + OFF_SF_UC_STACK + 8#64) = ts.sigAltStack.flags ts.sp ∧
      m4.read64 (frameAddr + OFF_SF_UC_STACK + 16#64) = ts.sigAltStack.size := by
    intro m0
    dsimp only
    have hUc := read_ucHeader m0 frameAddr ts
    generalize hm1 : m0.writeBytes (frameAddr + OFF_SF_UC) (ucHeaderBytesOf ts) = m1 at hUc ⊢
    have hSc := read_scCore m1 frameAddr ts
    generalize hm2 : m1.writeBytes (frameAddr + OFF_SF_MC_FAULT_ADDR) (scCoreBytesOf ts) = m2 at hSc ⊢
    have hFp := read_fpBlock m2 frameAddr ts
    generalize hm3 : m2.writeBytes (frameAddr + OFF_SF_FPSIMD) (fpBlockBytesOf ts) = m3 at hFp ⊢
    have hnf64 : ∀ (off : BitVec 64), off.toNat + 8 ≤ 0x1250 →
        (m3.writeBytes (frameAddr + OFF_SF_NEXT_FRAME) (nextFrameBytesOf ts)).read64 (frameAddr + off) =
        m3.read64 (frameAddr + off) := fun off hoff =>
      read64_writeBytes_outside m3 _ _ _ fun k hk => by
        rw [length_nextFrameBytesOf]; unfold OFF_SF_NEXT_FRAME; bv_omega
    have hnf32 : ∀ (off : BitVec 64), off.toNat + 4 ≤ 0x1250 →
        (m3.writeBytes (frameAddr + OFF_SF_NEXT_FRAME) (nextFrameBytesOf ts)).read32 (frameAddr + off) =
        m3.read32 (frameAddr + off) := fun off hoff =>
      read32_writeBytes_outside m3 _ _ _ fun k hk => by
        rw [length_nextFrameBytesOf]; unfold OFF_SF_NEXT_FRAME; bv_omega
    have hfp64 : ∀ (off : BitVec 64), off.toNat + 8 ≤ 0x250 →
        m3.read64 (frameAddr + off) = m2.read64 (frameAddr + off) := fun off hoff => by
      rw [← hm3]
      exact read64_writeBytes_outside m2 _ _ _ fun k hk => by
        rw [length_fpBlockBytesOf]; unfold OFF_SF_FPSIMD; bv_omega
    have hfp32 : ∀ (off : BitVec 64), off.toNat + 4 ≤ 0x250 →
        m3.read32 (frameAddr + off) = m2.read32 (frameAddr + off) := fun off hoff => by
      rw [← hm3]
      exact read32_writeBytes_outside m2 _ _ _ fun k hk => by
        rw [length_fpBlockBytesOf]; unfold OFF_SF_FPSIMD; bv_omega
    have hsc64 : ∀ (off : BitVec 64), off.toNat + 8 ≤ 0x130 →
        m2.read64 (frameAddr + off) = m1.read64 (frameAddr + off) := fun off hoff => by
      rw [← hm2]
      exact read64_writeBytes_outside m1 _ _ _ fun k hk => by
        rw [length_scCoreBytesOf]; unfold OFF_SF_MC_FAULT_ADDR; bv_omega
    have hsc32 : ∀ (off : BitVec 64), off.toNat + 4 ≤ 0x130 →
        m2.read32 (frameAddr + off) = m1.read32 (frameAddr + off) := fun off hoff => by
      rw [← hm2]
      exact read32_writeBytes_outside m1 _ _ _ fun k hk => by
        rw [length_scCoreBytesOf]; unfold OFF_SF_MC_FAULT_ADDR; bv_omega
    have hv4 : readVRegs32 (m3.writeBytes (frameAddr + OFF_SF_NEXT_FRAME) (nextFrameBytesOf ts))
        (frameAddr + 0x260#64) = ts.vregs := by
      rw [← hFp.2.2.2.2.1]
      apply vregFile_ext; intro r
      rw [readVRegs32_read, readVRegs32_read]
      exact read128_writeBytes_outside m3 _ _ _ fun k hk => by
        rw [length_nextFrameBytesOf]; unfold OFF_SF_NEXT_FRAME; bv_omega
    have hreg4 : ∀ i < 31,
        (m3.writeBytes (frameAddr + OFF_SF_NEXT_FRAME) (nextFrameBytesOf ts)).read64
          (frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * i)) =
        ts.regs.read (BitVec.ofNat 5 i) := by
      intro i hi
      have haddr : frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * i) =
          frameAddr + (OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * i)) := by bv_omega
      rw [haddr, hnf64 _ (by unfold OFF_SF_MC_REGS; bv_omega),
          hfp64 _ (by unfold OFF_SF_MC_REGS; bv_omega), ← haddr]
      exact hSc.1 i hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h220 : frameAddr + 0x220#64 = frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * 29) := by
        unfold OFF_SF_MC_REGS; bv_omega
      rw [h220]; exact hreg4 29 (by omega)
    · have h228 : frameAddr + 0x228#64 = frameAddr + OFF_SF_MC_REGS + BitVec.ofNat 64 (8 * 30) := by
        unfold OFF_SF_MC_REGS; bv_omega
      rw [h228]; exact hreg4 30 (by omega)
    · rw [hnf64 0x230#64 (by decide), hfp64 0x230#64 (by decide)]; exact hSc.2.1
    · rw [hnf64 0x238#64 (by decide), hfp64 0x238#64 (by decide)]; exact hSc.2.2.1
    · rw [hnf64 0x240#64 (by decide), hfp64 0x240#64 (by decide)]; exact hSc.2.2.2
    · rw [hnf32 0x250#64 (by decide)]; exact hFp.1
    · rw [hnf32 0x254#64 (by decide)]; exact hFp.2.1
    · intro r hr
      rw [readRegs31_read]
      have hlt : r.toNat < 31 := by
        have h32 := r.isLt
        have hne : r.toNat ≠ 31 := fun h => hr (BitVec.eq_of_toNat_eq h)
        omega
      simp only [hlt, ↓reduceIte, hreg4 r.toNat hlt]
      have hbv : BitVec.ofNat 5 r.toNat = r :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt r.isLt)
      rw [hbv]
    · exact parseReservedRecs_of_fields
        (m3.writeBytes (frameAddr + OFF_SF_NEXT_FRAME) (nextFrameBytesOf ts)) cpu frameAddr
        ts.fpsr ts.fpcr ts.vregs 254
        (by rw [hnf32 0x250#64 (by decide)]; exact hFp.1)
        (by rw [hnf32 0x254#64 (by decide)]; exact hFp.2.1)
        (by rw [hnf32 0x258#64 (by decide)]; exact hFp.2.2.1)
        (by rw [hnf32 0x25c#64 (by decide)]; exact hFp.2.2.2.1)
        hfpcrOk
        hv4
        (by rw [hnf32 0x460#64 (by decide)]; exact hFp.2.2.2.2.2.1)
        (by rw [hnf32 0x464#64 (by decide)]; exact hFp.2.2.2.2.2.2)
    · rw [hnf64 OFF_SF_UC_SIGMASK (by decide), hfp64 OFF_SF_UC_SIGMASK (by decide),
          hsc64 OFF_SF_UC_SIGMASK (by decide)]
      exact hUc.1
    · rw [hnf64 OFF_SF_UC_STACK (by decide), hfp64 OFF_SF_UC_STACK (by decide),
          hsc64 OFF_SF_UC_STACK (by decide)]
      exact hUc.2.1
    · have ha : frameAddr + OFF_SF_UC_STACK + 8#64 = frameAddr + 0x098#64 := by
        unfold OFF_SF_UC_STACK; bv_omega
      rw [ha, hnf32 0x098#64 (by decide), hfp32 0x098#64 (by decide), hsc32 0x098#64 (by decide), ← ha]
      exact hUc.2.2.1
    · have ha : frameAddr + OFF_SF_UC_STACK + 16#64 = frameAddr + 0x0a0#64 := by
        unfold OFF_SF_UC_STACK; bv_omega
      rw [ha, hnf64 0x0a0#64 (by decide), hfp64 0x0a0#64 (by decide), hsc64 0x0a0#64 (by decide), ← ha]
      exact hUc.2.2.2
  exact hstep (if (sa.flags &&& SA_SIGINFO) != 0#64 then
    m.writeBytes (frameAddr + OFF_SF_INFO) (if fromShared then encodeSiginfo sig SI_USER 0#32 else encodeTkSiginfo sig)
    else m)

private def userStackBase : BitVec 64 := 0x200000#64
private def userStackSize : Nat := 0x4000
private def altStackBase  : BitVec 64 := 0x300000#64
private def altStackSize  : Nat := 0x4000
private def handlerPc     : BitVec 64 := 0x401000#64
private def e2eHandlerPc  : BitVec 64 := handlerPc + 0x10#64
private def expectedNextFrame : BitVec 64 := (altStackBase + BitVec.ofNat 64 altStackSize - 16#64) &&& ~~~15#64
private def expectedFrameAddr : BitVec 64 := expectedNextFrame - BitVec.ofNat 64 RT_SIGFRAME_SIZE

private theorem expectedFrameAddr_val : expectedFrameAddr = 0x302da0#64 := by decide

private def sigTestMem : Memory :=
  let mCode0 := (Mem.mapFresh (Mem.empty : Memory) handlerPc 0x1000 Perm.rx).writeBytes handlerPc (leBytes32 0xd4000001#32)
  let mCode := (mCode0.writeBytes e2eHandlerPc (leBytes32 0x91000400#32)).writeBytes
    (e2eHandlerPc + 4#64) (leBytes32 0xd65f03c0#32)
  let mUser := Mem.mapZero mCode userStackBase userStackSize
  Mem.mapZero mUser altStackBase altStackSize

private theorem perm_mapZero_inside (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64)
    (hin : (a - base).toNat < len) (hunmap : (m.perm a).mapped = false) :
    (m.mapZero base len).perm a = some Perm.rw ∧ (m.mapZero base len).metaReadable a = true := by
  have hinB : decide ((a - base).toNat < len) = true := decide_eq_true hin
  refine ⟨?_, ?_⟩
  · unfold Mem.perm Mem.mapZero
    simp only [hinB, hunmap, Bool.not_false, Bool.and_self, ↓reduceIte]
  · unfold Mem.metaReadable Mem.mapZero
    simp only [hinB, hunmap, Bool.not_false, Bool.and_self, ↓reduceIte]
    rfl

private theorem sigTestMem_alt_perm (a : BitVec 64) (ha : (a - altStackBase).toNat < altStackSize) :
    sigTestMem.perm a = some Perm.rw ∧ sigTestMem.metaReadable a = true := by
  have hnotUser : ¬ (a - userStackBase).toNat < userStackSize := by
    unfold altStackBase altStackSize userStackBase userStackSize at *; bv_omega
  have hnotCode : ¬ (a - handlerPc).toNat < 0x1000 := by
    unfold altStackBase altStackSize handlerPc at *; bv_omega
  let mCode0 := (Mem.mapFresh (Mem.empty : Memory) handlerPc 0x1000 Perm.rx).writeBytes handlerPc (leBytes32 0xd4000001#32)
  let mCode := (mCode0.writeBytes e2eHandlerPc (leBytes32 0x91000400#32)).writeBytes
    (e2eHandlerPc + 4#64) (leBytes32 0xd65f03c0#32)
  have hunmap : ((Mem.mapZero mCode userStackBase userStackSize).perm a).mapped = false := by
    have hnotUserB : decide ((a - userStackBase).toNat < userStackSize) = false := decide_eq_false hnotUser
    have hnotCodeB : decide ((a - handlerPc).toNat < 0x1000) = false := decide_eq_false hnotCode
    have h1 : (Mem.mapZero mCode userStackBase userStackSize).perm a = mCode.perm a := by
      unfold Mem.perm Mem.mapZero
      simp only [hnotUserB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [h1]
    dsimp only [mCode, mCode0]
    rw [perm_writeBytes, perm_writeBytes, perm_writeBytes]
    unfold Mem.perm Mem.mapFresh Mem.empty
    simp only [hnotCodeB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  exact perm_mapZero_inside _ altStackBase altStackSize a ha hunmap

private theorem sigTestMem_canWrite_frame :
    sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES = true := by
  unfold Mem.canWrite
  refine allPerm_of_forall sigTestMem _ expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES fun i hi => ?_
  have hin : ((expectedFrameAddr + BitVec.ofNat 64 i) - altStackBase).toNat < altStackSize := by
    rw [expectedFrameAddr_val]
    unfold altStackBase altStackSize RT_SIGFRAME_TOTAL_BYTES at *
    bv_omega
  rw [(sigTestMem_alt_perm _ hin).1]
  rfl

private theorem sigTestMem_canRead_frame :
    sigTestMem.canRead expectedFrameAddr RT_SIGFRAME_SIZE = true := by
  unfold Mem.canRead
  simp only [Bool.and_eq_true]
  refine ⟨allPerm_of_forall _ _ expectedFrameAddr RT_SIGFRAME_SIZE fun i hi => ?_,
    allMetaReadable_of_forall _ expectedFrameAddr RT_SIGFRAME_SIZE fun i hi => ?_⟩
  · have hin : ((expectedFrameAddr + BitVec.ofNat 64 i) - altStackBase).toNat < altStackSize := by
      rw [expectedFrameAddr_val]; unfold altStackBase altStackSize RT_SIGFRAME_SIZE at *; bv_omega
    rw [(sigTestMem_alt_perm _ hin).1]; rfl
  · have hin : ((expectedFrameAddr + BitVec.ofNat 64 i) - altStackBase).toNat < altStackSize := by
      rw [expectedFrameAddr_val]; unfold altStackBase altStackSize RT_SIGFRAME_SIZE at *; bv_omega
    exact (sigTestMem_alt_perm _ hin).2

private theorem sigTestMem_code_perm (i : Nat) (hi : i < 4) :
    sigTestMem.perm (handlerPc + BitVec.ofNat 64 i) = some Perm.rx := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem sigTestMem_code_read32 : sigTestMem.read32 handlerPc = 0xd4000001#32 := by decide

private theorem sigTestMem_e2e_perm (i : Nat) (hi : i < 8) :
    sigTestMem.perm (e2eHandlerPc + BitVec.ofNat 64 i) = some Perm.rx := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem sigTestMem_e2e_add_read32 : sigTestMem.read32 e2eHandlerPc = 0x91000400#32 := by decide
private theorem sigTestMem_e2e_ret_read32 : sigTestMem.read32 (e2eHandlerPc + 4#64) = 0xd65f03c0#32 := by decide
private theorem sigTestMem_sigret_unmapped : sigTestMem.perm KERNEL_RT_SIGRETURN_PC = none := by decide

private theorem sigTestMem_user_perm (a : BitVec 64) (ha : (a - userStackBase).toNat < userStackSize) :
    sigTestMem.perm a = some Perm.rw ∧ sigTestMem.metaReadable a = true := by
  have hnotAlt : ¬ (a - altStackBase).toNat < altStackSize := by
    unfold altStackBase altStackSize userStackBase userStackSize at *; bv_omega
  have hnotCode : ¬ (a - handlerPc).toNat < 0x1000 := by
    unfold userStackBase userStackSize handlerPc at *; bv_omega
  let mCode0 := (Mem.mapFresh (Mem.empty : Memory) handlerPc 0x1000 Perm.rx).writeBytes handlerPc (leBytes32 0xd4000001#32)
  let mCode := (mCode0.writeBytes e2eHandlerPc (leBytes32 0x91000400#32)).writeBytes
    (e2eHandlerPc + 4#64) (leBytes32 0xd65f03c0#32)
  have hunmapCode : (mCode.perm a).mapped = false := by
    have hnotCodeB : decide ((a - handlerPc).toNat < 0x1000) = false := decide_eq_false hnotCode
    dsimp only [mCode, mCode0]
    rw [perm_writeBytes, perm_writeBytes, perm_writeBytes]
    unfold Mem.perm Mem.mapFresh Mem.empty
    simp only [hnotCodeB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  have huser := perm_mapZero_inside mCode userStackBase userStackSize a ha hunmapCode
  have hnotAltB : decide ((a - altStackBase).toNat < altStackSize) = false := decide_eq_false hnotAlt
  refine ⟨?_, ?_⟩
  · unfold sigTestMem Mem.perm Mem.mapZero
    dsimp only
    simp only [hnotAltB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact huser.1
  · unfold sigTestMem Mem.metaReadable Mem.mapZero
    dsimp only
    simp only [hnotAltB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact huser.2

attribute [local irreducible] sigTestMem

private def richRegs : RegFile :=
  { regs := fun r => if r == 31#5 then 0#64 else 0x1000#64 + r.zeroExtend 64 * 0x1111#64 }

private def richVRegs : VRegFile :=
  { regs := fun r => 0x20000000000000000000000000000000#128 + r.zeroExtend 128 * 0x0102030405060708#128 }

private def richAltStack : SigAltStack :=
  { sp := altStackBase, size := BitVec.ofNat 64 altStackSize, ssFlags := 0#32 }

private def richFpcr : BitVec 32 := 0x03c00000#32

private def richThread (sig : BitVec 32) : ThreadState :=
  { regs        := richRegs
    vregs       := richVRegs
    sp          := userStackBase + 0x2000#64
    pc          := 0x400200#64
    pstate      := { n := true, z := false, c := true, v := true }
    tpidrEl0    := 0x700000#64
    fpsr        := 0x0800001f#32
    fpcr        := richFpcr
    dit         := true
    sigAltStack := richAltStack
    sigMask     := 0x200#64
    sigPending  := sigMaskBit sig }

private theorem canRead_writeRtSigFrame (sig : BitVec 32) (sa : SigAction) (ts : ThreadState)
    (fromShared : Bool) :
    (writeRtSigFrame sigTestMem expectedFrameAddr sig sa ts fromShared).canRead
      expectedFrameAddr RT_SIGFRAME_SIZE = true := by
  unfold writeRtSigFrame
  dsimp only
  apply canRead_writeBytes_of_canRead
  apply canRead_writeBytes_of_canRead
  apply canRead_writeBytes_of_canRead
  apply canRead_writeBytes_of_canRead
  split
  · exact canRead_writeBytes_of_canRead _ _ _ _ _ sigTestMem_canRead_frame
  · exact sigTestMem_canRead_frame

private theorem perm_writeRtSigFrame (sig : BitVec 32) (sa : SigAction) (ts : ThreadState)
    (fromShared : Bool) (a : BitVec 64) :
    (writeRtSigFrame sigTestMem expectedFrameAddr sig sa ts fromShared).perm a = sigTestMem.perm a := by
  unfold writeRtSigFrame
  dsimp only
  rw [perm_writeBytes, perm_writeBytes, perm_writeBytes, perm_writeBytes]
  split <;> simp [perm_writeBytes]

private theorem code_outside_frame (a : BitVec 64) (ha : (a - handlerPc).toNat < 0x100) :
    16 ≤ (a - (expectedFrameAddr + OFF_SF_NEXT_FRAME)).toNat ∧
    536 ≤ (a - (expectedFrameAddr + OFF_SF_FPSIMD)).toNat ∧
    280 ≤ (a - (expectedFrameAddr + OFF_SF_MC_FAULT_ADDR)).toNat ∧
    48 ≤ (a - (expectedFrameAddr + OFF_SF_UC)).toNat ∧
    128 ≤ (a - (expectedFrameAddr + OFF_SF_INFO)).toNat := by
  rw [expectedFrameAddr_val]
  unfold OFF_SF_NEXT_FRAME OFF_SF_FPSIMD OFF_SF_MC_FAULT_ADDR OFF_SF_UC OFF_SF_INFO
  unfold handlerPc at ha
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem read8_writeRtSigFrame_code (sig : BitVec 32) (sa : SigAction) (ts : ThreadState)
    (fromShared : Bool) (a : BitVec 64) (ha : (a - handlerPc).toNat < 0x100) :
    (writeRtSigFrame sigTestMem expectedFrameAddr sig sa ts fromShared).read8 a = sigTestMem.read8 a := by
  have ⟨hc4, hc3, hc2, hc1, hc0⟩ := code_outside_frame a ha
  let m0 :=
    if sa.flags &&& SA_SIGINFO != 0#64 then
      let info := if fromShared then encodeSiginfo sig SI_USER 0#32 else encodeTkSiginfo sig
      sigTestMem.writeBytes (expectedFrameAddr + OFF_SF_INFO) info
    else sigTestMem
  let b1 := ucHeaderBytesOf ts
  let b2 := scCoreBytesOf ts
  let b3 := fpBlockBytesOf ts
  let b4 := nextFrameBytesOf ts
  have hstep : writeRtSigFrame sigTestMem expectedFrameAddr sig sa ts fromShared =
      ((((m0.writeBytes (expectedFrameAddr + OFF_SF_UC) b1).writeBytes
        (expectedFrameAddr + OFF_SF_MC_FAULT_ADDR) b2).writeBytes
        (expectedFrameAddr + OFF_SF_FPSIMD) b3).writeBytes
        (expectedFrameAddr + OFF_SF_NEXT_FRAME) b4) := rfl
  rw [hstep]
  have h4 : b4.length ≤ (a - (expectedFrameAddr + OFF_SF_NEXT_FRAME)).toNat := by
    rw [show b4.length = 16 from length_nextFrameBytesOf ts]; exact hc4
  have h3 : b3.length ≤ (a - (expectedFrameAddr + OFF_SF_FPSIMD)).toNat := by
    rw [show b3.length = 536 from length_fpBlockBytesOf ts]; exact hc3
  have h2 : b2.length ≤ (a - (expectedFrameAddr + OFF_SF_MC_FAULT_ADDR)).toNat := by
    rw [show b2.length = 280 from length_scCoreBytesOf ts]; exact hc2
  have h1 : b1.length ≤ (a - (expectedFrameAddr + OFF_SF_UC)).toNat := by
    rw [show b1.length = 48 from length_ucHeaderBytesOf ts]; exact hc1
  rw [read8_writeBytes_outside _ _ _ _ h4,
      read8_writeBytes_outside _ _ _ _ h3,
      read8_writeBytes_outside _ _ _ _ h2,
      read8_writeBytes_outside _ _ _ _ h1]
  dsimp only [m0]
  split
  · apply read8_writeBytes_outside
    have hsi : (if fromShared then encodeSiginfo sig SI_USER 0#32 else encodeTkSiginfo sig).length = 128 := by
      cases fromShared <;> simp [encodeSiginfo, encodeTkSiginfo, leBytes32]
    rw [hsi]; exact hc0
  · rfl

private theorem mtSvcStep_rt_sigreturn {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState} (hthr : prog.threading = .multiThread)
    (hx8 : ts.regs.read 8#5 = SYS_RT_SIGRETURN)
    (h : MtSigReturnStep ms tid ts ms') :
    MtSvcStep prog ms tid ts ms' := by
  unfold MtSvcStep
  have hnr : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGRETURN := by
    simp [MtState.toThreadSingle, CpuState.readReg64, hx8]
  dsimp only
  rw [hthr, hnr]
  simp only [↓reduceIte,
    show (SYS_RT_SIGRETURN == SYS_CLONE) = false by decide,
    show (SYS_RT_SIGRETURN == SYS_EXIT) = false by decide,
    show (SYS_RT_SIGRETURN == SYS_EXIT_GROUP) = false by decide,
    show (SYS_RT_SIGRETURN == SYS_GETTID) = false by decide,
    show (SYS_RT_SIGRETURN == SYS_SET_TID_ADDRESS) = false by decide,
    show (SYS_RT_SIGRETURN == SYS_FUTEX) = false by decide,
    show (SYS_RT_SIGRETURN == SYS_TGKILL) = false by decide,
    show (SYS_RT_SIGRETURN == SYS_RT_SIGPROCMASK) = false by decide,
    beq_self_eq_true, Bool.false_eq_true]
  exact h

/-- 3a. Full `MtDeliverSigStep` → `MtSigReturnStep` round-trip on `sigAltStack`
    (`SA_ONSTACK | SA_SIGINFO`), parameterized over catchable POSIX signals (`SIGURG`, `SIGUSR1`,
    `SIGTERM`), verifying handler entry registers, exact `uc_mcontext` offsets, and full
    restoration of `X0..X30`, `V0..V31`, `SP`, `PC`, `PSTATE`, `FPSR`, non-zero valid `FPCR`,
    `DIT`, `sigMask`, and `sigAltStack` via BOTH `exec_rt_sigreturn_trampoline` and direct
    `SYS_rt_sigreturn`. -/
theorem deliver_sig_and_sigreturn_full_roundtrip (sig : BitVec 32)
    (hsig : sig = LINUX_SIGURG ∨ sig = LINUX_SIGUSR1 ∨ sig = LINUX_SIGTERM) :
    let ts0 := { richThread sig with sigMask := 0x400#64 }
    let ms0 : MtState := {
      shared := { mem := sigTestMem, sigActions := fun s => if s == sig then customSigAction else {} }
      threads := fun t => if t == mainTid then some ts0 else none
    }
    ∃ (ms1 ms2Tramp ms2Svc : MtState),
      MtStep Program.pureMem ms0 mainTid ms1 ∧
      (∃ ts1, ms1.threads mainTid = some ts1 ∧
        ts1.regs.read 0#5 = sig.zeroExtend 64 ∧
        ts1.regs.read 1#5 = expectedFrameAddr ∧
        ts1.regs.read 2#5 = expectedFrameAddr + 0x80#64 ∧
        ts1.regs.read 29#5 = expectedNextFrame ∧
        ts1.regs.read 30#5 = KERNEL_RT_SIGRETURN_PC ∧
        ts1.sp = expectedFrameAddr ∧
        ts1.pc = handlerPc ∧
        ts1.sigPending = 0#64 ∧
        ts1.sigTrampolineDepth = 1 ∧
        ms1.shared.mem.read64 (expectedFrameAddr + 0x220#64) = ts0.regs.read 29#5 ∧
        ms1.shared.mem.read64 (expectedFrameAddr + 0x228#64) = ts0.regs.read 30#5 ∧
        ms1.shared.mem.read64 (expectedFrameAddr + 0x230#64) = ts0.sp ∧
        ms1.shared.mem.read64 (expectedFrameAddr + 0x238#64) = ts0.pc ∧
        ms1.shared.mem.read64 (expectedFrameAddr + 0x240#64) = encodePstate ts0.pstate ts0.dit ∧
        ms1.shared.mem.read32 (expectedFrameAddr + 0x250#64) = FPSIMD_MAGIC) ∧
      (∃ tsRet, ms1.threads mainTid = some tsRet ∧
        MtStep Program.pureMem (ms1.setThread mainTid { tsRet with pc := tsRet.regs.read 30#5 })
          mainTid ms2Tramp ∧
        (∃ ts2, ms2Tramp.threads mainTid = some ts2 ∧
          ts2.regs = ts0.regs ∧ ts2.vregs = ts0.vregs ∧ ts2.sp = ts0.sp ∧ ts2.pc = ts0.pc ∧
          ts2.pstate = ts0.pstate ∧ ts2.fpsr = ts0.fpsr ∧ ts2.fpcr = ts0.fpcr ∧
          ts2.dit = ts0.dit ∧ ts2.sigMask = ts0.sigMask ∧ ts2.sigAltStack = ts0.sigAltStack ∧
          ts2.sigTrampolineDepth = 0)) ∧
      (∃ tsSvc, ms1.threads mainTid = some tsSvc ∧
        MtStep Program.pureMem
          (ms1.setThread mainTid { tsSvc with regs := tsSvc.regs.write 8#5 SYS_RT_SIGRETURN })
          mainTid ms2Svc ∧
        (∃ ts2, ms2Svc.threads mainTid = some ts2 ∧
          ts2.regs = ts0.regs ∧ ts2.vregs = ts0.vregs ∧ ts2.sp = ts0.sp ∧ ts2.pc = ts0.pc ∧
          ts2.pstate = ts0.pstate ∧ ts2.fpsr = ts0.fpsr ∧ ts2.fpcr = ts0.fpcr ∧
          ts2.dit = ts0.dit ∧ ts2.sigMask = ts0.sigMask ∧ ts2.sigAltStack = ts0.sigAltStack)) := by
  intro ts0 ms0
  let mFrame := writeRtSigFrame sigTestMem expectedFrameAddr sig customSigAction ts0 false
  let regs1 : RegFile :=
    ((((ts0.regs.write 0#5 (sig.zeroExtend 64)).write 29#5 expectedNextFrame).write
      30#5 KERNEL_RT_SIGRETURN_PC).write 1#5 expectedFrameAddr).write 2#5 (expectedFrameAddr + OFF_SF_UC)
  let ts1 : ThreadState :=
    { ts0 with
      regs := regs1
      sp := expectedFrameAddr
      pc := handlerPc
      sigMask := (ts0.sigMask ||| customSigAction.mask ||| sigMaskBit sig) &&& ~~~SIG_UNBLOCKABLE_MASK
      sigPending := 0#64
      sigTrampolineDepth := 1
      exclMon := none }
  let ms1 : MtState :=
    { shared := { ms0.shared with mem := mFrame }
      threads := fun t => if t == mainTid then some ts1 else none }
  have hnotKill : (sig == LINUX_SIGKILL) = false := by rcases hsig with rfl | rfl | rfl <;> decide
  have hnotStop : (sig == LINUX_SIGSTOP) = false := by rcases hsig with rfl | rfl | rfl <;> decide
  have hfromPriv : (sigMaskBit sig &&& sigMaskBit sig != 0#64) = true := by
    rcases hsig with rfl | rfl | rfl <;> decide
  have hclrPriv : (sigMaskBit sig &&& ~~~sigMaskBit sig) = 0#64 := by
    rcases hsig with rfl | rfl | rfl <;> decide
  have hdeliv : isDeliverableSig ms0 ts0 sig = true := by
    rcases hsig with rfl | rfl | rfl <;> decide
  have hstep1 : MtStep Program.pureMem ms0 mainTid ms1 := by
    refine MtStep.deliver_sig (ts := ts0) (sig := sig) rfl rfl (by simp [ms0]) rfl rfl rfl hdeliv ?_
    unfold MtDeliverSigStep
    have hok :
        (decide (expectedFrameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
          decide (expectedFrameAddr.toNat ≤ (altStackBase + BitVec.ofNat 64 altStackSize).toNat) &&
          sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES) = true := by
      rw [sigTestMem_canWrite_frame]; decide
    simp only [ms0, ts0, richThread, beq_self_eq_true, ↓reduceIte, hnotKill, hnotStop, hfromPriv,
      show (customSigAction.handler == SIG_IGN) = false by decide,
      show (customSigAction.handler == SIG_DFL) = false by decide,
      show cpuHasExtraSigFrameRecords CpuProfile.baseline = false by decide,
      Bool.false_eq_true, Bool.not_true]
    change (if !(decide (expectedFrameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
        decide (expectedFrameAddr.toNat ≤ (altStackBase + BitVec.ofNat 64 altStackSize).toNat) &&
        sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES) then _ else _)
    rw [hok]
    refine ⟨ts0.sve, 0#32, 0#32, rfl, rfl, ?_⟩
    apply MtState.ext
    · simp only [ms1, ms0, mFrame, customSigAction, SA_RESETHAND]
      rfl
    · funext t
      by_cases ht : t = mainTid
      · subst ht
        simp only [ms1, ts1, regs1, MtState.setThread, MtState.invalidateOtherMonitors,
          customSigAction, handlerPc, ts0, richThread, SA_RESTORER, SA_SIGINFO, SA_NODEFER,
          richAltStack, beq_self_eq_true, ↓reduceIte, hclrPriv,
          show (SigAltStack.autodisarm { sp := altStackBase, size := BitVec.ofNat 64 altStackSize, ssFlags := 0#32 }) = false by decide,
          Bool.false_eq_true]
        rfl
      · simp [ms1, MtState.setThread, MtState.invalidateOtherMonitors, ht]
  have hrb := writeRtSigFrame_readbacks sigTestMem CpuProfile.baseline expectedFrameAddr sig
    customSigAction ts0 false (by dsimp only [ts0, richThread]; decide)
  rcases hrb with ⟨hr29, hlr, hsp, hpc, hps, hmagic, _hfpsize, hregs31, hparse, hmask, haltSp, haltFl, haltSz⟩
  have hregsEq : readRegs31 mFrame (expectedFrameAddr + OFF_SF_MC_REGS) = ts0.regs := by
    apply regFile_ext; intro r
    by_cases hr31 : r = 31#5
    · subst hr31; rw [readRegs31_read]; rfl
    · exact hregs31 r hr31
  have haltEq : restoreAltStack mFrame (expectedFrameAddr + OFF_SF_UC_STACK)
      ts0.sp ts1.sigAltStack = ts0.sigAltStack := by
    unfold restoreAltStack; rw [haltSp, haltFl, haltSz]
    have h1 : ts1.sigAltStack = richAltStack := rfl
    have h3 : ts0.sp = userStackBase + 0x2000#64 := rfl
    rw [h1, h3]; decide
  have hmaskEq : (mFrame.read64 (expectedFrameAddr + OFF_SF_UC_SIGMASK)) &&& ~~~SIG_UNBLOCKABLE_MASK =
      ts0.sigMask := by
    rw [hmask]; show (0x400#64 &&& ~~~SIG_UNBLOCKABLE_MASK) = 0x400#64; decide
  have hfpsrEq : (ts0.fpsr &&& fpsrMask) = ts0.fpsr := by
    show (0x0800001f#32 &&& fpsrMask) = 0x0800001f#32; decide
  have hfpcrEq : (ts0.fpcr &&& CpuProfile.baseline.fpcrWriteMask) = ts0.fpcr := by
    show (richFpcr &&& CpuProfile.baseline.fpcrWriteMask) = richFpcr; decide
  have hsigretCore : ∀ (tsIn : ThreadState) (fromTramp : Bool),
      tsIn.sp = expectedFrameAddr →
      tsIn.sigAltStack = ts1.sigAltStack →
      tsIn.sve = ts0.sve →
      ∃ ms2, MtSigReturnStep (ms1.setThread mainTid tsIn) mainTid tsIn ms2 fromTramp ∧
        ∃ ts2, ms2.threads mainTid = some ts2 ∧
          ts2.regs = ts0.regs ∧ ts2.vregs = ts0.vregs ∧ ts2.sp = ts0.sp ∧ ts2.pc = ts0.pc ∧
          ts2.pstate = ts0.pstate ∧ ts2.fpsr = ts0.fpsr ∧ ts2.fpcr = ts0.fpcr ∧
          ts2.dit = ts0.dit ∧ ts2.sigMask = ts0.sigMask ∧ ts2.sigAltStack = ts0.sigAltStack ∧
          ts2.sigTrampolineDepth = (if fromTramp then tsIn.sigTrampolineDepth - 1 else tsIn.sigTrampolineDepth) := by
    intro tsIn fromTramp hspIn haltIn hsveIn
    let ts2 : ThreadState :=
      { tsIn with
        regs := ts0.regs, vregs := ts0.vregs, sp := ts0.sp, pc := ts0.pc,
        pstate := ts0.pstate, fpsr := ts0.fpsr, fpcr := ts0.fpcr, dit := ts0.dit,
        sigAltStack := ts0.sigAltStack, sigMask := ts0.sigMask,
        sigTrampolineDepth := if fromTramp then tsIn.sigTrampolineDepth - 1 else tsIn.sigTrampolineDepth,
        exclMon := none, sve := ts0.sve }
    refine ⟨(ms1.setThread mainTid tsIn).setThread mainTid ts2, ?_, ts2,
      by simp [MtState.setThread], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold MtSigReturnStep
    have hbad :
        ((expectedFrameAddr &&& 15#64) != 0#64 ||
          !decide (expectedFrameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
          !mFrame.canRead expectedFrameAddr RT_SIGFRAME_SIZE) = false := by
      rw [canRead_writeRtSigFrame]; decide
    have ⟨hbadPerm, hcrFalse⟩ := sigret_guards_of_canRead_ok mFrame expectedFrameAddr hbad
    have hmemEq : (ms1.setThread mainTid tsIn).shared.mem = mFrame := rfl
    have hcpuEq : (ms1.setThread mainTid tsIn).shared.cpu = CpuProfile.baseline := rfl
    simp only [hspIn, hmemEq, hcpuEq, hbadPerm, hcrFalse, Bool.false_eq_true, ↓reduceIte]
    have hpst : mFrame.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE) = encodePstate ts0.pstate ts0.dit := hps
    rw [hpst, encode_decode_pstate_roundtrip, hparse]
    refine ⟨ts0.sve, congrArg SveState.vlLen hsveIn.symm, rfl, ?_⟩
    have hsp' : mFrame.read64 (expectedFrameAddr + 0x230#64) = ts0.sp := hsp
    have hpc' : mFrame.read64 (expectedFrameAddr + 0x238#64) = ts0.pc := hpc
    dsimp only [OFF_SF_MC_SP, OFF_SF_MC_PC]
    simp only [hregsEq, hsp', hpc', hmaskEq, haltIn, haltEq, hfpsrEq, hfpcrEq, ts2]
  obtain ⟨ms2Tramp, hsrTramp, ts2T, hts2T, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10, hT11⟩ :=
    hsigretCore { ts1 with pc := ts1.regs.read 30#5 } true rfl rfl rfl
  have htrampStep : MtStep Program.pureMem
      (ms1.setThread mainTid { ts1 with pc := ts1.regs.read 30#5 }) mainTid ms2Tramp :=
    MtStep.exec_rt_sigreturn_trampoline rfl rfl (by simp [MtState.setThread]) rfl rfl (by show 1 > 0; decide)
      (by simp [ts1, regs1, RegFile.read, RegFile.write]) hsrTramp
  let tsSvc := { ts1 with regs := ts1.regs.write 8#5 SYS_RT_SIGRETURN }
  obtain ⟨ms2Svc, hsrSvc, ts2S, hts2S, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, _⟩ :=
    hsigretCore tsSvc false rfl rfl rfl
  have hfetchSvc : Program.pureMem.fetchState ((ms1.setThread mainTid tsSvc).toThreadSingle tsSvc) =
      some (.system false 0#16) := by
    unfold CpuProgram.fetchState
    have hsync : ((ms1.setThread mainTid tsSvc).toThreadSingle tsSvc).allIcacheSynced
        ((ms1.setThread mainTid tsSvc).toThreadSingle tsSvc).pc 4 = true := by
      simp [CpuState.allIcacheSynced, MtState.toThreadSingle, MtState.setThread, ms1, ms0]
    rw [hsync]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if handlerPc.toNat % 4 ≠ 0 then none
            else if !(mFrame.canExec handlerPc 4) then none
            else decode (mFrame.read32 handlerPc)) = some (.system false 0#16)
    have hce : mFrame.canExec handlerPc 4 = true := by
      unfold Mem.canExec
      refine allPerm_of_forall mFrame _ handlerPc 4 fun i hi => ?_
      rw [perm_writeRtSigFrame, sigTestMem_code_perm i hi]; rfl
    have hr32 : mFrame.read32 handlerPc = 0xd4000001#32 := by
      unfold Mem.read32
      rw [read8_writeRtSigFrame_code _ _ _ _ (handlerPc + 0#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (handlerPc + 1#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (handlerPc + 2#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (handlerPc + 3#64) (by decide)]
      exact sigTestMem_code_read32
    rw [hce, hr32]; decide
  have hsvcStep : MtStep Program.pureMem (ms1.setThread mainTid tsSvc) mainTid ms2Svc :=
    MtStep.exec_svc (ts := tsSvc) rfl (by simp [MtState.setThread]) rfl rfl hfetchSvc rfl
      (mtSvcStep_rt_sigreturn rfl (by simp [tsSvc, RegFile.read, RegFile.write]) hsrSvc)
  refine ⟨ms1, ms2Tramp, ms2Svc, hstep1,
    ⟨ts1, by simp [ms1],
      by simp [ts1, regs1, RegFile.read, RegFile.write],
      by simp [ts1, regs1, RegFile.read, RegFile.write],
      by simp [ts1, regs1, RegFile.read, RegFile.write, OFF_SF_UC],
      by simp [ts1, regs1, RegFile.read, RegFile.write],
      by simp [ts1, regs1, RegFile.read, RegFile.write],
      rfl, rfl, rfl, rfl, hr29, hlr, hsp, hpc, hps, hmagic⟩,
    ⟨ts1, by simp [ms1], htrampStep, ts2T, hts2T, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10, hT11⟩,
    ⟨ts1, by simp [ms1], hsvcStep, ts2S, hts2S, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10⟩⟩

/-- 3b. End-to-end 4-step `MtSteps` round-trip: `deliver_sig` (`SIGUSR1`) → `ADD X0, X0, #1` →
    `RET` (jumping to `KERNEL_RT_SIGRETURN_PC`) → `exec_rt_sigreturn_trampoline` restoring full
    interrupted state (including `FPCR`) with `sigTrampolineDepth = 0`. -/
theorem deliver_exec_ret_sigreturn_e2e_roundtrip :
    let saE2e : SigAction := { handler := e2eHandlerPc, flags := SA_ONSTACK ||| SA_SIGINFO }
    let ts0 := { richThread LINUX_SIGUSR1 with sigMask := 0x400#64 }
    let ms0 : MtState := {
      shared := { mem := sigTestMem, sigActions := fun s => if s == LINUX_SIGUSR1 then saE2e else {} }
      threads := fun t => if t == mainTid then some ts0 else none
    }
    ∃ (ms1 ms2 ms3 ms4 : MtState),
      MtStep Program.pureMem ms0 mainTid ms1 ∧
      MtStep Program.pureMem ms1 mainTid ms2 ∧
      MtStep Program.pureMem ms2 mainTid ms3 ∧
      MtStep Program.pureMem ms3 mainTid ms4 ∧
      MtSteps Program.pureMem ms0 ms4 ∧
      (∃ ts4, ms4.threads mainTid = some ts4 ∧
        ts4.regs = ts0.regs ∧ ts4.vregs = ts0.vregs ∧ ts4.sp = ts0.sp ∧ ts4.pc = ts0.pc ∧
        ts4.pstate = ts0.pstate ∧ ts4.fpsr = ts0.fpsr ∧ ts4.fpcr = ts0.fpcr ∧
        ts4.dit = ts0.dit ∧ ts4.sigMask = ts0.sigMask ∧ ts4.sigAltStack = ts0.sigAltStack ∧
        ts4.sigTrampolineDepth = 0) := by
  intro saE2e ts0 ms0
  let mFrame := writeRtSigFrame sigTestMem expectedFrameAddr LINUX_SIGUSR1 saE2e ts0 false
  let regs1 : RegFile :=
    ((((ts0.regs.write 0#5 (LINUX_SIGUSR1.zeroExtend 64)).write 29#5 expectedNextFrame).write
      30#5 KERNEL_RT_SIGRETURN_PC).write 1#5 expectedFrameAddr).write 2#5 (expectedFrameAddr + OFF_SF_UC)
  let ts1 : ThreadState :=
    { ts0 with
      regs := regs1, sp := expectedFrameAddr, pc := e2eHandlerPc,
      sigMask := (ts0.sigMask ||| saE2e.mask ||| sigMaskBit LINUX_SIGUSR1) &&& ~~~SIG_UNBLOCKABLE_MASK,
      sigPending := 0#64, sigTrampolineDepth := 1, exclMon := none }
  let ms1 : MtState :=
    { shared := { ms0.shared with mem := mFrame }
      threads := fun t => if t == mainTid then some ts1 else none }
  have hstep1 : MtStep Program.pureMem ms0 mainTid ms1 := by
    refine MtStep.deliver_sig (ts := ts0) (sig := LINUX_SIGUSR1) rfl rfl (by simp [ms0]) rfl rfl rfl (by decide) ?_
    unfold MtDeliverSigStep
    have hok :
        (decide (expectedFrameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
          decide (expectedFrameAddr.toNat ≤ (altStackBase + BitVec.ofNat 64 altStackSize).toNat) &&
          sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES) = true := by
      rw [sigTestMem_canWrite_frame]; decide
    simp only [ms0, ts0, richThread, saE2e, beq_self_eq_true, ↓reduceIte,
      show (LINUX_SIGUSR1 == LINUX_SIGKILL) = false by decide,
      show (LINUX_SIGUSR1 == LINUX_SIGSTOP) = false by decide,
      show (sigMaskBit LINUX_SIGUSR1 &&& sigMaskBit LINUX_SIGUSR1 != 0#64) = true by decide,
      show (e2eHandlerPc == SIG_IGN) = false by decide,
      show (e2eHandlerPc == SIG_DFL) = false by decide,
      show cpuHasExtraSigFrameRecords CpuProfile.baseline = false by decide,
      Bool.false_eq_true, Bool.not_true]
    change (if !(decide (expectedFrameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
        decide (expectedFrameAddr.toNat ≤ (altStackBase + BitVec.ofNat 64 altStackSize).toNat) &&
        sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES) then _ else _)
    rw [hok]
    refine ⟨ts0.sve, 0#32, 0#32, rfl, rfl, ?_⟩
    apply MtState.ext
    · simp only [ms1, ms0, mFrame, saE2e, SA_RESETHAND]
      rfl
    · funext t
      by_cases ht : t = mainTid
      · subst ht
        simp only [ms1, ts1, regs1, MtState.setThread, MtState.invalidateOtherMonitors,
          saE2e, ts0, richThread, SA_RESTORER, SA_SIGINFO, SA_NODEFER,
          richAltStack, beq_self_eq_true, ↓reduceIte,
          show (sigMaskBit LINUX_SIGUSR1 &&& ~~~sigMaskBit LINUX_SIGUSR1) = 0#64 by decide,
          show (SigAltStack.autodisarm { sp := altStackBase, size := BitVec.ofNat 64 altStackSize, ssFlags := 0#32 }) = false by decide,
          Bool.false_eq_true]
        rfl
      · simp [ms1, MtState.setThread, MtState.invalidateOtherMonitors, ht]
  let addInst : Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false
  let retInst : Instr := .ret (.gpr 30#5)
  have hfetchAdd : Program.pureMem.fetchState (ms1.toThreadSingle ts1) = some addInst := by
    unfold CpuProgram.fetchState
    have hsync : (ms1.toThreadSingle ts1).allIcacheSynced (ms1.toThreadSingle ts1).pc 4 = true := by
      simp [CpuState.allIcacheSynced, MtState.toThreadSingle, ms1, ms0]
    rw [hsync]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if e2eHandlerPc.toNat % 4 ≠ 0 then none
            else if !(mFrame.canExec e2eHandlerPc 4) then none
            else decode (mFrame.read32 e2eHandlerPc)) = some addInst
    have hce : mFrame.canExec e2eHandlerPc 4 = true := by
      unfold Mem.canExec
      refine allPerm_of_forall mFrame _ e2eHandlerPc 4 fun i hi => ?_
      rw [perm_writeRtSigFrame, sigTestMem_e2e_perm i (by omega)]; rfl
    have hr32 : mFrame.read32 e2eHandlerPc = 0x91000400#32 := by
      unfold Mem.read32
      rw [read8_writeRtSigFrame_code _ _ _ _ (e2eHandlerPc + 0#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (e2eHandlerPc + 1#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (e2eHandlerPc + 2#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (e2eHandlerPc + 3#64) (by decide)]
      exact sigTestMem_e2e_add_read32
    rw [hce, hr32]; decide
  let s2 := execInstPure addInst (ms1.toThreadSingle ts1)
  let ms2 := applyThreadExec ms1 mainTid ts1 addInst s2
  have hstep2 : MtStep Program.pureMem ms1 mainTid ms2 :=
    MtStep.exec (ts := ts1) rfl (by simp [ms1]) rfl rfl hfetchAdd (by decide) rfl
  let ts2 : ThreadState :=
    { ts1 with regs := ts1.regs.write 0#5 11#64, pc := e2eHandlerPc + 4#64 }
  have hs2_eq : s2 = { (ms1.toThreadSingle ts1) with regs := ts1.regs.write 0#5 11#64, pc := e2eHandlerPc + 4#64 } := by
    dsimp only [s2, addInst, execInstPure, execAddSubImm, evalAddSub, CpuState.writeReg,
      CpuState.writeReg64, CpuState.readReg, CpuState.readReg64, CpuState.advancePC]
    simp only [MtState.toThreadSingle, ts1]
    rfl
  have hms2_ge : ms2.shared.groupExit = none := by
    simp [ms2, applyThreadExec, MtState.applyThreadSingle, hs2_eq, MtState.toThreadSingle, ms1, ms0, ts1, ts0, richThread]
  have hms2_mem : ms2.shared.mem = mFrame := by
    simp [ms2, applyThreadExec, MtState.applyThreadSingle, hs2_eq, MtState.toThreadSingle, ms1]
  have hms2_ic : ms2.shared.icache = ms1.shared.icache := by
    simp [ms2, applyThreadExec, MtState.applyThreadSingle, hs2_eq, MtState.toThreadSingle]
  have hms2_cpu : ms2.shared.cpu = CpuProfile.baseline := by
    simp [ms2, applyThreadExec, MtState.applyThreadSingle, hs2_eq, MtState.toThreadSingle, ms1, ms0]
  have hms2_th : ms2.threads mainTid = some ts2 := by
    simp [ms2, applyThreadExec, MtState.applyThreadSingle, instrMayWriteMem, hs2_eq,
      MtState.toThreadSingle, ts2, ts1, ts0, richThread, ms1]
  have hfetchRet : Program.pureMem.fetchState (ms2.toThreadSingle ts2) = some retInst := by
    unfold CpuProgram.fetchState
    have hsync : (ms2.toThreadSingle ts2).allIcacheSynced (ms2.toThreadSingle ts2).pc 4 = true := by
      simp [CpuState.allIcacheSynced, MtState.toThreadSingle, hms2_ic, ms1, ms0]
    rw [hsync]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if (e2eHandlerPc + 4#64).toNat % 4 ≠ 0 then none
            else if !(ms2.shared.mem.canExec (e2eHandlerPc + 4#64) 4) then none
            else decode (ms2.shared.mem.read32 (e2eHandlerPc + 4#64))) = some retInst
    rw [hms2_mem]
    have hce : mFrame.canExec (e2eHandlerPc + 4#64) 4 = true := by
      unfold Mem.canExec
      refine allPerm_of_forall mFrame _ (e2eHandlerPc + 4#64) 4 fun i hi => ?_
      have hadd : e2eHandlerPc + 4#64 + BitVec.ofNat 64 i = e2eHandlerPc + BitVec.ofNat 64 (i + 4) := by bv_omega
      rw [hadd, perm_writeRtSigFrame, sigTestMem_e2e_perm (i + 4) (by omega)]; rfl
    have hr32 : mFrame.read32 (e2eHandlerPc + 4#64) = 0xd65f03c0#32 := by
      unfold Mem.read32
      rw [read8_writeRtSigFrame_code _ _ _ _ (e2eHandlerPc + 4#64 + 0#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (e2eHandlerPc + 4#64 + 1#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (e2eHandlerPc + 4#64 + 2#64) (by decide),
          read8_writeRtSigFrame_code _ _ _ _ (e2eHandlerPc + 4#64 + 3#64) (by decide)]
      exact sigTestMem_e2e_ret_read32
    rw [hce, hr32]; decide
  let s3 := execInstPure retInst (ms2.toThreadSingle ts2)
  let ms3 := applyThreadExec ms2 mainTid ts2 retInst s3
  have hstep3 : MtStep Program.pureMem ms2 mainTid ms3 :=
    MtStep.exec (ts := ts2) hms2_ge hms2_th rfl rfl hfetchRet (by decide) rfl
  let ts3 : ThreadState := { ts2 with pc := KERNEL_RT_SIGRETURN_PC }
  have hs3_eq : s3 = { (ms2.toThreadSingle ts2) with pc := KERNEL_RT_SIGRETURN_PC } := by
    have hlr30 : (ms2.toThreadSingle ts2).regs.read 30#5 = KERNEL_RT_SIGRETURN_PC := by
      simp [MtState.toThreadSingle, ts2, ts1, regs1, RegFile.read, RegFile.write]
    simp [s3, retInst, execInstPure, CpuState.setPC, CpuState.readReg64, hlr30]
  have hms3_ge : ms3.shared.groupExit = none := by
    simp [ms3, applyThreadExec, MtState.applyThreadSingle, hs3_eq, MtState.toThreadSingle, hms2_ge, ts2, ts1, ts0, richThread]
  have hms3_th : ms3.threads mainTid = some ts3 := by
    simp [ms3, applyThreadExec, MtState.applyThreadSingle, instrMayWriteMem, hs3_eq,
      MtState.toThreadSingle, ts3, ts2, ts1, ts0, richThread]
  have hms3_mem : ms3.shared.mem = mFrame := by
    simp [ms3, applyThreadExec, MtState.applyThreadSingle, hs3_eq, MtState.toThreadSingle, hms2_mem]
  have hms3_cpu : ms3.shared.cpu = CpuProfile.baseline := by
    simp [ms3, applyThreadExec, MtState.applyThreadSingle, hs3_eq, MtState.toThreadSingle, hms2_cpu]
  have hrb := writeRtSigFrame_readbacks sigTestMem CpuProfile.baseline expectedFrameAddr LINUX_SIGUSR1
    saE2e ts0 false (by decide)
  rcases hrb with ⟨_, _, hsp, hpc, hps, _, _, hregs31, hparse, hmask, haltSp, haltFl, haltSz⟩
  have hregsEq : readRegs31 mFrame (expectedFrameAddr + OFF_SF_MC_REGS) = ts0.regs := by
    apply regFile_ext; intro r
    by_cases hr31 : r = 31#5
    · subst hr31; rw [readRegs31_read]; rfl
    · exact hregs31 r hr31
  have haltEq : restoreAltStack mFrame (expectedFrameAddr + OFF_SF_UC_STACK)
      ts0.sp ts3.sigAltStack = ts0.sigAltStack := by
    unfold restoreAltStack; rw [haltSp, haltFl, haltSz]; decide
  let ts4 : ThreadState :=
    { ts3 with
      regs := ts0.regs, vregs := ts0.vregs, sp := ts0.sp, pc := ts0.pc,
      pstate := ts0.pstate, fpsr := ts0.fpsr, fpcr := ts0.fpcr, dit := ts0.dit,
      sigAltStack := ts0.sigAltStack, sigMask := ts0.sigMask,
      sigTrampolineDepth := 0, exclMon := none, sve := ts0.sve }
  let ms4 := ms3.setThread mainTid ts4
  have hstep4 : MtStep Program.pureMem ms3 mainTid ms4 := by
    refine MtStep.exec_rt_sigreturn_trampoline (ts := ts3) rfl hms3_ge hms3_th rfl rfl (by show 1 > 0; decide) rfl ?_
    unfold MtSigReturnStep
    have hbad :
        ((expectedFrameAddr &&& 15#64) != 0#64 ||
          !decide (expectedFrameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
          !mFrame.canRead expectedFrameAddr RT_SIGFRAME_SIZE) = false := by
      rw [canRead_writeRtSigFrame]; decide
    have ⟨hbadPerm, hcrFalse⟩ := sigret_guards_of_canRead_ok mFrame expectedFrameAddr hbad
    have hmaskEq : (mFrame.read64 (expectedFrameAddr + OFF_SF_UC_SIGMASK)) &&& ~~~SIG_UNBLOCKABLE_MASK =
        ts0.sigMask := by rw [hmask]; decide
    have hfpsrEq : (ts0.fpsr &&& fpsrMask) = ts0.fpsr := by decide
    have hfpcrEq : (ts0.fpcr &&& CpuProfile.baseline.fpcrWriteMask) = ts0.fpcr := by decide
    have hsp3 : ts3.sp = expectedFrameAddr := rfl
    simp only [hms3_mem, hms3_cpu, hsp3, hbadPerm, hcrFalse, Bool.false_eq_true, ↓reduceIte]
    rw [show mFrame.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE) = encodePstate ts0.pstate ts0.dit from hps,
        encode_decode_pstate_roundtrip, hparse]
    refine ⟨ts0.sve, rfl, rfl, ?_⟩
    have hsp' : mFrame.read64 (expectedFrameAddr + 0x230#64) = ts0.sp := hsp
    have hpc' : mFrame.read64 (expectedFrameAddr + 0x238#64) = ts0.pc := hpc
    dsimp only [OFF_SF_MC_SP, OFF_SF_MC_PC]
    simp only [hregsEq, hsp', hpc', hmaskEq, haltEq, hfpsrEq, hfpcrEq, ms4, ts4]
    rfl
  exact ⟨ms1, ms2, ms3, ms4, hstep1, hstep2, hstep3, hstep4,
    .step ⟨mainTid, hstep1⟩ (.step ⟨mainTid, hstep2⟩ (.step ⟨mainTid, hstep3⟩ (.step ⟨mainTid, hstep4⟩ (.refl _)))),
    ts4, by simp [ms4, MtState.setThread], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Negative `MtDeliverSigStep` & `MtSigReturnStep` Fault/Exception Tests -/

private theorem mtSigReturnStep_bad_pstate (ms ms' : MtState) (tid : Tid) (ts : ThreadState)
    (hok : ((ts.sp &&& 15#64) != 0#64 ||
      !decide (ts.sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
      !ms.shared.mem.canRead ts.sp RT_SIGFRAME_SIZE) = false)
    (hbadPs : decodePstate? (ms.shared.mem.read64 (ts.sp + OFF_SF_MC_PSTATE)) = none) :
    MtSigReturnStep ms tid ts ms' ↔
      ms' = forceSigsegvState ms ts "unmodeled custom SIGSEGV handler on rt_sigreturn badframe" := by
  have ⟨hbadPerm, hcrFalse⟩ := sigret_guards_of_canRead_ok ms.shared.mem ts.sp hok
  unfold MtSigReturnStep
  simp only [hbadPerm, hcrFalse, Bool.false_eq_true, ↓reduceIte, hbadPs]

private theorem mtSigReturnStep_bad_frame (ms ms' : MtState) (tid : Tid) (ts : ThreadState)
    (ps' : PState) (dit' : Bool)
    (hok : ((ts.sp &&& 15#64) != 0#64 ||
      !decide (ts.sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
      !ms.shared.mem.canRead ts.sp RT_SIGFRAME_SIZE) = false)
    (hps : decodePstate? (ms.shared.mem.read64 (ts.sp + OFF_SF_MC_PSTATE)) = some (ps', dit'))
    (hbadFr : parseReservedRecs ms.shared.mem ms.shared.cpu (ts.sp + OFF_SF_MC_RESERVED) 256 0 none = .badFrame) :
    MtSigReturnStep ms tid ts ms' ↔
      ms' = forceSigsegvState ms ts "unmodeled custom SIGSEGV handler on rt_sigreturn badframe" := by
  have ⟨hbadPerm, hcrFalse⟩ := sigret_guards_of_canRead_ok ms.shared.mem ts.sp hok
  unfold MtSigReturnStep
  simp only [hbadPerm, hcrFalse, Bool.false_eq_true, ↓reduceIte, hps, hbadFr]

private theorem mtSigReturnStep_unmodeled (ms ms' : MtState) (tid : Tid) (ts : ThreadState)
    (ps' : PState) (dit' : Bool) (msg : String)
    (hok : ((ts.sp &&& 15#64) != 0#64 ||
      !decide (ts.sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
      !ms.shared.mem.canRead ts.sp RT_SIGFRAME_SIZE) = false)
    (hps : decodePstate? (ms.shared.mem.read64 (ts.sp + OFF_SF_MC_PSTATE)) = some (ps', dit'))
    (hunmod : parseReservedRecs ms.shared.mem ms.shared.cpu (ts.sp + OFF_SF_MC_RESERVED) 256 0 none = .unmodeled msg) :
    MtSigReturnStep ms tid ts ms' ↔
      ms' = ms.setThread tid { ts with status := .Exception msg } := by
  have ⟨hbadPerm, hcrFalse⟩ := sigret_guards_of_canRead_ok ms.shared.mem ts.sp hok
  unfold MtSigReturnStep
  simp only [hbadPerm, hcrFalse, Bool.false_eq_true, ↓reduceIte, hps, hunmod]

private def baseRichFrame : Memory :=
  writeRtSigFrame sigTestMem expectedFrameAddr LINUX_SIGURG customSigAction (richThread LINUX_SIGURG) false

private theorem canRead_baseRichFrame : baseRichFrame.canRead expectedFrameAddr RT_SIGFRAME_SIZE = true :=
  canRead_writeRtSigFrame LINUX_SIGURG customSigAction (richThread LINUX_SIGURG) false

private theorem perm_baseRichFrame (a : BitVec 64) : baseRichFrame.perm a = sigTestMem.perm a :=
  perm_writeRtSigFrame LINUX_SIGURG customSigAction (richThread LINUX_SIGURG) false a

private theorem baseRichFrame_readbacks :
    baseRichFrame.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE) =
      encodePstate (richThread LINUX_SIGURG).pstate (richThread LINUX_SIGURG).dit ∧
    baseRichFrame.read32 (expectedFrameAddr + 0x250#64) = FPSIMD_MAGIC ∧
    baseRichFrame.read32 (expectedFrameAddr + 0x254#64) = FPSIMD_CONTEXT_SIZE := by
  have hrb := writeRtSigFrame_readbacks sigTestMem CpuProfile.baseline expectedFrameAddr LINUX_SIGURG
    customSigAction (richThread LINUX_SIGURG) false (by decide)
  exact ⟨hrb.2.2.2.2.1, hrb.2.2.2.2.2.1, hrb.2.2.2.2.2.2.1⟩

attribute [local irreducible] baseRichFrame

private def emptySigMem : Memory := Mem.empty

attribute [local irreducible] emptySigMem

private def ovTs : ThreadState := { sp := 0x1000#64, pc := 0x400000#64, sigPending := SIGURG_MASK }

private def ovMs : MtState := {
  shared := { mem := emptySigMem, sigActions := fun s => if s == LINUX_SIGURG then customSigAction else {} }
  threads := fun t => if t == mainTid then some ovTs else none
}

private theorem deliver_overflow_eq (ms' : MtState) :
    MtDeliverSigStep ovMs mainTid ovTs LINUX_SIGURG ms' ↔
      ms' = { ovMs with shared := { ovMs.shared with groupExit := some (.Signaled 11#7) } } := by
  have hwrap : decide (((0x1000#64 - 16#64 &&& ~~~15#64) - BitVec.ofNat 64 RT_SIGFRAME_SIZE).toNat +
      RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) = false := by decide
  unfold MtDeliverSigStep
  have huse : ((customSigAction.flags &&& SA_ONSTACK) != 0#64 &&
      ovTs.sigAltStack.size != 0#64 && !ovTs.sigAltStack.onSigStack ovTs.sp) = false := by decide
  have hsa : ovMs.shared.sigActions LINUX_SIGURG = customSigAction := by decide
  rw [hsa]
  have hkill : (LINUX_SIGURG == LINUX_SIGKILL) = false := by decide
  have hstop : (LINUX_SIGURG == LINUX_SIGSTOP) = false := by decide
  have hign : (customSigAction.handler == SIG_IGN) = false := by decide
  have hdfl : (customSigAction.handler == SIG_DFL) = false := by decide
  have hsve : cpuHasExtraSigFrameRecords ovMs.shared.cpu = false := by decide
  simp only [hkill, hstop, hign, hdfl, hsve, huse, Bool.false_eq_true, ↓reduceIte]
  have hsp0 : ovTs.sp = 0x1000#64 := rfl
  rw [hsp0, hwrap]
  simp only [Bool.false_and, Bool.not_false, ↓reduceIte]
  have hfs : forceSigsegvState ovMs ovTs "unmodeled custom SIGSEGV handler on rt_sigframe setup fault" =
      { ovMs with shared := { ovMs.shared with groupExit := some (.Signaled 11#7) } } := by
    unfold forceSigsegvState
    simp [ovMs, SIG_DFL, LINUX_SIGSEGV, LINUX_SIGURG]
  rw [hfs]

/-- 4a. Stack overflow in `MtDeliverSigStep` forces `SIGSEGV`. -/
theorem deliver_overflow_forces_sigsegv :
    (∀ ms', MtDeliverSigStep ovMs mainTid ovTs LINUX_SIGURG ms' → ms'.shared.groupExit = some (.Signaled 11#7)) ∧
    (∃ ms', MtDeliverSigStep ovMs mainTid ovTs LINUX_SIGURG ms' ∧ ms'.shared.groupExit = some (.Signaled 11#7)) := by
  let msOv' : MtState := { ovMs with shared := { ovMs.shared with groupExit := some (.Signaled 11#7) } }
  exact ⟨fun ms' h => by rw [(deliver_overflow_eq ms').mp h],
         ⟨msOv', (deliver_overflow_eq msOv').mpr rfl, rfl⟩⟩

/-- 4a'. Misaligned `SP` in `MtSigReturnStep` forces `SIGSEGV`. -/
theorem sigreturn_misaligned_forces_sigsegv :
    let tsMis : ThreadState := { richThread LINUX_SIGURG with sp := expectedFrameAddr + 8#64 }
    let msMis : MtState := {
      shared := { mem := baseRichFrame }
      threads := fun t => if t == mainTid then some tsMis else none
    }
    (∀ ms', MtSigReturnStep msMis mainTid tsMis ms' → ms'.shared.groupExit = some (.Signaled 11#7)) ∧
    (∃ ms', MtSigReturnStep msMis mainTid tsMis ms' ∧ ms'.shared.groupExit = some (.Signaled 11#7)) := by
  intro tsMis msMis
  have hMis : ∀ ms', MtSigReturnStep msMis mainTid tsMis ms' ↔
      ms' = { msMis with shared := { msMis.shared with groupExit := some (.Signaled 11#7) } } := by
    intro ms'
    unfold MtSigReturnStep
    have hm : (((expectedFrameAddr + 8#64) &&& 15#64) != 0#64) = true := by decide
    change (if (((expectedFrameAddr + 8#64) &&& 15#64) != 0#64 || _ || _) then _ else _) ↔ _
    rw [hm]; simp only [Bool.true_or, ↓reduceIte]
    have hfs : forceSigsegvState msMis tsMis "unmodeled custom SIGSEGV handler on rt_sigreturn badframe" =
        { msMis with shared := { msMis.shared with groupExit := some (.Signaled 11#7) } } := by
      unfold forceSigsegvState
      simp [msMis, SIG_DFL]
    rw [hfs]
  let msMis' : MtState := { msMis with shared := { msMis.shared with groupExit := some (.Signaled 11#7) } }
  exact ⟨fun ms' h => by rw [(hMis ms').mp h], ⟨msMis', (hMis msMis').mpr rfl, rfl⟩⟩

/-- 4b. `MtSigReturnStep` rejects invalid `pstate` (`0x004#64`) and missing `FPSIMD_MAGIC` with
    `SIGSEGV`, and fails closed on unsupported `FPCR` extension bits (`fpcrUnsupportedExtMask`,
    e.g. `1#32`) with `.Exception`. -/
theorem sigreturn_bad_pstate_missing_fpsimd_and_bad_fpcr :
    let tsIn : ThreadState := { richThread LINUX_SIGURG with sp := expectedFrameAddr }
    let badPsMem := baseRichFrame.writeBytes (expectedFrameAddr + OFF_SF_MC_PSTATE) (leBytes64 0x004#64)
    let noFpMem  := baseRichFrame.writeBytes (expectedFrameAddr + OFF_SF_MC_RESERVED) (leBytes32 0#32 ++ leBytes32 0#32)
    let badFpcrM := baseRichFrame.writeBytes (expectedFrameAddr + OFF_SF_FPSIMD + 12#64) (leBytes32 1#32)
    let msPs  : MtState := { shared := { mem := badPsMem }, threads := fun t => if t == mainTid then some tsIn else none }
    let msNoF : MtState := { shared := { mem := noFpMem  }, threads := fun t => if t == mainTid then some tsIn else none }
    let msFpc : MtState := { shared := { mem := badFpcrM }, threads := fun t => if t == mainTid then some tsIn else none }
    (∀ ms', MtSigReturnStep msPs mainTid tsIn ms' → ms'.shared.groupExit = some (.Signaled 11#7)) ∧
    (∀ ms', MtSigReturnStep msNoF mainTid tsIn ms' → ms'.shared.groupExit = some (.Signaled 11#7)) ∧
    (∀ ms', MtSigReturnStep msFpc mainTid tsIn ms' →
      (ms'.threads mainTid).map (·.status) =
        some (.Exception "unsupported FPCR extension bits in rt_sigreturn fpsimd_context")) := by
  intro tsIn badPsMem noFpMem badFpcrM msPs msNoF msFpc
  have ⟨hrbPs, hrbMagic, hrbSz⟩ := baseRichFrame_readbacks
  refine ⟨?_, ?_, ?_⟩
  · intro ms' h
    have hcr : badPsMem.canRead expectedFrameAddr RT_SIGFRAME_SIZE = true :=
      canRead_writeBytes_of_canRead baseRichFrame _ _ _ _ canRead_baseRichFrame
    have hps : badPsMem.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE) = 0x004#64 :=
      read64_writeBytes_leBytes64 baseRichFrame _ 0x004#64
    have hok : ((tsIn.sp &&& 15#64) != 0#64 ||
        !decide (tsIn.sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
        !msPs.shared.mem.canRead tsIn.sp RT_SIGFRAME_SIZE) = false := by
      change ((expectedFrameAddr &&& 15#64) != 0#64 ||
        !decide (expectedFrameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
        !badPsMem.canRead expectedFrameAddr RT_SIGFRAME_SIZE) = false
      rw [hcr]; decide
    have hdec : decodePstate? (msPs.shared.mem.read64 (tsIn.sp + OFF_SF_MC_PSTATE)) = none := by
      change decodePstate? (badPsMem.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE)) = none
      rw [hps]; decide
    rw [(mtSigReturnStep_bad_pstate msPs ms' mainTid tsIn hok hdec).mp h]
    rfl
  · intro ms' h
    have hcr : noFpMem.canRead expectedFrameAddr RT_SIGFRAME_SIZE = true :=
      canRead_writeBytes_of_canRead baseRichFrame _ _ _ _ canRead_baseRichFrame
    have hps : noFpMem.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE) =
        encodePstate (richThread LINUX_SIGURG).pstate (richThread LINUX_SIGURG).dit := by
      rw [read64_writeBytes_outside baseRichFrame _ _ _ (fun k hk => by
        unfold OFF_SF_MC_PSTATE OFF_SF_MC_RESERVED; show 8 ≤ _; bv_omega)]
      exact hrbPs
    have hm0 : noFpMem.read32 (expectedFrameAddr + OFF_SF_MC_RESERVED) = 0#32 := by
      dsimp only [noFpMem]
      rw [writeBytes_append, show (leBytes32 0#32).length = 4 from rfl,
          read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
      exact read32_writeBytes_leBytes32 _ _ _
    have hm4 : noFpMem.read32 (expectedFrameAddr + OFF_SF_MC_RESERVED + 4#64) = 0#32 := by
      dsimp only [noFpMem]
      rw [writeBytes_append, show (leBytes32 0#32).length = 4 from rfl]
      exact read32_writeBytes_leBytes32 _ _ _
    have hparse : parseReservedRecs msNoF.shared.mem msNoF.shared.cpu
        (tsIn.sp + OFF_SF_MC_RESERVED) 256 0 none = .badFrame := by
      change parseReservedRecs noFpMem CpuProfile.baseline (expectedFrameAddr + OFF_SF_MC_RESERVED) 256 0 none = .badFrame
      rw [parseReservedRecs]
      simp only [show (0 + 8 > SIGCONTEXT_RESERVED_SIZE) = false by decide,
        show expectedFrameAddr + OFF_SF_MC_RESERVED + BitVec.ofNat 64 0 = expectedFrameAddr + OFF_SF_MC_RESERVED by decide,
        Bool.false_eq_true, ↓reduceIte, hm0, hm4, beq_self_eq_true, Bool.and_self]
    have hok : ((tsIn.sp &&& 15#64) != 0#64 ||
        !decide (tsIn.sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
        !msNoF.shared.mem.canRead tsIn.sp RT_SIGFRAME_SIZE) = false := by
      change ((expectedFrameAddr &&& 15#64) != 0#64 ||
        !decide (expectedFrameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
        !noFpMem.canRead expectedFrameAddr RT_SIGFRAME_SIZE) = false
      rw [hcr]; decide
    have hdec : decodePstate? (msNoF.shared.mem.read64 (tsIn.sp + OFF_SF_MC_PSTATE)) =
        some ((richThread LINUX_SIGURG).pstate, (richThread LINUX_SIGURG).dit) := by
      change decodePstate? (noFpMem.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE)) = _
      rw [hps, encode_decode_pstate_roundtrip]
    rw [(mtSigReturnStep_bad_frame msNoF ms' mainTid tsIn _ _ hok hdec hparse).mp h]
    rfl
  · intro ms' h
    have hcr : badFpcrM.canRead expectedFrameAddr RT_SIGFRAME_SIZE = true :=
      canRead_writeBytes_of_canRead baseRichFrame _ _ _ _ canRead_baseRichFrame
    have hps : badFpcrM.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE) =
        encodePstate (richThread LINUX_SIGURG).pstate (richThread LINUX_SIGURG).dit := by
      rw [read64_writeBytes_outside baseRichFrame _ _ _ (fun k hk => by
        unfold OFF_SF_MC_PSTATE OFF_SF_FPSIMD; show 4 ≤ _; bv_omega)]
      exact hrbPs
    have hmagic : badFpcrM.read32 (expectedFrameAddr + OFF_SF_MC_RESERVED) = FPSIMD_MAGIC := by
      rw [read32_writeBytes_outside baseRichFrame _ _ _ (fun k hk => by
        unfold OFF_SF_MC_RESERVED OFF_SF_FPSIMD; show 4 ≤ _; bv_omega)]
      exact hrbMagic
    have hsz : badFpcrM.read32 (expectedFrameAddr + OFF_SF_MC_RESERVED + 4#64) = FPSIMD_CONTEXT_SIZE := by
      rw [read32_writeBytes_outside baseRichFrame _ _ _ (fun k hk => by
        unfold OFF_SF_MC_RESERVED OFF_SF_FPSIMD; show 4 ≤ _; bv_omega)]
      rw [show expectedFrameAddr + OFF_SF_MC_RESERVED + 4#64 = expectedFrameAddr + 0x254#64 by decide]
      exact hrbSz
    have hfpcr : badFpcrM.read32 (expectedFrameAddr + OFF_SF_MC_RESERVED + 12#64) = 1#32 := by
      dsimp only [badFpcrM, OFF_SF_MC_RESERVED, OFF_SF_FPSIMD]
      exact read32_writeBytes_leBytes32 baseRichFrame (expectedFrameAddr + 0x250#64 + 12#64) 1#32
    have hparse : parseReservedRecs msFpc.shared.mem msFpc.shared.cpu
        (tsIn.sp + OFF_SF_MC_RESERVED) 256 0 none =
        .unmodeled "unsupported FPCR extension bits in rt_sigreturn fpsimd_context" := by
      change parseReservedRecs badFpcrM CpuProfile.baseline (expectedFrameAddr + OFF_SF_MC_RESERVED) 256 0 none = _
      rw [parseReservedRecs]
      simp only [show (0 + 8 > SIGCONTEXT_RESERVED_SIZE) = false by decide,
        show expectedFrameAddr + OFF_SF_MC_RESERVED + BitVec.ofNat 64 0 = expectedFrameAddr + OFF_SF_MC_RESERVED by decide,
        Bool.false_eq_true, ↓reduceIte, hmagic, hsz, hfpcr,
        show (FPSIMD_MAGIC == 0#32 && FPSIMD_CONTEXT_SIZE == 0#32) = false by decide,
        show (FPSIMD_CONTEXT_SIZE.toNat < 8 || FPSIMD_CONTEXT_SIZE.toNat % 16 != 0 ||
          0 + FPSIMD_CONTEXT_SIZE.toNat > SIGCONTEXT_RESERVED_SIZE) = false by decide,
        beq_self_eq_true, Option.isSome_none, bne_self_eq_false, Bool.or_self,
        show ((1#32 &&& fpcrUnsupportedExtMask) != 0#32) = true by decide]
    have hok : ((tsIn.sp &&& 15#64) != 0#64 ||
        !decide (tsIn.sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
        !msFpc.shared.mem.canRead tsIn.sp RT_SIGFRAME_SIZE) = false := by
      change ((expectedFrameAddr &&& 15#64) != 0#64 ||
        !decide (expectedFrameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
        !badFpcrM.canRead expectedFrameAddr RT_SIGFRAME_SIZE) = false
      rw [hcr]; decide
    have hdec : decodePstate? (msFpc.shared.mem.read64 (tsIn.sp + OFF_SF_MC_PSTATE)) =
        some ((richThread LINUX_SIGURG).pstate, (richThread LINUX_SIGURG).dit) := by
      change decodePstate? (badFpcrM.read64 (expectedFrameAddr + OFF_SF_MC_PSTATE)) = _
      rw [hps, encode_decode_pstate_roundtrip]
    rw [(mtSigReturnStep_unmodeled msFpc ms' mainTid tsIn _ _ _ hok hdec hparse).mp h]
    simp [MtState.setThread]

/-- 4c. With `sigTrampolineDepth = 0` at `pc = KERNEL_RT_SIGRETURN_PC`, every `MtStep` halts via
    `halt_unmapped` (never firing `exec_rt_sigreturn_trampoline`); and a `MADV_FREE` lazy-free
    `rt_sigframe` fails closed with `.Exception "rt_sigreturn frame in lazy-free memory"`. -/
theorem sigreturn_depth_zero_halts_and_lazy_free_traps :
    let tsZero : ThreadState := { sp := expectedFrameAddr, pc := KERNEL_RT_SIGRETURN_PC, sigTrampolineDepth := 0 }
    let msZero : MtState := { shared := { mem := baseRichFrame }, threads := fun t => if t == mainTid then some tsZero else none }
    let lazyMem := baseRichFrame.madvFreeNonFrozen expectedFrameAddr RT_SIGFRAME_SIZE
    let tsLazy : ThreadState := { sp := expectedFrameAddr, pc := KERNEL_RT_SIGRETURN_PC, sigTrampolineDepth := 1 }
    let msLazy : MtState := { shared := { mem := lazyMem }, threads := fun t => if t == mainTid then some tsLazy else none }
    (∃ ms', MtStep Program.pureMem msZero mainTid ms' ∧ (ms'.threads mainTid).map ThreadState.status = some .Halted) ∧
    (∀ ms', MtStep Program.pureMem msZero mainTid ms' → (ms'.threads mainTid).map ThreadState.status = some .Halted) ∧
    (∀ ms', MtSigReturnStep msLazy mainTid tsLazy ms' →
      (ms'.threads mainTid).map ThreadState.status = some (.Exception "rt_sigreturn frame in lazy-free memory") ∧
      ms'.shared.groupExit = none) := by
  intro tsZero msZero lazyMem tsLazy msLazy
  have hfetchNone : Program.pureMem.fetchState (msZero.toThreadSingle tsZero) = none := by
    unfold CpuProgram.fetchState
    have hsync : (msZero.toThreadSingle tsZero).allIcacheSynced (msZero.toThreadSingle tsZero).pc 4 = true := by
      simp [CpuState.allIcacheSynced, MtState.toThreadSingle, msZero]
    rw [hsync]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if KERNEL_RT_SIGRETURN_PC.toNat % 4 ≠ 0 then none
            else if !(baseRichFrame.canExec KERNEL_RT_SIGRETURN_PC 4) then none
            else decode (baseRichFrame.read32 KERNEL_RT_SIGRETURN_PC)) = none
    have hce : baseRichFrame.canExec KERNEL_RT_SIGRETURN_PC 4 = false := by
      unfold Mem.canExec Mem.allPerm
      rw [perm_baseRichFrame, sigTestMem_sigret_unmapped]; rfl
    rw [hce]; simp [KERNEL_RT_SIGRETURN_PC]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨_, MtStep.halt_unmapped (ts := tsZero) rfl (by simp [msZero]) rfl rfl
      (fun _ hd => absurd hd (Nat.lt_irrefl 0)) hfetchNone, by simp [MtState.applyThreadSingle]⟩
  · intro ms' hstep
    cases hstep with
    | exec _ htid _ _ hf _ _ => simp [msZero] at htid; subst htid; rw [hfetchNone] at hf; cases hf
    | exec_svc _ htid _ _ hf _ _ => simp [msZero] at htid; subst htid; rw [hfetchNone] at hf; cases hf
    | exec_svc_movprfx _ htid _ _ hf _ => simp [msZero] at htid; subst htid; rw [hfetchNone] at hf; cases hf
    | halt_unmapped _ htid _ _ _ _ => simp [msZero] at htid; subst htid; simp [MtState.applyThreadSingle]
    | deliver_sig _ _ htid _ _ _ hsig _ =>
      simp [msZero] at htid; subst htid
      simp [isDeliverableSig, deliverableStdSigs, msZero, tsZero] at hsig
    | exec_rt_sigreturn_trampoline _ _ htid _ _ hd _ _ =>
      simp [msZero] at htid; subst htid; cases hd
    | futex_signal_wake _ _ htid _ hw _ _ => simp [msZero] at htid; subst htid; cases hw
    | futex_spurious_wake _ htid _ hw _ _ => simp [msZero] at htid; subst htid; cases hw
    | futex_deadlock_stutter _ htid _ hw _ _ => simp [msZero] at htid; subst htid; cases hw
  · intro ms' h
    have hpermAll : lazyMem.allPerm (·.r) expectedFrameAddr RT_SIGFRAME_SIZE = true := by
      rw [allPerm_eq_of_perm_eq lazyMem baseRichFrame (·.r)
        (fun a => perm_madvFreeNonFrozen baseRichFrame expectedFrameAddr RT_SIGFRAME_SIZE a)]
      exact allPerm_r_of_canRead baseRichFrame expectedFrameAddr RT_SIGFRAME_SIZE canRead_baseRichFrame
    have hmeta0 : lazyMem.metaReadable expectedFrameAddr = false := by
      have hin : (expectedFrameAddr - altStackBase).toNat < altStackSize := by
        rw [expectedFrameAddr_val]; unfold altStackBase altStackSize; bv_omega
      have hperm0 : baseRichFrame.perm expectedFrameAddr = some Perm.rw := by
        rw [perm_baseRichFrame]; exact (sigTestMem_alt_perm expectedFrameAddr hin).1
      have hcond :
          (decide ((expectedFrameAddr - expectedFrameAddr).toNat < RT_SIGFRAME_SIZE) &&
            (baseRichFrame.perm expectedFrameAddr).mapped &&
            !(baseRichFrame.perm expectedFrameAddr).frozen) = true := by
        rw [hperm0]; decide
      unfold lazyMem Mem.metaReadable Mem.madvFreeNonFrozen
      dsimp only
      rw [hcond, hperm0]; rfl
    have hnotCanRead : lazyMem.canRead expectedFrameAddr RT_SIGFRAME_SIZE = false := by
      unfold Mem.canRead
      have hsz : RT_SIGFRAME_SIZE = (RT_SIGFRAME_SIZE - 1) + 1 := by decide
      rw [hsz, allMetaReadable_false_of_head lazyMem expectedFrameAddr (RT_SIGFRAME_SIZE - 1) hmeta0, Bool.and_false]
    have hpermOk : ((tsLazy.sp &&& 15#64) != 0#64 ||
        !decide (tsLazy.sp.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
        !msLazy.shared.mem.allPerm (·.r) tsLazy.sp RT_SIGFRAME_SIZE) = false := by
      change ((expectedFrameAddr &&& 15#64) != 0#64 ||
        !decide (expectedFrameAddr.toNat + RT_SIGFRAME_SIZE ≤ USER_VA_LIMIT) ||
        !lazyMem.allPerm (·.r) expectedFrameAddr RT_SIGFRAME_SIZE) = false
      rw [hpermAll]; decide
    unfold MtSigReturnStep at h
    simp only [hpermOk, Bool.false_eq_true, ↓reduceIte] at h
    change (if !lazyMem.canRead expectedFrameAddr RT_SIGFRAME_SIZE then _ else _) at h
    rw [hnotCanRead] at h
    simp only [Bool.not_false, ↓reduceIte] at h
    rw [h]
    exact ⟨by simp [MtState.setThread], rfl⟩

/-! ## 5. POSIX `1..31` Default & Unblockable Signal Dispositions -/

/-- 5a. Default dispositions for standard POSIX signals `1..31`:
    - `SIGTERM` (`15`) and `SIGINT` (`2`) with `SIG_DFL` terminate with `.Signaled 15#7` / `.Signaled 2#7`;
    - `SIGKILL` (`9`) is unblockable & uncatchable: terminates immediately with `.Signaled 9#7`
      even when `sigMask` sets bit 8 AND `sigActions 9` installs a custom handler or `SIG_IGN`;
    - `SIGCHLD` (`17`), `SIGURG` (`23`), and `SIGWINCH` (`28`) with `SIG_DFL` are ignored (dequeues
      pending bit, `groupExit = none`);
    - `SIGSTOP` (`19`) and `SIGTSTP` (`20`) with `SIG_DFL` fail closed with `.Exception`. -/
theorem posix_std_signal_default_and_sigkill_dispositions :
    let mkMs (sig : BitVec 32) (mask : BitVec 64) (sa : SigAction) : MtState × ThreadState :=
      let ts : ThreadState := { pc := 0x400000#64, sigMask := mask, sigPending := sigMaskBit sig }
      ({ shared := { sigActions := fun s => if s == sig then sa else {} }
         threads := fun t => if t == mainTid then some ts else none }, ts)
    let (msTerm, _tsTerm) := mkMs LINUX_SIGTERM 0#64 {}
    let (msInt, _tsInt)   := mkMs LINUX_SIGINT 0#64 {}
    let (msKill, tsKill)  := mkMs LINUX_SIGKILL 0xffffffffffffffff#64 customSigAction
    let (msChld, _tsChld) := mkMs LINUX_SIGCHLD 0#64 {}
    let (msUrg, _tsUrg)   := mkMs LINUX_SIGURG 0#64 {}
    let (msWinc, _tsWinc) := mkMs LINUX_SIGWINCH 0#64 {}
    let (msStop, _tsStop) := mkMs LINUX_SIGSTOP 0xffffffffffffffff#64 {}
    let (msTstp, _tsTstp) := mkMs LINUX_SIGTSTP 0#64 {}
    (∃ ms', MtStep Program.pureMem msTerm mainTid ms' ∧ ms'.shared.groupExit = some (.Signaled 15#7)) ∧
    (∃ ms', MtStep Program.pureMem msInt mainTid ms' ∧ ms'.shared.groupExit = some (.Signaled 2#7)) ∧
    (isDeliverableSig msKill tsKill LINUX_SIGKILL = true ∧
      ∃ ms', MtStep Program.pureMem msKill mainTid ms' ∧ ms'.shared.groupExit = some (.Signaled 9#7)) ∧
    (∃ ms', MtStep Program.pureMem msChld mainTid ms' ∧
      ms'.shared.groupExit = none ∧ (ms'.threads mainTid).map (·.sigPending) = some 0#64) ∧
    (∃ ms', MtStep Program.pureMem msUrg mainTid ms' ∧
      ms'.shared.groupExit = none ∧ (ms'.threads mainTid).map (·.sigPending) = some 0#64) ∧
    (∃ ms', MtStep Program.pureMem msWinc mainTid ms' ∧
      ms'.shared.groupExit = none ∧ (ms'.threads mainTid).map (·.sigPending) = some 0#64) ∧
    (∃ ms', MtStep Program.pureMem msStop mainTid ms' ∧
      ms'.shared.groupExit = some (.Exception "unmodeled job-control stop signal")) ∧
    (∃ ms', MtStep Program.pureMem msTstp mainTid ms' ∧
      ms'.shared.groupExit = some (.Exception "unmodeled job-control stop signal")) := by
  dsimp only
  refine ⟨?_, ?_, ⟨by decide, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, MtStep.deliver_sig (sig := LINUX_SIGTERM) rfl rfl rfl rfl rfl rfl (by decide)
      (by unfold MtDeliverSigStep; rfl), rfl⟩
  · exact ⟨_, MtStep.deliver_sig (sig := LINUX_SIGINT) rfl rfl rfl rfl rfl rfl (by decide)
      (by unfold MtDeliverSigStep; rfl), rfl⟩
  · exact ⟨_, MtStep.deliver_sig (sig := LINUX_SIGKILL) rfl rfl rfl rfl rfl rfl (by decide)
      (by unfold MtDeliverSigStep; rfl), rfl⟩
  · exact ⟨_, MtStep.deliver_sig (sig := LINUX_SIGCHLD) rfl rfl rfl rfl rfl rfl (by decide)
      (by unfold MtDeliverSigStep; rfl), rfl, by decide⟩
  · exact ⟨_, MtStep.deliver_sig (sig := LINUX_SIGURG) rfl rfl rfl rfl rfl rfl (by decide)
      (by unfold MtDeliverSigStep; rfl), rfl, by decide⟩
  · exact ⟨_, MtStep.deliver_sig (sig := LINUX_SIGWINCH) rfl rfl rfl rfl rfl rfl (by decide)
      (by unfold MtDeliverSigStep; rfl), rfl, by decide⟩
  · exact ⟨_, MtStep.deliver_sig (sig := LINUX_SIGSTOP) rfl rfl rfl rfl rfl rfl (by decide)
      (by unfold MtDeliverSigStep; rfl), rfl⟩
  · exact ⟨_, MtStep.deliver_sig (sig := LINUX_SIGTSTP) rfl rfl rfl rfl rfl rfl (by decide)
      (by unfold MtDeliverSigStep; rfl), rfl⟩

/-! ## 6. `sharedSigPending` Coalescing vs. Thread-Directed `ts.sigPending` -/

/-- 6a. `MtEnvStep (.extSignal sig none)` queues onto `sharedSigPending` (coalescing duplicate
    deliveries into one bitmask bit) and appends `.extSignal sig none` to `ioTrace`; delivery
    dequeues from `sharedSigPending` when thread-private `sigPending = 0`, whereas
    `MtEnvStep (.extSignal sig (some tid))` queues onto live thread `tid` only and refuses dead
    or nonexistent threads. -/
theorem shared_sigpending_coalescing_vs_thread_directed :
    let ts1 : ThreadState := { pc := 0x400000#64 }
    let ts2 : ThreadState := { pc := 0x400100#64 }
    let ms0 : MtState := {
      shared := {}
      threads := fun t => if t == 1 then some ts1 else if t == 2 then some ts2 else none
    }
    -- Process-directed SIGTERM injected twice coalesces in `sharedSigPending` and can be delivered to tid 2.
    (∃ ms1 ms2 ms3,
      MtEnvStep (.extSignal LINUX_SIGTERM none) ms0 ms1 ∧
      MtEnvStep (.extSignal LINUX_SIGTERM none) ms1 ms2 ∧
      ms2.shared.sharedSigPending = sigMaskBit LINUX_SIGTERM ∧
      ms2.shared.ioTrace = [.extSignal LINUX_SIGTERM none, .extSignal LINUX_SIGTERM none] ∧
      isDeliverableSig ms2 ts2 LINUX_SIGTERM = true ∧
      MtStep Program.pureMem ms2 2 ms3 ∧
      ms3.shared.sharedSigPending = 0#64 ∧
      ms3.shared.groupExit = some (.Signaled 15#7)) ∧
    -- Thread-directed SIGUSR1 to tid 2 updates only tid 2's `sigPending`, leaving `sharedSigPending = 0` and tid 1 untouched.
    (∃ msT,
      MtEnvStep (.extSignal LINUX_SIGUSR1 (some 2)) ms0 msT ∧
      msT.shared.sharedSigPending = 0#64 ∧
      (msT.threads 1).map (·.sigPending) = some 0#64 ∧
      (msT.threads 2).map (·.sigPending) = some (sigMaskBit LINUX_SIGUSR1)) ∧
    -- Thread-directed signal to nonexistent thread 99 is uninhabited.
    (∀ ms', ¬ MtEnvStep (.extSignal LINUX_SIGUSR1 (some 99)) ms0 ms') := by
  intro ts1 ts2 ms0
  refine ⟨?_, ?_, ?_⟩
  · let ms1 : MtState := { ms0 with shared := { ms0.shared with
      sharedSigPending := 0#64 ||| sigMaskBit LINUX_SIGTERM,
      ioTrace := [.extSignal LINUX_SIGTERM none] } }
    let ms2 : MtState := { ms1 with shared := { ms1.shared with
      sharedSigPending := ms1.shared.sharedSigPending ||| sigMaskBit LINUX_SIGTERM,
      ioTrace := [.extSignal LINUX_SIGTERM none, .extSignal LINUX_SIGTERM none] } }
    let ms3 : MtState := {
      shared := { ms2.shared with
        sharedSigPending := ms2.shared.sharedSigPending &&& ~~~sigMaskBit LINUX_SIGTERM,
        groupExit := some (.Signaled 15#7) }
      threads := fun t => if t == 2 then some ts2 else ms2.threads t
    }
    refine ⟨ms1, ms2, ms3, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, rfl, by decide, ?_, by decide, rfl⟩
    refine MtStep.deliver_sig (ts := ts2) (sig := LINUX_SIGTERM) rfl rfl (by simp [ms2, ms1, ms0])
      rfl rfl rfl (by decide) ?_
    unfold MtDeliverSigStep
    simp only [ms3, ms2, ms1, ms0, ts2,
      show (0#64 &&& sigMaskBit LINUX_SIGTERM != 0#64) = false by decide,
      show (LINUX_SIGTERM == LINUX_SIGKILL) = false by decide,
      show (LINUX_SIGTERM == LINUX_SIGSTOP) = false by decide,
      show (defaultSigDisposition LINUX_SIGTERM) = .terminate by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · let msT : MtState :=
      ({ ms0 with shared := { ms0.shared with ioTrace := [.extSignal LINUX_SIGUSR1 (some 2)] } }).setThread 2
        { ts2 with sigPending := 0#64 ||| sigMaskBit LINUX_SIGUSR1 }
    refine ⟨msT, ⟨rfl, rfl, ts2, by simp [ms0], rfl, rfl⟩, rfl, by simp [msT, MtState.setThread, ms0, ts1],
      by simp [msT, MtState.setThread, sigMaskBit, LINUX_SIGUSR1]⟩
  · intro ms' h
    rcases h with ⟨_, _, tts, hth, _, _⟩
    simp [ms0] at hth

/-! ## 7. `ProcessInit.initSigMask` & `ProcessInputs.ValidWithSigMask` vs. `ProcessInputs.Valid` -/

/-- 7a. Universal loader theorem: `ElfImage.loadState` preserves `inputs.init.initSigMask` stripped
    of unblockable `SIGKILL`/`SIGSTOP` (`SIG_UNBLOCKABLE_MASK = 0x40100#64`). -/
theorem loadState_preserves_initSigMask_stripped {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State} (hload : img.loadState inputs cpu = .ok s0) :
    s0.os.sigMask = inputs.init.initSigMask &&& ~~~SIG_UNBLOCKABLE_MASK := by
  unfold ElfImage.loadState at hload
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hload
  repeat (first
    | (cases hload; rfl)
    | cases hload
    | split at hload)

/-- 7b. `ProcessInputs.ValidWithSigMask` accepts non-zero `initSigMask` (e.g., blocking `SIGTERM`
    and `SIGINT` across `execve(2)`), whereas `ProcessInputs.Valid` requires `initSigMask = 0#64`. -/
theorem processInputs_validWithSigMask_vs_valid :
    let baseInputs : ProcessInputs := {
      argv := [[0x61#8]]
      init := { auxv := { uid := 1000#64, euid := 1000#64, gid := 1000#64, egid := 1000#64 } }
    }
    let maskedInputs : ProcessInputs := {
      baseInputs with
      init := { baseInputs.init with
        initSigMask := sigMaskBit LINUX_SIGTERM ||| sigMaskBit LINUX_SIGINT ||| SIG_UNBLOCKABLE_MASK }
    }
    baseInputs.Valid ∧
    baseInputs.ValidWithSigMask ∧
    maskedInputs.ValidWithSigMask ∧
    ¬ maskedInputs.Valid ∧
    (maskedInputs.init.initSigMask &&& ~~~SIG_UNBLOCKABLE_MASK =
      (sigMaskBit LINUX_SIGTERM ||| sigMaskBit LINUX_SIGINT)) := by
  decide

/-! ## 8. `SYS_rt_sigprocmask` Unblocking & `SYS_rt_sigaction` `SIG_IGN` Flush -/

/-- 8a. `MtRtSigprocmaskStep` unblocking pending `SIGTERM` updates `sigMask` and preserves
    `SIGTERM` in `sigPending` (making it deliverable asynchronously), while clearing newly
    unblocked default-ignore `SIGURG`. -/
theorem rt_sigprocmask_unblocks_pending_sigterm_and_clears_ignored_sigurg :
    let setAddr := userStackBase
    let unmaskBoth := sigMaskBit LINUX_SIGTERM ||| SIGURG_MASK
    let mem := sigTestMem.writeBytes setAddr (leBytes64 unmaskBoth)
    let regs := ((((RegFile.empty.write 8#5 SYS_RT_SIGPROCMASK).write 0#5 1#64).write
      1#5 setAddr).write 2#5 0#64).write 3#5 8#64
    let ts0 : ThreadState := {
      regs := regs, pc := handlerPc, sigMask := unmaskBoth, sigPending := unmaskBoth
    }
    let ms0 : MtState := {
      shared := { mem := mem }
      threads := fun t => if t == mainTid then some ts0 else none
    }
    ∃ ms', MtRtSigprocmaskStep Program.pureMem ms0 mainTid ts0 ms' ∧
      (ms'.threads mainTid).map (fun t =>
        (t.regs.read 0#5, t.pc, t.sigMask, t.sigPending, isDeliverableSig ms' t LINUX_SIGTERM)) =
        some (0#64, handlerPc + 4#64, 0#64, sigMaskBit LINUX_SIGTERM, true) := by
  intro setAddr unmaskBoth mem regs ts0 ms0
  have hcr : mem.canRead setAddr 8 = true := by
    apply canRead_writeBytes_of_canRead
    unfold Mem.canRead
    simp only [Bool.and_eq_true]
    have hall : ∀ i < 8, sigTestMem.perm (setAddr + BitVec.ofNat 64 i) = some Perm.rw ∧
        sigTestMem.metaReadable (setAddr + BitVec.ofNat 64 i) = true := fun i hi =>
      sigTestMem_user_perm _ (by unfold setAddr userStackBase userStackSize; bv_omega)
    exact ⟨allPerm_of_forall _ _ _ 8 (fun i hi => by rw [(hall i hi).1]; rfl),
           allMetaReadable_of_forall _ _ 8 (fun i hi => (hall i hi).2)⟩
  have hperm : mem.allPerm (·.r) setAddr 8 = true := allPerm_r_of_canRead mem setAddr 8 hcr
  have hread : mem.read64 setAddr = unmaskBoth := read64_writeBytes_leBytes64 sigTestMem setAddr unmaskBoth
  have hclr : clearIgnoredPending (fun _ => {}) 0#64 unmaskBoth = sigMaskBit LINUX_SIGTERM := by decide
  let ts' : ThreadState :=
    { ts0 with
      regs := ts0.regs.write 0#5 0#64
      pc := ts0.pc + 4#64
      sigMask := 0#64
      sigPending := sigMaskBit LINUX_SIGTERM
      exclMon := none
      sve := ts0.sve }
  let ms' := ms0.setThread mainTid ts'
  refine ⟨ms', ?_, ?_⟩
  · unfold MtRtSigprocmaskStep
    have hleg : (ms0.shared.sharedSigPending == 0#64 &&
        (ts0.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
        ((ts0.sigPending &&& SIGABRT_MASK) == 0#64 ||
          (ms0.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
          (ms0.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = false := by decide
    simp only [hleg, Bool.false_eq_true, ↓reduceIte]
    have hr0 : (ts0.regs.read 0#5).truncate 32 = 1#32 := by decide
    have hr1 : ts0.regs.read 1#5 = setAddr := by decide
    have hr2 : ts0.regs.read 2#5 = 0#64 := by decide
    have hr3 : ts0.regs.read 3#5 = 8#64 := by decide
    dsimp only [ms0]
    rw [hr0, hr1, hr2, hr3, hperm, hcr, hread]
    simp only [show (8#64 != 8#64) = false by decide,
      show (setAddr != 0#64) = true by decide,
      show (setAddr == 0#64) = false by decide,
      show (1#32 == 0#32) = false by decide,
      beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hnm : (unmaskBoth &&& ~~~unmaskBoth) &&& ~~~SIG_UNBLOCKABLE_MASK = 0#64 := by decide
    rw [hnm, hclr]
    simp only [show (((sigMaskBit LINUX_SIGTERM ||| 0#64) &&& ~~~0#64) &&& ~~~POSIX_STD_SIG_MASK != 0#64) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨ts0.sve, rfl, rfl, rfl⟩
  · simp [ms', ts', ts0, ms0, MtState.setThread, RegFile.read, RegFile.write, isDeliverableSig, deliverableStdSigs,
      effectiveSigMask, isStdSig, sigMaskBit, LINUX_SIGTERM, POSIX_STD_SIG_MASK, SIG_UNBLOCKABLE_MASK]

/-- 8b. `MtRtSigactionFlushStep` installing `SIG_IGN` for `SIGTERM` clears `sigMaskBit LINUX_SIGTERM`
    across `sharedSigPending` AND every thread's `sigPending` (preserving unrelated pending bits
    such as `SIGUSR1`). -/
theorem rt_sigaction_ign_flushes_shared_and_all_threads :
    let actAddr := userStackBase
    let actIgn : SigAction := { handler := SIG_IGN }
    let mem := sigTestMem.writeBytes actAddr (SigAction.toBytes actIgn)
    let regs := ((((RegFile.empty.write 8#5 SYS_RT_SIGACTION).write 0#5 (LINUX_SIGTERM.zeroExtend 64)).write
      1#5 actAddr).write 2#5 0#64).write 3#5 8#64
    let both := sigMaskBit LINUX_SIGTERM ||| sigMaskBit LINUX_SIGUSR1
    let ts1 : ThreadState := { regs := regs, pc := handlerPc, sigPending := both }
    let ts2 : ThreadState := { pc := 0x400100#64, sigPending := both }
    let ms0 : MtState := {
      shared := { mem := mem, sharedSigPending := both }
      threads := fun t => if t == 1 then some ts1 else if t == 2 then some ts2 else none
    }
    isMtRtSigactionFlush (ms0.toThreadSingle ts1) = true ∧
    ∃ ms', MtRtSigactionFlushStep Program.pureMem ms0 1 ts1 ms' ∧
      ms'.shared.sharedSigPending = sigMaskBit LINUX_SIGUSR1 ∧
      (ms'.threads 1).map (·.sigPending) = some (sigMaskBit LINUX_SIGUSR1) ∧
      (ms'.threads 2).map (·.sigPending) = some (sigMaskBit LINUX_SIGUSR1) ∧
      (ms'.shared.sigActions LINUX_SIGTERM).handler = SIG_IGN := by
  intro actAddr actIgn mem regs both ts1 ts2 ms0
  have hcr : mem.canRead actAddr 32 = true := by
    apply canRead_writeBytes_of_canRead
    unfold Mem.canRead
    simp only [Bool.and_eq_true]
    have hall : ∀ i < 32, sigTestMem.perm (actAddr + BitVec.ofNat 64 i) = some Perm.rw ∧
        sigTestMem.metaReadable (actAddr + BitVec.ofNat 64 i) = true := fun i hi =>
      sigTestMem_user_perm _ (by unfold actAddr userStackBase userStackSize; bv_omega)
    exact ⟨allPerm_of_forall _ _ _ 32 (fun i hi => by rw [(hall i hi).1]; rfl),
           allMetaReadable_of_forall _ _ 32 (fun i hi => (hall i hi).2)⟩
  have hperm : mem.allPerm (·.r) actAddr 32 = true := allPerm_r_of_canRead mem actAddr 32 hcr
  have hreadH : mem.read64 actAddr = SIG_IGN := by
    dsimp only [mem, SigAction.toBytes, actIgn]
    simp only [List.append_assoc, writeBytes_append]
    rw [show (leBytes64 SIG_IGN).length = 8 from rfl,
        show (leBytes64 0#64).length = 8 from rfl]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    rw [read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega)]
    exact read64_writeBytes_leBytes64 _ _ _
  have hflush : isMtRtSigactionFlush (ms0.toThreadSingle ts1) = true := by
    unfold isMtRtSigactionFlush
    have hr0 : (ms0.toThreadSingle ts1).readReg64 Reg.x0 = LINUX_SIGTERM.zeroExtend 64 := by decide
    have hr1 : (ms0.toThreadSingle ts1).readReg64 Reg.x1 = actAddr := by decide
    have hr3 : (ms0.toThreadSingle ts1).readReg64 Reg.x3 = 8#64 := by decide
    rw [hr0, hr1, hr3]
    dsimp only [MtState.toThreadSingle, ms0]
    rw [hcr, hreadH]; decide
  refine ⟨hflush, ?_⟩
  let s0 := ms0.toThreadSingle ts1
  let sRaw := execRtSigaction s0
  let s' := { wrapSvcState s0 sRaw with sve := ts1.sve }
  have heval : evalSvcRel Program.pureMem.svc s0 s' := by
    refine ⟨sRaw, ts1.sve, ?_, rfl, rfl, rfl⟩
    change Syscall.standard s0 sRaw
    have hx8 : s0.readReg64 .x8 = SYS_RT_SIGACTION := by decide
    dsimp only [Syscall.standard, Syscall.dispatch]; rw [hx8]; rfl
  have hraw : sRaw = applySyscallResult s0
      (SyscallResult.retVal mem (s0.os.setSigAction LINUX_SIGTERM
        { handler := SIG_IGN, flags := mem.read64 (actAddr + 8#64) &&& arm64Abi.uapiSaFlags,
          restorer := mem.read64 (actAddr + 16#64), mask := mem.read64 (actAddr + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }) 0#64) := by
    dsimp only [sRaw]
    unfold execRtSigaction AsmCore.execRtSigaction
    have hx0 : (arm64Args s0).a0 = LINUX_SIGTERM.zeroExtend 64 := by decide
    have hx1 : (arm64Args s0).a1 = actAddr := by decide
    have hx2 : (arm64Args s0).a2 = 0#64 := by decide
    have hx3 : (arm64Args s0).a3 = 8#64 := by decide
    have hmem0 : s0.mem = mem := rfl
    rw [hx0, hx1, hx2, hx3, hmem0]
    dsimp +zetaHave only
    rw [hperm, hcr, hreadH]
    simp only [show (8#64 != 8#64) = false by decide,
      show (actAddr != 0#64) = true by decide,
      show ((LINUX_SIGTERM.zeroExtend 64).truncate 32).sle 0#32 = false by decide,
      show ((LINUX_SIGTERM.zeroExtend 64).truncate 32).toNat > 64 ↔ False by decide,
      show ((LINUX_SIGTERM.zeroExtend 64).truncate 32 == LINUX_SIGKILL) = false by decide,
      show ((LINUX_SIGTERM.zeroExtend 64).truncate 32 == LINUX_SIGSTOP) = false by decide,
      show ((LINUX_SIGTERM.zeroExtend 64).truncate 32 == LINUX_SIGABRT) = false by decide,
      show (actAddr == 0#64) = false by decide,
      beq_self_eq_true, Bool.not_true, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  let msApplied := ms0.applyThreadSingle 1 ts1 s' none true
  let clearMask := ~~~sigMaskBit LINUX_SIGTERM
  let msOut : MtState := {
    shared := { msApplied.shared with sharedSigPending := msApplied.shared.sharedSigPending &&& clearMask }
    threads := fun t => (msApplied.threads t).map fun th =>
      if th.status == .Running then { th with sigPending := th.sigPending &&& clearMask } else th
  }
  refine ⟨msOut, ⟨s', heval, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rfl
  · change (both &&& ~~~sigMaskBit LINUX_SIGTERM) = sigMaskBit LINUX_SIGUSR1; decide
  · simp only [msOut, msApplied, clearMask, MtState.applyThreadSingle, s', wrapSvcState, hraw,
      applySyscallResult, SyscallResult.retVal, LinuxOsState.setSigAction, s0, MtState.toThreadSingle, ms0, ts1,
      beq_self_eq_true, ↓reduceIte]
    decide
  · simp only [msOut, msApplied, clearMask, MtState.applyThreadSingle, MtState.invalidateOtherMonitors, ms0, ts2,
      show (2 == (1 : Tid)) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    decide
  · simp [msOut, msApplied, MtState.applyThreadSingle, AsmCore.Process.SharedLinuxState.updateFromLinuxOs,
      s', wrapSvcState, hraw, applySyscallResult, SyscallResult.retVal, LinuxOsState.setSigAction]

/-! ## 9. `FUTEX_WAIT` `-EINTR` / `SA_RESTART` Wakeup & Deadlock Stutter Guard -/

/-- 9a. `MtFutexSignalWakeStep` wakes a `FUTEX_WAIT` sleeper on `SIGTERM` (via `sharedSigPending`),
    `SIGUSR1`, and `SIGURG` with `-EINTR` (`PC += 4`) and with `SA_RESTART` (`PC` preserved);
    without `SA_RESTART` (or on `SIGKILL`) only `-EINTR` is allowed; and `futex_deadlock_stutter`
    is blocked whenever any thread has a deliverable signal. -/
theorem futex_signal_wake_and_deadlock_stutter_blocked :
    let uaddr : BitVec 64 := 0x200000#64
    let tsSleep (priv : BitVec 64) : ThreadState :=
      { regs := RegFile.empty.write 0#5 uaddr, pc := 0x400500#64, sigPending := priv, futexWait := some uaddr }
    let saRestart : SigAction := { handler := handlerPc, flags := SA_RESTART }
    let msTermShared : MtState := {
      shared := { sigActions := fun s => if s == LINUX_SIGTERM then saRestart else {},
                  sharedSigPending := sigMaskBit LINUX_SIGTERM }
      threads := fun t => if t == mainTid then some (tsSleep 0#64) else none
    }
    let msUsrNoRestart : MtState := {
      shared := { sigActions := fun s => if s == LINUX_SIGUSR1 then customSigAction else {} }
      threads := fun t => if t == mainTid then some (tsSleep (sigMaskBit LINUX_SIGUSR1)) else none
    }
    -- SIGTERM in sharedSigPending wakes FUTEX_WAIT with both -EINTR and SA_RESTART
    (∃ msE, MtStep Program.pureMem msTermShared mainTid msE ∧
      (msE.threads mainTid).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (-EINTR, 0x400504#64, none)) ∧
    (∃ msR, MtStep Program.pureMem msTermShared mainTid msR ∧
      (msR.threads mainTid).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (uaddr, 0x400500#64, none)) ∧
    -- Without SA_RESTART, SIGUSR1 wakeup only allows -EINTR
    (∀ ms', MtFutexSignalWakeStep msUsrNoRestart mainTid (tsSleep (sigMaskBit LINUX_SIGUSR1)) LINUX_SIGUSR1 ms' →
      (ms'.threads mainTid).map (fun t => (t.regs.read 0#5, t.pc, t.futexWait)) = some (-EINTR, 0x400504#64, none)) ∧
    -- Deadlock stutter is blocked when SIGTERM is deliverable (no `h_no_sig` proof exists)
    ¬ (∀ t ts', msTermShared.threads t = some ts' → hasDeliverableSig msTermShared ts' = false) := by
  intro uaddr tsSleep saRestart msTermShared msUsrNoRestart
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨_, MtStep.futex_signal_wake (ts := tsSleep 0#64) (uaddr := uaddr) (sig := LINUX_SIGTERM)
      rfl rfl (by simp [msTermShared]) rfl rfl (by decide) ⟨{}, rfl, rfl, Or.inl rfl⟩,
      by simp [MtState.setThread, RegFile.read, RegFile.write, tsSleep]⟩
  · refine ⟨_, MtStep.futex_signal_wake (ts := tsSleep 0#64) (uaddr := uaddr) (sig := LINUX_SIGTERM)
      rfl rfl (by simp [msTermShared]) rfl rfl (by decide)
      ⟨{}, rfl, rfl, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, rfl⟩⟩,
      by simp [MtState.setThread, RegFile.read, RegFile.write, tsSleep]⟩
  · intro ms' h
    unfold MtFutexSignalWakeStep at h
    rcases h with ⟨_, _, _, rfl | ⟨_, _, hflag, _, _, _⟩⟩
    · simp [MtState.setThread, RegFile.read, RegFile.write, tsSleep]
    · simp [msUsrNoRestart, customSigAction, SA_ONSTACK, SA_SIGINFO, SA_RESTART] at hflag
  · intro hno
    have h := hno mainTid (tsSleep 0#64) (by simp [msTermShared])
    revert h; decide

/-! ## 10. `monoNs` + `ExtEvent.extTick` + `clock_gettime(CLOCK_MONOTONIC)` -/

private theorem mtSvcStep_clock_gettime_mono {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {ns : Nat}
    (hx8 : ts.regs.read 8#5 = SYS_CLOCK_GETTIME)
    (hmono : ms.shared.monoNs = some ns)
    (hclk : isMonotonicClockId ((ts.regs.read 0#5).truncate 32) = true)
    (hsvc : MtSvcStep Program.pureMem ms tid ts ms') :
    MtClockGettimeStep ms tid ts ns ms' := by
  unfold MtSvcStep at hsvc
  have hnr : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_CLOCK_GETTIME := by
    simp [MtState.toThreadSingle, CpuState.readReg64, hx8]
  simp only [Program.pureMem, Program.pureWithSvc, hnr, hmono, hclk,
    show (SYS_CLOCK_GETTIME == SYS_CLONE) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_EXIT) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_EXIT_GROUP) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_GETTID) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_SET_TID_ADDRESS) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_FUTEX) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_TGKILL) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_RT_SIGPROCMASK) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_RT_SIGRETURN) = false by decide,
    show (SYS_CLOCK_GETTIME == SYS_RT_SIGACTION) = false by decide,
    beq_self_eq_true, Option.isSome_some, Option.getD_some,
    Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hsvc
  exact hsvc

private theorem timespec_ofNs_1500m :
    Timespec.ofNs 1500000000 = { sec := 1#64, nsec := ⟨500000000, by unfold NSEC_PER_SEC; omega⟩ } := by
  unfold Timespec.ofNs
  congr 1

private theorem mtClockGettimeStep_ok {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {tp : BitVec 64} {ns : Nat}
    (htp : ts.regs.read 1#5 = tp)
    (hcw : ms.shared.mem.canWrite tp TIMESPEC_SIZE = true)
    (h : MtClockGettimeStep ms tid ts ns ms') :
    (ms'.threads tid).map (·.regs.read 0#5) = some 0#64 ∧
    ms'.shared.mem = ms.shared.mem.writeBytes tp (encodeTimespec (Timespec.ofNs ns)) := by
  unfold MtClockGettimeStep at h
  dsimp only at h
  rw [htp, hcw] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  rcases h with ⟨_, _, _, rfl⟩
  exact ⟨by simp [MtState.setThread, RegFile.read, RegFile.write], rfl⟩

private theorem monoNs_read64_sec (m : Memory) (tp : BitVec 64) :
    (m.writeBytes tp (encodeTimespec (Timespec.ofNs 1500000000))).read64 tp = 1#64 := by
  rw [timespec_ofNs_1500m]
  unfold encodeTimespec
  rw [writeBytes_append, show (leBytes64 1#64).length = 8 from rfl,
      read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega),
      read64_writeBytes_leBytes64]

private theorem monoNs_read64_nsec (m : Memory) (tp : BitVec 64) :
    (m.writeBytes tp (encodeTimespec (Timespec.ofNs 1500000000))).read64 (tp + 8#64) = 500000000#64 := by
  rw [timespec_ofNs_1500m]
  unfold encodeTimespec
  rw [writeBytes_append, show (leBytes64 1#64).length = 8 from rfl,
      read64_writeBytes_leBytes64]

/-- 10a. `MtEnvStep (.extTick deltaNs)` advances `monoNs` deterministically (`none → some d`,
    `some ns → some (ns + d)`), and when `monoNs = some 1_500_000_000`,
    `SYS_clock_gettime(CLOCK_MONOTONIC)` writes exact `(tv_sec = 1, tv_nsec = 500_000_000)`. -/
theorem monoNs_extTick_and_clock_gettime_deterministic :
    let tp := userStackBase
    let regs := ((RegFile.empty.write 8#5 SYS_CLOCK_GETTIME).write 0#5 1#64).write 1#5 tp
    let ts : ThreadState := { regs := regs, pc := handlerPc }
    let msNone : MtState := {
      shared := { mem := sigTestMem, monoNs := none }
      threads := fun t => if t == mainTid then some ts else none
    }
    ∃ ms1 ms2,
      MtEnvStep (.extTick 1000000000) msNone ms1 ∧
      MtEnvStep (.extTick 500000000) ms1 ms2 ∧
      ms2.shared.monoNs = some 1500000000 ∧
      ms2.shared.ioTrace = [.extTick 1000000000, .extTick 500000000] ∧
      (∀ ms', MtSvcStep Program.pureMem ms2 mainTid ts ms' →
        (ms'.threads mainTid).map (·.regs.read 0#5) = some 0#64 ∧
        ms'.shared.mem.read64 tp = 1#64 ∧
        ms'.shared.mem.read64 (tp + 8#64) = 500000000#64) := by
  intro tp regs ts msNone
  have hcw : sigTestMem.canWrite tp TIMESPEC_SIZE = true := by
    unfold Mem.canWrite
    refine allPerm_of_forall sigTestMem _ tp TIMESPEC_SIZE fun i hi => ?_
    rw [(sigTestMem_user_perm _ (by unfold tp userStackBase userStackSize TIMESPEC_SIZE at *; bv_omega)).1]
    rfl
  let ms1 : MtState := { msNone with shared := { msNone.shared with monoNs := some 1000000000, ioTrace := [.extTick 1000000000] } }
  let ms2 : MtState := { ms1 with shared := { ms1.shared with monoNs := some 1500000000, ioTrace := [.extTick 1000000000, .extTick 500000000] } }
  have htick1 : MtEnvStep (.extTick 1000000000) msNone ms1 := by
    refine ⟨rfl, ?_⟩
    change ms1 = { msNone with shared := { msNone.shared with monoNs := some (0 + 1000000000), ioTrace := [.extTick 1000000000] } }
    rw [Nat.zero_add]
  have htick2 : MtEnvStep (.extTick 500000000) ms1 ms2 := by
    refine ⟨rfl, ?_⟩
    change ms2 = { ms1 with shared := { ms1.shared with monoNs := some (1000000000 + 500000000), ioTrace := [.extTick 1000000000, .extTick 500000000] } }
    rw [show (1000000000 : Nat) + 500000000 = 1500000000 by omega]
  refine ⟨ms1, ms2, htick1, htick2, rfl, rfl, ?_⟩
  intro ms' hsvc
  have hx8 : ts.regs.read 8#5 = SYS_CLOCK_GETTIME := by
    simp [ts, regs, RegFile.read, RegFile.write]
  have hclk : isMonotonicClockId ((ts.regs.read 0#5).truncate 32) = true := by
    simp [ts, regs, RegFile.read, RegFile.write, isMonotonicClockId]
  have htp : ts.regs.read 1#5 = tp := by
    simp [ts, regs, RegFile.read, RegFile.write]
  have hcw2 : ms2.shared.mem.canWrite tp TIMESPEC_SIZE = true := by
    rw [show ms2.shared.mem = sigTestMem from rfl]; exact hcw
  have ⟨hret, hmem'⟩ := mtClockGettimeStep_ok htp hcw2 (mtSvcStep_clock_gettime_mono hx8 rfl hclk hsvc)
  exact ⟨hret, by rw [hmem']; exact monoNs_read64_sec _ _, by rw [hmem']; exact monoNs_read64_nsec _ _⟩

/-- 10b. When `monoNs = none`, `SYS_clock_gettime(CLOCK_MONOTONIC)` falls back to unconstrained
    `evalSvcRel`, permitting distinct arbitrary timespecs (`42s + 123ns` and `99s + 456ns`). -/
theorem monoNs_none_clock_gettime_unconstrained :
    let tp := userStackBase
    let regs := ((RegFile.empty.write 8#5 SYS_CLOCK_GETTIME).write 0#5 1#64).write 1#5 tp
    let ts : ThreadState := { regs := regs, pc := handlerPc }
    let msNone : MtState := {
      shared := { mem := sigTestMem, monoNs := none }
      threads := fun t => if t == mainTid then some ts else none
    }
    ∃ msA msB,
      MtSvcStep Program.pureMem msNone mainTid ts msA ∧
      MtSvcStep Program.pureMem msNone mainTid ts msB ∧
      msA.shared.mem.read64 tp = 42#64 ∧ msA.shared.mem.read64 (tp + 8#64) = 123#64 ∧
      msB.shared.mem.read64 tp = 99#64 ∧ msB.shared.mem.read64 (tp + 8#64) = 456#64 := by
  intro tp regs ts msNone
  have hcw : sigTestMem.canWrite tp TIMESPEC_SIZE = true := by
    unfold Mem.canWrite
    refine allPerm_of_forall sigTestMem _ tp TIMESPEC_SIZE fun i hi => ?_
    rw [(sigTestMem_user_perm _ (by unfold tp userStackBase userStackSize TIMESPEC_SIZE at *; bv_omega)).1]
    rfl
  have mkUnconstrained : ∀ (sec : BitVec 64) (nsec : Nat) (hnsec : nsec < NSEC_PER_SEC),
      ∃ ms', MtSvcStep Program.pureMem msNone mainTid ts ms' ∧
        ms'.shared.mem.read64 tp = sec ∧ ms'.shared.mem.read64 (tp + 8#64) = BitVec.ofNat 64 nsec := by
    intro sec nsec hnsec
    let s0 := msNone.toThreadSingle ts
    let tsVal : Timespec := { sec := sec, nsec := ⟨nsec, hnsec⟩ }
    let mem' := sigTestMem.writeBytes tp (encodeTimespec tsVal)
    let sRaw := applySyscallResult s0 (SyscallResult.retVal mem' s0.os 0#64)
    let s' := { wrapSvcState s0 sRaw with sve := ts.sve }
    refine ⟨msNone.applyThreadSingle mainTid ts s' none true, ?_, ?_, ?_⟩
    · unfold MtSvcStep
      have hnr : s0.readReg64 Reg.x8 = SYS_CLOCK_GETTIME := by
        simp [s0, MtState.toThreadSingle, CpuState.readReg64, ts, regs, RegFile.read, RegFile.write]
      simp only [Program.pureMem, Program.pureWithSvc, show msNone.toThreadSingle ts = s0 from rfl, hnr,
        show (SYS_CLOCK_GETTIME == SYS_CLONE) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_EXIT) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_EXIT_GROUP) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_GETTID) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_SET_TID_ADDRESS) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_FUTEX) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_TGKILL) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_RT_SIGPROCMASK) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_RT_SIGRETURN) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_RT_SIGACTION) = false by decide,
        show (SYS_CLOCK_GETTIME == SYS_TKILL) = false by decide,
        show msNone.shared.monoNs.isSome = false from rfl,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨s', ⟨sRaw, ts.sve, ?_, rfl, rfl, rfl⟩, rfl⟩
      change Syscall.standard s0 sRaw
      dsimp only [Syscall.standard, Syscall.dispatch]; rw [hnr]
      change execClockGettimeRel s0 sRaw
      unfold execClockGettimeRel AsmCore.execClockGettimeRel
      have ha0 : (arm64Args s0).a0 = 1#64 := by
        simp [s0, MtState.toThreadSingle, CpuState.readReg64, ts, regs, RegFile.read, RegFile.write]
      have ha1 : (arm64Args s0).a1 = tp := by
        simp [s0, MtState.toThreadSingle, CpuState.readReg64, ts, regs, RegFile.read, RegFile.write]
      rw [ha0, ha1]
      have hva : decide (tp.toNat + TIMESPEC_SIZE ≤ arm64Abi.userVaLimit.toNat) = true := by
        unfold tp userStackBase TIMESPEC_SIZE arm64Abi USER_VA_LIMIT; decide
      change (if ((1#64 : BitVec 64).truncate 32).toNat > 7 then _
              else if !decide (tp.toNat + TIMESPEC_SIZE ≤ arm64Abi.userVaLimit.toNat) then _
              else if !sigTestMem.canWrite tp TIMESPEC_SIZE then _
              else _)
      rw [hva, hcw]
      simp only [show (((1#64 : BitVec 64).truncate 32).toNat > 7) ↔ False by decide,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨tsVal, rfl⟩
    · have hfrz : ∀ k < 8, (sigTestMem.perm (tp + BitVec.ofNat 64 k)).frozen = false := fun k hk => by
        rw [(sigTestMem_user_perm _ (by unfold tp userStackBase userStackSize; bv_omega)).1]; rfl
      have hread : s'.mem.read64 tp = mem'.read64 tp := by
        unfold Mem.read64 Mem.read8
        dsimp only [s', wrapSvcState, sRaw, applySyscallResult, SyscallResult.retVal, s0, MtState.toThreadSingle, msNone]
        simp only [hfrz 0 (by omega), hfrz 1 (by omega), hfrz 2 (by omega), hfrz 3 (by omega),
          hfrz 4 (by omega), hfrz 5 (by omega), hfrz 6 (by omega), hfrz 7 (by omega),
          Bool.false_eq_true, ↓reduceIte]
      change s'.mem.read64 tp = sec
      rw [hread]
      dsimp only [mem', encodeTimespec, tsVal]
      rw [writeBytes_append, show (leBytes64 sec).length = 8 from rfl,
          read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega),
          read64_writeBytes_leBytes64]
    · have hfrz : ∀ k < 8, (sigTestMem.perm (tp + 8#64 + BitVec.ofNat 64 k)).frozen = false := fun k hk => by
        rw [(sigTestMem_user_perm _ (by unfold tp userStackBase userStackSize; bv_omega)).1]; rfl
      have hread : s'.mem.read64 (tp + 8#64) = mem'.read64 (tp + 8#64) := by
        unfold Mem.read64 Mem.read8
        dsimp only [s', wrapSvcState, sRaw, applySyscallResult, SyscallResult.retVal, s0, MtState.toThreadSingle, msNone]
        simp only [hfrz 0 (by omega), hfrz 1 (by omega), hfrz 2 (by omega), hfrz 3 (by omega),
          hfrz 4 (by omega), hfrz 5 (by omega), hfrz 6 (by omega), hfrz 7 (by omega),
          Bool.false_eq_true, ↓reduceIte]
      change s'.mem.read64 (tp + 8#64) = BitVec.ofNat 64 nsec
      rw [hread]
      dsimp only [mem', encodeTimespec, tsVal]
      rw [writeBytes_append, show (leBytes64 sec).length = 8 from rfl,
          read64_writeBytes_leBytes64]
  obtain ⟨msA, hA, hA1, hA2⟩ := mkUnconstrained 42#64 123 (by unfold NSEC_PER_SEC; omega)
  obtain ⟨msB, hB, hB1, hB2⟩ := mkUnconstrained 99#64 456 (by unfold NSEC_PER_SEC; omega)
  exact ⟨msA, msB, hA, hB, hA1, hA2, hB1, hB2⟩

/-! ## 11. `EnvModel` Combinators via `MtOpenStep` / `MtOpenSteps` -/

/-- 11a. `EnvModel.quiet` forbids ALL external steps; `EnvModel.signalOnce` fires once (`false → true`)
    and forbids any second injection; `EnvModel.signalOnceAfter` enforces a causal barrier on
    `"READY\n"` in `.stdout` `ioTrace`; and `EnvModel.signalSchedule` injects a concrete ordered
    sequence via `MtOpenSteps` and then stops. -/
theorem envModel_combinators_open_steps :
    let readyBytes : List (BitVec 8) := [0x52#8, 0x45#8, 0x41#8, 0x44#8, 0x59#8, 0x0a#8]
    let ts0 : ThreadState := { pc := 0x400000#64 }
    let ms0 : MtState := { shared := {}, threads := fun t => if t == mainTid then some ts0 else none }
    let msReady : MtState := { ms0 with shared := { ms0.shared with ioTrace := [.outWrite .stdout readyBytes] } }
    let envOnce := AsmCore.EnvModel.signalOnce LINUX_SIGTERM none
    let envAfter := AsmCore.EnvModel.signalOnceAfter .stdout readyBytes LINUX_SIGTERM none
    let envSched := AsmCore.EnvModel.signalSchedule [(LINUX_SIGUSR1, some mainTid), (LINUX_SIGTERM, none)]
    -- 1. `EnvModel.quiet`: zero external steps possible
    (∀ es es' ev ms', ¬ (AsmCore.EnvModel.quiet.canInject es ms0.shared.ioTrace ev es' ∧ MtEnvStep ev ms0 ms')) ∧
    -- 2. `EnvModel.signalOnce`: exactly one external injection (`false -> true`), then none
    (∃ ms1, MtOpenStep Program.pureMem envOnce (ms0, false) (ms1, true) ∧
      ms1.shared.sharedSigPending = sigMaskBit LINUX_SIGTERM ∧
      ∀ ev es' ms2, ¬ (envOnce.canInject true ms1.shared.ioTrace ev es' ∧ MtEnvStep ev ms1 ms2)) ∧
    -- 3. `EnvModel.signalOnceAfter`: blocked before `"READY\n"` in `ioTrace`, enabled once present
    (∀ ev es' ms1, ¬ (envAfter.canInject false ms0.shared.ioTrace ev es' ∧ MtEnvStep ev ms0 ms1)) ∧
    (∃ ms1, MtOpenStep Program.pureMem envAfter (msReady, false) (ms1, true) ∧
      ms1.shared.sharedSigPending = sigMaskBit LINUX_SIGTERM) ∧
    -- 4. `EnvModel.signalSchedule`: fires `SIGUSR1` (thread) then `SIGTERM` (shared), then empty
    (∃ msF, MtOpenSteps Program.pureMem envSched (ms0, envSched.init) (msF, []) ∧
      (msF.threads mainTid).map (·.sigPending) = some (sigMaskBit LINUX_SIGUSR1) ∧
      msF.shared.sharedSigPending = sigMaskBit LINUX_SIGTERM ∧
      ∀ ev es', ¬ envSched.canInject [] msF.shared.ioTrace ev es') := by
  intro readyBytes ts0 ms0 msReady envOnce envAfter envSched
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ ⟨hcan, _⟩; exact hcan
  · let ms1 : MtState := { ms0 with shared := { ms0.shared with
      sharedSigPending := 0#64 ||| sigMaskBit LINUX_SIGTERM,
      ioTrace := [.extSignal LINUX_SIGTERM none] } }
    refine ⟨ms1, MtOpenStep.external rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, by decide, ?_⟩
    intro _ _ _ ⟨⟨hfalse, _, _⟩, _⟩; cases hfalse
  · intro _ _ _ ⟨⟨_, hcont, _, _⟩, _⟩
    simp [ms0, ExtEvent.ioTraceStreamBytes, ExtEvent.containsBytes, readyBytes] at hcont
  · let ms1 : MtState := { msReady with shared := { msReady.shared with
      sharedSigPending := 0#64 ||| sigMaskBit LINUX_SIGTERM,
      ioTrace := msReady.shared.ioTrace ++ [.extSignal LINUX_SIGTERM none] } }
    refine ⟨ms1, MtOpenStep.external rfl ⟨rfl, by decide, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩, by decide⟩
  · let ms1 : MtState :=
      ({ ms0 with shared := { ms0.shared with ioTrace := [.extSignal LINUX_SIGUSR1 (some mainTid)] } }).setThread mainTid
        { ts0 with sigPending := 0#64 ||| sigMaskBit LINUX_SIGUSR1 }
    let msF : MtState :=
      { ms1 with shared := { ms1.shared with
          sharedSigPending := 0#64 ||| sigMaskBit LINUX_SIGTERM,
          ioTrace := ms1.shared.ioTrace ++ [.extSignal LINUX_SIGTERM none] } }
    have h1 : MtOpenStep Program.pureMem envSched
        (ms0, [(LINUX_SIGUSR1, some mainTid), (LINUX_SIGTERM, none)])
        (ms1, [(LINUX_SIGTERM, none)]) :=
      MtOpenStep.external rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, ts0, by simp [ms0], rfl, rfl⟩
    have h2 : MtOpenStep Program.pureMem envSched
        (ms1, [(LINUX_SIGTERM, none)]) (msF, []) :=
      MtOpenStep.external rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    refine ⟨msF, .step h1 (.step h2 (.refl _)),
      by simp [msF, ms1, MtState.setThread, sigMaskBit, LINUX_SIGUSR1],
      by decide, fun _ _ h => h⟩

/-! ## 12. Trace-Effect Soundness & `MtCloneStep` Trampoline-Depth Reset -/

/-- 12a. `mtStepEffects` emits `[]` when `MtStep.deliver_sig` hits `!okBounds` (`SIGSEGV`) even
    when `ts.pc` maps a valid instruction, and `MtCloneStep` resets `sigTrampolineDepth := 0` on
    the spawned child while preserving the parent's `sigTrampolineDepth`. -/
theorem mtStepEffects_overflow_nil_and_clone_resets_depth :
    let tsOv : ThreadState := { sp := 0x100#64, pc := e2eHandlerPc, sigPending := SIGURG_MASK }
    let msOv : MtState := {
      shared := { mem := sigTestMem, sigActions := fun s => if s == LINUX_SIGURG then customSigAction else {} }
      threads := fun t => if t == mainTid then some tsOv else none
    }
    let msSegv : MtState := { msOv with shared := { msOv.shared with groupExit := some (.Signaled 11#7) } }
    let tsParent : ThreadState := {
      regs := (RegFile.empty.write 8#5 SYS_CLONE).write 0#5 CLONE_THREAD_REQUIRED
      pc := handlerPc
      sigTrampolineDepth := 2
    }
    let msClone : MtState := {
      shared := { mem := sigTestMem }
      threads := fun t => if t == mainTid then some tsParent else none
    }
    (MtStep Program.pureMem msOv mainTid msSegv ∧
      mtStepEffects Program.pureMem msOv mainTid msSegv = []) ∧
    (∃ ms', MtCloneStep msClone mainTid tsParent ms' ∧
      (ms'.threads mainTid).map (·.sigTrampolineDepth) = some 2 ∧
      (ms'.threads 2).map (·.sigTrampolineDepth) = some 0) := by
  intro tsOv msOv msSegv tsParent msClone
  have h1 : decide ((((0x100#64 - 16#64) &&& ~~~15#64) - BitVec.ofNat 64 RT_SIGFRAME_SIZE).toNat +
      RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) = false := by decide
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine MtStep.deliver_sig (ts := tsOv) (sig := LINUX_SIGURG) rfl rfl (by simp [msOv]) rfl rfl rfl (by decide) ?_
    unfold MtDeliverSigStep
    simp only [msOv, tsOv, customSigAction, beq_self_eq_true, ↓reduceIte,
      show (LINUX_SIGURG == LINUX_SIGKILL) = false by decide,
      show (LINUX_SIGURG == LINUX_SIGSTOP) = false by decide,
      show (0x401000#64 == SIG_IGN) = false by decide,
      show (0x401000#64 == SIG_DFL) = false by decide,
      show ((SA_ONSTACK ||| SA_SIGINFO) &&& SA_ONSTACK != 0#64 && (0#64 : BitVec 64) != 0#64 &&
        !(SigAltStack.onSigStack {} 0x100#64)) = false by decide,
      Bool.false_eq_true, h1, Bool.false_and, Bool.not_false]
    rfl
  · unfold mtStepEffects
    have hth1 : msOv.threads mainTid = some tsOv := rfl
    rw [hth1]
    dsimp only
    rw [show (tsOv.futexWait.isSome ||
        ((Program.pureMem.threading == .multiThread) &&
          tsOv.sigTrampolineDepth > 0 && tsOv.pc == KERNEL_RT_SIGRETURN_PC)) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hdel : hasDeliverableSig msOv tsOv = true := by decide
    have htr : isDeliverSigTransition msOv tsOv tsOv msSegv = true := by
      unfold isDeliverSigTransition
      simp [msOv, msSegv, tsOv]
    simp [Program.pureMem, Program.pureWithSvc, hdel, htr]
  · let parentTs : ThreadState :=
      { tsParent with regs := tsParent.regs.write 0#5 (BitVec.ofNat 64 2), pc := tsParent.pc + 4#64, exclMon := none, sve := tsParent.sve }
    let childTs : ThreadState :=
      { tsParent with
        regs := tsParent.regs.write 0#5 0#64, sp := tsParent.sp, pc := tsParent.pc + 4#64,
        tpidrEl0 := tsParent.tpidrEl0, clearChildTid := none, status := .Running, futexWait := none,
        sigPending := 0#64, sigAltStack := {}, sigTrampolineDepth := 0, exclMon := none, sve := tsParent.sve }
    let msClone' := (msClone.setThread mainTid parentTs).setThread 2 childTs
    refine ⟨msClone', ?_, by simp [msClone', parentTs, tsParent, MtState.setThread, mainTid],
      by simp [msClone', childTs, MtState.setThread]⟩
    unfold MtCloneStep
    have hr0 : (msClone.toThreadSingle tsParent).readReg64 Reg.x0 = CLONE_THREAD_REQUIRED := by decide
    have hr1 : (msClone.toThreadSingle tsParent).readReg64 Reg.x1 = 0#64 := by decide
    have hr2 : (msClone.toThreadSingle tsParent).readReg64 Reg.x2 = 0#64 := by decide
    have hsup : cloneFlagsUnsupported CLONE_THREAD_REQUIRED = false := by decide
    dsimp only
    rw [hr0, hr1, hr2, hsup]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨tsParent.sve, rfl, rfl, ?_⟩
    unfold cloneAllocAndPtid
    refine Or.inr ⟨2, by decide, by decide, by decide, ?_, ?_⟩
    · intro ts' ht; simp [msClone, mainTid] at ht
    · simp only [show (CLONE_THREAD_REQUIRED &&& CLONE_PARENT_SETTID != 0#64) = false by decide,
        show (CLONE_THREAD_REQUIRED &&& CLONE_SETTLS != 0#64) = false by decide,
        show (CLONE_THREAD_REQUIRED &&& CLONE_CHILD_CLEARTID != 0#64) = false by decide,
        show ((0#64 : BitVec 64) == 0#64) = true by decide,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], tsParent.sve, rfl, rfl, by
        apply MtState.ext
        · rfl
        · funext t; simp [msClone', MtState.setThread, parentTs, childTs, tsParent]⟩

/-! ## 13. Trusted Audit Regression Tests (G2, G4, G6, G7, D1.A, D2.A) -/

/-- 13a (G2). `isMonotonicClockId` matches ONLY `CLOCK_MONOTONIC` (`1#32`), while
    `CLOCK_MONOTONIC_RAW` (`4#32`), `CLOCK_MONOTONIC_COARSE` (`6#32`), and `CLOCK_BOOTTIME` (`7#32`)
    fall through to relational `clock_gettime` and can return a timestamp distinct from `monoNs`. -/
theorem monotonic_clock_id_strict_and_non_monotonic_relational :
    (∀ clk : BitVec 32, isMonotonicClockId clk = true ↔ clk = 1#32) ∧
    (isMonotonicClockId 1#32 = true ∧
     isMonotonicClockId 4#32 = false ∧
     isMonotonicClockId 6#32 = false ∧
     isMonotonicClockId 7#32 = false) ∧
    (∀ clk : BitVec 32, clk = 4#32 ∨ clk = 6#32 ∨ clk = 7#32 →
      let tp := userStackBase
      let regs := ((RegFile.empty.write 8#5 SYS_CLOCK_GETTIME).write 0#5 (clk.zeroExtend 64)).write 1#5 tp
      let ts : ThreadState := { regs := regs, pc := handlerPc }
      let ms : MtState := {
        shared := { mem := sigTestMem, monoNs := some 1500000000 }
        threads := fun t => if t == mainTid then some ts else none
      }
      ∃ ms', MtSvcStep Program.pureMem ms mainTid ts ms' ∧
        ms'.shared.mem.read64 tp = 99#64 ∧
        ms'.shared.mem.read64 (tp + 8#64) = 456#64) := by
  refine ⟨fun clk => by simp [isMonotonicClockId], by decide, ?_⟩
  intro clk hclk tp regs ts ms
  have hcw : sigTestMem.canWrite tp TIMESPEC_SIZE = true := by
    unfold Mem.canWrite
    refine allPerm_of_forall sigTestMem _ tp TIMESPEC_SIZE fun i hi => ?_
    rw [(sigTestMem_user_perm _ (by unfold tp userStackBase userStackSize TIMESPEC_SIZE at *; bv_omega)).1]
    rfl
  let s0 := ms.toThreadSingle ts
  let tsVal : Timespec := { sec := 99#64, nsec := ⟨456, by unfold NSEC_PER_SEC; omega⟩ }
  let mem' := sigTestMem.writeBytes tp (encodeTimespec tsVal)
  let sRaw := applySyscallResult s0 (SyscallResult.retVal mem' s0.os 0#64)
  let s' := { wrapSvcState s0 sRaw with sve := ts.sve }
  refine ⟨ms.applyThreadSingle mainTid ts s' none true, ?_, ?_, ?_⟩
  · unfold MtSvcStep
    have hnr : s0.readReg64 Reg.x8 = SYS_CLOCK_GETTIME := by
      simp [s0, MtState.toThreadSingle, CpuState.readReg64, ts, regs, RegFile.read, RegFile.write]
    have hnotMono : isMonotonicClockId ((ts.regs.read 0#5).truncate 32) = false := by
      rcases hclk with rfl | rfl | rfl <;> decide
    simp only [Program.pureMem, Program.pureWithSvc, show ms.toThreadSingle ts = s0 from rfl, hnr, hnotMono,
      show (SYS_CLOCK_GETTIME == SYS_CLONE) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_EXIT) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_EXIT_GROUP) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_GETTID) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_SET_TID_ADDRESS) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_FUTEX) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_TGKILL) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_RT_SIGPROCMASK) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_RT_SIGRETURN) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_RT_SIGACTION) = false by decide,
      show (SYS_CLOCK_GETTIME == SYS_TKILL) = false by decide,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨s', ⟨sRaw, ts.sve, ?_, rfl, rfl, rfl⟩, rfl⟩
    change Syscall.standard s0 sRaw
    dsimp only [Syscall.standard, Syscall.dispatch]; rw [hnr]
    change execClockGettimeRel s0 sRaw
    unfold execClockGettimeRel AsmCore.execClockGettimeRel
    have ha0 : (arm64Args s0).a0 = clk.zeroExtend 64 := by
      simp [s0, MtState.toThreadSingle, CpuState.readReg64, ts, regs, RegFile.read, RegFile.write]
    have ha1 : (arm64Args s0).a1 = tp := by
      simp [s0, MtState.toThreadSingle, CpuState.readReg64, ts, regs, RegFile.read, RegFile.write]
    rw [ha0, ha1]
    have hva : decide (tp.toNat + TIMESPEC_SIZE ≤ arm64Abi.userVaLimit.toNat) = true := by
      unfold tp userStackBase TIMESPEC_SIZE arm64Abi USER_VA_LIMIT; decide
    have hle7 : ((clk.zeroExtend 64).truncate 32).toNat > 7 ↔ False := by
      rcases hclk with rfl | rfl | rfl <;> decide
    change (if ((clk.zeroExtend 64).truncate 32).toNat > 7 then _
            else if !decide (tp.toNat + TIMESPEC_SIZE ≤ arm64Abi.userVaLimit.toNat) then _
            else if !sigTestMem.canWrite tp TIMESPEC_SIZE then _
            else _)
    rw [hva, hcw]
    simp only [hle7, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨tsVal, rfl⟩
  · have hfrz : ∀ k < 8, (sigTestMem.perm (tp + BitVec.ofNat 64 k)).frozen = false := fun k hk => by
      rw [(sigTestMem_user_perm _ (by unfold tp userStackBase userStackSize; bv_omega)).1]; rfl
    have hread : s'.mem.read64 tp = mem'.read64 tp := by
      unfold Mem.read64 Mem.read8
      dsimp only [s', wrapSvcState, sRaw, applySyscallResult, SyscallResult.retVal, s0, MtState.toThreadSingle, ms]
      simp only [hfrz 0 (by omega), hfrz 1 (by omega), hfrz 2 (by omega), hfrz 3 (by omega),
        hfrz 4 (by omega), hfrz 5 (by omega), hfrz 6 (by omega), hfrz 7 (by omega),
        Bool.false_eq_true, ↓reduceIte]
    change s'.mem.read64 tp = 99#64
    rw [hread]
    dsimp only [mem', encodeTimespec, tsVal]
    rw [writeBytes_append, show (leBytes64 99#64).length = 8 from rfl,
        read64_writeBytes_outside _ _ _ _ (fun k hk => by show 8 ≤ _; bv_omega),
        read64_writeBytes_leBytes64]
  · have hfrz : ∀ k < 8, (sigTestMem.perm (tp + 8#64 + BitVec.ofNat 64 k)).frozen = false := fun k hk => by
      rw [(sigTestMem_user_perm _ (by unfold tp userStackBase userStackSize; bv_omega)).1]; rfl
    have hread : s'.mem.read64 (tp + 8#64) = mem'.read64 (tp + 8#64) := by
      unfold Mem.read64 Mem.read8
      dsimp only [s', wrapSvcState, sRaw, applySyscallResult, SyscallResult.retVal, s0, MtState.toThreadSingle, ms]
      simp only [hfrz 0 (by omega), hfrz 1 (by omega), hfrz 2 (by omega), hfrz 3 (by omega),
        hfrz 4 (by omega), hfrz 5 (by omega), hfrz 6 (by omega), hfrz 7 (by omega),
        Bool.false_eq_true, ↓reduceIte]
    change s'.mem.read64 (tp + 8#64) = 456#64
    rw [hread]
    dsimp only [mem', encodeTimespec, tsVal]
    rw [writeBytes_append, show (leBytes64 99#64).length = 8 from rfl,
        read64_writeBytes_leBytes64]

/-- 13b (G4). Frame-setup failure (`MtDeliverSigStep` with `!okBounds`) and `MtSigReturnStep`
    badframe terminate with `.Signaled 11#7` when `SIGSEGV` is `SIG_DFL`, `SIG_IGN`, or blocked,
    and fail closed with `.Exception` when an unblocked custom `SIGSEGV` handler is installed. -/
theorem force_sigsegv_deliver_and_sigreturn_handler_dispositions :
    let saSegvCust : SigAction := { handler := 0x402000#64 }
    let mkActs (segvSa : SigAction) : BitVec 32 → SigAction := fun s =>
      if s == LINUX_SIGURG then customSigAction
      else if s == LINUX_SIGSEGV then segvSa
      else {}
    let mkOvMs (segvSa : SigAction) (mask : BitVec 64) : MtState × ThreadState :=
      let ts : ThreadState := { ovTs with sigMask := mask }
      ({ shared := { mem := emptySigMem, sigActions := mkActs segvSa }
         threads := fun t => if t == mainTid then some ts else none }, ts)
    let mkSrMs (segvSa : SigAction) (mask : BitVec 64) : MtState × ThreadState :=
      let ts : ThreadState := { richThread LINUX_SIGURG with sp := expectedFrameAddr + 8#64, sigMask := mask }
      ({ shared := { mem := baseRichFrame, sigActions := mkActs segvSa }
         threads := fun t => if t == mainTid then some ts else none }, ts)
    let (ovDfl, tsOvDfl) := mkOvMs { handler := SIG_DFL } 0#64
    let (ovIgn, tsOvIgn) := mkOvMs { handler := SIG_IGN } 0#64
    let (ovBlk, tsOvBlk) := mkOvMs saSegvCust (sigMaskBit LINUX_SIGSEGV)
    let (ovCst, tsOvCst) := mkOvMs saSegvCust 0#64
    let (srDfl, tsSrDfl) := mkSrMs { handler := SIG_DFL } 0#64
    let (srIgn, tsSrIgn) := mkSrMs { handler := SIG_IGN } 0#64
    let (srBlk, tsSrBlk) := mkSrMs saSegvCust (sigMaskBit LINUX_SIGSEGV)
    let (srCst, tsSrCst) := mkSrMs saSegvCust 0#64
    -- Frame-setup fault (`MtDeliverSigStep` with `!okBounds`)
    (∀ ms', MtDeliverSigStep ovDfl mainTid tsOvDfl LINUX_SIGURG ms' ↔
      ms' = { ovDfl with shared := { ovDfl.shared with groupExit := some (.Signaled 11#7) } }) ∧
    (∀ ms', MtDeliverSigStep ovIgn mainTid tsOvIgn LINUX_SIGURG ms' ↔
      ms' = { ovIgn with shared := { ovIgn.shared with groupExit := some (.Signaled 11#7) } }) ∧
    (∀ ms', MtDeliverSigStep ovBlk mainTid tsOvBlk LINUX_SIGURG ms' ↔
      ms' = { ovBlk with shared := { ovBlk.shared with groupExit := some (.Signaled 11#7) } }) ∧
    (∀ ms', MtDeliverSigStep ovCst mainTid tsOvCst LINUX_SIGURG ms' ↔
      ms' = { ovCst with shared := { ovCst.shared with
        groupExit := some (.Exception "unmodeled custom SIGSEGV handler on rt_sigframe setup fault") } }) ∧
    -- `rt_sigreturn` badframe (`MtSigReturnStep` with misaligned `SP`)
    (∀ ms', MtSigReturnStep srDfl mainTid tsSrDfl ms' ↔
      ms' = { srDfl with shared := { srDfl.shared with groupExit := some (.Signaled 11#7) } }) ∧
    (∀ ms', MtSigReturnStep srIgn mainTid tsSrIgn ms' ↔
      ms' = { srIgn with shared := { srIgn.shared with groupExit := some (.Signaled 11#7) } }) ∧
    (∀ ms', MtSigReturnStep srBlk mainTid tsSrBlk ms' ↔
      ms' = { srBlk with shared := { srBlk.shared with groupExit := some (.Signaled 11#7) } }) ∧
    (∀ ms', MtSigReturnStep srCst mainTid tsSrCst ms' ↔
      ms' = { srCst with shared := { srCst.shared with
        groupExit := some (.Exception "unmodeled custom SIGSEGV handler on rt_sigreturn badframe") } }) := by
  intro saSegvCust mkActs mkOvMs mkSrMs
  dsimp only [mkOvMs, mkSrMs]
  have hwrap : decide (((0x1000#64 - 16#64 &&& ~~~15#64) - BitVec.ofNat 64 RT_SIGFRAME_SIZE).toNat +
      RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) = false := by decide
  have hm : (((expectedFrameAddr + 8#64) &&& 15#64) != 0#64) = true := by decide
  have hOvCore : ∀ (segvSa : SigAction) (mask : BitVec 64) (ms' : MtState),
      MtDeliverSigStep
        { shared := { mem := emptySigMem, sigActions := mkActs segvSa }
          threads := fun t => if t == mainTid then some { ovTs with sigMask := mask } else none }
        mainTid { ovTs with sigMask := mask } LINUX_SIGURG ms' ↔
        ms' = forceSigsegvState
          { shared := { mem := emptySigMem, sigActions := mkActs segvSa }
            threads := fun t => if t == mainTid then some { ovTs with sigMask := mask } else none }
          { ovTs with sigMask := mask }
          "unmodeled custom SIGSEGV handler on rt_sigframe setup fault" := by
    intro segvSa mask ms'
    unfold MtDeliverSigStep
    have hsa : mkActs segvSa LINUX_SIGURG = customSigAction := by simp [mkActs]
    have huse : ((customSigAction.flags &&& SA_ONSTACK) != 0#64 &&
        ovTs.sigAltStack.size != 0#64 && !ovTs.sigAltStack.onSigStack ovTs.sp) = false := by decide
    have hkill : (LINUX_SIGURG == LINUX_SIGKILL) = false := by decide
    have hstop : (LINUX_SIGURG == LINUX_SIGSTOP) = false := by decide
    have hign : (customSigAction.handler == SIG_IGN) = false := by decide
    have hdfl : (customSigAction.handler == SIG_DFL) = false := by decide
    have hsve : cpuHasExtraSigFrameRecords CpuProfile.baseline = false := by decide
    simp only [hsa, hkill, hstop, hign, hdfl, hsve, huse, Bool.false_eq_true, ↓reduceIte]
    have hsp0 : ovTs.sp = 0x1000#64 := rfl
    rw [hsp0, hwrap]
    simp only [Bool.false_and, Bool.not_false, ↓reduceIte]
  have hSrCore : ∀ (segvSa : SigAction) (mask : BitVec 64) (ms' : MtState),
      MtSigReturnStep
        { shared := { mem := baseRichFrame, sigActions := mkActs segvSa }
          threads := fun t => if t == mainTid then some { richThread LINUX_SIGURG with sp := expectedFrameAddr + 8#64, sigMask := mask } else none }
        mainTid { richThread LINUX_SIGURG with sp := expectedFrameAddr + 8#64, sigMask := mask } ms' ↔
        ms' = forceSigsegvState
          { shared := { mem := baseRichFrame, sigActions := mkActs segvSa }
            threads := fun t => if t == mainTid then some { richThread LINUX_SIGURG with sp := expectedFrameAddr + 8#64, sigMask := mask } else none }
          { richThread LINUX_SIGURG with sp := expectedFrameAddr + 8#64, sigMask := mask }
          "unmodeled custom SIGSEGV handler on rt_sigreturn badframe" := by
    intro segvSa mask ms'
    unfold MtSigReturnStep
    change (if (((expectedFrameAddr + 8#64) &&& 15#64) != 0#64 || _ || _) then _ else _) ↔ _
    rw [hm]; simp only [Bool.true_or, ↓reduceIte]
  refine ⟨fun ms' => ?_, fun ms' => ?_, fun ms' => ?_, fun ms' => ?_,
          fun ms' => ?_, fun ms' => ?_, fun ms' => ?_, fun ms' => ?_⟩
  · rw [hOvCore]; unfold forceSigsegvState; simp [mkActs, LINUX_SIGSEGV, LINUX_SIGURG, SIG_DFL]
  · rw [hOvCore]; unfold forceSigsegvState; simp [mkActs, LINUX_SIGSEGV, LINUX_SIGURG, SIG_IGN]
  · rw [hOvCore]; unfold forceSigsegvState
    simp [mkActs, saSegvCust, LINUX_SIGSEGV, LINUX_SIGURG, sigMaskBit]
  · rw [hOvCore]; unfold forceSigsegvState
    simp [mkActs, saSegvCust, LINUX_SIGSEGV, LINUX_SIGURG, SIG_DFL, SIG_IGN]
  · rw [hSrCore]; unfold forceSigsegvState; simp [mkActs, LINUX_SIGSEGV, LINUX_SIGURG, SIG_DFL]
  · rw [hSrCore]; unfold forceSigsegvState; simp [mkActs, LINUX_SIGSEGV, LINUX_SIGURG, SIG_IGN]
  · rw [hSrCore]; unfold forceSigsegvState
    simp [mkActs, saSegvCust, LINUX_SIGSEGV, LINUX_SIGURG, sigMaskBit]
  · rw [hSrCore]; unfold forceSigsegvState
    simp [mkActs, saSegvCust, LINUX_SIGSEGV, LINUX_SIGURG, SIG_DFL, SIG_IGN]

/-- 13c (G6). `MtRtSigprocmaskStep` with a page-straddling partial-fault `oldset` (byte 0 writable,
    byte 7 unmapped/unwritable) traps fail-closed with
    `.Exception "unmodeled rt_sigprocmask partial-fault oldset"`. -/
theorem rt_sigprocmask_partial_fault_oldset_traps :
    let partialMem : Memory := Mem.mapZero (Mem.empty : Memory) 0x200000#64 0x1000
    let oldset : BitVec 64 := 0x200ff9#64
    let regs := ((((RegFile.empty.write 8#5 SYS_RT_SIGPROCMASK).write 0#5 0#64).write
      1#5 0#64).write 2#5 oldset).write 3#5 8#64
    let ts0 : ThreadState := {
      regs := regs, pc := handlerPc, sigMask := 0x10#64, sigPending := sigMaskBit LINUX_SIGTERM
    }
    let ms0 : MtState := {
      shared := { mem := partialMem }
      threads := fun t => if t == mainTid then some ts0 else none
    }
    partialMem.canWrite oldset 1 = true ∧
    partialMem.canWrite oldset 8 = false ∧
    (∃ ms', MtRtSigprocmaskStep Program.pureMem ms0 mainTid ts0 ms' ∧
      (ms'.threads mainTid).map (·.status) =
        some (.Exception "unmodeled rt_sigprocmask partial-fault oldset")) ∧
    (∀ ms', MtRtSigprocmaskStep Program.pureMem ms0 mainTid ts0 ms' →
      (ms'.threads mainTid).map (·.status) =
        some (.Exception "unmodeled rt_sigprocmask partial-fault oldset")) := by
  intro partialMem oldset regs ts0 ms0
  have hcw1 : partialMem.canWrite oldset 1 = true := by decide
  have hcw8 : partialMem.canWrite oldset 8 = false := by decide
  have hiff : ∀ ms', MtRtSigprocmaskStep Program.pureMem ms0 mainTid ts0 ms' ↔
      ms' = ms0.applyThreadSingle mainTid ts0
        ((ms0.toThreadSingle ts0).setStatus (.Exception "unmodeled rt_sigprocmask partial-fault oldset"))
        none false := by
    intro ms'
    unfold MtRtSigprocmaskStep
    have hleg : (ms0.shared.sharedSigPending == 0#64 &&
        (ts0.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
        ((ts0.sigPending &&& SIGABRT_MASK) == 0#64 ||
          (ms0.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
          (ms0.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = false := by decide
    simp only [hleg, Bool.false_eq_true, ↓reduceIte]
    have hr0 : (ts0.regs.read 0#5).truncate 32 = 0#32 := by decide
    have hr1 : ts0.regs.read 1#5 = 0#64 := by decide
    have hr2 : ts0.regs.read 2#5 = oldset := by decide
    have hr3 : ts0.regs.read 3#5 = 8#64 := by decide
    dsimp only [ms0]
    rw [hr0, hr1, hr2, hr3, hcw1, hcw8]
    simp only [show (8#64 != 8#64) = false by decide,
      show (0#64 != 0#64) = false by decide,
      show (oldset != 0#64) = true by decide,
      show decide (oldset.toNat + 8 ≤ USER_VA_LIMIT) = true by decide,
      Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hcw1, hcw8,
    ⟨_, (hiff _).mpr rfl, by simp [MtState.applyThreadSingle, CpuState.setStatus, MtState.toThreadSingle]⟩,
    fun ms' h => by rw [(hiff ms').mp h]; simp [MtState.applyThreadSingle, CpuState.setStatus, MtState.toThreadSingle]⟩

private theorem read_encodeSiginfo_fields (m : Memory) (base : BitVec 64)
    (sig siCode siPid siUid : BitVec 32) :
    let m' := m.writeBytes base (encodeSiginfo sig siCode siPid siUid)
    m'.read32 base = sig ∧
    m'.read32 (base + 0x08#64) = siCode ∧
    m'.read32 (base + 0x10#64) = siPid ∧
    m'.read32 (base + 0x14#64) = siUid := by
  dsimp only
  unfold encodeSiginfo
  simp only [List.append_assoc, writeBytes_append]
  have h4 : ∀ v : BitVec 32, (leBytes32 v).length = 4 := fun _ => rfl
  have h104 : (List.replicate 104 0#8).length = 104 := List.length_replicate
  rw [h4, h4, h4, h4, h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by rw [h104]; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · have ha : base + 0x08#64 = base + 4#64 + 4#64 := by bv_omega
    rw [ha]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by rw [h104]; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · have ha : base + 0x10#64 = base + 4#64 + 4#64 + 4#64 + 4#64 := by bv_omega
    rw [ha]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by rw [h104]; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by show 4 ≤ _; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _
  · have ha : base + 0x14#64 = base + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 := by bv_omega
    rw [ha]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by rw [h104]; bv_omega)]
    exact read32_writeBytes_leBytes32 _ _ _

private theorem read_writeRtSigFrame_siginfo_shared (m : Memory) (frameAddr : BitVec 64)
    (sig : BitVec 32) (sa : SigAction) (ts : ThreadState) (siPid siUid : BitVec 32)
    (hinfo : ((sa.flags &&& SA_SIGINFO) != 0#64) = true) :
    let m' := writeRtSigFrame m frameAddr sig sa ts true siPid siUid
    m'.read32 (frameAddr + OFF_SF_INFO) = sig ∧
    m'.read32 (frameAddr + OFF_SF_INFO + 0x08#64) = SI_USER ∧
    m'.read32 (frameAddr + OFF_SF_INFO + 0x10#64) = siPid ∧
    m'.read32 (frameAddr + OFF_SF_INFO + 0x14#64) = siUid := by
  dsimp only
  let m0 := m.writeBytes (frameAddr + OFF_SF_INFO) (encodeSiginfo sig SI_USER siPid siUid)
  have hstep : writeRtSigFrame m frameAddr sig sa ts true siPid siUid =
      ((((m0.writeBytes (frameAddr + OFF_SF_UC) (ucHeaderBytesOf ts)).writeBytes
        (frameAddr + OFF_SF_MC_FAULT_ADDR) (scCoreBytesOf ts)).writeBytes
        (frameAddr + OFF_SF_FPSIMD) (fpBlockBytesOf ts)).writeBytes
        (frameAddr + OFF_SF_NEXT_FRAME) (nextFrameBytesOf ts)) := by
    unfold writeRtSigFrame
    simp only [hinfo, ↓reduceIte]
    rfl
  rw [hstep]
  have hout : ∀ (off : BitVec 64), off.toNat + 4 ≤ 0x80 →
      ((((m0.writeBytes (frameAddr + OFF_SF_UC) (ucHeaderBytesOf ts)).writeBytes
        (frameAddr + OFF_SF_MC_FAULT_ADDR) (scCoreBytesOf ts)).writeBytes
        (frameAddr + OFF_SF_FPSIMD) (fpBlockBytesOf ts)).writeBytes
        (frameAddr + OFF_SF_NEXT_FRAME) (nextFrameBytesOf ts)).read32 (frameAddr + off) =
      m0.read32 (frameAddr + off) := fun off hoff => by
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by
          rw [length_nextFrameBytesOf]; unfold OFF_SF_NEXT_FRAME; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by
          rw [length_fpBlockBytesOf]; unfold OFF_SF_FPSIMD; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by
          rw [length_scCoreBytesOf]; unfold OFF_SF_MC_FAULT_ADDR; bv_omega)]
    rw [read32_writeBytes_outside _ _ _ _ (fun k hk => by
          rw [length_ucHeaderBytesOf]; unfold OFF_SF_UC; bv_omega)]
  have hsi := read_encodeSiginfo_fields m (frameAddr + OFF_SF_INFO) sig SI_USER siPid siUid
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hout OFF_SF_INFO (by decide)]; exact hsi.1
  · have ha : frameAddr + OFF_SF_INFO + 0x08#64 = frameAddr + 0x08#64 := by unfold OFF_SF_INFO; bv_omega
    rw [ha, hout 0x08#64 (by decide), ← ha]; exact hsi.2.1
  · have ha : frameAddr + OFF_SF_INFO + 0x10#64 = frameAddr + 0x10#64 := by unfold OFF_SF_INFO; bv_omega
    rw [ha, hout 0x10#64 (by decide), ← ha]; exact hsi.2.2.1
  · have ha : frameAddr + OFF_SF_INFO + 0x14#64 = frameAddr + 0x14#64 := by unfold OFF_SF_INFO; bv_omega
    rw [ha, hout 0x14#64 (by decide), ← ha]; exact hsi.2.2.2

/-- 13d (G7). `MtDeliverSigStep` for an external (`sharedSigPending`) `SA_SIGINFO` signal admits
    arbitrary `(siPid, siUid)` in `struct siginfo` (including non-zero sender `siPid = 1234`,
    `siUid = 1000`). -/
theorem deliver_external_siginfo_allows_arbitrary_pid_uid (siPid siUid : BitVec 32) :
    let ts0 : ThreadState := { richThread LINUX_SIGTERM with sigPending := 0#64 }
    let ms0 : MtState := {
      shared := {
        mem := sigTestMem
        sigActions := fun s => if s == LINUX_SIGTERM then customSigAction else {}
        sharedSigPending := sigMaskBit LINUX_SIGTERM
      }
      threads := fun t => if t == mainTid then some ts0 else none
    }
    ∃ ms', MtStep Program.pureMem ms0 mainTid ms' ∧
      ms'.shared.sharedSigPending = 0#64 ∧
      ms'.shared.mem.read32 (expectedFrameAddr + OFF_SF_INFO) = LINUX_SIGTERM ∧
      ms'.shared.mem.read32 (expectedFrameAddr + OFF_SF_INFO + 0x08#64) = SI_USER ∧
      ms'.shared.mem.read32 (expectedFrameAddr + OFF_SF_INFO + 0x10#64) = siPid ∧
      ms'.shared.mem.read32 (expectedFrameAddr + OFF_SF_INFO + 0x14#64) = siUid := by
  intro ts0 ms0
  let mFrame := writeRtSigFrame sigTestMem expectedFrameAddr LINUX_SIGTERM customSigAction ts0 true siPid siUid
  let regs1 : RegFile :=
    ((((ts0.regs.write 0#5 (LINUX_SIGTERM.zeroExtend 64)).write 29#5 expectedNextFrame).write
      30#5 KERNEL_RT_SIGRETURN_PC).write 1#5 expectedFrameAddr).write 2#5 (expectedFrameAddr + OFF_SF_UC)
  let ts1 : ThreadState :=
    { ts0 with
      regs := regs1
      sp := expectedFrameAddr
      pc := handlerPc
      sigMask := (ts0.sigMask ||| customSigAction.mask ||| sigMaskBit LINUX_SIGTERM) &&& ~~~SIG_UNBLOCKABLE_MASK
      sigPending := 0#64
      sigTrampolineDepth := 1
      exclMon := none }
  let ms1 : MtState :=
    { shared := { ms0.shared with mem := mFrame, sharedSigPending := 0#64 }
      threads := fun t => if t == mainTid then some ts1 else none }
  have hsi := read_writeRtSigFrame_siginfo_shared sigTestMem expectedFrameAddr LINUX_SIGTERM
    customSigAction ts0 siPid siUid (by decide)
  refine ⟨ms1, ?_, rfl, hsi.1, hsi.2.1, hsi.2.2.1, hsi.2.2.2⟩
  refine MtStep.deliver_sig (ts := ts0) (sig := LINUX_SIGTERM) rfl rfl (by simp [ms0]) rfl rfl rfl (by decide) ?_
  unfold MtDeliverSigStep
  have hok :
      (decide (expectedFrameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
        decide (expectedFrameAddr.toNat ≤ (altStackBase + BitVec.ofNat 64 altStackSize).toNat) &&
        sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES) = true := by
    rw [sigTestMem_canWrite_frame]; decide
  simp only [ms0, ts0, richThread, beq_self_eq_true, ↓reduceIte,
    show (LINUX_SIGTERM == LINUX_SIGKILL) = false by decide,
    show (LINUX_SIGTERM == LINUX_SIGSTOP) = false by decide,
    show (0#64 &&& sigMaskBit LINUX_SIGTERM != 0#64) = false by decide,
    show (customSigAction.handler == SIG_IGN) = false by decide,
    show (customSigAction.handler == SIG_DFL) = false by decide,
    show cpuHasExtraSigFrameRecords CpuProfile.baseline = false by decide,
    Bool.false_eq_true, Bool.not_false]
  change (if !(decide (expectedFrameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
      decide (expectedFrameAddr.toNat ≤ (altStackBase + BitVec.ofNat 64 altStackSize).toNat) &&
      sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES) then _ else _)
  rw [hok]
  refine ⟨ts0.sve, siPid, siUid, rfl, rfl, ?_⟩
  apply MtState.ext
  · simp only [ms1, ms0, mFrame, customSigAction, SA_RESETHAND,
      show (sigMaskBit LINUX_SIGTERM &&& ~~~sigMaskBit LINUX_SIGTERM) = 0#64 by decide]
    rfl
  · funext t
    by_cases ht : t = mainTid
    · subst ht
      simp only [ms1, ts1, regs1, MtState.setThread, MtState.invalidateOtherMonitors,
        customSigAction, handlerPc, ts0, richThread, SA_RESTORER, SA_SIGINFO, SA_NODEFER,
        richAltStack, beq_self_eq_true, ↓reduceIte,
        show (SigAltStack.autodisarm { sp := altStackBase, size := BitVec.ofNat 64 altStackSize, ssFlags := 0#32 }) = false by decide,
        Bool.false_eq_true]
      rfl
    · simp [ms1, MtState.setThread, MtState.invalidateOtherMonitors, ht]

/-- 13d' (G7 concrete witness): non-zero `siPid = 1234`, `siUid = 1000`. -/
theorem deliver_external_siginfo_nonzero_1234_1000 :
    let ts0 : ThreadState := { richThread LINUX_SIGTERM with sigPending := 0#64 }
    let ms0 : MtState := {
      shared := {
        mem := sigTestMem
        sigActions := fun s => if s == LINUX_SIGTERM then customSigAction else {}
        sharedSigPending := sigMaskBit LINUX_SIGTERM
      }
      threads := fun t => if t == mainTid then some ts0 else none
    }
    ∃ ms', MtStep Program.pureMem ms0 mainTid ms' ∧
      ms'.shared.mem.read32 (expectedFrameAddr + OFF_SF_INFO + 0x10#64) = 1234#32 ∧
      ms'.shared.mem.read32 (expectedFrameAddr + OFF_SF_INFO + 0x14#64) = 1000#32 := by
  obtain ⟨ms', hstep, _, _, _, hpid, huid⟩ :=
    deliver_external_siginfo_allows_arbitrary_pid_uid 1234#32 1000#32
  exact ⟨ms', hstep, hpid, huid⟩

/-- 13e (D1.A). `MtDeliverSigStep` custom-handler delivery traps with
    `.Exception "unmodeled SVE signal frame delivery"` when `cpu.sve = true` (`CpuProfile.neoverseV2`),
    while `SIG_DFL` and `SIG_IGN` delivery on `neoverseV2` and custom-handler delivery on
    non-SVE profiles (`CpuProfile.appleM4`, `CpuProfile.baseline`) succeed. -/
theorem deliver_sig_sve_profile_traps_custom_but_allows_dfl_ign_and_non_sve :
    let tsUsr := { richThread LINUX_SIGUSR1 with sigMask := 0x400#64 }
    let tsTerm := { richThread LINUX_SIGTERM with sigMask := 0x400#64 }
    let saCust : BitVec 32 → SigAction := fun s => if s == LINUX_SIGUSR1 then customSigAction else {}
    let saIgn  : BitVec 32 → SigAction := fun s => if s == LINUX_SIGUSR1 then { handler := SIG_IGN } else {}
    let msV2Cust : MtState := {
      shared := { mem := sigTestMem, cpu := CpuProfile.neoverseV2, sigActions := saCust }
      threads := fun t => if t == mainTid then some tsUsr else none
    }
    let msV2Dfl : MtState := {
      shared := { mem := sigTestMem, cpu := CpuProfile.neoverseV2 }
      threads := fun t => if t == mainTid then some tsTerm else none
    }
    let msV2Ign : MtState := {
      shared := { mem := sigTestMem, cpu := CpuProfile.neoverseV2, sigActions := saIgn }
      threads := fun t => if t == mainTid then some tsUsr else none
    }
    let msM4Cust : MtState := {
      shared := { mem := sigTestMem, cpu := CpuProfile.appleM4, sigActions := saCust }
      threads := fun t => if t == mainTid then some tsUsr else none
    }
    -- 1. `neoverseV2` (`cpu.sve = true`) + custom handler fails closed
    (∀ ms', MtDeliverSigStep msV2Cust mainTid tsUsr LINUX_SIGUSR1 ms' ↔
      ms' = { msV2Cust with shared := { msV2Cust.shared with
        groupExit := some (.Exception "unmodeled SVE signal frame delivery") } }) ∧
    -- 2. `neoverseV2` + `SIG_DFL` (`SIGTERM`) terminates normally with `.Signaled 15#7`
    (∃ ms', MtStep Program.pureMem msV2Dfl mainTid ms' ∧ ms'.shared.groupExit = some (.Signaled 15#7)) ∧
    -- 3. `neoverseV2` + `SIG_IGN` (`SIGUSR1`) clears pending bit without trapping
    (∃ ms', MtStep Program.pureMem msV2Ign mainTid ms' ∧
      ms'.shared.groupExit = none ∧ (ms'.threads mainTid).map (·.sigPending) = some 0#64) ∧
    -- 4. `appleM4` (`cpu.sve = false`, `cpu.sve2 = false`) + custom handler succeeds
    (∃ ms', MtStep Program.pureMem msM4Cust mainTid ms' ∧
      ms'.shared.groupExit = none ∧
      (ms'.threads mainTid).map (fun t => (t.pc, t.sp, t.sigPending)) =
        some (handlerPc, expectedFrameAddr, 0#64)) := by
  intro tsUsr tsTerm saCust saIgn msV2Cust msV2Dfl msV2Ign msM4Cust
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ms'
    unfold MtDeliverSigStep
    have hsve : cpuHasExtraSigFrameRecords CpuProfile.neoverseV2 = true := by decide
    simp only [msV2Cust, saCust, hsve,
      show (LINUX_SIGUSR1 == LINUX_SIGKILL) = false by decide,
      show (LINUX_SIGUSR1 == LINUX_SIGSTOP) = false by decide,
      show (customSigAction.handler == SIG_IGN) = false by decide,
      show (customSigAction.handler == SIG_DFL) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · let msV2Dfl' : MtState :=
      { shared := { msV2Dfl.shared with groupExit := some (.Signaled 15#7) }
        threads := fun t => if t == mainTid then some { tsTerm with sigPending := tsTerm.sigPending &&& ~~~sigMaskBit LINUX_SIGTERM } else msV2Dfl.threads t }
    refine ⟨msV2Dfl', MtStep.deliver_sig (ts := tsTerm) (sig := LINUX_SIGTERM) rfl rfl (by simp [msV2Dfl])
      rfl rfl rfl (by decide) ?_, rfl⟩
    unfold MtDeliverSigStep
    simp only [msV2Dfl, msV2Dfl', tsTerm, richThread,
      show (LINUX_SIGTERM == LINUX_SIGKILL) = false by decide,
      show (LINUX_SIGTERM == LINUX_SIGSTOP) = false by decide,
      show (sigMaskBit LINUX_SIGTERM &&& sigMaskBit LINUX_SIGTERM != 0#64) = true by decide,
      show (defaultSigDisposition LINUX_SIGTERM) = .terminate by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · let msV2Ign' : MtState :=
      { shared := msV2Ign.shared
        threads := fun t => if t == mainTid then some { tsUsr with sigPending := tsUsr.sigPending &&& ~~~sigMaskBit LINUX_SIGUSR1 } else msV2Ign.threads t }
    refine ⟨msV2Ign', MtStep.deliver_sig (ts := tsUsr) (sig := LINUX_SIGUSR1) rfl rfl (by simp [msV2Ign])
      rfl rfl rfl (by decide) ?_, rfl, by simp [msV2Ign', tsUsr, richThread]⟩
    unfold MtDeliverSigStep
    simp only [msV2Ign, msV2Ign', saIgn, tsUsr, richThread, beq_self_eq_true, ↓reduceIte,
      show (LINUX_SIGUSR1 == LINUX_SIGKILL) = false by decide,
      show (LINUX_SIGUSR1 == LINUX_SIGSTOP) = false by decide,
      show (sigMaskBit LINUX_SIGUSR1 &&& sigMaskBit LINUX_SIGUSR1 != 0#64) = true by decide,
      Bool.false_eq_true]
  · let mFrame := writeRtSigFrame sigTestMem expectedFrameAddr LINUX_SIGUSR1 customSigAction tsUsr false 0#32 0#32
    let regs1 : RegFile :=
      ((((tsUsr.regs.write 0#5 (LINUX_SIGUSR1.zeroExtend 64)).write 29#5 expectedNextFrame).write
        30#5 KERNEL_RT_SIGRETURN_PC).write 1#5 expectedFrameAddr).write 2#5 (expectedFrameAddr + OFF_SF_UC)
    let ts1 : ThreadState :=
      { tsUsr with
        regs := regs1
        sp := expectedFrameAddr
        pc := handlerPc
        sigMask := (tsUsr.sigMask ||| customSigAction.mask ||| sigMaskBit LINUX_SIGUSR1) &&& ~~~SIG_UNBLOCKABLE_MASK
        sigPending := 0#64
        sigTrampolineDepth := 1
        exclMon := none }
    let ms1 : MtState :=
      { shared := { msM4Cust.shared with mem := mFrame }
        threads := fun t => if t == mainTid then some ts1 else none }
    refine ⟨ms1, ?_, rfl, by simp [ms1, ts1]⟩
    refine MtStep.deliver_sig (ts := tsUsr) (sig := LINUX_SIGUSR1) rfl rfl (by simp [msM4Cust])
      rfl rfl rfl (by decide) ?_
    unfold MtDeliverSigStep
    have hok :
        (decide (expectedFrameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
          decide (expectedFrameAddr.toNat ≤ (altStackBase + BitVec.ofNat 64 altStackSize).toNat) &&
          sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES) = true := by
      rw [sigTestMem_canWrite_frame]; decide
    simp only [msM4Cust, saCust, tsUsr, richThread, beq_self_eq_true, ↓reduceIte,
      show (LINUX_SIGUSR1 == LINUX_SIGKILL) = false by decide,
      show (LINUX_SIGUSR1 == LINUX_SIGSTOP) = false by decide,
      show (sigMaskBit LINUX_SIGUSR1 &&& sigMaskBit LINUX_SIGUSR1 != 0#64) = true by decide,
      show (customSigAction.handler == SIG_IGN) = false by decide,
      show (customSigAction.handler == SIG_DFL) = false by decide,
      show cpuHasExtraSigFrameRecords CpuProfile.appleM4 = false by decide,
      Bool.false_eq_true, Bool.not_true]
    change (if !(decide (expectedFrameAddr.toNat + RT_SIGFRAME_TOTAL_BYTES ≤ USER_VA_LIMIT) &&
        decide (expectedFrameAddr.toNat ≤ (altStackBase + BitVec.ofNat 64 altStackSize).toNat) &&
        sigTestMem.canWrite expectedFrameAddr RT_SIGFRAME_TOTAL_BYTES) then _ else _)
    rw [hok]
    refine ⟨tsUsr.sve, 0#32, 0#32, rfl, rfl, ?_⟩
    apply MtState.ext
    · simp only [ms1, msM4Cust, mFrame, customSigAction, SA_RESETHAND]
      rfl
    · funext t
      by_cases ht : t = mainTid
      · subst ht
        simp only [ms1, ts1, regs1, MtState.setThread, MtState.invalidateOtherMonitors,
          customSigAction, handlerPc, tsUsr, richThread, SA_RESTORER, SA_SIGINFO, SA_NODEFER,
          richAltStack, beq_self_eq_true, ↓reduceIte,
          show (sigMaskBit LINUX_SIGUSR1 &&& ~~~sigMaskBit LINUX_SIGUSR1) = 0#64 by decide,
          show (SigAltStack.autodisarm { sp := altStackBase, size := BitVec.ofNat 64 altStackSize, ssFlags := 0#32 }) = false by decide,
          Bool.false_eq_true]
        rfl
      · simp [ms1, MtState.setThread, MtState.invalidateOtherMonitors, ht]

/-- 13f (D2.A). `MtExitThreadStep` on a non-last thread whose `clearChildTid` lies on a read-only
    shared page traps fail-closed with `.Exception "unmodeled shared futex on non-writable memory"`
    instead of silently skipping `FUTEX_WAKE`. -/
theorem exit_thread_readonly_clear_child_tid_traps_shared_futex :
    let roPerm : Perm := { r := true, w := false, x := false }
    let roMem : Memory := Mem.mapFresh (Mem.empty : Memory) 0x500000#64 0x1000 roPerm
    let ctid : BitVec 64 := 0x500000#64
    let ts1 : ThreadState := {
      regs := (RegFile.empty.write 8#5 SYS_EXIT).write 0#5 0#64
      pc := handlerPc
      clearChildTid := some ctid
    }
    let ts2 : ThreadState := {
      pc := 0x400100#64
      status := .Running
      futexWait := some ctid
      futexPrivate := false
    }
    let ms0 : MtState := {
      shared := { mem := roMem }
      threads := fun t => if t == 1 then some ts1 else if t == 2 then some ts2 else none
    }
    (∃ ms', MtExitThreadStep ms0 1 ts1 ms' ∧
      ms'.shared.groupExit = some (.Exception "unmodeled shared futex on non-writable memory") ∧
      (ms'.threads 1).map (·.status) =
        some (.Exception "unmodeled shared futex on non-writable memory")) ∧
    (∀ ms', MtExitThreadStep ms0 1 ts1 ms' →
      ms'.shared.groupExit = some (.Exception "unmodeled shared futex on non-writable memory") ∧
      (ms'.threads 1).map (·.status) =
        some (.Exception "unmodeled shared futex on non-writable memory")) := by
  intro roPerm roMem ctid ts1 ts2 ms0
  have hnotLast : ¬ ms0.noOtherLiveThreads 1 := by
    intro hno
    exact hno 2 ts2 (by decide) (by simp [ms0]) rfl
  have hvw : validUserWrite4Addr roMem ctid = false := by decide
  have hpw : partialUserWrite4Addr roMem ctid = false := by decide
  have hfk : futexKeyCheck USER_VA_LIMIT roMem ctid false false =
      .trap "unmodeled shared futex on non-writable memory" := by decide
  refine ⟨?_, ?_⟩
  · let ts1' : ThreadState :=
      { ts1 with
        status := .Exception "unmodeled shared futex on non-writable memory"
        exclMon := none
        futexWait := none
        sve := ts1.sve }
    let ms' : MtState := {
      ms0 with
      shared := { ms0.shared with
        groupExit := some (.Exception "unmodeled shared futex on non-writable memory") }
      threads := fun t => if t == 1 then some ts1' else ms0.threads t
    }
    refine ⟨ms', ?_, rfl, by simp [ms', ts1']⟩
    unfold MtExitThreadStep
    refine ⟨false, ts1.sve, rfl, rfl, ⟨(fun h => by cases h), (fun h => absurd h hnotLast)⟩, ?_⟩
    simp only [ms0, ts1, hvw, hpw, hfk, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro ms' h
    unfold MtExitThreadStep at h
    rcases h with ⟨isLast, sve', _, _, hlast, hbody⟩
    have hisFalse : isLast = false := by
      cases isLast with
      | false => rfl
      | true => exact absurd (hlast.mp rfl) hnotLast
    subst hisFalse
    simp only [ms0, ts1, hvw, hpw, hfk, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hbody
    rw [hbody]
    exact ⟨rfl, by simp⟩

end Arm64.Testing.Regression.MtSignal
