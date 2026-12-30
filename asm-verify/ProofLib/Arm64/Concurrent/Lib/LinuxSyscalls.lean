/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Core.MtCoreBridge
public import ProofLib.Core.SyscallArch
public import ProofLib.Arm64.Core.ModelSyscalls
public import ProofLib.Core.ModelVmProtectCore
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Arm64.Core.Model
import ProofLib.Core.ModelVmSyscallsCore
import ProofLib.Core.ModelVmMadviseCore
import ProofLib.Core.ModelBasicSyscallsCore
import Iris.BI.DerivedLaws

/-!
# Multi-Threaded Delegated Linux Syscalls, `MRS TPIDR_EL0`, & Full ELF State Extraction

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Exports**:
  1. `isDelegatedMtSyscallNr`, `wpOneStep_linuxSyscallStep`: generic bridge lifting any
     mapped-permission-preserving `LinuxSyscallStep` over `arm64SyscallEnv` into
     `wpOneStepModeStop .tot`.
  2. Concrete delegated syscall rules:
     - `wpOneStep_mmap_anon_rw_zero`, `wpOneStep_mmap_anon_rw_zero_vma`, `wpOneStep_mmap_anon_rw`,
       `wpOneStep_mmap_anon_protNoneZero`, `wpOneStep_mmap_anon_protNoneZero_vma`,
       `wpOneStep_mmap_fixedNoreplace_protNoneZero`, `wpOneStep_mmap_fixedNoreplace_protNoneZero_vma`,
       `wpOneStep_mmap_fixedNoreplace_eexist`, `wpOneStep_mmap_fixedNoreplace_overlap_reject`
       (minting exclusive Slot-2 `mtMappedPageRange (ret.toNat / 4096) (size / 4096)`),
     - `wpOneStep_mprotect_protNoneZero_to_zero`, `wpStop_mprotect_protNoneZero_to_zero`,
     - `wpOneStep_munmap`, `wpOneStep_munmap_vma` (consuming exclusive Slot-2
       `mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096)`),
     - `wpOneStep_madvise_dontneed_raw`, `wpOneStep_madvise_dontneed`,
       `wpOneStep_madvise_dontneed_uninit`, `wpOneStep_madvise_dontneed_zero`,
       `wpStop_madvise_dontneed_raw`, `wpStop_madvise_dontneed`,
       `wpOneStep_madvise_dontneed_locked_raw`, `wpOneStep_madvise_dontneed_locked`,
       `wpOneStep_madvise_dontneed_locked_uninit`, `wpOneStep_madvise_dontneed_locked_zero`,
       `wpOneStep_madvise_dontneed_locked_protNone`, `wpOneStep_madvise_dontneed_locked_protNoneZero`,
       `wpOneStep_madvise_noop`, `wpOneStep_madvise_noop_zero`,
       `wpStop_madvise_dontneed_locked_raw`, `wpStop_madvise_dontneed_locked`,
       `wpStop_madvise_dontneed_locked_protNoneZero`, `wpStop_madvise_noop`,
     - `wpOneStep_prctl_set_vma_anon_name_clear`, `wpOneStep_prctl_set_vma_anon_name_set`,
       `wpStop_prctl_set_vma_anon_name_clear`, `wpStop_prctl_set_vma_anon_name_set`,
     - `wpOneStep_read_stdin_uninit`, `wpOneStep_read_stdin_ptsTo`, `wpOneStep_write_stdout`,
       `wpOneStep_write_stderr`.
  3. `wpOneStep_mrs_tpidr`: read-only `MRS rt, TPIDR_EL0` step rule (any `dq`, no `exclMonAt`).
  4. `fullStateFragAtConc_extract_full`, `loadState_fullStateFragAtConc_extract_full`: lossless
     initial ELF state extractors retaining `fragStdin`, `fragFdOwn 1/2`, `fragBrk`, `fragPhysMem`,
     `fragFdCredit`, `fragVaSlotsAt`, and `fragSigActions`.
-/

set_option autoImplicit false

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep AtomSep.MtIris
open Iris Iris.ORA Iris.UORA Iris.BI

/-! ## 0. Private BI & `applyThreadSingle` Helpers -/

private theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q; congr 1; funext n x; exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩

private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := h ▸ .rfl

private theorem bupd_sep_combine {Extra : Nat → Iris.GFunctor} {P1 P2 Q1 Q2 : MtIPropFor Extra}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : iprop(P1 ∗ P2) ⊢ |==> iprop(Q1 ∗ Q2) :=
  (sep_mono h1 h2).trans (bupd_frame_right.trans ((bupd_mono bupd_frame_left).trans bupd_trans))

private theorem sep_pure_elim_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  sep_and.trans (pure_elim_left h)

private theorem sep_pure_intro_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : φ) (hPQ : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  emp_sep.mpr.trans (sep_mono (pure_intro hφ) hPQ)

private theorem pure_elim_keep {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : P ⊢ ⌜φ⌝) (h : φ → P ⊢ Q) : P ⊢ Q :=
  (and_intro hφ .rfl).trans (pure_elim_left h)

private theorem sharedLinuxOnly_op {a b : LinuxMemFrag}
    (ha : SharedLinuxOnly a) (hb : SharedLinuxOnly b) : SharedLinuxOnly (a • b) :=
  ⟨by change a.os.sigAltStack • b.os.sigAltStack = none; rw [ha.1, hb.1]; rfl,
   by change a.os.sigMask • b.os.sigMask = none; rw [ha.2.1, hb.2.1]; rfl,
   by change a.os.sigPending • b.os.sigPending = none; rw [ha.2.2, hb.2.2]; rfl⟩

private theorem mtSigStateInv_applyThreadSingle_of_core {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hsig : MtSigStateInv ms) (hsig' : SigStateInvCore s'.os) :
    MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  refine ⟨hsig'.2.2, fun t ts' hts' => ?_⟩
  by_cases hteq : t = tid
  · subst hteq
    rw [GhostMtState.threads_applyThreadSingle_self] at hts'
    cases hts'; exact ⟨hsig'.1, hsig'.2.1⟩
  · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ hteq] at hts'
    cases invOthers
    · simp only [Bool.false_eq_true, ↓reduceIte] at hts'; exact hsig.2 t ts' hts'
    · simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
      obtain ⟨ts0, hts0, rfl⟩ := hts'
      simpa [ThreadState.invalidateExclMonIfChanged] using hsig.2 t ts0 hts0

private theorem close_applyThreadSingle_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {ms : GhostMtState} {tid os : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool} {tr : List Arm64.Effect} {pc' : BitVec 64}
    {P Res Q : MtIPropFor Extra}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running)
    (haw : ts.futexWait = none) (hrun' : s'.status = .Running) (hpc' : s'.pc = pc')
    (hupd : P ⊢ |==> iprop(ownMtStateAuth (Extra := Extra)
                              (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                           ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗ Res))
    (hpost : Res ⊢ Q) :
    iprop(P ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
          blockedRegsPoolU ms (ms.nextTid - 1)) ⊢
      |==> (∃ ms' : GhostMtState,
        iprop(⌜ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers ∧
               GhostMtStepRel ms ms' tid⌝ ∗
              MtStateInterpStop prog stop ms'
                (tr ++ mtStepEffects prog ms.ms os
                  (ms.ms.applyThreadSingle os ts s' newMon invOthers)) ∗
              (⌜threadNextU ms' tid = .runnable pc'⌝ ∗ Q) ∗
              wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
              (if ms'.nextTid > ms.nextTid
               then threadContU .tot W ms' ms.nextTid ⊤
               else iprop(emp)))) := by
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hms_eq : ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers :=
    ms_applyThreadSingle_of_lthreads hl
  have hstep_rel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers
  have hite : (if ms'.nextTid > ms.nextTid then threadContU .tot W ms' ms.nextTid ⊤ else iprop(emp)) =
      iprop(emp) := by have hne : ¬ ms'.nextTid > ms.nextTid := Nat.lt_irrefl _; simp [hne]
  refine (sep_mono hupd .rfl).trans (bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans))
  have htr : iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ erasedTrace) ⊢
      |==> iprop(∃ rem' : Nat, ownTraceChanAuth
        (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem') :=
    sep_exists_right.mp.trans (exists_elim fun rem =>
      (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
        (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem).trans (bupd_mono sep_elim_left))
  have hsi_upd :
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗ ownExclMonAuth ms' ∗ Res) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1)) ⊢
      |==> iprop(MtStateInterpStop prog stop ms'
                   (tr ++ mtStepEffects prog ms.ms os
                     (ms.ms.applyThreadSingle os ts s' newMon invOthers)) ∗
                 wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗ Res) := by
    refine (entails_of_eq (by ac_rfl) : _ ⊢
      iprop(((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ erasedTrace) ∗
            (ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms' ∗ Res))).trans ?_
    refine (sep_mono htr .rfl).trans (bupd_frame_right.trans (bupd_mono ?_))
    refine sep_exists_right.mp.trans (exists_elim fun rem' => ?_)
    refine (entails_of_eq (by ac_rfl) : _ ⊢
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' newMon invOthers)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms') ∗ Res)).trans ?_
    exact (sep_mono (sep_emp.mpr.trans (sep_mono
      (mtStateInterpStop_applyThreadSingle_running (prog := prog) (stop := stop)
        (newMon := newMon) (invOthers := invOthers)
        (tr' := tr ++ mtStepEffects prog ms.ms os
          (ms.ms.applyThreadSingle os ts s' newMon invOthers))
        (rem' := rem') hwf hge hts hrun haw hrun')
      (wokenRegsPoolU_applyThreadSingle (ms := ms) (tid := tid) (ts := ts) (s' := s')
        (newMon := newMon) (invOthers := invOthers)))) .rfl).trans (entails_of_eq (by ac_rfl))
  refine hsi_upd.trans (bupd_mono (Entails.trans ?_ (exists_intro ms')))
  rw [threadNextU_applyThreadSingle_running hge hrun', hpc', hite]
  exact sep_pure_intro_l ⟨hms_eq, hstep_rel⟩
    ((sep_mono .rfl (sep_mono .rfl (sep_pure_intro_l rfl hpost))).trans
      ((entails_of_eq (by ac_rfl)).trans (sep_mono .rfl (sep_mono .rfl sep_emp.mpr))))

/-! ## 1. Generic Delegated Linux Syscall Bridge -/

/-- Decidable check that a Linux AArch64 syscall number takes the delegated non-threading branch of
    `MtSvcStep` under `prog.threading = .multiThread`. -/
@[expose] public def isDelegatedMtSyscallNr (nr : BitVec 64) : Bool :=
  nr != SYS_CLONE && nr != SYS_EXIT && nr != SYS_EXIT_GROUP &&
  nr != SYS_GETTID && nr != SYS_SET_TID_ADDRESS && nr != SYS_FUTEX &&
  nr != SYS_TKILL && nr != SYS_TGKILL && nr != SYS_RT_SIGPROCMASK &&
  nr != SYS_RT_SIGRETURN && nr != SYS_RT_SIGACTION

private theorem mtSvcStep_delegated_iff {prog : Arm64.Program} {ms ms' : MtState}
    {tid : Tid} {ts : ThreadState}
    (hthreads : prog.threading = .multiThread)
    (hdeleg : isDelegatedMtSyscallNr ((ms.toThreadSingle ts).readReg64 .x8) = true)
    (hmono : ms.shared.monoNs = none) :
    MtSvcStep prog ms tid ts ms' ↔
      ∃ s', evalSvcRel prog.svc (ms.toThreadSingle ts) s' ∧
        ms' = ms.applyThreadSingle tid ts s' none true := by
  unfold MtSvcStep; rw [hthreads]
  dsimp only [isDelegatedMtSyscallNr] at hdeleg
  simp only [Bool.and_eq_true, bne_iff_ne] at hdeleg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hdeleg
  simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
    beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4,
    beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h6,
    beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h8,
    beq_eq_false_iff_ne.mpr h9, beq_eq_false_iff_ne.mpr h10, beq_eq_false_iff_ne.mpr h11,
    hmono, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem mem_perm_ite_eq {c : Bool} {r1 r2 : SyscallResult} {m : Memory} {a : BitVec 64}
    (h1 : r1.mem.perm a = m.perm a) (h2 : r2.mem.perm a = m.perm a) :
    (if c then r1 else r2).mem.perm a = m.perm a := by
  cases c <;> assumption

private theorem mem_ite_eq {c : Bool} {r1 r2 : SyscallResult} {m : Memory}
    (h1 : r1.mem = m) (h2 : r2.mem = m) :
    (if c then r1 else r2).mem = m := by
  cases c <;> assumption

private theorem mem_except_eq {x : Except SyscallResult Nat} {f : Nat → SyscallResult} {m : Memory}
    (herr : ∀ r, x = .error r → r.mem = m) (hok : ∀ n, (f n).mem = m) :
    (match x with | .error r => r | .ok n => f n).mem = m := by
  cases x with
  | error r => exact herr r rfl
  | ok n => exact hok n

private theorem execEventfdRead_perm (abi : SyscallAbi) (buf count fd : BitVec 64)
    (desc : FdEntry) (efd : EventfdDesc) (mem : Memory) (os : LinuxOsState) (a : BitVec 64) :
    (AsmCore.execEventfdRead abi buf count fd desc efd mem os).mem.perm a = mem.perm a := by
  unfold AsmCore.execEventfdRead
  dsimp only
  repeat (any_goals first
    | rfl
    | exact AtomSep.perm_writeBytes_core _ _ _ _
    | apply mem_perm_ite_eq)

private theorem execRead_perm (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory)
    (os : LinuxOsState) (a : BitVec 64) :
    (AsmCore.execRead abi args mem os).mem.perm a = mem.perm a := by
  unfold AsmCore.execRead
  dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => rfl
  | trap _ => rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩
    repeat (any_goals first
      | rfl
      | exact AtomSep.perm_writeBytes_core _ _ _ _
      | apply mem_perm_ite_eq)
    · cases desc.kind <;> first | rfl | exact execEventfdRead_perm _ _ _ _ _ _ _ _ _
    · cases os.fs.stdinQueue with
      | nil => apply mem_perm_ite_eq <;> rfl
      | cons _ _ =>
        apply mem_perm_ite_eq
        · exact AtomSep.perm_writeBytes_core _ _ _ _
        · apply mem_perm_ite_eq <;> rfl

private theorem execReadRel_perm (abi : SyscallAbi) (args : SyscallArgs) (m : Memory)
    (os : LinuxOsState) (P : SyscallResult → Prop)
    (h : AsmCore.execReadRel abi args m os P) :
    AsmCore.execReadRel abi args m os
      (fun res => P res ∧ ∀ a, (m.perm a).mapped = true → (res.mem.perm a).mapped = true) := by
  unfold AsmCore.execReadRel at h ⊢
  revert h
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => exact fun h => ⟨h, fun a ha => by rw [execRead_perm]; exact ha⟩
  | trap _ => exact fun h => ⟨h, fun a ha => by rw [execRead_perm]; exact ha⟩
  | ok p =>
    rcases p with ⟨fd, desc⟩
    dsimp only
    by_cases hdev : (desc.kind == .devUrandom) = true
    · simp only [hdev, ↓reduceIte]
      unfold AsmCore.execDevUrandomReadRel
      dsimp only
      split
      · exact fun h => ⟨h, fun _ ha => ha⟩
      · split
        · exact fun h => ⟨h, fun _ ha => ha⟩
        · split
          · exact fun h => ⟨h, fun _ ha => ha⟩
          · split
            · exact fun h => ⟨h, fun _ ha => ha⟩
            · split
              · split <;> exact fun h => ⟨h, fun _ ha => ha⟩
              · rintro ⟨bs, hlen, hP⟩
                exact ⟨bs, hlen, hP, fun a ha => by
                  dsimp only [SyscallResult.retVal]; rw [AtomSep.perm_writeBytes_core]; exact ha⟩
    · simp only [hdev]
      exact fun h => ⟨h, fun a ha => by rw [execRead_perm]; exact ha⟩

private theorem fsizeExceededResult_mem (mem : Memory) (os : LinuxOsState) :
    (AsmCore.fsizeExceededResult mem os).mem = mem := by
  unfold AsmCore.fsizeExceededResult
  dsimp only
  apply mem_ite_eq
  · rfl
  · apply mem_ite_eq <;> rfl

private theorem except_ite_error {c : Bool} {r e : SyscallResult} {n : Nat}
    (h : (if c then Except.error e else Except.ok n) = Except.error r) : r = e := by
  cases c
  · cases h
  · cases h; rfl

private theorem execEventfdWrite_mem (abi : SyscallAbi) (buf count fd : BitVec 64)
    (desc : FdEntry) (efd : EventfdDesc) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execEventfdWrite abi buf count fd desc efd mem os).mem = mem := by
  unfold AsmCore.execEventfdWrite
  dsimp only
  repeat (any_goals first | rfl | apply mem_ite_eq)

private theorem execWrite_mem (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory)
    (os : LinuxOsState) :
    (AsmCore.execWrite abi args mem os).mem = mem := by
  unfold AsmCore.execWrite AsmCore.execWriteCommon
  dsimp only
  apply mem_ite_eq
  · rfl
  · cases os.fs.lookupFdSlot (args.a0.truncate 32) with
    | errno _ => rfl
    | trap _ => rfl
    | ok p =>
      rcases p with ⟨fd32, slot, ofd⟩
      repeat (any_goals first | rfl | apply mem_ite_eq)
      · cases os.fs.stdioKindOfSlot fd32 slot ofd <;>
          repeat (any_goals first | rfl | apply mem_ite_eq)
      · cases os.fs.stdioOutputStream? fd32 slot <;>
          repeat (any_goals first | rfl | apply mem_ite_eq)
      · cases (FdEntry.ofSlotOfd slot ofd).kind <;>
          repeat (any_goals first | rfl | apply mem_ite_eq | exact execEventfdWrite_mem _ _ _ _ _ _ _ _)
      · apply mem_except_eq
        · intro r hr
          cases hrl : os.rlimits.rlimFsize with
          | none => rw [hrl] at hr; cases hr
          | some lim =>
            rw [hrl] at hr
            rw [except_ite_error hr]
            exact fsizeExceededResult_mem _ _
        · intro count''
          repeat (any_goals first | rfl | apply mem_ite_eq)

private theorem execMadvise_perm (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory)
    (os : LinuxOsState) (a : BitVec 64) :
    (AsmCore.execMadvise abi args mem os).mem.perm a = mem.perm a := by
  unfold AsmCore.execMadvise
  dsimp only
  repeat (any_goals first
    | rfl
    | exact LinuxMem.zeroNonFrozen_perm _ _ _ _
    | exact LinuxMem.madvFreeNonFrozen_perm _ _ _ _
    | apply mem_perm_ite_eq)

private theorem execMadviseRel_perm_dontneed (abi : SyscallAbi) {args : SyscallArgs}
    (hadv : args.a2 = MADV_DONTNEED) (m : Memory) (os : LinuxOsState) (P : SyscallResult → Prop)
    (h : AsmCore.execMadviseRel abi args m os P) :
    AsmCore.execMadviseRel abi args m os
      (fun res => P res ∧ ∀ a, (m.perm a).mapped = true → (res.mem.perm a).mapped = true) := by
  unfold AsmCore.execMadviseRel at h ⊢
  rw [hadv] at h ⊢
  have hcond :
      (((MADV_DONTNEED.truncate 32).signExtend 64 == MADV_MERGEABLE) ||
       ((MADV_DONTNEED.truncate 32).signExtend 64 == MADV_UNMERGEABLE) ||
       ((MADV_DONTNEED.truncate 32).signExtend 64 == MADV_POPULATE_READ) ||
       ((MADV_DONTNEED.truncate 32).signExtend 64 == MADV_POPULATE_WRITE) ||
       ((MADV_DONTNEED.truncate 32).signExtend 64 == MADV_COLLAPSE)) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
  exact ⟨h, fun a ha => by rw [execMadvise_perm]; exact ha⟩

private theorem sharedLinuxOnly_of_rawMunmapRegionCore {f : LinuxMemFrag} {addr : BitVec 64}
    {size refund : Nat} (h : RawMunmapRegionCore f addr size refund) : SharedLinuxOnly f := by
  have hos : f.os = {} := rawMunmapRegionCore_os h
  exact ⟨by rw [hos], by rw [hos], by rw [hos]⟩

private theorem execMmapRel_anon_iff_mt (env : LinuxSyscallEnv) {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {P : SyscallResult → Prop}
    (hlen_pos : 0 < args.a1.toNat)
    (hlen_le : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE)
    (hprot : args.a2 = MMAP_PROT_RW ∨ args.a2 = MMAP_PROT_NONE)
    (hflags : args.a3 = MMAP_FLAGS_PRIVATE_ANON ∨ args.a3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : args.a5 = 0#64) :
    let size := AsmCore.pageAlignUp args.a1.toNat
    AsmCore.execMmapRel env.abi args m os P ↔
      ((∃ base, ValidMmapAddr env.cfg.vaLimit m base size ∧
          P (execMmapAt m os base size args.a2)) ∨
       ((¬ ∃ base, ValidMmapAddr env.cfg.vaLimit m base size) ∧
          P (SyscallResult.oom m os))) := by
  intro size
  unfold AsmCore.execMmapRel
  rw [env.vaLimit_eq, hoff0]
  have hp_bad : (args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_NONE &&
      args.a2 != MMAP_PROT_READ) = false := by
    rcases hprot with hp | hp <;> (rw [hp]; decide)
  have hfl_sup : mmapFlagsSupported args.a3 = true := by
    rcases hflags with hf | hf <;> (rw [hf]; decide)
  have hfl_fnr : (args.a3 &&& MAP_FIXED_NOREPLACE != 0#64) = false := by
    rcases hflags with hf | hf <;> (rw [hf]; decide)
  have hfl_fix : (args.a3 &&& MAP_FIXED != 0#64) = false := by
    rcases hflags with hf | hf <;> (rw [hf]; decide)
  have hlen_beq : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [hp_bad, hfl_sup, hfl_fnr, hfl_fix, hlen_beq, decide_eq_true hlen_le,
    bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, size]

section StepRules
variable {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
  {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
  {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {r : ExclRes}

/-- Internal bridge lifting any architecture-neutral normal-returning `LinuxSyscallStep` over
    `arm64SyscallEnv` into `wpOneStepModeStop .tot`, passing `MachineRegs.ofState s = rb` to
    `hdisp` so handlers like `Arm64.execMprotect` can inspect argument registers. -/
private theorem wpOneStep_linuxSyscallStep_regs {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {fPre : LinuxMemFrag} {postCore : BitVec 64 → LinuxMemFrag → Prop}
    (hthreads : prog.threading = .multiThread) (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr) (hdeleg : isDelegatedMtSyscallNr nr = true)
    (hsharedPre : SharedLinuxOnly fPre)
    (hsharedPost : ∀ ret fPost, postCore ret fPost → SharedLinuxOnly fPost)
    (hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)))
    (hstep : LinuxSyscallStep arm64SyscallEnv h (arm64ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) postCore)
    (hcodePost : ∀ ret fPost, postCore ret fPost →
      ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux fPre)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ (ret : BitVec 64) (fPost : LinuxMemFrag),
          iprop(⌜tn = .runnable (pc + 4#64) ∧ postCore ret fPost⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (ofLinux fPost)) ∗ exclMonAt tid none)) := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_valid ms)))
    fun ⟨hva, hsig⟩ => ?_
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)))
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  refine pure_elim_keep ((sep_mono sep_elim_left sep_elim_left).trans (sep_comm.mp.trans
    (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hpc halign decode_svc0WordU))) fun hfetch' => ?_
  have hagree :
      iprop((codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
             ownMtFrag (atTid mainTid (ofLinux fPre)) ∗ exclMonAt tid r ∗ erasedTrace) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
            ownExclMonAuth ms) ⊢
      ⌜MtMachineRelProp ms (atTid tid (fragRegs rb • ofLinux fPre))⌝ := by
    have hjoin : iprop(regsOwnAt (Extra := Extra) tid rb ∗ ownMtFrag (atTid mainTid (ofLinux fPre))) ⊢
        ownMtFrag (atTid tid (fragRegs rb • ofLinux fPre)) := by
      rw [regsOwnAt_eq, ← atTid_ofLinux_shared tid mainTid fPre hsharedPre, ← ownMtFrag_op, ← atTid_op]
    exact ((sep_mono (sep_elim_right.trans (sep_assoc.mpr.trans (sep_elim_left.trans hjoin)))
      sep_elim_left).trans (sep_comm.mp.trans (ownMtStateAuth_frag_agree ms _))).trans
      (pure_mono fun ⟨_, _, hm⟩ => hm)
  refine pure_elim_keep hagree fun hmr_pre => ?_
  let s := ms.toThreadSingle ts
  have hmr_s : MachineRelProp s (fragRegs rb • ofLinux fPre) := by
    simpa only [projectTid_atTid] using ((mtMachineRelProp_threadSingle_iff hts _).mp hmr_pre).2.1
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hmr_s
  have hx8 : s.readReg64 .x8 = nr := readReg64_x8 hrb ▸ hnr
  have hlin_pre : LinuxMemRel arm64VaSlotConfig s.mem s.os fPre := by
    have h2 := ((machineRelProp_iff_linux s (fragRegs rb • ofLinux fPre)).mp hmr_s).2.2.2.2
    simpa only [toLinux_op, toLinux_fragRegs, toLinux_ofLinux, LinuxMemFrag.empty_op] using h2
  have hdeleg_s : isDelegatedMtSyscallNr (s.readReg64 .x8) = true := hx8 ▸ hdeleg
  obtain ⟨⟨rTot, hrTot⟩, hsafety⟩ :=
    hstep s.mem s.os hva (mtSigStateInv_toThreadSingle hsig hts) hlin_pre
  have htot : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw := by
    have hsvc_tot : prog.svc s (Arm64.applySyscallResult s rTot) := by
      rw [hdisp s _ hrb, arm64Args_eq_of_regs hrb]; exact hrTot _ rfl
    exact ⟨_, MtStep.exec_svc hge hos_ms hrun haw hfetch' hmov
      ((mtSvcStep_delegated_iff hthreads hdeleg_s (mtStateWfU_monoNs hwf)).mpr
        ⟨_, ⟨Arm64.applySyscallResult s rTot, s.sve, hsvc_tot, rfl, hmov, rfl⟩, rfl⟩)⟩
  refine sep_pure_intro_l htot (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans
    (sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨s', ⟨sRaw, sve', hsRaw, _, hmov', hs'_eq⟩, hms'_eq⟩ :=
    (mtSvcStep_delegated_iff hthreads hdeleg_s (mtStateWfU_monoNs hwf)).mp (mtStep_svc_inv hos_ms haw hfetch' hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  have hh := (hdisp s sRaw hrb).mp hsRaw; rw [arm64Args_eq_of_regs hrb] at hh
  obtain ⟨res, hsRaw_eq, hf, hout⟩ := hsafety _ hh
  rcases hout with ⟨_, _, hF⟩ | ⟨_, hF⟩ | ⟨hrun_r, hwr_r, hadv_r, hva', hsig', fPost, hupd, hpost_r⟩
  · exact False.elim hF
  · exact False.elim hF
  · have hs'_simp : s' = { sRaw with exclMon := none, sve := sve' } := by
      rw [hs'_eq, wrapSvcState_eq_of_keepsFrozen (by rw [hsRaw_eq]; exact hf) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; intro _ _ h; exact h) (by rw [hsRaw_eq])]
    have hrun' : s'.status = .Running := by
      rw [hs'_simp, hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hrun_r]; exact hrun
    have hpc' : s'.pc = pc + 4#64 := by
      rw [hs'_simp, hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hadv_r]
      exact congrArg (· + 4#64) hpc
    have hmem' : s'.mem = res.mem := by rw [hs'_simp, hsRaw_eq]
    have hos' : s'.os = res.os := by rw [hs'_simp, hsRaw_eq]
    have htp' : s'.tpidrEl0 = s.tpidrEl0 := by rw [hs'_simp, hsRaw_eq]
    have hdit' : s'.dit = ts.dit := by rw [hs'_simp, hsRaw_eq]; rfl
    have hef' : s'.exclFails = s.exclFails := by rw [hs'_simp, hsRaw_eq]
    have hfpcr' : s'.fpcr = ts.fpcr := by rw [hs'_simp, hsRaw_eq]; rfl
    have hmov_s' : s'.sve.pendingMovprfx = none := by rw [hs'_simp]; exact hmov'
    have hzva' : s'.zvaGranule = ms.shared.zvaGranule := by rw [hs'_simp, hsRaw_eq]; rfl
    have hcache' : s'.cacheLine = ms.shared.cacheLine := by rw [hs'_simp, hsRaw_eq]; rfl
    have hcpu' : s'.cpu = ms.shared.cpu := by rw [hs'_simp, hsRaw_eq]; rfl
    have hic' : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank := by
      rw [hs'_simp, hsRaw_eq]; intro _; exact Nat.le_refl _
    have hregs' : MachineRegs.ofState s' = { rb with x0 := res.ret } := by
      have h1 : MachineRegs.ofState s' = MachineRegs.ofState (s.writeReg64 Reg.x0 res.ret) := by
        rw [hs'_simp, hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hwr_r]; rfl
      rw [h1, MachineRegs.ofState_writeReg64, hrb]; rfl
    have hauth_upd :
        iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
              ownMtFrag (atTid mainTid (ofLinux fPre))) ⊢
        |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' none true) ∗
                   regsOwnAt tid { rb with x0 := res.ret } ∗
                   ownMtFrag (atTid mainTid (ofLinux fPost))) := by
      rw [regsOwnAt_eq, regsOwnAt_eq,
        ← atTid_ofLinux_shared tid mainTid fPre hsharedPre,
        ← atTid_ofLinux_shared tid mainTid fPost (hsharedPost res.ret fPost hpost_r),
        ← ownMtFrag_op, ← ownMtFrag_op, ← atTid_op, ← atTid_op]
      refine ownMtStateAuth_frag_update
        (hva' := by change UserVaMapped s'.mem; rw [hmem']; exact hva')
        (hsig' := mtSigStateInv_applyThreadSingle_of_core hsig (hos' ▸ hsig'))
        (hrel := fun ff _ _ hmr => ?_)
        (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
        (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit' (mtDitRel_mono_right hd))
        (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
        (hfpcr' := fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr hfpcr')
        (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h hmov_s')
        (hhw' := fun ff _ hhw =>
          mtHwMonRel_conc_preserved_swap (ms := ms)
            (ms' := ms.applyThreadSingle tid ts s' none true)
            (f := atTid tid (fragRegs rb • ofLinux fPre))
            (f' := atTid tid (fragRegs { rb with x0 := res.ret } • ofLinux fPost))
            (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
            (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
            rfl rfl hzva' hcache'
            (exclMonPreservedOrCleared_applyThreadSingle hts (Or.inl rfl)) hhw (hcpu := hcpu'))
      have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
      refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
      · have hs_mr := hts_mr.2.1; rw [projectTid_op, projectTid_atTid] at hs_mr
        exact machineRelProp_upd_linux hregs' htp' hef' (by rw [hmem', hos']; exact hupd)
          hic' (fun a ag hc => Or.inl (hcodePost res.ret fPost hpost_r a ag hc)) _ hs_mr
      · simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, ofLinux,
          ofLinuxCore] using hts_mr.2.2.2.2.1
      · have hhw := hts_mr.2.2.2.2.2.1
        rw [projectTid_op, projectTid_atTid] at hhw
        exact hhw
    rw [hms'_eq]
    refine ((sep_mono sep_elim_right .rfl).trans (entails_of_eq (by ac_rfl) : _ ⊢
      iprop(((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
              ownMtFrag (atTid mainTid (ofLinux fPre))) ∗
             (ownExclMonAuth ms ∗ exclMonAt tid r)) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1)))).trans ?_
    refine (close_applyThreadSingle_step (W := W) (stop := stop) (newMon := none) (invOthers := true)
      hwf hge hl hrun haw hrun' hpc'
      (Res := iprop(regsOwnAt tid { rb with x0 := res.ret } ∗
                    ownMtFrag (atTid mainTid (ofLinux fPost)) ∗ exclMonAt tid none))
      ((sep_mono hauth_upd (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s')
          (newMon := none) (r := r))).trans
        ((bupd_sep_combine .rfl .rfl).trans (bupd_mono (entails_of_eq (by ac_rfl))))) .rfl).trans
      (bupd_mono (exists_mono fun ms' => sep_mono .rfl (sep_mono .rfl (sep_mono ?_ .rfl))))
    refine Entails.trans ?_ (exists_intro res.ret)
    refine Entails.trans ?_ (exists_intro fPost)
    exact sep_pure_elim_l fun htn => sep_pure_intro_l ⟨htn, hpost_r⟩ .rfl

/-- Generic bridge lifting any architecture-neutral normal-returning, mapped-permission-preserving
    `LinuxSyscallStep` over `arm64SyscallEnv` into `wpOneStepModeStop .tot` for any multi-threaded
    `Arm64.Program` whose `nr` takes the delegated non-threading branch of `MtSvcStep`. -/
public theorem wpOneStep_linuxSyscallStep {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {fPre : LinuxMemFrag} {postCore : BitVec 64 → LinuxMemFrag → Prop}
    (hthreads : prog.threading = .multiThread) (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr) (hdeleg : isDelegatedMtSyscallNr nr = true)
    (hsharedPre : SharedLinuxOnly fPre)
    (hsharedPost : ∀ ret fPost, postCore ret fPost → SharedLinuxOnly fPost)
    (hdisp : ∀ s sRaw : Arm64.State, s.readReg64 .x8 = nr →
      (prog.svc s sRaw ↔
        h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)))
    (_hperm : ∀ (m : Memory) (os : LinuxOsState) (P : SyscallResult → Prop),
      h Arm64.arm64Abi (arm64ArgsOfRegs rb) m os P →
      h Arm64.arm64Abi (arm64ArgsOfRegs rb) m os
        (fun res => P res ∧ ∀ a, (m.perm a).mapped = true → (res.mem.perm a).mapped = true))
    (hstep : LinuxSyscallStep arm64SyscallEnv h (arm64ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) postCore)
    (hcodePost : ∀ ret fPost, postCore ret fPost →
      ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro _ _ h _ _ hc
      repeat (first | (rcases h with ⟨_, h⟩) | (rcases h with (h | h)))
      all_goals
        subst_vars
        try exact hc
        try simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
          LinuxMemFrag.fragProtNone, LinuxMemFrag.fragProtNoneZero, LinuxMemFrag.fragLazyFree,
          LinuxMemFrag.fragAnonRange, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragBrk, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragSigActions, LinuxMemFrag.fragSigAltStack,
          LinuxMemFrag.fragSigMask, LinuxMemFrag.fragSigPending, LinuxMemFrag.fragFdOwn,
          LinuxMemFrag.fragFdCredit, LinuxMemFrag.fragStdin, LinuxMemFrag.fragStdout,
          LinuxMemFrag.fragStderr, LinuxMemFrag.fragFsEntries, LinuxMemFrag.fragFsTree,
          LinuxMemFrag.fragChannelTrace, LinuxMemFrag.fragBrkUnmapped,
          LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragStrictMode]) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux fPre)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ (ret : BitVec 64) (fPost : LinuxMemFrag),
          iprop(⌜tn = .runnable (pc + 4#64) ∧ postCore ret fPost⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (ofLinux fPost)) ∗ exclMonAt tid none)) :=
  wpOneStep_linuxSyscallStep_regs hthreads halign hnr hdeleg hsharedPre hsharedPost
    (fun s sRaw hrb => hdisp s sRaw (readReg64_x8 hrb ▸ hnr)) hstep hcodePost

/-! ## 2. Concrete Delegated Syscall Rules -/

private theorem wpOneStep_det_std {nr : BitVec 64} {h : AsmCore.SyscallHandler}
    {hnd : Arm64.State → Arm64.State} {fPre fPost : LinuxMemFrag} {retVal : BitVec 64}
    {Pre Post : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = nr) (hdeleg : isDelegatedMtSyscallNr nr = true)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, SvcRel.ofFn hnd))
    (heq : ∀ s : Arm64.State,
      hnd s = Arm64.applySyscallResult s (h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os))
    (hperm : ∀ (m : Memory) (os : LinuxOsState) (a : BitVec 64),
      (m.perm a).mapped = true → ((h Arm64.arm64Abi (arm64ArgsOfRegs rb) m os).mem.perm a).mapped = true)
    (hshPre : SharedLinuxOnly fPre) (hshPost : SharedLinuxOnly fPost)
    (hstep : LinuxSyscallStep arm64SyscallEnv (SyscallHandlerRel.ofFn h) (arm64ArgsOfRegs rb)
      fPre (fun _ => False) (fun _ _ => False) (fun ret f => ret = retVal ∧ f = fPost))
    (hpre : Pre ⊢ ownMtFrag (atTid mainTid (ofLinux fPre)))
    (hpost : ownMtFrag (atTid mainTid (ofLinux fPost)) ⊢ Post)
    (hcodePost : ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro a ag hc
      simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
        LinuxMemFrag.fragAnonRange, LinuxMemFrag.fragStdin, LinuxMemFrag.fragStdout,
        LinuxMemFrag.fragStderr]
      try cases hc) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ Pre ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := retVal } ∗ Post ∗ exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, s.readReg64 .x8 = nr →
      (prog.svc s sRaw ↔
        AsmCore.SyscallHandlerRel.ofFn h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hx8 => by
    rw [hsvc, syscall_standard_of_find hx8 hfind]; change sRaw = hnd s ↔ _; rw [heq s]; rfl
  have hwp := wpOneStep_linuxSyscallStep (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := nr) (rb := rb) (r := r)
    hthreads halign hnr hdeleg hshPre (fun _ _ ⟨_, hf⟩ => hf ▸ hshPost) hdisp
    (fun m os _ hP => ⟨hP, hperm m os⟩) hstep
    (fun _ _ ⟨_, hf⟩ a ag hc => hcodePost a ag (hf ▸ hc))
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact sep_pure_intro_l htn (sep_mono .rfl (sep_mono hpost .rfl))))

private theorem wpOneStep_det_std2 {nr : BitVec 64} {h : AsmCore.SyscallHandler}
    {hnd : Arm64.State → Arm64.State} {fPre fPost : LinuxMemFrag} {retVal : BitVec 64}
    {A B C D : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = nr) (hdeleg : isDelegatedMtSyscallNr nr = true)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, SvcRel.ofFn hnd))
    (heq : ∀ s : Arm64.State,
      hnd s = Arm64.applySyscallResult s (h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os))
    (hperm : ∀ (m : Memory) (os : LinuxOsState) (a : BitVec 64),
      (m.perm a).mapped = true → ((h Arm64.arm64Abi (arm64ArgsOfRegs rb) m os).mem.perm a).mapped = true)
    (hshPre : SharedLinuxOnly fPre) (hshPost : SharedLinuxOnly fPost)
    (hstep : LinuxSyscallStep arm64SyscallEnv (SyscallHandlerRel.ofFn h) (arm64ArgsOfRegs rb)
      fPre (fun _ => False) (fun _ _ => False) (fun ret f => ret = retVal ∧ f = fPost))
    (hpre : iprop(A ∗ B) ⊢ ownMtFrag (atTid mainTid (ofLinux fPre)))
    (hpost : ownMtFrag (atTid mainTid (ofLinux fPost)) ⊢ iprop(C ∗ D))
    (hcodePost : ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro a ag hc
      simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
        LinuxMemFrag.fragAnonRange, LinuxMemFrag.fragStdin, LinuxMemFrag.fragStdout,
        LinuxMemFrag.fragStderr]
      try cases hc) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ A ∗ B ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := retVal } ∗ C ∗ D ∗ exclMonAt tid none)) :=
  (entails_of_eq (by ac_rfl)).trans
    ((wpOneStep_det_std hthreads hsvc halign hnr hdeleg hfind heq hperm hshPre hshPost hstep hpre hpost hcodePost).trans
      (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => entails_of_eq (by ac_rfl)))

private theorem wpOneStep_mmap_core (g : VaGranularity) (zeroInit withVma : Bool)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat) (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragPhysMem size)) ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧ MMAP_MIN_ADDR ≤ ret.toNat ∧
                 ret.toNat % PAGE_SIZE = 0 ∧ ret.toNat + size ≤ USER_VA_LIMIT⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                (if zeroInit then ptsToBytes ret (.own 1) (List.replicate size 0#8)
                 else ownMtFrag (atTid mainTid (fragPtsToUninit ret size))) ∗
                ownMtFrag (atTid mainTid (fragAnonRange ret size)) ∗
                (if withVma then ownMtFrag (atTid mainTid (fragVmaTokenAt g ret size)) else iprop(emp)) ∗
                mtMappedPageRange (ret.toNat / 4096) (size / 4096) ∗
                exclMonAt tid none)) := by
  intro size
  let fPre : LinuxMemFrag := LinuxMemFrag.fragPhysMem size • LinuxMemFrag.fragVaSlotsAt g 2
  have hsharedPre : SharedLinuxOnly fPre := sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  have hpre_join :
      iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
            ownMtFrag (atTid mainTid (fragPhysMem size)) ∗
            ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
            ownMtFrag (atTid mainTid (ofLinux fPre)) ∗ exclMonAt tid r ∗ erasedTrace) := by
    simp only [fPre, ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, atTid_op, ownMtFrag_op]
    exact entails_of_eq (by ac_rfl)
  refine hpre_join.trans (wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_)
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_valid ms)))
    fun ⟨hva, hsig⟩ => ?_
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)))
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  refine pure_elim_keep ((sep_mono sep_elim_left sep_elim_left).trans (sep_comm.mp.trans
    (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hpc halign decode_svc0WordU))) fun hfetch' => ?_
  have hagree :
      iprop((codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
             ownMtFrag (atTid mainTid (ofLinux fPre)) ∗ exclMonAt tid r ∗ erasedTrace) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
            ownExclMonAuth ms) ⊢
      ⌜MtMachineRelProp ms (atTid tid (fragRegs rb • ofLinux fPre))⌝ := by
    have hjoin : iprop(regsOwnAt (Extra := Extra) tid rb ∗ ownMtFrag (atTid mainTid (ofLinux fPre))) ⊢
        ownMtFrag (atTid tid (fragRegs rb • ofLinux fPre)) := by
      rw [regsOwnAt_eq, ← atTid_ofLinux_shared tid mainTid fPre hsharedPre, ← ownMtFrag_op, ← atTid_op]
    exact ((sep_mono (sep_elim_right.trans (sep_assoc.mpr.trans (sep_elim_left.trans hjoin)))
      sep_elim_left).trans (sep_comm.mp.trans (ownMtStateAuth_frag_agree ms _))).trans
      (pure_mono fun ⟨_, _, hm⟩ => hm)
  refine pure_elim_keep hagree fun hmr_pre => ?_
  let s := ms.toThreadSingle ts
  have hmr_s : MachineRelProp s (fragRegs rb • ofLinux fPre) := by
    simpa only [projectTid_atTid] using ((mtMachineRelProp_threadSingle_iff hts _).mp hmr_pre).2.1
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hmr_s
  have hx8 : s.readReg64 .x8 = SYS_MMAP := readReg64_x8 hrb ▸ hnr
  have hlin_pre : LinuxMemRel arm64VaSlotConfig s.mem s.os fPre := by
    have h2 := ((machineRelProp_iff_linux s (fragRegs rb • ofLinux fPre)).mp hmr_s).2.2.2.2
    simpa only [toLinux_op, toLinux_fragRegs, toLinux_ofLinux, LinuxMemFrag.empty_op] using h2
  have hdeleg_s : isDelegatedMtSyscallNr (s.readReg64 .x8) = true := hx8 ▸ (by decide)
  have hphys_le : size ≤ s.os.physMemAvail := linuxMemRel_physBudget_le (linuxMemRel_mono_left hlin_pre)
  have hex : ∃ base, ValidMmapAddr arm64SyscallEnv.cfg.vaLimit s.mem base size :=
    vaSlotsRelCore_validMmapAddr_exists_at arm64SyscallEnv.cfg g (by decide)
      (linuxMemRel_vaSlots (linuxMemRel_mono_right hlin_pre))
      (pageAlignUp_pos hlen_pos) hsize (pageAlignUp_mod rb.x1.toNat)
  have hlen_le : rb.x1.toNat ≤ 2 ^ 64 - PAGE_SIZE :=
    Nat.le_trans (le_pageAlignUp rb.x1.toNat) (Nat.le_trans hsize (by cases g <;> decide))
  have hiff := fun P => execMmapRel_anon_iff_mt arm64SyscallEnv (args := arm64ArgsOfRegs rb)
    (m := s.mem) (os := s.os) (P := P) hlen_pos hlen_le (Or.inl hprot) hflags hoff0
  have hdisp_mmap : ∀ s0 sRaw : Arm64.State, s0.readReg64 .x8 = SYS_MMAP →
      (Syscall.standard s0 sRaw ↔
        AsmCore.execMmapRel Arm64.arm64Abi (Arm64.arm64Args s0) s0.mem s0.os
          (fun res => sRaw = Arm64.applySyscallResult s0 res)) :=
    fun _ _ h => syscall_standard_of_find h rfl
  have htot : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw := by
    obtain ⟨base0, hval0⟩ := hex
    have hsvc_tot : prog.svc s (Arm64.applySyscallResult s (execMmapAt s.mem s.os base0 size rb.x2)) := by
      rw [hsvc, hdisp_mmap s _ hx8, arm64Args_eq_of_regs hrb]
      exact (hiff _).mpr (Or.inl ⟨base0, hval0, rfl⟩)
    exact ⟨_, MtStep.exec_svc hge hos_ms hrun haw hfetch' hmov
      ((mtSvcStep_delegated_iff hthreads hdeleg_s (mtStateWfU_monoNs hwf)).mpr
        ⟨_, ⟨Arm64.applySyscallResult s (execMmapAt s.mem s.os base0 size rb.x2), s.sve, hsvc_tot, rfl, hmov, rfl⟩, rfl⟩)⟩
  refine sep_pure_intro_l htot (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans
    (sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨s', ⟨sRaw, sve', hsRaw, _, hmov', hs'_eq⟩, hms'_eq⟩ :=
    (mtSvcStep_delegated_iff hthreads hdeleg_s (mtStateWfU_monoNs hwf)).mp (mtStep_svc_inv hos_ms haw hfetch' hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  rw [hsvc, hdisp_mmap s sRaw hx8, arm64Args_eq_of_regs hrb] at hsRaw
  rcases (hiff _).mp hsRaw with ⟨base, ⟨_, hsz_mod, hmin, hpg, hlim, hcanMap⟩, hsRaw_eq⟩ | ⟨hno, _⟩
  · dsimp only [arm64ArgsOfRegs] at hsz_mod hmin hpg hlim hcanMap hsRaw_eq
    have hlim48 := arm64SyscallEnv.cfg.vaLimit_le
    have hnowrap : base.toNat + size ≤ 2 ^ 64 := by omega
    have hsig_s := mtSigStateInv_toThreadSingle hsig hts
    have hres := LinuxMem.execMmapAt_rw (mem := s.mem) (baseMem := s.mem) (os := s.os)
      (base := base) (size := size) (reclaimed := 0) (oldMapped := 0) (oldData := 0)
      hsig_s.2.2 (by omega)
    rw [hprot, hres, Nat.add_zero] at hsRaw_eq
    let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail - size)).setVmAccounting
      (s.os.totalVm + size - 0) (s.os.dataVm + size - 0)).clearStackRange base size
    let res : SyscallResult := SyscallResult.retVal (s.mem.mapZero base size) os' base
    have hf : KeepsFrozen s.mem (s.mem.mapZero base size) := by
      have hkf := LinuxMem.execMmapAt_keepsFrozen (keepsFrozen_refl s.mem) s.os base size MMAP_PROT_RW 0
      rw [hres, Nat.add_zero] at hkf
      exact hkf
    have hs'_simp : s' = { sRaw with exclMon := none, sve := sve' } := by
      rw [hs'_eq, wrapSvcState_eq_of_keepsFrozen (by rw [hsRaw_eq]; exact hf) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; intro _ _ h; exact h) (by rw [hsRaw_eq])]
    have hrun' : s'.status = .Running := by
      rw [hs'_simp, hsRaw_eq]; exact hrun
    have hpc' : s'.pc = pc + 4#64 := by
      rw [hs'_simp, hsRaw_eq]; exact congrArg (· + 4#64) hpc
    have hmem' : s'.mem = ms.shared.mem.mapZero base size := by rw [hs'_simp, hsRaw_eq]; rfl
    have hos' : s'.os = os' := by rw [hs'_simp, hsRaw_eq]; rfl
    have htp' : s'.tpidrEl0 = s.tpidrEl0 := by rw [hs'_simp, hsRaw_eq]
    have hdit' : s'.dit = ts.dit := by rw [hs'_simp, hsRaw_eq]; rfl
    have hef' : s'.exclFails = s.exclFails := by rw [hs'_simp, hsRaw_eq]
    have hfpcr' : s'.fpcr = ts.fpcr := by rw [hs'_simp, hsRaw_eq]; rfl
    have hmov_s' : s'.sve.pendingMovprfx = none := by rw [hs'_simp]; exact hmov'
    have hzva' : s'.zvaGranule = ms.shared.zvaGranule := by rw [hs'_simp, hsRaw_eq]; rfl
    have hcache' : s'.cacheLine = ms.shared.cacheLine := by rw [hs'_simp, hsRaw_eq]; rfl
    have hcpu' : s'.cpu = ms.shared.cpu := by rw [hs'_simp, hsRaw_eq]; rfl
    have hic' : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank := by
      rw [hs'_simp, hsRaw_eq]; intro _; exact Nat.le_refl _
    have hregs' : MachineRegs.ofState s' = { rb with x0 := base } := by
      have h1 : MachineRegs.ofState s' = MachineRegs.ofState (s.writeReg64 Reg.x0 base) := by
        rw [hs'_simp, hsRaw_eq]; rfl
      rw [h1, MachineRegs.ofState_writeReg64, hrb]; rfl
    let fData : LinuxMemFrag := if zeroInit then LinuxMemFrag.fragPtsTo base (.own 1) (List.replicate size 0#8)
                                else LinuxMemFrag.fragPtsToUninit base size
    let fVma : LinuxMemFrag := if withVma then LinuxMemFrag.fragVmaTokenAt g base size else {}
    let fOut : LinuxMemFrag := Iris.ORA.op fData (Iris.ORA.op (LinuxMemFrag.fragAnonRange base size) fVma)
    let fMp : LinuxMemFrag := LinuxMemFrag.fragMappedPageRange (base.toNat / PAGE_SIZE) (size / PAGE_SIZE)
    let fPost : LinuxMemFrag := Iris.ORA.op fOut fMp
    have hsharedPost : SharedLinuxOnly fPost := by
      cases zeroInit <;> cases withVma <;>
        exact sharedLinuxOnly_op
          (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩))
          ⟨rfl, rfl, rfl⟩
    have hupd_lin : ∀ frame : LinuxMemFrag,
        LinuxMemRel arm64VaSlotConfig s.mem s.os (fPre • frame) →
        LinuxMemRel arm64VaSlotConfig (s.mem.mapZero base size) os' (fPost • frame) := by
      intro frame hfr
      have hfr_comm : LinuxMemRel arm64VaSlotConfig s.mem s.os
          (LinuxMemFrag.fragVaSlotsAt g 2 • (LinuxMemFrag.fragPhysMem size • frame)) := by
        rwa [show LinuxMemFrag.fragVaSlotsAt g 2 • (LinuxMemFrag.fragPhysMem size • frame) =
          fPre • frame by dsimp only [fPre]; ac_rfl]
      have hm0 : LinuxMemRel arm64VaSlotConfig (s.mem.mapZero base size) (s.os.clearStackRange base size)
          (fOut • (LinuxMemFrag.fragPhysMem size • frame)) := by
        have h := linuxMemRel_mapZero_gen (cfg := arm64VaSlotConfig) g zeroInit withVma
          (fun _ => pageAlignUp_pos hlen_pos) hsize hnowrap hcanMap hfr_comm
        have hfrag_eq :
            Iris.ORA.op fData (Iris.ORA.op (LinuxMemFrag.fragAnonRange base size)
              (Iris.ORA.op fVma (Iris.ORA.op (LinuxMemFrag.fragPhysMem size) frame))) =
            fOut • (LinuxMemFrag.fragPhysMem size • frame) := by
          dsimp only [fOut]; ac_rfl
        change LinuxMemRel arm64VaSlotConfig (s.mem.mapZero base size) (s.os.clearStackRange base size)
          (Iris.ORA.op fData (Iris.ORA.op (LinuxMemFrag.fragAnonRange base size)
            (Iris.ORA.op fVma (Iris.ORA.op (LinuxMemFrag.fragPhysMem size) frame)))) at h
        rwa [hfrag_eq] at h
      have hfOut_mp : fOut.os.mappedPages = fun _ => none := by
        cases zeroInit <;> cases withVma <;> funext p <;> rfl
      have hm1 : LinuxMemRel arm64VaSlotConfig (s.mem.mapZero base size) (s.os.clearStackRange base size)
          (fPost • (LinuxMemFrag.fragPhysMem size • frame)) := by
        have h := linuxMemRel_mint_mappedPageRange (cfg := arm64VaSlotConfig)
          hpg hsz_mod hnowrap hcanMap
          (fun a ha => LinuxMem.mapZero_mapped_in s.mem base size ha)
          hfOut_mp (linuxMemRel_mono_right hfr_comm) hm0
        rwa [show Iris.ORA.op fOut (Iris.ORA.op fMp (LinuxMemFrag.fragPhysMem size • frame)) =
          fPost • (LinuxMemFrag.fragPhysMem size • frame) by dsimp only [fPost, fMp]; ac_rfl] at h
      exact (linuxMemRel_sub_physBudget (n := size) (by
        rwa [show LinuxMemFrag.fragPhysMem size • (fPost • frame) =
          fPost • (LinuxMemFrag.fragPhysMem size • frame) by ac_rfl])).2
    have hauth_upd :
        iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
              ownMtFrag (atTid mainTid (ofLinux fPre))) ⊢
        |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' none true) ∗
                   regsOwnAt tid { rb with x0 := base } ∗
                   ownMtFrag (atTid mainTid (ofLinux fPost))) := by
      rw [regsOwnAt_eq, regsOwnAt_eq,
        ← atTid_ofLinux_shared tid mainTid fPre hsharedPre,
        ← atTid_ofLinux_shared tid mainTid fPost hsharedPost,
        ← ownMtFrag_op, ← ownMtFrag_op, ← atTid_op, ← atTid_op]
      refine ownMtStateAuth_frag_update
        (hva' := by
          change UserVaMapped s'.mem; rw [hmem']
          exact LinuxMem.mapZero_userVaMapped (by decide) hva hlim)
        (hsig' := mtSigStateInv_applyThreadSingle_of_core hsig (hos' ▸ hsig_s))
        (hrel := fun ff _ _ hmr => ?_)
        (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
        (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit' (mtDitRel_mono_right hd))
        (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
        (hfpcr' := fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr hfpcr')
        (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h hmov_s')
        (hhw' := fun ff _ hhw =>
          mtHwMonRel_conc_preserved_swap (ms := ms)
            (ms' := ms.applyThreadSingle tid ts s' none true)
            (f := atTid tid (fragRegs rb • ofLinux fPre))
            (f' := atTid tid (fragRegs { rb with x0 := base } • ofLinux fPost))
            (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
            (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
            rfl rfl hzva' hcache'
            (exclMonPreservedOrCleared_applyThreadSingle hts (Or.inl rfl)) hhw (hcpu := hcpu'))
      have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
      refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
      · have hs_mr := hts_mr.2.1; rw [projectTid_op, projectTid_atTid] at hs_mr
        have hcode_post : ∀ a ag, fPost.codeMem a = some ag →
            fPre.codeMem a = some ag ∨ 5 ≤ (s'.icache a).rank := by
          intro a ag hc
          cases zeroInit <;> cases withVma <;>
            (simp [fPost, fOut, fMp, fData, fVma, LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo,
              LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange,
              LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragMappedPageRange] at hc; cases hc)
        exact machineRelProp_upd_linux hregs' htp' hef' (by rw [hmem', hos']; exact hupd_lin)
          hic' hcode_post _ hs_mr
      · simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, ofLinux,
          ofLinuxCore] using hts_mr.2.2.2.2.1
      · have hhw := hts_mr.2.2.2.2.2.1
        rw [projectTid_op, projectTid_atTid] at hhw
        exact hhw
    rw [hms'_eq]
    refine ((sep_mono sep_elim_right .rfl).trans (entails_of_eq (by ac_rfl) : _ ⊢
      iprop(((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
              ownMtFrag (atTid mainTid (ofLinux fPre))) ∗
             (ownExclMonAuth ms ∗ exclMonAt tid r)) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1)))).trans ?_
    refine (close_applyThreadSingle_step (W := W) (stop := stop) (newMon := none) (invOthers := true)
      hwf hge hl hrun haw hrun' hpc'
      (Res := iprop(regsOwnAt tid { rb with x0 := base } ∗
                    ownMtFrag (atTid mainTid (ofLinux fPost)) ∗
                    exclMonAt tid none))
      ((sep_mono hauth_upd (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s')
          (newMon := none) (r := r))).trans
        ((bupd_sep_combine .rfl .rfl).trans (bupd_mono (entails_of_eq (by ac_rfl))))) .rfl).trans
      (bupd_mono (exists_mono fun ms' => sep_mono .rfl (sep_mono .rfl (sep_mono ?_ .rfl))))
    refine Entails.trans ?_ (exists_intro base)
    refine sep_pure_elim_l fun htn => sep_pure_intro_l ⟨htn, hmin, hpg, hlim⟩ ?_
    have hmp_eq :
        ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux fMp)) =
        mtMappedPageRange (base.toNat / 4096) (size / 4096) := rfl
    cases zeroInit <;> cases withVma <;>
      simp only [fPost, fOut, fData, fVma, Bool.false_eq_true, ↓reduceIte, ofLinux_op, ofLinux_unit,
        ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragVmaTokenAt,
        atTid_op, atTid_unit, ownMtFrag_op, hmp_eq, ← ptsToBytes_eq]
    · exact (entails_of_eq (by ac_rfl) : _ ⊢
        iprop(regsOwnAt tid { rb with x0 := base } ∗ ownMtFrag (atTid mainTid (fragPtsToUninit base size)) ∗
              ownMtFrag (atTid mainTid (fragAnonRange base size)) ∗
              ownMtFrag (Extra := Extra) {} ∗
              mtMappedPageRange (base.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)).trans
        (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_elim_right.trans emp_sep.mpr))))
    · exact entails_of_eq (by ac_rfl)
    · exact (entails_of_eq (by ac_rfl) : _ ⊢
        iprop(regsOwnAt tid { rb with x0 := base } ∗ ptsToBytes base (.own 1) (List.replicate size 0#8) ∗
              ownMtFrag (atTid mainTid (fragAnonRange base size)) ∗
              ownMtFrag (Extra := Extra) {} ∗
              mtMappedPageRange (base.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)).trans
        (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_elim_right.trans emp_sep.mpr))))
    · exact entails_of_eq (by ac_rfl)
  · exact absurd hex hno

/-- `SYS_mmap` (`222`) anonymous RW zero-initialized allocation (`fragPhysMem` + `fragVaSlotsAt` →
    zeroed `ptsToBytes` + `fragAnonRange` + `mtMappedPageRange`). -/
public theorem wpOneStep_mmap_anon_rw_zero (g : VaGranularity)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat) (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragPhysMem size)) ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧ MMAP_MIN_ADDR ≤ ret.toNat ∧
                 ret.toNat % PAGE_SIZE = 0 ∧ ret.toNat + size ≤ USER_VA_LIMIT⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ptsToBytes ret (.own 1) (List.replicate size 0#8) ∗
                ownMtFrag (atTid mainTid (fragAnonRange ret size)) ∗
                mtMappedPageRange (ret.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)) := by
  refine (wpOneStep_mmap_core g true false hthreads hsvc halign hnr hlen_pos hsize hprot hflags hoff0).trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => exists_elim fun ret => ?_)
  simp only [↓reduceIte, Bool.false_eq_true]
  refine Entails.trans ?_ (exists_intro ret)
  exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl emp_sep.mp)))

/-- `SYS_mmap` (`222`) anonymous RW zero-initialized allocation returning `fragVmaTokenAt` for
    VA-slot recycling via `wpOneStep_munmap_vma` and `mtMappedPageRange`. -/
public theorem wpOneStep_mmap_anon_rw_zero_vma (g : VaGranularity)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat) (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragPhysMem size)) ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧ MMAP_MIN_ADDR ≤ ret.toNat ∧
                 ret.toNat % PAGE_SIZE = 0 ∧ ret.toNat + size ≤ USER_VA_LIMIT⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ptsToBytes ret (.own 1) (List.replicate size 0#8) ∗
                ownMtFrag (atTid mainTid (fragAnonRange ret size)) ∗
                ownMtFrag (atTid mainTid (fragVmaTokenAt g ret size)) ∗
                mtMappedPageRange (ret.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)) := by
  simpa only [↓reduceIte] using
    wpOneStep_mmap_core (Extra := Extra) (prog := prog) (stop := stop) (W := W) (tid := tid)
      (E := E) (pc := pc) (rb := rb) (r := r) g true true hthreads hsvc halign hnr hlen_pos hsize
      hprot hflags hoff0

/-- `SYS_mmap` (`222`) anonymous RW uninitialized allocation (`fragPtsToUninit` + `fragAnonRange` +
    `mtMappedPageRange`). -/
public theorem wpOneStep_mmap_anon_rw (g : VaGranularity)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat) (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragPhysMem size)) ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧ MMAP_MIN_ADDR ≤ ret.toNat ∧
                 ret.toNat % PAGE_SIZE = 0 ∧ ret.toNat + size ≤ USER_VA_LIMIT⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (fragPtsToUninit ret size)) ∗
                ownMtFrag (atTid mainTid (fragAnonRange ret size)) ∗
                mtMappedPageRange (ret.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)) := by
  refine (wpOneStep_mmap_core g false false hthreads hsvc halign hnr hlen_pos hsize hprot hflags hoff0).trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => exists_elim fun ret => ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans ?_ (exists_intro ret)
  exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl emp_sep.mp)))

/-- `SYS_mmap` (`222`) anonymous `PROT_NONE` zero-filled reservation (`fragVaSlotsAt g 2` →
    `fragProtNoneZero` + `fragAnonRange` + optional `fragVmaTokenAt g` + `mtMappedPageRange`). -/
public theorem wpOneStep_mmap_anon_protNoneZero_gen (g : VaGranularity) (withVma : Bool)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat) (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧ MMAP_MIN_ADDR ≤ ret.toNat ∧
                 ret.toNat % PAGE_SIZE = 0 ∧ ret.toNat + size ≤ USER_VA_LIMIT⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (fragProtNoneZero ret size)) ∗
                ownMtFrag (atTid mainTid (fragAnonRange ret size)) ∗
                (if withVma then ownMtFrag (atTid mainTid (fragVmaTokenAt g ret size)) else iprop(emp)) ∗
                mtMappedPageRange (ret.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)) := by
  intro size
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMmapRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MMAP) (rb := rb) (r := r)
    hthreads halign hnr (by decide) ⟨rfl, rfl, rfl⟩
    (fun _ _ ⟨_, _, _, hf⟩ => by
      subst hf
      cases withVma <;>
        exact sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩
          (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩
            (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)))
    hdisp
    (linuxStep_mmap_anon_protNoneZero_gen arm64SyscallEnv g withVma (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hlen_pos hsize hprot hflags hoff0)
    (fun _ _ ⟨_, _, _, hf⟩ a ag hc => by
      subst hf
      cases withVma <;>
        (simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragProtNoneZero,
          LinuxMemFrag.fragAnonRange, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragVmaTokenAt] at hc; cases hc))
  rw [ofLinux_fragVaSlotsAt] at hwp
  refine hwp.trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hmin, hpg, hlim, hf⟩ => ?_)
  subst hf
  refine Entails.trans ?_ (exists_intro ret)
  refine sep_pure_intro_l ⟨htn, hmin, hpg, hlim⟩ ?_
  have hmp_eq :
      ownMtFrag (Extra := Extra) (atTid mainTid
        (ofLinux (LinuxMemFrag.fragMappedPageRange (ret.toNat / PAGE_SIZE)
          (AsmCore.pageAlignUp rb.x1.toNat / PAGE_SIZE)))) =
      mtMappedPageRange (ret.toNat / 4096) (size / 4096) := rfl
  cases withVma <;>
    simp only [arm64ArgsOfRegs, Bool.false_eq_true, ↓reduceIte, ofLinux_op, ofLinux_unit,
      ofLinux_fragProtNoneZero, ofLinux_fragAnonRange, ofLinux_fragVmaTokenAt, atTid_op,
      atTid_unit, ownMtFrag_op, hmp_eq]
  · exact (entails_of_eq (by ac_rfl) : _ ⊢
      iprop(regsOwnAt tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (fragProtNoneZero ret size)) ∗
            ownMtFrag (atTid mainTid (fragAnonRange ret size)) ∗
            ownMtFrag (Extra := Extra) {} ∗
            mtMappedPageRange (ret.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)).trans
      (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_elim_right.trans emp_sep.mpr))))
  · exact entails_of_eq (by ac_rfl)

/-- `SYS_mmap` (`222`) anonymous `PROT_NONE` zero-filled reservation (`fragVaSlotsAt g 2` →
    `fragProtNoneZero` + `fragAnonRange` + `mtMappedPageRange`). -/
public theorem wpOneStep_mmap_anon_protNoneZero (g : VaGranularity)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat) (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧ MMAP_MIN_ADDR ≤ ret.toNat ∧
                 ret.toNat % PAGE_SIZE = 0 ∧ ret.toNat + size ≤ USER_VA_LIMIT⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (fragProtNoneZero ret size)) ∗
                ownMtFrag (atTid mainTid (fragAnonRange ret size)) ∗
                mtMappedPageRange (ret.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)) := by
  refine (wpOneStep_mmap_anon_protNoneZero_gen g false hthreads hsvc halign hnr hlen_pos hsize
    hprot hflags hoff0).trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => exists_elim fun ret => ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans ?_ (exists_intro ret)
  exact sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl emp_sep.mp)))

/-- `SYS_mmap` (`222`) anonymous `PROT_NONE` zero-filled reservation returning `fragVmaTokenAt`
    for VA-slot recycling via `wpOneStep_munmap_vma` and `mtMappedPageRange`. -/
public theorem wpOneStep_mmap_anon_protNoneZero_vma (g : VaGranularity)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat) (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧ MMAP_MIN_ADDR ≤ ret.toNat ∧
                 ret.toNat % PAGE_SIZE = 0 ∧ ret.toNat + size ≤ USER_VA_LIMIT⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (fragProtNoneZero ret size)) ∗
                ownMtFrag (atTid mainTid (fragAnonRange ret size)) ∗
                ownMtFrag (atTid mainTid (fragVmaTokenAt g ret size)) ∗
                mtMappedPageRange (ret.toNat / 4096) (size / 4096) ∗ exclMonAt tid none)) := by
  simpa only [↓reduceIte] using
    wpOneStep_mmap_anon_protNoneZero_gen (Extra := Extra) (prog := prog) (stop := stop) (W := W)
      (tid := tid) (E := E) (pc := pc) (rb := rb) (r := r) g true hthreads hsvc halign hnr
      hlen_pos hsize hprot hflags hoff0

/-- `SYS_mmap` (`222`) `MAP_FIXED_NOREPLACE` `PROT_NONE` zero-filled reservation: either maps
    `[rb.x0, rb.x0 + size)` returning `rb.x0` with `fragProtNoneZero`, `fragAnonRange`, optional
    `fragVmaTokenAt g`, and `mtMappedPageRange`, or returns `-EEXIST` preserving
    `fragVaSlotsAt g 2`. -/
public theorem wpOneStep_mmap_fixedNoreplace_protNoneZero_gen (g : VaGranularity) (withVma : Bool)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : mmapFlagsSupported rb.x3 = true)
    (hfnr : (rb.x3 &&& MAP_FIXED_NOREPLACE) ≠ 0#64)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ((⌜ret = rb.x0⌝ ∗
                  ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
                  ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                  (if withVma then ownMtFrag (atTid mainTid (fragVmaTokenAt g rb.x0 size)) else iprop(emp)) ∗
                  mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096)) ∨
                 (⌜ret = -EEXIST⌝ ∗
                  ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)))) ∗
                exclMonAt tid none)) := by
  intro size
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMmapRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MMAP) (rb := rb) (r := r)
    hthreads halign hnr (by decide) ⟨rfl, rfl, rfl⟩
    (fun _ _ hpost => by
      rcases hpost with ⟨_, hf⟩ | ⟨_, hf⟩
      · subst hf
        cases withVma <;>
          exact sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩
            (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩
              (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩))
      · subst hf; exact ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_mmap_fixedNoreplace_protNoneZero_gen arm64SyscallEnv g withVma
      (args := arm64ArgsOfRegs rb) (onExit := fun _ => False) (onOom := fun _ _ => False)
      hprot hflags hfnr hoff0 hpg hmin hlen_pos hsize hlim)
    (fun _ _ hpost a ag hc => by
      rcases hpost with ⟨_, hf⟩ | ⟨_, hf⟩
      · subst hf
        cases withVma <;>
          (simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragProtNoneZero,
            LinuxMemFrag.fragAnonRange, LinuxMemFrag.fragMappedPageRange,
            LinuxMemFrag.fragVmaTokenAt] at hc; cases hc)
      · subst hf; exact hc)
  rw [ofLinux_fragVaSlotsAt] at hwp
  refine hwp.trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hpost⟩ => ?_)
  refine Entails.trans ?_ (exists_intro ret)
  refine sep_pure_intro_l htn ?_
  rcases hpost with ⟨hret, hf⟩ | ⟨hret, hf⟩
  · subst hf
    have hmp_eq :
        ownMtFrag (Extra := Extra) (atTid mainTid
          (ofLinux (LinuxMemFrag.fragMappedPageRange (rb.x0.toNat / PAGE_SIZE)
            (AsmCore.pageAlignUp rb.x1.toNat / PAGE_SIZE)))) =
        mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096) := rfl
    refine sep_mono .rfl (sep_mono ?_ .rfl)
    refine Entails.trans ?_ or_intro_l
    refine sep_pure_intro_l hret ?_
    cases withVma <;>
      simp only [arm64ArgsOfRegs, Bool.false_eq_true, ↓reduceIte, ofLinux_op, ofLinux_unit,
        ofLinux_fragProtNoneZero, ofLinux_fragAnonRange, ofLinux_fragVmaTokenAt, atTid_op,
        atTid_unit, ownMtFrag_op, hmp_eq]
    · exact (entails_of_eq (by ac_rfl) : _ ⊢
        iprop(ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
              ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
              ownMtFrag (Extra := Extra) {} ∗
              mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096))).trans
        (sep_mono .rfl (sep_mono .rfl (sep_elim_right.trans emp_sep.mpr)))
    · exact entails_of_eq (by ac_rfl)
  · subst hf
    refine sep_mono .rfl (sep_mono ?_ .rfl)
    refine Entails.trans ?_ or_intro_r
    rw [ofLinux_fragVaSlotsAt]
    exact sep_pure_intro_l hret .rfl

/-- `SYS_mmap` (`222`) `MAP_FIXED_NOREPLACE` `PROT_NONE` zero-filled reservation without VMA token. -/
public theorem wpOneStep_mmap_fixedNoreplace_protNoneZero (g : VaGranularity)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : mmapFlagsSupported rb.x3 = true)
    (hfnr : (rb.x3 &&& MAP_FIXED_NOREPLACE) ≠ 0#64)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ((⌜ret = rb.x0⌝ ∗
                  ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
                  ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                  mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096)) ∨
                 (⌜ret = -EEXIST⌝ ∗
                  ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)))) ∗
                exclMonAt tid none)) := by
  refine (wpOneStep_mmap_fixedNoreplace_protNoneZero_gen g false hthreads hsvc halign hnr hprot
    hflags hfnr hoff0 hpg hmin hlen_pos hsize hlim).trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => exists_elim fun ret => ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Entails.trans ?_ (exists_intro ret)
  exact sep_mono .rfl (sep_mono .rfl (sep_mono
    (or_elim ((sep_mono .rfl (sep_mono .rfl (sep_mono .rfl emp_sep.mp))).trans or_intro_l)
      or_intro_r) .rfl))

/-- `SYS_mmap` (`222`) `MAP_FIXED_NOREPLACE` `PROT_NONE` zero-filled reservation with VMA token. -/
public theorem wpOneStep_mmap_fixedNoreplace_protNoneZero_vma (g : VaGranularity)
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : mmapFlagsSupported rb.x3 = true)
    (hfnr : (rb.x3 &&& MAP_FIXED_NOREPLACE) ≠ 0#64)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : AsmCore.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ((⌜ret = rb.x0⌝ ∗
                  ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
                  ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                  ownMtFrag (atTid mainTid (fragVmaTokenAt g rb.x0 size)) ∗
                  mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096)) ∨
                 (⌜ret = -EEXIST⌝ ∗
                  ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)))) ∗
                exclMonAt tid none)) := by
  simpa only [↓reduceIte] using
    wpOneStep_mmap_fixedNoreplace_protNoneZero_gen (Extra := Extra) (prog := prog) (stop := stop)
      (W := W) (tid := tid) (E := E) (pc := pc) (rb := rb) (r := r) g true hthreads hsvc halign
      hnr hprot hflags hfnr hoff0 hpg hmin hlen_pos hsize hlim

/-- `SYS_mmap` (`222`) deterministic `-EEXIST` for `MAP_FIXED_NOREPLACE` when an owned non-empty
    `RawMunmapRegionCore` overlaps `[rb.x0, rb.x0 + size)` with `MMAP_MIN_ADDR ≤ rb.x0.toNat`. -/
public theorem wpOneStep_mmap_fixedNoreplace_eexist {f : LinuxMemFrag}
    {subAddr : BitVec 64} {subSize refund : Nat}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW ∨ rb.x2 = MMAP_PROT_NONE ∨ rb.x2 = MMAP_PROT_READ)
    (hflags : mmapFlagsSupported rb.x3 = true)
    (hfnr : (rb.x3 &&& MAP_FIXED_NOREPLACE) ≠ 0#64)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f subAddr subSize refund)
    (hsub_pos : 0 < subSize)
    (hov : (subAddr - rb.x0).toNat < AsmCore.pageAlignUp rb.x1.toNat) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := -EEXIST } ∗
                         ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMmapRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MMAP) (rb := rb) (r := r)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_of_rawMunmapRegionCore hreg)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_of_rawMunmapRegionCore hreg)
    hdisp
    (linuxStep_mmap_fixedNoreplace_eexist arm64SyscallEnv (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False)
      hprot hflags hfnr hoff0 hpg hmin hlen_pos hlim hreg hsub_pos hov)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  refine hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
    exists_elim fun ret => exists_elim fun fPost' =>
      sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
        subst hret; subst hf
        exact sep_pure_intro_l htn .rfl)

/-- `SYS_mmap` (`222`) overlapping `MAP_FIXED_NOREPLACE` rejection without the `MMAP_MIN_ADDR`
    lower bound: when an owned non-empty `RawMunmapRegionCore` overlaps
    `[rb.x0, rb.x0 + size)`, returns `-EPERM ∨ -EACCES ∨ -EEXIST` and preserves `f`. -/
public theorem wpOneStep_mmap_fixedNoreplace_overlap_reject {f : LinuxMemFrag}
    {subAddr : BitVec 64} {subSize refund : Nat}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW ∨ rb.x2 = MMAP_PROT_NONE ∨ rb.x2 = MMAP_PROT_READ)
    (hflags : mmapFlagsSupported rb.x3 = true)
    (hfnr : (rb.x3 &&& MAP_FIXED_NOREPLACE) ≠ 0#64)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f subAddr subSize refund)
    (hsub_pos : 0 < subSize)
    (hov : (subAddr - rb.x0).toNat < AsmCore.pageAlignUp rb.x1.toNat) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧
                 (ret = -EPERM ∨ ret = -EACCES ∨ ret = -EEXIST)⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMmapRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MMAP) (rb := rb) (r := r)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_of_rawMunmapRegionCore hreg)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_of_rawMunmapRegionCore hreg)
    hdisp
    (linuxStep_mmap_fixedNoreplace_overlap_reject arm64SyscallEnv (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False)
      hprot hflags hfnr hoff0 hpg hlen_pos hlim hreg hsub_pos hov)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  refine hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
    exists_elim fun ret => exists_elim fun fPost' =>
      sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
        subst hf
        refine Entails.trans ?_ (exists_intro ret)
        exact sep_pure_intro_l ⟨htn, hret⟩ .rfl)

/-- `SYS_mprotect` (`226`) upgrading zero-filled `PROT_NONE` reservation `fragProtNoneZero` plus
    `fragPhysMem size` to `PROT_READ | PROT_WRITE`: returns `0` and produces zero-filled writable
    bytes `ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8)`. -/
public theorem wpOneStep_mprotect_protNoneZero_to_zero
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
          ownMtFrag (atTid mainTid (fragPhysMem size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8) ∗
                         exclMonAt tid none)) := by
  intro size
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        SyscallHandlerRel.ofFn AsmCore.execMprotect Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]
    change sRaw = Arm64.execMprotect s ↔ _
    have hnoDirty : Arm64.execMprotect s =
        Arm64.applySyscallResult s
          (AsmCore.execMprotect Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os) := by
      have ha2 : s.readReg64 .x2 = MMAP_PROT_RW := by
        have h := congrArg SyscallArgs.a2 (arm64Args_eq_of_regs hrb)
        simpa [Arm64.arm64Args, arm64ArgsOfRegs, hprot] using h
      have hne : (MMAP_PROT_RW == MMAP_PROT_RX) = false := by decide
      unfold Arm64.execMprotect Arm64.execMprotectDirtySpan
      dsimp only [Arm64.arm64Args]
      simp only [ha2, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hnoDirty]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MPROTECT) (rb := rb) (r := r)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (fun _ _ ⟨_, hf⟩ => hf ▸ ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_mprotect_protNoneZero_to_zero (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hprot hpg hlen_pos hlim)
    (fun _ _ ⟨_, hf⟩ a ag hc => by
      subst hf
      simp only [LinuxMemFrag.fragPtsTo] at hc; cases hc)
  have hpre :
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
            ownMtFrag (atTid mainTid (fragPhysMem size))) ⊢
      ownMtFrag (atTid mainTid (ofLinux
        (LinuxMemFrag.fragProtNoneZero rb.x0 size • LinuxMemFrag.fragPhysMem size))) := by
    simp only [ofLinux_op, ofLinux_fragProtNoneZero, ofLinux_fragPhysMem, atTid_op, ownMtFrag_op]
    exact .rfl
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          (ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
           ownMtFrag (atTid mainTid (fragPhysMem size))) ∗
          exclMonAt tid r ∗ erasedTrace)).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          rw [ofLinux_fragPtsTo, ← ptsToBytes_eq]
          exact sep_pure_intro_l htn .rfl))

/-- Partial-correctness CPS step rule for `SYS_mprotect` upgrading `fragProtNoneZero` plus
    `fragPhysMem size` to zero-filled RW bytes, minting `£ 1`. -/
public theorem wpStop_mprotect_protNoneZero_to_zero {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        ownMtFrag (atTid mainTid (fragPhysMem (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                   ptsToBytes rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := F)
    (wpOneStep_mprotect_protNoneZero_to_zero hthreads hsvc halign hnr hprot hpg hlen_pos hlim)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

private theorem wpOneStep_munmap_core {fPre fPost : LinuxMemFrag}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MUNMAP)
    (hsharedPre : SharedLinuxOnly fPre) (hsharedPost : SharedLinuxOnly fPost)
    (hstep : LinuxSyscallStep arm64SyscallEnv (SyscallHandlerRel.ofFn AsmCore.execMunmap)
      (arm64ArgsOfRegs rb) fPre (fun _ => False) (fun _ _ => False)
      (fun ret f => ret = 0#64 ∧ f = fPost))
    (hcodePost : ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro a ag hc
      simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt]
      try cases hc) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux fPre)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ownMtFrag (atTid mainTid (ofLinux fPost)) ∗ exclMonAt tid none)) := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_valid ms)))
    fun ⟨hva, hsig⟩ => ?_
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)))
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  refine pure_elim_keep ((sep_mono sep_elim_left sep_elim_left).trans (sep_comm.mp.trans
    (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hpc halign decode_svc0WordU))) fun hfetch' => ?_
  have hagree :
      iprop((codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
             ownMtFrag (atTid mainTid (ofLinux fPre)) ∗
             exclMonAt tid r ∗ erasedTrace) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
            ownExclMonAuth ms) ⊢
      ⌜MtMachineRelProp ms (atTid tid (fragRegs rb • ofLinux fPre))⌝ := by
    have hjoin : iprop(regsOwnAt (Extra := Extra) tid rb ∗ ownMtFrag (atTid mainTid (ofLinux fPre))) ⊢
        ownMtFrag (atTid tid (fragRegs rb • ofLinux fPre)) := by
      rw [regsOwnAt_eq, ← atTid_ofLinux_shared tid mainTid fPre hsharedPre, ← ownMtFrag_op, ← atTid_op]
    exact ((sep_mono (sep_elim_right.trans (sep_assoc.mpr.trans (sep_elim_left.trans hjoin)))
      sep_elim_left).trans (sep_comm.mp.trans (ownMtStateAuth_frag_agree ms _))).trans
      (pure_mono fun ⟨_, _, hm⟩ => hm)
  refine pure_elim_keep hagree fun hmr_pre => ?_
  let s := ms.toThreadSingle ts
  have hmr_s : MachineRelProp s (fragRegs rb • ofLinux fPre) := by
    simpa only [projectTid_atTid] using ((mtMachineRelProp_threadSingle_iff hts _).mp hmr_pre).2.1
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hmr_s
  have hx8 : s.readReg64 .x8 = SYS_MUNMAP := readReg64_x8 hrb ▸ hnr
  have hlin_pre : LinuxMemRel arm64VaSlotConfig s.mem s.os fPre := by
    have h2 := ((machineRelProp_iff_linux s (fragRegs rb • ofLinux fPre)).mp hmr_s).2.2.2.2
    simpa only [toLinux_op, toLinux_fragRegs, toLinux_ofLinux, LinuxMemFrag.empty_op] using h2
  have hdeleg_s : isDelegatedMtSyscallNr (s.readReg64 .x8) = true := hx8 ▸ (by decide)
  have hdisp : ∀ s0 sRaw : Arm64.State, s0.readReg64 .x8 = SYS_MUNMAP →
      (prog.svc s0 sRaw ↔
        sRaw = Arm64.applySyscallResult s0
          (AsmCore.execMunmap Arm64.arm64Abi (Arm64.arm64Args s0) s0.mem s0.os)) := fun s0 sRaw h0 => by
    rw [hsvc, syscall_standard_of_find h0 rfl]; rfl
  obtain ⟨⟨rTot, hrTot⟩, hsafety⟩ :=
    hstep s.mem s.os hva (mtSigStateInv_toThreadSingle hsig hts) hlin_pre
  have htot : ∃ ms'_raw, MtStep prog ms.ms os ms'_raw := by
    have hsvc_tot : prog.svc s (Arm64.applySyscallResult s rTot) := by
      rw [hdisp s _ hx8, arm64Args_eq_of_regs hrb]
      exact congrArg (Arm64.applySyscallResult s) (hrTot (· = rTot) rfl).symm
    exact ⟨_, MtStep.exec_svc hge hos_ms hrun haw hfetch' hmov
      ((mtSvcStep_delegated_iff hthreads hdeleg_s (mtStateWfU_monoNs hwf)).mpr
        ⟨_, ⟨Arm64.applySyscallResult s rTot, s.sve, hsvc_tot, rfl, hmov, rfl⟩, rfl⟩)⟩
  refine sep_pure_intro_l htot (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans
    (sep_pure_elim_l fun hmt => ?_)))
  obtain ⟨s', ⟨sRaw, sve', hsRaw, _, hmov', hs'_eq⟩, hms'_eq⟩ :=
    (mtSvcStep_delegated_iff hthreads hdeleg_s (mtStateWfU_monoNs hwf)).mp (mtStep_svc_inv hos_ms haw hfetch' hmt hmov
      (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts))
  have hh := (hdisp s sRaw hx8).mp hsRaw; rw [arm64Args_eq_of_regs hrb] at hh
  obtain ⟨res, hres_eq, hf, hout⟩ :=
    hsafety (· = AsmCore.execMunmap Arm64.arm64Abi (arm64ArgsOfRegs rb) s.mem s.os) rfl
  have hsRaw_eq : sRaw = Arm64.applySyscallResult s res := hh.trans (congrArg _ hres_eq.symm)
  rcases hout with ⟨_, _, hF⟩ | ⟨_, hF⟩ | ⟨hrun_r, hwr_r, hadv_r, hva', hsig', fPost', hupd, hret0, hfPost'⟩
  · exact False.elim hF
  · exact False.elim hF
  · subst fPost'
    have hs'_simp : s' = { sRaw with exclMon := none, sve := sve' } := by
      rw [hs'_eq, wrapSvcState_eq_of_keepsFrozen (by rw [hsRaw_eq]; exact hf) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; intro _ _ h; exact h) (by rw [hsRaw_eq])]
    have hrun' : s'.status = .Running := by
      rw [hs'_simp, hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hrun_r]; exact hrun
    have hpc' : s'.pc = pc + 4#64 := by
      rw [hs'_simp, hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hadv_r]
      exact congrArg (· + 4#64) hpc
    have hmem' : s'.mem = res.mem := by rw [hs'_simp, hsRaw_eq]
    have hos' : s'.os = res.os := by rw [hs'_simp, hsRaw_eq]
    have htp' : s'.tpidrEl0 = s.tpidrEl0 := by rw [hs'_simp, hsRaw_eq]
    have hdit' : s'.dit = ts.dit := by rw [hs'_simp, hsRaw_eq]; rfl
    have hef' : s'.exclFails = s.exclFails := by rw [hs'_simp, hsRaw_eq]
    have hfpcr' : s'.fpcr = ts.fpcr := by rw [hs'_simp, hsRaw_eq]; rfl
    have hmov_s' : s'.sve.pendingMovprfx = none := by rw [hs'_simp]; exact hmov'
    have hzva' : s'.zvaGranule = ms.shared.zvaGranule := by rw [hs'_simp, hsRaw_eq]; rfl
    have hcache' : s'.cacheLine = ms.shared.cacheLine := by rw [hs'_simp, hsRaw_eq]; rfl
    have hcpu' : s'.cpu = ms.shared.cpu := by rw [hs'_simp, hsRaw_eq]; rfl
    have hic' : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank := by
      rw [hs'_simp, hsRaw_eq]; intro _; exact Nat.le_refl _
    have hregs' : MachineRegs.ofState s' = { rb with x0 := 0#64 } := by
      have h1 : MachineRegs.ofState s' = MachineRegs.ofState (s.writeReg64 Reg.x0 res.ret) := by
        rw [hs'_simp, hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hwr_r]; rfl
      rw [h1, hret0, MachineRegs.ofState_writeReg64, hrb]; rfl
    have hauth_upd :
        iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
              ownMtFrag (atTid mainTid (ofLinux fPre))) ⊢
        |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' none true) ∗
                   regsOwnAt tid { rb with x0 := 0#64 } ∗
                   ownMtFrag (atTid mainTid (ofLinux fPost))) := by
      rw [regsOwnAt_eq, regsOwnAt_eq,
        ← atTid_ofLinux_shared tid mainTid fPre hsharedPre,
        ← atTid_ofLinux_shared tid mainTid fPost hsharedPost,
        ← ownMtFrag_op, ← ownMtFrag_op, ← atTid_op, ← atTid_op]
      refine ownMtStateAuth_frag_update
        (hva' := by change UserVaMapped s'.mem; rw [hmem']; exact hva')
        (hsig' := mtSigStateInv_applyThreadSingle_of_core hsig (hos' ▸ hsig'))
        (hrel := fun ff _ _ hmr => ?_)
        (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
        (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit' (mtDitRel_mono_right hd))
        (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
        (hfpcr' := fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr hfpcr')
        (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h hmov_s')
        (hhw' := fun ff _ hhw =>
          mtHwMonRel_conc_preserved_swap (ms := ms)
            (ms' := ms.applyThreadSingle tid ts s' none true)
            (f := atTid tid (fragRegs rb • ofLinux fPre))
            (f' := atTid tid (fragRegs { rb with x0 := 0#64 } • ofLinux fPost))
            (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
            (fun _ => by simp only [atTid, toThreadCpu]; split <;> rfl)
            rfl rfl hzva' hcache'
            (exclMonPreservedOrCleared_applyThreadSingle hts (Or.inl rfl)) hhw (hcpu := hcpu'))
      have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
      refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
      · have hs_mr := hts_mr.2.1; rw [projectTid_op, projectTid_atTid] at hs_mr
        exact machineRelProp_upd_linux hregs' htp' hef' (by rw [hmem', hos']; exact hupd)
          hic' (fun a ag hc => Or.inl (hcodePost a ag hc)) _ hs_mr
      · simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, ofLinux,
          ofLinuxCore] using hts_mr.2.2.2.2.1
      · have hhw := hts_mr.2.2.2.2.2.1
        rw [projectTid_op, projectTid_atTid] at hhw
        exact hhw
    rw [hms'_eq]
    refine ((sep_mono sep_elim_right .rfl).trans (entails_of_eq (by ac_rfl) : _ ⊢
      iprop(((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
              ownMtFrag (atTid mainTid (ofLinux fPre))) ∗
             (ownExclMonAuth ms ∗ exclMonAt tid r)) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1)))).trans ?_
    exact close_applyThreadSingle_step (W := W) (stop := stop) (newMon := none) (invOthers := true)
      hwf hge hl hrun haw hrun' hpc'
      (Res := iprop(regsOwnAt tid { rb with x0 := 0#64 } ∗
                    ownMtFrag (atTid mainTid (ofLinux fPost)) ∗ exclMonAt tid none))
      ((sep_mono hauth_upd (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s')
          (newMon := none) (r := r))).trans
        ((bupd_sep_combine .rfl .rfl).trans (bupd_mono (entails_of_eq (by ac_rfl))))) .rfl

/-- `SYS_munmap` (`215`) over any owned `RawMunmapRegionCore` fragment and its exclusive
    `mtMappedPageRange` token (refunding `fragPhysMem`). -/
public theorem wpOneStep_munmap {f : LinuxMemFrag} {refund : Nat}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hshared : SharedLinuxOnly f)
    (hreg : RawMunmapRegionCore f rb.x0 (AsmCore.pageAlignUp rb.x1.toNat) refund) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗
          mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ownMtFrag (atTid mainTid (fragPhysMem refund)) ∗ exclMonAt tid none)) := by
  intro size
  have hwp := wpOneStep_munmap_core (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (rb := rb) (r := r)
    hthreads hsvc halign hnr
    (sharedLinuxOnly_op hshared ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩
    (linuxStep_munmap (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hpg hlen_pos hlim hreg)
  have hmp_eq :
      ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux
        (LinuxMemFrag.fragMappedPageRange (rb.x0.toNat / PAGE_SIZE)
          (AsmCore.pageAlignUp rb.x1.toNat / PAGE_SIZE)))) =
      mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096) := rfl
  simp only [arm64ArgsOfRegs, ofLinux_op, ofLinux_fragPhysMem, atTid_op, ownMtFrag_op, hmp_eq] at hwp
  exact (entails_of_eq (by ac_rfl)).trans hwp

/-- `SYS_munmap` (`215`) redeeming a `fragVmaTokenAt` and its exclusive `mtMappedPageRange` token
    (refunding `fragPhysMem` and `fragVaSlotsAt g 2`). -/
public theorem wpOneStep_munmap_vma (g : VaGranularity) {f : LinuxMemFrag} {refund : Nat}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hshared : SharedLinuxOnly f)
    (hreg : RawMunmapRegionCore f rb.x0 (AsmCore.pageAlignUp rb.x1.toNat) refund) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗
          ownMtFrag (atTid mainTid (fragVmaTokenAt g rb.x0 size)) ∗
          mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ownMtFrag (atTid mainTid (fragPhysMem refund)) ∗
                         ownMtFrag (atTid mainTid (fragVaSlotsAt g 2)) ∗ exclMonAt tid none)) := by
  intro size
  have hwp := wpOneStep_munmap_core (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (rb := rb) (r := r)
    hthreads hsvc halign hnr
    (sharedLinuxOnly_op hshared (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩))
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (linuxStep_munmap_vma_at (env := arm64SyscallEnv) g (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hpg hlen_pos hlim hreg)
  have hmp_eq :
      ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux
        (LinuxMemFrag.fragMappedPageRange (rb.x0.toNat / PAGE_SIZE)
          (AsmCore.pageAlignUp rb.x1.toNat / PAGE_SIZE)))) =
      mtMappedPageRange (rb.x0.toNat / 4096) (size / 4096) := rfl
  simp only [arm64ArgsOfRegs, ofLinux_op, ofLinux_fragVmaTokenAt, ofLinux_fragPhysMem,
    ofLinux_fragVaSlotsAt, atTid_op, ownMtFrag_op, hmp_eq] at hwp
  exact (entails_of_eq (by ac_rfl)).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => entails_of_eq (by ac_rfl)))

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED` (`4`) over any owned RW anonymous region
    `RawMunmapRegionCore f rb.x0 size size` and `fragAnonRange rb.x0 size`: synchronously
    zero-fills `[rb.x0, rb.x0 + size)` to `ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8)`
    (clearing any prior `lazyFree` state), preserves `fragAnonRange rb.x0 size`, leaves
    `physMemAvail` and mapping permissions unchanged, and returns `0`. -/
public theorem wpOneStep_madvise_dontneed_raw {f : LinuxMemFrag}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)
      (AsmCore.pageAlignUp rb.x1.toNat)) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, s.readReg64 .x8 = SYS_MADVISE →
      (prog.svc s sRaw ↔
        AsmCore.execMadviseRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hx8 => by
    rw [hsvc, syscall_standard_of_find hx8 rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MADVISE) (rb := rb) (r := r)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_op (sharedLinuxOnly_of_rawMunmapRegionCore hreg) ⟨rfl, rfl, rfl⟩)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    hdisp
    (execMadviseRel_perm_dontneed Arm64.arm64Abi (args := arm64ArgsOfRegs rb) hadv)
    (linuxStep_madviseRel_dontneed (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hadv hpg hlen_pos hlim hreg)
    (hcodePost := fun _ _ ⟨_, hf⟩ a ag hc => by
      subst hf
      simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragAnonRange] at hc
      cases hc)
  have hpre :
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux f)) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) ⊢
      ownMtFrag (atTid mainTid (ofLinux (f • LinuxMemFrag.fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) := by
    simp only [ofLinux_op, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op]; exact .rfl
  have hpost :
      ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux
        (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) •
          LinuxMemFrag.fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) ⊢
      iprop(ptsToBytes rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) := by
    simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op,
      ← ptsToBytes_eq]; exact .rfl
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          (ownMtFrag (atTid mainTid (ofLinux f)) ∗
           ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) ∗
          exclMonAt tid r ∗ erasedTrace)).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact (sep_pure_intro_l htn (sep_mono .rfl (sep_mono hpost .rfl))).trans
            (entails_of_eq (by ac_rfl))))

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED` (`4`) over initialized exclusive bytes
    `ptsToBytes rb.x0 (.own 1) oldBs` and `fragAnonRange rb.x0 size`: synchronously zero-fills
    `[rb.x0, rb.x0 + size)` to `ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8)`, preserves
    `fragAnonRange rb.x0 size`, leaves `physMemAvail` and mapping permissions unchanged, and
    returns `0`. -/
public theorem wpOneStep_madvise_dontneed {oldBs : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hlen : oldBs.length = AsmCore.pageAlignUp rb.x1.toNat) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsToBytes rb.x0 (.own 1) oldBs ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  have hle64 : oldBs.length ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  have hreg : RawMunmapRegionCore (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) oldBs) rb.x0
      (AsmCore.pageAlignUp rb.x1.toNat) (AsmCore.pageAlignUp rb.x1.toNat) := by
    simpa only [hlen] using RawMunmapRegionCore.ptsTo rb.x0 oldBs hle64
  simpa only [ofLinux_fragPtsTo, ← ptsToBytes_eq] using
    wpOneStep_madvise_dontneed_raw (Extra := Extra) (prog := prog) (stop := stop) (W := W)
      (tid := tid) (E := E) (pc := pc) (rb := rb) (r := r)
      hthreads hsvc halign hnr hadv hpg hlen_pos hlim hreg

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED` (`4`) over uninitialized exclusive bytes
    `fragPtsToUninit rb.x0 size` and `fragAnonRange rb.x0 size`: synchronously zero-fills
    `[rb.x0, rb.x0 + size)` to `ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8)`, preserves
    `fragAnonRange rb.x0 size`, leaves `physMemAvail` and mapping permissions unchanged, and
    returns `0`. -/
public theorem wpOneStep_madvise_dontneed_uninit
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragPtsToUninit rb.x0 size)) ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  have hle64 : AsmCore.pageAlignUp rb.x1.toNat ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  simpa only [ofLinux_fragPtsToUninit] using
    wpOneStep_madvise_dontneed_raw (Extra := Extra) (prog := prog) (stop := stop) (W := W)
      (tid := tid) (E := E) (pc := pc) (rb := rb) (r := r)
      hthreads hsvc halign hnr hadv hpg hlen_pos hlim
      (RawMunmapRegionCore.uninit rb.x0 (AsmCore.pageAlignUp rb.x1.toNat) hle64)

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED` (`4`) and zero length (`rb.x1 = 0#64`): no-op
    returning `0` without modifying memory or requiring byte ownership. -/
public theorem wpOneStep_madvise_dontneed_zero
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, s.readReg64 .x8 = SYS_MADVISE →
      (prog.svc s sRaw ↔
        AsmCore.execMadviseRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hx8 => by
    rw [hsvc, syscall_standard_of_find hx8 rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MADVISE) (rb := rb) (r := r)
    hthreads halign hnr (by decide) ⟨rfl, rfl, rfl⟩
    (fun _ _ ⟨_, hf⟩ => hf ▸ ⟨rfl, rfl, rfl⟩)
    hdisp
    (execMadviseRel_perm_dontneed Arm64.arm64Abi (args := arm64ArgsOfRegs rb) hadv)
    (linuxStep_madviseRel_zero (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) (Or.inl hadv) hpg hlen0 hlim)
  have hpre : (iprop(emp) : MtIPropFor Extra) ⊢ ownMtFrag (atTid mainTid (ofLinux {})) := by
    simp only [ofLinux_unit, atTid_unit, ownMtFrag_unit]; exact .rfl
  have hpost : ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux {})) ⊢ iprop(emp) := by
    simp only [ofLinux_unit, atTid_unit, ownMtFrag_unit]; exact .rfl
  refine (sep_mono .rfl (sep_mono .rfl (emp_sep.mpr.trans (sep_mono hpre .rfl)))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact sep_pure_intro_l htn (sep_mono .rfl ((sep_mono hpost .rfl).trans emp_sep.mp))))

/-- Partial-correctness CPS step rule for `SYS_madvise(MADV_DONTNEED)` over any owned
    `RawMunmapRegionCore f rb.x0 size size` and `fragAnonRange rb.x0 size`, minting `£ 1`. -/
public theorem wpStop_madvise_dontneed_raw {f : LinuxMemFrag} {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)
      (AsmCore.pageAlignUp rb.x1.toNat))
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ownMtFrag (atTid mainTid (ofLinux f)) ∗
                        ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                   ptsToBytes rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) ∗
                   ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := F)
    (wpOneStep_madvise_dontneed_raw hthreads hsvc halign hnr hadv hpg hlen_pos hlim hreg)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Partial-correctness CPS step rule for `SYS_madvise(MADV_DONTNEED)` over initialized exclusive
    bytes `ptsToBytes rb.x0 (.own 1) oldBs` and `fragAnonRange rb.x0 size`, minting `£ 1`. -/
public theorem wpStop_madvise_dontneed {oldBs : List (BitVec 8)} {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hlen : oldBs.length = AsmCore.pageAlignUp rb.x1.toNat)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ptsToBytes rb.x0 (.own 1) oldBs ∗
                        ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                   ptsToBytes rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) ∗
                   ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := F)
    (wpOneStep_madvise_dontneed hthreads hsvc halign hnr hadv hpg hlen_pos hlim hlen)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED_LOCKED` (`24`) over any owned RW
    `RawMunmapRegionCore f rb.x0 size size` and `fragAnonRange rb.x0 size`: synchronously
    zero-fills `[rb.x0, rb.x0 + size)` to `ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8)`,
    preserves `fragAnonRange rb.x0 size`, and returns `0`. -/
public theorem wpOneStep_madvise_dontneed_locked_raw {f : LinuxMemFrag}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)
      (AsmCore.pageAlignUp rb.x1.toNat)) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMadviseRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MADVISE) (rb := rb) (r := r)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_op (sharedLinuxOnly_of_rawMunmapRegionCore hreg) ⟨rfl, rfl, rfl⟩)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_madviseRel_dontneed_locked (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hadv hpg hlen_pos hlim hreg)
    (fun _ _ ⟨_, hf⟩ a ag hc => by
      subst hf
      simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragAnonRange] at hc
      cases hc)
  have hpre :
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux f)) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) ⊢
      ownMtFrag (atTid mainTid (ofLinux (f • LinuxMemFrag.fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) := by
    simp only [ofLinux_op, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op]; exact .rfl
  have hpost :
      ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux
        (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) •
          LinuxMemFrag.fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) ⊢
      iprop(ptsToBytes rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) := by
    simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op,
      ← ptsToBytes_eq]; exact .rfl
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          (ownMtFrag (atTid mainTid (ofLinux f)) ∗
           ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)))) ∗
          exclMonAt tid r ∗ erasedTrace)).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact (sep_pure_intro_l htn (sep_mono .rfl (sep_mono hpost .rfl))).trans
            (entails_of_eq (by ac_rfl))))

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED_LOCKED` (`24`) over initialized exclusive bytes
    `ptsToBytes rb.x0 (.own 1) oldBs` and `fragAnonRange rb.x0 size`. -/
public theorem wpOneStep_madvise_dontneed_locked {oldBs : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hlen : oldBs.length = AsmCore.pageAlignUp rb.x1.toNat) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsToBytes rb.x0 (.own 1) oldBs ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  have hle64 : oldBs.length ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  have hreg : RawMunmapRegionCore (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) oldBs) rb.x0
      (AsmCore.pageAlignUp rb.x1.toNat) (AsmCore.pageAlignUp rb.x1.toNat) := by
    simpa only [hlen] using RawMunmapRegionCore.ptsTo rb.x0 oldBs hle64
  simpa only [ofLinux_fragPtsTo, ← ptsToBytes_eq] using
    wpOneStep_madvise_dontneed_locked_raw (Extra := Extra) (prog := prog) (stop := stop) (W := W)
      (tid := tid) (E := E) (pc := pc) (rb := rb) (r := r)
      hthreads hsvc halign hnr hadv hpg hlen_pos hlim hreg

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED_LOCKED` (`24`) over uninitialized exclusive bytes
    `fragPtsToUninit rb.x0 size` and `fragAnonRange rb.x0 size`. -/
public theorem wpOneStep_madvise_dontneed_locked_uninit
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragPtsToUninit rb.x0 size)) ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ptsToBytes rb.x0 (.own 1) (List.replicate size 0#8) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  have hle64 : AsmCore.pageAlignUp rb.x1.toNat ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  simpa only [ofLinux_fragPtsToUninit] using
    wpOneStep_madvise_dontneed_locked_raw (Extra := Extra) (prog := prog) (stop := stop) (W := W)
      (tid := tid) (E := E) (pc := pc) (rb := rb) (r := r)
      hthreads hsvc halign hnr hadv hpg hlen_pos hlim
      (RawMunmapRegionCore.uninit rb.x0 (AsmCore.pageAlignUp rb.x1.toNat) hle64)

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED_LOCKED` (`24`) and zero length (`rb.x1 = 0#64`). -/
public theorem wpOneStep_madvise_dontneed_locked_zero
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMadviseRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MADVISE) (rb := rb) (r := r)
    hthreads halign hnr (by decide) ⟨rfl, rfl, rfl⟩
    (fun _ _ ⟨_, hf⟩ => hf ▸ ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_madviseRel_dontneed_locked_zero (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hadv hpg hlen0 hlim)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  have hpre : (iprop(emp) : MtIPropFor Extra) ⊢ ownMtFrag (atTid mainTid (ofLinux {})) := by
    simp only [ofLinux_unit, atTid_unit, ownMtFrag_unit]; exact .rfl
  have hpost : ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux {})) ⊢ iprop(emp) := by
    simp only [ofLinux_unit, atTid_unit, ownMtFrag_unit]; exact .rfl
  refine (sep_mono .rfl (sep_mono .rfl (emp_sep.mpr.trans (sep_mono hpre .rfl)))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact sep_pure_intro_l htn (sep_mono .rfl ((sep_mono hpost .rfl).trans emp_sep.mp))))

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED_LOCKED` (`24`) on an owned `PROT_NONE` anonymous
    region (`fragProtNone rb.x0 size ∗ fragAnonRange rb.x0 size`): returns `0` and preserves both
    resources. -/
public theorem wpOneStep_madvise_dontneed_locked_protNone
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragProtNone rb.x0 size)) ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ownMtFrag (atTid mainTid (fragProtNone rb.x0 size)) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  intro size
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMadviseRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MADVISE) (rb := rb) (r := r)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_madviseRel_dontneed_locked_protNone (env := arm64SyscallEnv)
      (args := arm64ArgsOfRegs rb) (onExit := fun _ => False) (onOom := fun _ _ => False)
      hadv hpg hlen_pos hlim)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  have hpre :
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragProtNone rb.x0 size)) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size))) ⊢
      ownMtFrag (atTid mainTid (ofLinux
        (LinuxMemFrag.fragProtNone rb.x0 size • LinuxMemFrag.fragAnonRange rb.x0 size))) := by
    simp only [ofLinux_op, ofLinux_fragProtNone, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op]
    exact .rfl
  have hpost :
      ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux
        (LinuxMemFrag.fragProtNone rb.x0 size • LinuxMemFrag.fragAnonRange rb.x0 size))) ⊢
      iprop(ownMtFrag (atTid mainTid (fragProtNone rb.x0 size)) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size))) := by
    simp only [ofLinux_op, ofLinux_fragProtNone, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op]
    exact .rfl
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          (ownMtFrag (atTid mainTid (fragProtNone rb.x0 size)) ∗
           ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size))) ∗
          exclMonAt tid r ∗ erasedTrace)).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact (sep_pure_intro_l htn (sep_mono .rfl (sep_mono hpost .rfl))).trans
            (entails_of_eq (by ac_rfl))))

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED_LOCKED` (`24`) on an owned zero-filled `PROT_NONE`
    anonymous region (`fragProtNoneZero rb.x0 size ∗ fragAnonRange rb.x0 size`): returns `0` and
    preserves both resources. -/
public theorem wpOneStep_madvise_dontneed_locked_protNoneZero
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  intro size
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMadviseRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MADVISE) (rb := rb) (r := r)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_madviseRel_dontneed_locked_protNoneZero (env := arm64SyscallEnv)
      (args := arm64ArgsOfRegs rb) (onExit := fun _ => False) (onOom := fun _ _ => False)
      hadv hpg hlen_pos hlim)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  have hpre :
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size))) ⊢
      ownMtFrag (atTid mainTid (ofLinux
        (LinuxMemFrag.fragProtNoneZero rb.x0 size • LinuxMemFrag.fragAnonRange rb.x0 size))) := by
    simp only [ofLinux_op, ofLinux_fragProtNoneZero, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op]
    exact .rfl
  have hpost :
      ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux
        (LinuxMemFrag.fragProtNoneZero rb.x0 size • LinuxMemFrag.fragAnonRange rb.x0 size))) ⊢
      iprop(ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size))) := by
    simp only [ofLinux_op, ofLinux_fragProtNoneZero, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op]
    exact .rfl
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          (ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 size)) ∗
           ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size))) ∗
          exclMonAt tid r ∗ erasedTrace)).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact (sep_pure_intro_l htn (sep_mono .rfl (sep_mono hpost .rfl))).trans
            (entails_of_eq (by ac_rfl))))

/-- `SYS_madvise` (`233`) with any no-op hint (`isMadviseNoopHint rb.x2 = true`, covering
    `MADV_NOHUGEPAGE`, `MADV_HUGEPAGE`, `MADV_NORMAL`, `MADV_WILLNEED`, `MADV_COLD`,
    `MADV_PAGEOUT`, etc.) over any owned `RawMunmapRegionCore f rb.x0 size refund` and
    `fragAnonRange rb.x0 size`: returns `0` and preserves `f` and `fragAnonRange rb.x0 size`. -/
public theorem wpOneStep_madvise_noop {f : LinuxMemFrag} {refund : Nat}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE)
    (hadv : isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x0 (AsmCore.pageAlignUp rb.x1.toNat) refund) :
    let size := AsmCore.pageAlignUp rb.x1.toNat
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗
          ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         ownMtFrag (atTid mainTid (ofLinux f)) ∗
                         ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size)) ∗
                         exclMonAt tid none)) := by
  intro size
  let fBoth := f • LinuxMemFrag.fragAnonRange rb.x0 size
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMadviseRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MADVISE) (rb := rb) (r := r)
    (fPre := fBoth)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_op (sharedLinuxOnly_of_rawMunmapRegionCore hreg) ⟨rfl, rfl, rfl⟩)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_op (sharedLinuxOnly_of_rawMunmapRegionCore hreg) ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_madviseRel_noop (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hadv hpg hlen_pos hlim hreg)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  have hpre : iprop(ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux f)) ∗
      ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size))) ⊢
      ownMtFrag (atTid mainTid (ofLinux fBoth)) := by
    simp only [fBoth, ofLinux_op, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op]; exact .rfl
  have hpost : ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux fBoth)) ⊢
      iprop(ownMtFrag (atTid mainTid (ofLinux f)) ∗
            ownMtFrag (atTid mainTid (fragAnonRange rb.x0 size))) := by
    simp only [fBoth, ofLinux_op, ofLinux_fragAnonRange, atTid_op, ownMtFrag_op]; exact .rfl
  refine (entails_of_eq (by ac_rfl)).trans
    (((sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
      (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
        exists_elim fun ret => exists_elim fun fPost' =>
          sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
            subst hret; subst hf
            exact sep_pure_intro_l htn (sep_mono .rfl (sep_mono hpost .rfl))))).trans
      (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => entails_of_eq (by ac_rfl)))

/-- `SYS_madvise` (`233`) with any no-op hint (`isMadviseNoopHint rb.x2 = true`) and zero length
    (`rb.x1 = 0#64`): returns `0` without requiring byte ownership. -/
public theorem wpOneStep_madvise_noop_zero
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE)
    (hadv : isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := 0#64 } ∗
                         exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execMadviseRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]; rfl
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_MADVISE) (rb := rb) (r := r)
    hthreads halign hnr (by decide) ⟨rfl, rfl, rfl⟩
    (fun _ _ ⟨_, hf⟩ => hf ▸ ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_madviseRel_zero (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False)
      (Or.inr (Or.inr (Or.inr hadv))) hpg hlen0 hlim)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  have hpre : (iprop(emp) : MtIPropFor Extra) ⊢ ownMtFrag (atTid mainTid (ofLinux {})) := by
    simp only [ofLinux_unit, atTid_unit, ownMtFrag_unit]; exact .rfl
  have hpost : ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux {})) ⊢ iprop(emp) := by
    simp only [ofLinux_unit, atTid_unit, ownMtFrag_unit]; exact .rfl
  refine (sep_mono .rfl (sep_mono .rfl (emp_sep.mpr.trans (sep_mono hpre .rfl)))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact sep_pure_intro_l htn (sep_mono .rfl ((sep_mono hpost .rfl).trans emp_sep.mp))))

/-- Partial-correctness CPS step rule for `SYS_madvise(MADV_DONTNEED_LOCKED)` over any owned RW
    `RawMunmapRegionCore f rb.x0 size size` and `fragAnonRange rb.x0 size`, minting `£ 1`. -/
public theorem wpStop_madvise_dontneed_locked_raw {f : LinuxMemFrag} {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x0 (AsmCore.pageAlignUp rb.x1.toNat)
      (AsmCore.pageAlignUp rb.x1.toNat))
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ownMtFrag (atTid mainTid (ofLinux f)) ∗
                        ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                   ptsToBytes rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) ∗
                   ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := F)
    (wpOneStep_madvise_dontneed_locked_raw hthreads hsvc halign hnr hadv hpg hlen_pos hlim hreg)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Partial-correctness CPS step rule for `SYS_madvise(MADV_DONTNEED_LOCKED)` over initialized
    exclusive bytes `ptsToBytes rb.x0 (.own 1) oldBs` and `fragAnonRange rb.x0 size`, minting `£ 1`. -/
public theorem wpStop_madvise_dontneed_locked {oldBs : List (BitVec 8)} {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hlen : oldBs.length = AsmCore.pageAlignUp rb.x1.toNat)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ptsToBytes rb.x0 (.own 1) oldBs ∗
                        ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                   ptsToBytes rb.x0 (.own 1) (List.replicate (AsmCore.pageAlignUp rb.x1.toNat) 0#8) ∗
                   ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := F)
    (wpOneStep_madvise_dontneed_locked hthreads hsvc halign hnr hadv hpg hlen_pos hlim hlen)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Partial-correctness CPS step rule for `SYS_madvise(MADV_DONTNEED_LOCKED)` on a zero-filled
    `PROT_NONE` anonymous region (`fragProtNoneZero ∗ fragAnonRange`), minting `£ 1`. -/
public theorem wpStop_madvise_dontneed_locked_protNoneZero {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE) (hadv : rb.x2 = MADV_DONTNEED_LOCKED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                   ownMtFrag (atTid mainTid (fragProtNoneZero rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                   ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := F)
    (wpOneStep_madvise_dontneed_locked_protNoneZero hthreads hsvc halign hnr hadv hpg hlen_pos hlim)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- Partial-correctness CPS step rule for `SYS_madvise` with any no-op hint over any owned
    `RawMunmapRegionCore f rb.x0 size refund`, minting `£ 1`. -/
public theorem wpStop_madvise_noop {f : LinuxMemFrag} {refund : Nat} {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_MADVISE)
    (hadv : isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0) (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + AsmCore.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x0 (AsmCore.pageAlignUp rb.x1.toNat) refund)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ownMtFrag (atTid mainTid (ofLinux f)) ∗
                        ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := 0#64 } ∗
                   ownMtFrag (atTid mainTid (ofLinux f)) ∗
                   ownMtFrag (atTid mainTid (fragAnonRange rb.x0 (AsmCore.pageAlignUp rb.x1.toNat))) ∗
                   exclMonAt tid none ∗ F) ⊢
      wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc :=
  wpStop_step_run_lc (R := F)
    (wpOneStep_madvise_noop hthreads hsvc halign hnr hadv hpg hlen_pos hlim hreg)
    (hsplit.trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-- `SYS_prctl` (`167`) `PR_SET_VMA` / `PR_SET_VMA_ANON_NAME` clearing the VMA name (`rb.x4 = 0#64`)
    over any owned `RawMunmapRegionCore f rb.x2 (pageAlignUp rb.x3.toNat) refund` (including `{}`
    when `rb.x3 = 0#64`): preserves `f` (and any framed `fragAnonRange`) and returns one of
    `{0, -EINVAL, -ENOMEM, -EAGAIN, -EBADF}`. -/
public theorem wpOneStep_prctl_set_vma_anon_name_clear {f : LinuxMemFrag} {refund : Nat}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_PRCTL)
    (hopt : rb.x0.truncate 32 = PR_SET_VMA)
    (hsub : rb.x1 = PR_SET_VMA_ANON_NAME)
    (hnull : rb.x4 = 0#64)
    (hpg : rb.x2.toNat % PAGE_SIZE = 0)
    (hlim : rb.x2.toNat + AsmCore.pageAlignUp rb.x3.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x2 (AsmCore.pageAlignUp rb.x3.toNat) refund) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧
                 (ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF)⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execPrctlRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]
  have hmapped : ∀ m os, LinuxMemRel arm64SyscallEnv.cfg m os f → rb.x3 ≠ 0#64 →
      m.allPerm (fun p => !p.frozen) rb.x2 ((rb.x3.toNat + 4095) / 4096 * 4096) = true ∧
      m.allPerm (·.mapped) rb.x2 ((rb.x3.toNat + 4095) / 4096 * 4096) = true := by
    intro m os hrel _
    have hrel0 : LinuxMemRel arm64SyscallEnv.cfg m os (f • {}) := by
      simpa only [LinuxMemFrag.op_empty] using hrel
    obtain ⟨_, _, hall_nf, hall_mp, _, _⟩ := linuxMemRel_rawMunmapRegion_props hreg hrel0
    exact ⟨hall_nf, hall_mp⟩
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_PRCTL) (rb := rb) (r := r)
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_of_rawMunmapRegionCore hreg)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_of_rawMunmapRegionCore hreg)
    hdisp
    (linuxStep_prctl_set_vma_anon_name_clear (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False)
      hopt hsub hnull hpg hlim hmapped)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  refine hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
    exists_elim fun ret => exists_elim fun fPost' =>
      sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
        subst hf
        refine Entails.trans ?_ (exists_intro ret)
        exact sep_pure_intro_l ⟨htn, hret⟩ .rfl)

/-- `SYS_prctl` (`167`) `PR_SET_VMA` / `PR_SET_VMA_ANON_NAME` setting the VMA name from a readable
    NUL-terminated string `name ++ 0#8 :: rest` at `rb.x4` (`name.length < ANON_VMA_NAME_MAX_LEN`,
    any `dq`, including `.discard` for `.rodata` literals) over any owned
    `RawMunmapRegionCore f rb.x2 (pageAlignUp rb.x3.toNat) refund`: preserves `f` and the name
    bytes (and any framed `fragAnonRange`), returning one of
    `{0, -EINVAL, -ENOMEM, -EAGAIN, -EBADF}`. -/
public theorem wpOneStep_prctl_set_vma_anon_name_set {f : LinuxMemFrag} {refund : Nat}
    {dq : Iris.DFrac} {name rest : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_PRCTL)
    (hopt : rb.x0.truncate 32 = PR_SET_VMA)
    (hsub : rb.x1 = PR_SET_VMA_ANON_NAME)
    (hnonnull : rb.x4 ≠ 0#64)
    (hlen_name : name.length < ANON_VMA_NAME_MAX_LEN)
    (hnul : ∀ b ∈ name, b ≠ 0#8)
    (hpg : rb.x2.toNat % PAGE_SIZE = 0)
    (hlim : rb.x2.toNat + AsmCore.pageAlignUp rb.x3.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x2 (AsmCore.pageAlignUp rb.x3.toNat) refund) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (ofLinux f)) ∗
          ptsToBytes rb.x4 dq (name ++ 0#8 :: rest) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => ∃ ret : BitVec 64,
          iprop(⌜tn = .runnable (pc + 4#64) ∧
                 (ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF)⌝ ∗
                regsOwnAt tid { rb with x0 := ret } ∗
                ownMtFrag (atTid mainTid (ofLinux f)) ∗
                ptsToBytes rb.x4 dq (name ++ 0#8 :: rest) ∗
                exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, MachineRegs.ofState s = rb →
      (prog.svc s sRaw ↔
        AsmCore.execPrctlRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hrb => by
    rw [hsvc, syscall_standard_of_find (readReg64_x8 hrb ▸ hnr) rfl]
  have hmapped : ∀ m os, LinuxMemRel arm64SyscallEnv.cfg m os f → rb.x3 ≠ 0#64 →
      m.allPerm (fun p => !p.frozen) rb.x2 ((rb.x3.toNat + 4095) / 4096 * 4096) = true ∧
      m.allPerm (·.mapped) rb.x2 ((rb.x3.toNat + 4095) / 4096 * 4096) = true := by
    intro m os hrel _
    have hrel0 : LinuxMemRel arm64SyscallEnv.cfg m os (f • {}) := by
      simpa only [LinuxMemFrag.op_empty] using hrel
    obtain ⟨_, _, hall_nf, hall_mp, _, _⟩ := linuxMemRel_rawMunmapRegion_props hreg hrel0
    exact ⟨hall_nf, hall_mp⟩
  have hwp := wpOneStep_linuxSyscallStep_regs (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_PRCTL) (rb := rb) (r := r)
    (fPre := f • LinuxMemFrag.fragPtsTo rb.x4 dq (name ++ 0#8 :: rest))
    hthreads halign hnr (by decide)
    (sharedLinuxOnly_op (sharedLinuxOnly_of_rawMunmapRegionCore hreg) ⟨rfl, rfl, rfl⟩)
    (fun _ _ ⟨_, hf⟩ => hf ▸ sharedLinuxOnly_op (sharedLinuxOnly_of_rawMunmapRegionCore hreg) ⟨rfl, rfl, rfl⟩)
    hdisp
    (linuxStep_prctl_set_vma_anon_name_set (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False)
      hopt hsub hnonnull hlen_name hnul hpg hlim hmapped)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by rw [hf] at hc; exact hc)
  have hpre :
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux f)) ∗
            ptsToBytes rb.x4 dq (name ++ 0#8 :: rest)) ⊢
      ownMtFrag (atTid mainTid (ofLinux
        (f • LinuxMemFrag.fragPtsTo rb.x4 dq (name ++ 0#8 :: rest)))) := by
    simp only [ofLinux_op, ofLinux_fragPtsTo, atTid_op, ownMtFrag_op, ← ptsToBytes_eq]
    exact .rfl
  have hpost :
      ownMtFrag (Extra := Extra) (atTid mainTid (ofLinux
        (f • LinuxMemFrag.fragPtsTo rb.x4 dq (name ++ 0#8 :: rest)))) ⊢
      iprop(ownMtFrag (atTid mainTid (ofLinux f)) ∗
            ptsToBytes rb.x4 dq (name ++ 0#8 :: rest)) := by
    simp only [ofLinux_op, ofLinux_fragPtsTo, atTid_op, ownMtFrag_op, ← ptsToBytes_eq]
    exact .rfl
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          (ownMtFrag (atTid mainTid (ofLinux f)) ∗
           ptsToBytes rb.x4 dq (name ++ 0#8 :: rest)) ∗
          exclMonAt tid r ∗ erasedTrace)).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hf
          refine Entails.trans ?_ (exists_intro ret)
          exact sep_pure_intro_l ⟨htn, hret⟩
            ((sep_mono .rfl (sep_mono hpost .rfl)).trans (entails_of_eq (by ac_rfl)))))

/-- Partial-correctness CPS step rule for `SYS_prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, ..., NULL)`
    over any owned `RawMunmapRegionCore f rb.x2 (pageAlignUp rb.x3.toNat) refund`, minting `£ 1`. -/
public theorem wpStop_prctl_set_vma_anon_name_clear {f : LinuxMemFrag} {refund : Nat}
    {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_PRCTL)
    (hopt : rb.x0.truncate 32 = PR_SET_VMA)
    (hsub : rb.x1 = PR_SET_VMA_ANON_NAME)
    (hnull : rb.x4 = 0#64)
    (hpg : rb.x2.toNat % PAGE_SIZE = 0)
    (hlim : rb.x2.toNat + AsmCore.pageAlignUp rb.x3.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x2 (AsmCore.pageAlignUp rb.x3.toNat) refund)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ownMtFrag (atTid mainTid (ofLinux f)) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : ∀ ret : BitVec 64,
      (ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid none ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (R := F)
    (B := iprop(∃ ret : BitVec 64,
      ⌜ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF⌝ ∗
      regsOwnAt tid { rb with x0 := ret } ∗
      ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid none))
    ((wpOneStep_prctl_set_vma_anon_name_clear hthreads hsvc halign hnr hopt hsub hnull hpg hlim hreg).trans
      (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => exists_elim fun ret =>
        sep_pure_elim_l fun ⟨htn, hret⟩ =>
          sep_pure_intro_l htn (by
            refine Entails.trans ?_ (exists_intro ret)
            exact sep_pure_intro_l hret .rfl)))
    (hsplit.trans (entails_of_eq (by ac_rfl))) ?_
  refine (entails_of_eq (by ac_rfl) :
    iprop((£ 1 : MtIPropFor Extra) ∗
      (∃ ret : BitVec 64,
        ⌜ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF⌝ ∗
        regsOwnAt tid { rb with x0 := ret } ∗
        ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid none) ∗ F) ⊢
    iprop((∃ ret : BitVec 64,
        ⌜ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF⌝ ∗
        regsOwnAt tid { rb with x0 := ret } ∗
        ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid none) ∗
      ((£ 1 : MtIPropFor Extra) ∗ F))).trans ?_
  refine wand_elim (exists_elim fun ret => wand_intro ?_)
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(⌜ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF⌝ ∗
      ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗
       ownMtFrag (atTid mainTid (ofLinux f)) ∗ exclMonAt tid none ∗ F))).trans ?_
  exact sep_pure_elim_l (hcont ret)

/-- Partial-correctness CPS step rule for `SYS_prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, ..., name)`
    over any owned `RawMunmapRegionCore f rb.x2 (pageAlignUp rb.x3.toNat) refund`, minting `£ 1`. -/
public theorem wpStop_prctl_set_vma_anon_name_set {f : LinuxMemFrag} {refund : Nat}
    {dq : Iris.DFrac} {name rest : List (BitVec 8)} {P F : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_PRCTL)
    (hopt : rb.x0.truncate 32 = PR_SET_VMA)
    (hsub : rb.x1 = PR_SET_VMA_ANON_NAME)
    (hnonnull : rb.x4 ≠ 0#64)
    (hlen_name : name.length < ANON_VMA_NAME_MAX_LEN)
    (hnul : ∀ b ∈ name, b ≠ 0#8)
    (hpg : rb.x2.toNat % PAGE_SIZE = 0)
    (hlim : rb.x2.toNat + AsmCore.pageAlignUp rb.x3.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegionCore f rb.x2 (AsmCore.pageAlignUp rb.x3.toNat) refund)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗ regsOwnAt tid rb ∗
                        ownMtFrag (atTid mainTid (ofLinux f)) ∗
                        ptsToBytes rb.x4 dq (name ++ 0#8 :: rest) ∗
                        exclMonAt tid r ∗ erasedTrace ∗ F))
    (hcont : ∀ ret : BitVec 64,
      (ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF) →
      iprop((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗
            ownMtFrag (atTid mainTid (ofLinux f)) ∗
            ptsToBytes rb.x4 dq (name ++ 0#8 :: rest) ∗ exclMonAt tid none ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  refine wpStop_step_run_lc (R := F)
    (B := iprop(∃ ret : BitVec 64,
      ⌜ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF⌝ ∗
      regsOwnAt tid { rb with x0 := ret } ∗
      ownMtFrag (atTid mainTid (ofLinux f)) ∗
      ptsToBytes rb.x4 dq (name ++ 0#8 :: rest) ∗ exclMonAt tid none))
    ((wpOneStep_prctl_set_vma_anon_name_set hthreads hsvc halign hnr hopt hsub hnonnull
        hlen_name hnul hpg hlim hreg).trans
      (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => exists_elim fun ret =>
        sep_pure_elim_l fun ⟨htn, hret⟩ =>
          sep_pure_intro_l htn (by
            refine Entails.trans ?_ (exists_intro ret)
            exact sep_pure_intro_l hret .rfl)))
    (hsplit.trans (entails_of_eq (by ac_rfl))) ?_
  refine (entails_of_eq (by ac_rfl) :
    iprop((£ 1 : MtIPropFor Extra) ∗
      (∃ ret : BitVec 64,
        ⌜ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF⌝ ∗
        regsOwnAt tid { rb with x0 := ret } ∗
        ownMtFrag (atTid mainTid (ofLinux f)) ∗
        ptsToBytes rb.x4 dq (name ++ 0#8 :: rest) ∗ exclMonAt tid none) ∗ F) ⊢
    iprop((∃ ret : BitVec 64,
        ⌜ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF⌝ ∗
        regsOwnAt tid { rb with x0 := ret } ∗
        ownMtFrag (atTid mainTid (ofLinux f)) ∗
        ptsToBytes rb.x4 dq (name ++ 0#8 :: rest) ∗ exclMonAt tid none) ∗
      ((£ 1 : MtIPropFor Extra) ∗ F))).trans ?_
  refine wand_elim (exists_elim fun ret => wand_intro ?_)
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(⌜ret = 0#64 ∨ ret = -EINVAL ∨ ret = -ENOMEM ∨ ret = -AsmCore.EAGAIN ∨ ret = -EBADF⌝ ∗
      ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid { rb with x0 := ret } ∗
       ownMtFrag (atTid mainTid (ofLinux f)) ∗
       ptsToBytes rb.x4 dq (name ++ 0#8 :: rest) ∗ exclMonAt tid none ∗ F))).trans ?_
  exact sep_pure_elim_l (hcont ret)

private theorem wpOneStep_read_stdin_core {fBuf fPost : LinuxMemFrag} {rem : List (BitVec 8)}
    {retVal : BitVec 64} {A B C D : MtIPropFor Extra}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hshBuf : SharedLinuxOnly fBuf) (hshPost : SharedLinuxOnly fPost)
    (hstep : LinuxSyscallStep arm64SyscallEnv (SyscallHandlerRel.ofFn AsmCore.execRead)
      (arm64ArgsOfRegs rb) (fBuf • LinuxMemFrag.fragStdin rem)
      (fun _ => False) (fun _ _ => False) (fun ret f => ret = retVal ∧ f = fPost))
    (hpre : iprop(A ∗ B) ⊢ ownMtFrag (atTid mainTid (ofLinux (fBuf • LinuxMemFrag.fragStdin rem))))
    (hpost : ownMtFrag (atTid mainTid (ofLinux fPost)) ⊢ iprop(C ∗ D))
    (hcodePost : ∀ a ag, fPost.codeMem a = some ag →
      (fBuf • LinuxMemFrag.fragStdin rem).codeMem a = some ag := by
      intro a ag hc
      simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
        LinuxMemFrag.fragStdin]
      try cases hc) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ A ∗ B ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := retVal } ∗ C ∗ D ∗ exclMonAt tid none)) := by
  have hdisp : ∀ s sRaw : Arm64.State, s.readReg64 .x8 = SYS_READ →
      (prog.svc s sRaw ↔
        AsmCore.execReadRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
          (fun res => sRaw = Arm64.applySyscallResult s res)) := fun s sRaw hx8 => by
    rw [hsvc]; unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [hx8]; rfl
  have hstepRel := linuxSyscallStep_execReadRel_of_execRead (fun m os hrel => by
    obtain ⟨pos, hfd0, _, _, _⟩ := linuxMemRel_stdin_full (linuxMemRel_mono_right hrel)
    have hfd0' : os.fs.fds ((0#32 : BitVec 32).zeroExtend 64) = some (stdioStdinFd pos) := hfd0
    obtain ⟨slot, ofd, hsl, _, _, heq⟩ :=
      AtomSep.fs_lookupFdSlot_eq_ok_of_fds (rawFd := 0#32) rfl hfd0'
    simp only [arm64ArgsOfRegs, hfd, FsState.lookupFd, hsl, heq, stdioStdinFd]
    rfl) hstep
  have hwp := wpOneStep_linuxSyscallStep (Extra := Extra) (prog := prog) (stop := stop)
    (W := W) (tid := tid) (E := E) (pc := pc) (nr := SYS_READ) (rb := rb) (r := r)
    hthreads halign hnr (by decide) (sharedLinuxOnly_op hshBuf ⟨rfl, rfl, rfl⟩)
    (fun _ _ ⟨_, hf⟩ => hf ▸ hshPost) hdisp
    (execReadRel_perm Arm64.arm64Abi (arm64ArgsOfRegs rb)) hstepRel
    (fun _ _ ⟨_, hf⟩ a ag hc => hcodePost a ag (hf ▸ hc))
  refine (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗ (A ∗ B) ∗
          exclMonAt tid r ∗ erasedTrace)).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono hpre .rfl))).trans
    (hwp.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      exists_elim fun ret => exists_elim fun fPost' =>
        sep_pure_elim_l fun ⟨htn, hret, hf⟩ => by
          subst hret; subst hf
          exact (sep_pure_intro_l htn (sep_mono .rfl (sep_mono hpost .rfl))).trans
            (entails_of_eq (by ac_rfl))))

/-- `SYS_read` (`63`) on `stdin` (`fd = 0`) into an uninitialized writable buffer. -/
public theorem wpOneStep_read_stdin_uninit {rem : List (BitVec 8)} {bufLen : Nat}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32) (hcnt : rb.x2.toNat = bufLen)
    (hmax : bufLen ≤ MAX_RW_COUNT) (hzero : bufLen = 0 → rb.x1.toNat ≤ USER_VA_LIMIT) :
    let chunk := rem.take bufLen
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ownMtFrag (atTid mainTid (fragPtsToUninit rb.x1 bufLen)) ∗
          ownMtFrag (atTid mainTid (fragStdin rem)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
                         ptsToBytes rb.x1 (.own 1) chunk ∗
                         ownMtFrag (atTid mainTid (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length)
                           (bufLen - chunk.length))) ∗
                         ownMtFrag (atTid mainTid (fragStdin (rem.drop chunk.length))) ∗
                         exclMonAt tid none)) :=
  (wpOneStep_read_stdin_core hthreads hsvc halign hnr hfd ⟨rfl, rfl, rfl⟩
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩))
    (linuxStep_read_stdin (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hfd hcnt hmax hzero)
    (by simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragStdin, atTid_op, ownMtFrag_op]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragStdin,
          atTid_op, ownMtFrag_op, ← ptsToBytes_eq]; exact .rfl)).trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => entails_of_eq (by ac_rfl))

/-- `SYS_read` (`63`) on `stdin` (`fd = 0`) over an initialized exclusive writable buffer. -/
public theorem wpOneStep_read_stdin_ptsTo {oldBs rem : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32) (hlen : oldBs.length = rb.x2.toNat)
    (hmax : oldBs.length ≤ MAX_RW_COUNT) (hzero : oldBs = [] → rb.x1.toNat ≤ USER_VA_LIMIT) :
    let chunk := rem.take oldBs.length
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsToBytes rb.x1 (.own 1) oldBs ∗
          ownMtFrag (atTid mainTid (fragStdin rem)) ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
                         ptsToBytes rb.x1 (.own 1) chunk ∗
                         ownMtFrag (atTid mainTid (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length)
                           (oldBs.length - chunk.length))) ∗
                         ownMtFrag (atTid mainTid (fragStdin (rem.drop chunk.length))) ∗
                         exclMonAt tid none)) :=
  (wpOneStep_read_stdin_core hthreads hsvc halign hnr hfd ⟨rfl, rfl, rfl⟩
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩))
    (linuxStep_read_stdin_ptsTo (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hfd hlen hmax hzero)
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdin, atTid_op, ownMtFrag_op,
          ← ptsToBytes_eq]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragStdin,
          atTid_op, ownMtFrag_op, ← ptsToBytes_eq]; exact .rfl)).trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => entails_of_eq (by ac_rfl))

/-- `SYS_write` (`64`) on `stdout` (`fd = 1`). -/
public theorem wpOneStep_write_stdout {dq : DFrac} {bufBs oldOut : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32) (hcnt : rb.x2.toNat = bufBs.length)
    (hmax : bufBs.length ≤ MAX_RW_COUNT) (hzero : bufBs = [] → rb.x1.toNat ≤ USER_VA_LIMIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsToBytes rb.x1 dq bufBs ∗ ownMtFrag (atTid mainTid (fragStdout oldOut)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := BitVec.ofNat 64 bufBs.length } ∗
                         ptsToBytes rb.x1 dq bufBs ∗
                         ownMtFrag (atTid mainTid (fragStdout (oldOut ++ bufBs))) ∗
                         exclMonAt tid none)) :=
  wpOneStep_det_std2 hthreads hsvc halign hnr (by decide) rfl (fun _ => rfl)
    (fun m os a ha => by rw [execWrite_mem]; exact ha)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (linuxStep_write_stdout (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hfd hcnt hmax hzero)
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdout, atTid_op, ownMtFrag_op,
          ← ptsToBytes_eq]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStdout, atTid_op, ownMtFrag_op,
          ← ptsToBytes_eq]; exact .rfl)

/-- `SYS_write` (`64`) on `stderr` (`fd = 2`). -/
public theorem wpOneStep_write_stderr {dq : DFrac} {bufBs oldErr : List (BitVec 8)}
    (hthreads : prog.threading = .multiThread) (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32) (hcnt : rb.x2.toNat = bufBs.length)
    (hmax : bufBs.length ≤ MAX_RW_COUNT) (hzero : bufBs = [] → rb.x1.toNat ≤ USER_VA_LIMIT) :
    iprop(codeWord (Extra := Extra) pc svc0WordU ∗ regsOwnAt tid rb ∗
          ptsToBytes rb.x1 dq bufBs ∗ ownMtFrag (atTid mainTid (fragStderr oldErr)) ∗
          exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid { rb with x0 := BitVec.ofNat 64 bufBs.length } ∗
                         ptsToBytes rb.x1 dq bufBs ∗
                         ownMtFrag (atTid mainTid (fragStderr (oldErr ++ bufBs))) ∗
                         exclMonAt tid none)) :=
  wpOneStep_det_std2 hthreads hsvc halign hnr (by decide) rfl (fun _ => rfl)
    (fun m os a ha => by rw [execWrite_mem]; exact ha)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (sharedLinuxOnly_op ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)
    (linuxStep_write_stderr (env := arm64SyscallEnv) (args := arm64ArgsOfRegs rb)
      (onExit := fun _ => False) (onOom := fun _ _ => False) hfd hcnt hmax hzero)
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStderr, atTid_op, ownMtFrag_op,
          ← ptsToBytes_eq]; exact .rfl)
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragStderr, atTid_op, ownMtFrag_op,
          ← ptsToBytes_eq]; exact .rfl)

/-! ## 3. Read-Only `MRS rt, TPIDR_EL0` Step Rule -/

/-- Single-step rule for `MRS rt, TPIDR_EL0` (`sysreg = 0x5e82#15`, `isRead = true`).
    Works for any `dq : DFrac` (including `.discard`) and requires no `exclMonAt` token. -/
public theorem wpOneStep_mrs_tpidr {word : BitVec 32} {rt : Reg} {dq : DFrac} {tpVal : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
          tpidrOwnAt tid dq tpVal ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
                         regsOwnAt tid (rb.writeReg64 rt tpVal) ∗ tpidrOwnAt tid dq tpVal)) := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_valid ms)))
    fun ⟨hva, hsig⟩ => ?_
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)))
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  refine pure_elim_keep ((sep_mono sep_elim_left sep_elim_left).trans (sep_comm.mp.trans
    (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hpc halign hdec))) fun hfetch' => ?_
  have hrel_inst : (execInst (.sysReg true 0x5e82#15 rt) (ms.ms.toThreadSingle ts)).Rel
      (execInstPure (.sysReg true 0x5e82#15 rt) (ms.ms.toThreadSingle ts)) := by
    unfold execInst
    rw [show (ms.ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov]
    rfl
  refine sep_pure_intro_l ⟨_, MtStep.exec hge hos_ms hrun haw hfetch' (fun h => by cases h) hrel_inst⟩
    (forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (sep_pure_elim_l fun hmt => ?_)))
  have hms'_eq : ms'_raw = ms.ms.applyThreadSingle os ts
      (execInstPure (.sysReg true 0x5e82#15 rt) (ms.toThreadSingle ts)) ts.exclMon false := by
    cases hmt with
    | exec _ hts2 _ _ hfetch2 _ hex =>
      rw [hos_ms] at hts2; cases hts2; rw [hfetch'] at hfetch2; cases hfetch2
      unfold execInst at hex
      rw [show (ms.ms.toThreadSingle ts).sve.pendingMovprfx = none from hmov] at hex
      have hdet : execInstCore (.sysReg true 0x5e82#15 rt) (ms.ms.toThreadSingle ts) =
          .det (execInstPure (.sysReg true 0x5e82#15 rt) (ms.ms.toThreadSingle ts)) := rfl
      rw [hdet] at hex
      subst hex
      unfold applyThreadExec
      have hmon_eq : (execInstPure (.sysReg true 0x5e82#15 rt) (ms.ms.toThreadSingle ts)).exclMon = ts.exclMon := by
        cases rt <;> rfl
      rw [hmon_eq]; rfl
    | exec_svc _ hts2 _ _ hfetch2 _ _ =>
      rw [hos_ms] at hts2; cases hts2; rw [hfetch'] at hfetch2; cases hfetch2
    | exec_svc_movprfx _ hts2 _ _ hfetch2 _ =>
      rw [hos_ms] at hts2; cases hts2; rw [hfetch'] at hfetch2; cases hfetch2
    | halt_unmapped _ hts2 _ _ _ hfetch2 =>
      rw [hos_ms] at hts2; cases hts2; rw [hfetch'] at hfetch2; cases hfetch2
    | deliver_sig _ _ hts2 _ _ _ hsigd _ =>
      rw [hos_ms] at hts2; cases hts2
      rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hsigd; cases hsigd
    | exec_rt_sigreturn_trampoline _ _ hts2 _ _ hd _ _ =>
      rw [hos_ms] at hts2; cases hts2
      have h0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
    | futex_signal_wake _ _ hts2 _ hwait _ _ =>
      rw [hos_ms] at hts2; cases hts2; rw [haw] at hwait; cases hwait
    | futex_spurious_wake _ hts2 _ hwait _ =>
      rw [hos_ms] at hts2; cases hts2; rw [haw] at hwait; cases hwait
    | futex_deadlock_stutter _ hts2 _ hwait _ _ =>
      rw [hos_ms] at hts2; cases hts2; rw [haw] at hwait; cases hwait
  rw [hms'_eq]
  have hregs_ent :
      iprop((codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
             tpidrOwnAt tid dq tpVal ∗ erasedTrace) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
            ownExclMonAuth ms) ⊢
      ⌜MachineRegs.ofState (ms.toThreadSingle ts) = rb ∧ ts.tpidrEl0 = tpVal⌝ := by
    have hjoin : iprop(regsOwnAt (Extra := Extra) tid rb ∗ tpidrOwnAt tid dq tpVal) ⊢
        ownMtFrag (atTid tid (fragRegs rb • fragTpidr dq tpVal)) := by
      rw [regsOwnAt_eq, tpidrOwnAt_eq, ← ownMtFrag_op, ← atTid_op]
    refine ((sep_mono (sep_elim_right.trans (sep_assoc.mpr.trans (sep_elim_left.trans hjoin)))
      sep_elim_left).trans (sep_comm.mp.trans (ownMtStateAuth_frag_agree ms _))).trans
      (pure_mono fun ⟨_, _, hm⟩ => ?_)
    have h2 : MachineRelProp (ms.toThreadSingle ts) (fragRegs rb • fragTpidr dq tpVal) := by
      simpa only [projectTid_atTid] using ((mtMachineRelProp_threadSingle_iff hts _).mp hm).2.1
    have htp_rel : DfracAgreeOptRel ts.tpidrEl0
        (Iris.ORA.op (some (dq, Iris.toAgree (DiscreteVal.mk tpVal))) none) := by
      have h := ((machineRelProp_iff_linux (ms.toThreadSingle ts) _).mp h2).2.1
      change DfracAgreeOptRel ts.tpidrEl0
        (Iris.ORA.op none (some (dq, Iris.toAgree (DiscreteVal.mk tpVal)))) at h
      rwa [Iris.ORA.comm] at h
    exact ⟨regs_of_fragRegs h2, (dfracAgreeOptRel_op_persist htp_rel).1⟩
  refine pure_elim_keep hregs_ent fun ⟨hrb, htp⟩ => ?_
  let s := ms.toThreadSingle ts; let s' := execInstPure (.sysReg true 0x5e82#15 rt) s
  have hs'_eq : s' = (s.writeReg64 rt s.tpidrEl0).advancePC := rfl
  have hrun' : s'.status = .Running := by rw [hs'_eq]; cases rt <;> exact hrun
  have hpc' : s'.pc = pc + 4#64 := by
    rw [hs'_eq]; cases rt <;> (dsimp only [CpuState.advancePC, CpuState.writeReg64, s]; exact congrArg (· + 4#64) hpc)
  have hmem' : s'.mem = ms.shared.mem := by rw [hs'_eq]; cases rt <;> rfl
  have htp' : s'.tpidrEl0 = ts.tpidrEl0 := by rw [hs'_eq]; cases rt <;> rfl
  have hdit' : s'.dit = ts.dit := by rw [hs'_eq]; cases rt <;> rfl
  have hos' : s'.os = s.os := by rw [hs'_eq]; cases rt <;> rfl
  have hef' : s'.exclFails.length ≤ ts.exclFails.length := by rw [hs'_eq]; cases rt <;> exact Nat.le_refl _
  have hrb' : MachineRegs.ofState s' = rb.writeReg64 rt tpVal := by
    have h1 : MachineRegs.ofState s' = MachineRegs.ofState (s.writeReg64 rt tpVal) := by
      rw [hs'_eq, show s.tpidrEl0 = tpVal from htp]; cases rt <;> rfl
    rw [h1, MachineRegs.ofState_writeReg64, hrb]
  refine ((sep_mono sep_elim_right .rfl).trans (entails_of_eq (by ac_rfl) : _ ⊢
    iprop(((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
           ownExclMonAuth ms ∗ tpidrOwnAt tid dq tpVal) ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
          blockedRegsPoolU ms (ms.nextTid - 1)))).trans ?_
  refine close_applyThreadSingle_step (W := W) (stop := stop) (newMon := ts.exclMon)
    (invOthers := false) hwf hge hl hrun haw hrun' hpc'
    (Res := iprop(regsOwnAt tid (rb.writeReg64 rt tpVal) ∗ tpidrOwnAt tid dq tpVal)) ?_ .rfl
  exact ((sep_mono (mtStateAuth_update_regs_apply (newMon := ts.exclMon) (invOthers := false)
      (rb := rb) hts hva hsig hrb' hmem' htp' hdit' hos' hef')
    (sep_mono (exclMon_step_ro (ms := ms) (ms' := ms.applyThreadSingle tid ts s' ts.exclMon false)
      hmem' (Nat.le_refl _) (exclMonPreserved_applyThreadSingle hts (Or.inr rfl))) .rfl)).trans
    ((sep_mono .rfl bupd_frame_right).trans
      ((bupd_sep_combine .rfl .rfl).trans (bupd_mono (entails_of_eq (by ac_rfl))))))

end StepRules

/-! ## 4. Lossless Initial ELF State Extractors -/

/-- Decompose `ownMtFrag (atTid mainTid (fullStateFragAtConc g s))` into all 17 initial fragments
    without dropping `fragStdin`, `fragFdOwn 1/2`, `fragBrk`, `fragPhysMem`, `fragFdCredit`,
    `fragVaSlotsAt`, or `fragSigActions`. -/
public theorem fullStateFragAtConc_extract_full {Extra : Nat → Iris.GFunctor} (g : VaGranularity)
    (s : Arm64.State) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s)) ⊢
      iprop(ownMtFrag (atTid mainTid (fragStdin s.os.fs.stdin)) ∗
            ownMtFrag (atTid mainTid (fragFdOwn 1#64 (.own 1) stdioOutFd)) ∗
            ownMtFrag (atTid mainTid (fragFdOwn 2#64 (.own 1) stdioOutFd)) ∗
            regsOwnAt mainTid (MachineRegs.ofState s) ∗
            tpidrOwnAt mainTid .discard s.tpidrEl0 ∗
            ownMtFrag (atTid mainTid (fragBrk s.os.brkStart s.os.brk)) ∗
            ownMtFrag (atTid mainTid (fragPhysMem s.os.physMemAvail)) ∗
            ownMtFrag (atTid mainTid (fragFdCredit (freeDynamicFds s.os.fs))) ∗
            ownMtFrag (atTid mainTid (fragVaSlotsAt g (freeVaSlotsAtCore arm64LinuxCpuView.vaCfg g s.mem))) ∗
            ownMtFrag (atTid mainTid (fragSigActions s.os.sigActions)) ∗
            ownMtFrag (atTid mainTid (fragSigAltStack s.os.sigAltStack)) ∗
            ownMtFrag (atTid mainTid (fragSigMask s.os.sigMask)) ∗
            ownMtFrag (atTid mainTid (fragSigPending s.os.sigPending)) ∗
            ownMtFrag (atTid mainTid (fragStdout (ProcessOutcome.traceStreamBytes .stdout s.os.trace))) ∗
            ownMtFrag (atTid mainTid (fragStderr (ProcessOutcome.traceStreamBytes .stderr s.os.trace))) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) s.os.fs.entries)) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag s.mem (fun _ => true)))) := by
  have hfrag :
      let op : MachineFrag → MachineFrag → MachineFrag := (· • ·)
      fullStateFragAtConc g s =
      op (fragStdin s.os.fs.stdin) (op (fragFdOwn 1#64 (.own 1) stdioOutFd)
      (op (fragFdOwn 2#64 (.own 1) stdioOutFd) (op (fragRegs (MachineRegs.ofState s))
      (op (fragTpidr .discard s.tpidrEl0) (op (fragBrk s.os.brkStart s.os.brk)
      (op (fragPhysMem s.os.physMemAvail) (op (fragFdCredit (freeDynamicFds s.os.fs))
      (op (fragVaSlotsAt g (freeVaSlotsAtCore arm64LinuxCpuView.vaCfg g s.mem))
      (op (fragSigActions s.os.sigActions) (op (fragSigAltStack s.os.sigAltStack)
      (op (fragSigMask s.os.sigMask) (op (fragSigPending s.os.sigPending)
      (op (fragStdout (ProcessOutcome.traceStreamBytes .stdout s.os.trace))
      (op (fragStderr (ProcessOutcome.traceStreamBytes .stderr s.os.trace))
      (op (fragFsEntries (.own 1) s.os.fs.entries)
        (memPoolFrag s.mem (fun _ => true))))))))))))))))) := by
    intro op
    have pushL : ∀ (a b : MachineFrag) (tp : BitVec 64), a.tpidr = none →
        ({ op a b with tpidr := some (DFrac.discard, Iris.toAgree (DiscreteVal.mk tp)) } : MachineFrag) =
          op a { b with tpidr := some (DFrac.discard, Iris.toAgree (DiscreteVal.mk tp)) } := fun a b tp ha => by
      refine MachineFragCore.ext rfl ?_ rfl rfl rfl rfl rfl
      change some _ = (a.tpidr • some (DFrac.discard, Iris.toAgree (DiscreteVal.mk tp)) : Option _)
      rw [ha]; rfl
    have pushTp : ∀ (tp : BitVec 64) (rest : MachineFrag), rest.tpidr = none →
        ({ op (fragTpidr (.own 1) tp) rest with
            tpidr := some (DFrac.discard, Iris.toAgree (DiscreteVal.mk tp)) } : MachineFrag) =
          op (fragTpidr .discard tp) rest := fun tp rest hr => by
      refine MachineFragCore.ext rfl ?_ rfl rfl rfl rfl rfl
      change some _ = (some (DFrac.discard, Iris.toAgree (DiscreteVal.mk tp)) • rest.tpidr : Option _)
      rw [hr]; rfl
    dsimp only [fullStateFragAtConc, fullStateFragAtCore, stateBaseFragAtCore, arm64LinuxCpuView]
    change ({ op (fragStdin s.os.fs.stdin) (op (fragFdOwn 1#64 (.own 1) stdioOutFd)
      (op (fragFdOwn 2#64 (.own 1) stdioOutFd) (op (fragRegs (MachineRegs.ofState s))
      (op (fragTpidr (.own 1) s.tpidrEl0) _)))) with
        tpidr := some (DFrac.discard, Iris.toAgree (DiscreteVal.mk s.tpidrEl0)) } : MachineFrag) = _
    rw [pushL _ _ _ rfl, pushL _ _ _ rfl, pushL _ _ _ rfl, pushL _ _ _ rfl, pushTp _ _ rfl]; rfl
  rw [hfrag]; simp only [atTid_op, ownMtFrag_op, ← regsOwnAt_eq, ← tpidrOwnAt_eq]; exact .rfl

/-- Lossless initial state extraction specialized to `img.loadState inputs = .ok s0`, retaining
    `fragStdin`, `fragFdOwn 1/2`, `fragBrk`, `fragPhysMem`, `fragFdCredit`, `fragVaSlotsAt`,
    and `fragSigActions` alongside registers, `tpidr`, signals, stdio, fs, and `mtMemPoolFrag`. -/
public theorem loadState_fullStateFragAtConc_extract_full {Extra : Nat → Iris.GFunctor}
    (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {s0 : Arm64.State}
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s0)) ⊢
      iprop(ownMtFrag (atTid mainTid (fragStdin inputs.stdin)) ∗
            ownMtFrag (atTid mainTid (fragFdOwn 1#64 (.own 1) stdioOutFd)) ∗
            ownMtFrag (atTid mainTid (fragFdOwn 2#64 (.own 1) stdioOutFd)) ∗
            regsOwnAt mainTid (elfInitMachineRegs s0.sp) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragBrk s0.os.brkStart s0.os.brk)) ∗
            ownMtFrag (atTid mainTid (fragPhysMem s0.os.physMemAvail)) ∗
            ownMtFrag (atTid mainTid (fragFdCredit (freeDynamicFds (initFsState inputs)))) ∗
            ownMtFrag (atTid mainTid (fragVaSlotsAt g (freeVaSlotsAtCore arm64LinuxCpuView.vaCfg g s0.mem))) ∗
            ownMtFrag (atTid mainTid (fragSigActions s0.os.sigActions)) ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragSigPending 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (initFsState inputs).entries)) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun _ => true)))) := by
  obtain ⟨_, _, _, _, _, hregs, htp, hfs, hsas, hsm, hspnd, htr⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  have h1 := fullStateFragAtConc_extract_full (Extra := Extra) g s0
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.os.trace = [] := by
    change ProcessOutcome.traceStreamBytes .stdout s0.trace = []; rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.os.trace = [] := by
    change ProcessOutcome.traceStreamBytes .stderr s0.trace = []; rw [htr]; rfl
  have hfs' : s0.os.fs = initFsState inputs := hfs
  have hstdin : (initFsState inputs).stdin = inputs.stdin := rfl
  have hsas' : s0.os.sigAltStack = {} := hsas
  have hsm' : s0.os.sigMask = 0#64 := hsm
  have hspnd' : s0.os.sigPending = 0#64 := hspnd
  rw [hfs', hstdin, hregs, htp, hsas', hsm', hspnd', hout, herr] at h1
  exact h1

end ProofLib.Arm64.Concurrent.Lib
