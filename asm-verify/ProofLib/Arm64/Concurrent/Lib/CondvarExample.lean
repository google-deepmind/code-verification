/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.MtSemantics
public import Arm64.Trusted.Process.Semantics
public import AsmCore.Process.Elf64
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.FutexSync
public import ProofLib.Arm64.Concurrent.Lib.FutexCondvar
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Core.MtAdequacyUnified

/-!
# Closed End-to-End 2-Thread Mutex + Condition Variable Example

Self-contained closed end-to-end 2-thread AArch64 machine-code verification under
`Program.pureMem` with real `SYS_clone` multi-threading, composing `FutexCondvar`
(`condvar_new`, `condvar_wait_loop`, `condvar_signal`) with `FutexSync`
(`futexMutex_newLock`, `futexMutex_isLock`).

- **Shared invariant (`sharedInv`)**:
  `∃ ready data : BitVec 32, ⌜ready = 0#32 ∨ (ready = 1#32 ∧ data = 42#32)⌝ ∗
    ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) data`.
- **Main / Consumer (tid 1)**: initializes mutex & condvar, spawns producer via `SYS_clone`
  (exiting `11`/`EAGAIN` on clone failure), acquires mutex, loops `while ([ready] == 0)` calling
  `condvar_wait` with its 48-byte `condvarWaitFrame`, loads `[data]` (`42`) into callee-saved
  `w19`, releases mutex, moves `w0 := w19`, and exits via `SYS_exit_group(42)`.
- **Producer (tid 2)**: acquires mutex, writes `data := 42` and `ready := 1`, releases mutex,
  calls `condvar_signal`, and exits via `SYS_exit(0)`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open Iris Iris.BI
open AtomSep AtomSep.MtIris

private local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (α := MtIPropFor Extra) (fun P Q => iprop(P ∗ Q)) where
  assoc P Q R := (BI.sep_assoc (P := P) (Q := Q) (R := R)).to_eq

private local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (α := MtIPropFor Extra) (fun P Q => iprop(P ∗ Q)) where
  comm P Q := (BI.sep_comm (P := P) (Q := Q)).to_eq

/-! ## Section 1: Program Layout, Machine Code, Initial State, and Exit Spec -/

public section

@[expose] def condvarMainAddr     : BitVec 64 := 0x1000#64
@[expose] def condvarLoopAddr     : BitVec 64 := 0x1034#64
@[expose] def condvarDoneAddr     : BitVec 64 := 0x1058#64
@[expose] def condvarProducerAddr : BitVec 64 := 0x1100#64
@[expose] def condvarFailAddr     : BitVec 64 := 0x1200#64
@[expose] def condvarMutexNewAddr : BitVec 64 := 0x1300#64
@[expose] def condvarMutexAcqAddr : BitVec 64 := 0x1400#64
@[expose] def condvarMutexRelAddr : BitVec 64 := 0x1500#64
@[expose] def condvarNewAddr      : BitVec 64 := 0x1600#64
@[expose] def condvarSignalAddr   : BitVec 64 := 0x1700#64
@[expose] def condvarWaitAddr     : BitVec 64 := 0x1800#64

@[expose] def condvarMutexAddr    : BitVec 64 := 0x2000#64
@[expose] def condvarCvAddr       : BitVec 64 := 0x2004#64
@[expose] def condvarReadyAddr    : BitVec 64 := 0x2008#64
@[expose] def condvarDataAddr     : BitVec 64 := 0x200c#64
@[expose] def condvarStackTop     : BitVec 64 := 0x4000#64

/-- Main / Consumer machine code at `0x1000` (29 instructions): init mutex & condvar, `SYS_clone`
(dispatching child `x0 == 0` -> `0x1100`, error `x0 < 0` -> `0x1200`), acquire mutex, loop
`while ([readyAddr] == 0)` calling `condvar_wait`, load `[dataAddr]` into `w19`, release mutex,
move `w0 := w19`, and invoke `SYS_exit_group`. -/
@[expose] def condvarMainWords : List (BitVec 32) :=
  [ 0xd2840000#32, 0x940000bf#32, 0xd2840080#32, 0x9400017d#32
  , 0xd281e000#32, 0xf2a00020#32, 0xd2800001#32, 0xd2801b88#32, svc0WordU
  , 0xb40006e0#32, 0xb7f80ec0#32
  , 0xd2840000#32, 0x940000f4#32
  , 0xd2840101#32, 0xb9400022#32, 0x350000e2#32
  , 0xd2840080#32, 0xd2840001#32, 0xd282a002#32, 0xd2828003#32, 0x940001ec#32, 0x17fffff8#32
  , 0xd2840181#32, 0xb9400033#32, 0xd2840000#32, 0x94000127#32
  , 0x2a1303e0#32, 0xd2800bc8#32, svc0WordU ]

/-- Producer machine code at `0x1100` (15 instructions): acquire mutex, store `data := 42` and
`ready := 1`, release mutex, call `condvar_signal`, and exit via `SYS_exit(0)`. -/
@[expose] def condvarProducerWords : List (BitVec 32) :=
  [ 0xd2840000#32, 0x940000bf#32
  , 0xd2840181#32, 0x52800542#32, 0xb9000022#32
  , 0xd2840101#32, 0x52800022#32, 0xb9000022#32
  , 0xd2840000#32, 0x940000f7#32
  , 0xd2840080#32, 0x94000175#32
  , 0xd2800000#32, 0xd2800ba8#32, svc0WordU ]

/-- Clone-failure stub at `0x1200`: `MOVZ X0, #11; MOVZ X8, #94; SVC #0`. -/
@[expose] def condvarFailWords : List (BitVec 32) :=
  [ 0xd2800160#32, 0xd2800bc8#32, svc0WordU ]

@[expose] def condvarCodeSlot : Nat → List (BitVec 8)
  | 0x10 => wordsToBytes condvarMainWords
  | 0x11 => wordsToBytes condvarProducerWords
  | 0x12 => wordsToBytes condvarFailWords
  | 0x13 => wordsToBytes futexMutexNewWords
  | 0x14 => wordsToBytes futexMutexAcquireWords
  | 0x15 => wordsToBytes futexMutexReleaseWords
  | 0x16 => wordsToBytes condvarNewWords
  | 0x17 => wordsToBytes condvarSignalWords
  | 0x18 => wordsToBytes condvarWaitWords
  | _    => []

@[expose] def condvarInitPerm (a : BitVec 64) : Option Perm :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1900 then some Perm.rx
  else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x2010 then some Perm.rw
  else if 0x3fd0 ≤ a.toNat ∧ a.toNat < 0x4000 then some Perm.rw
  else none

@[expose] def condvarInitBytes (a : BitVec 64) : BitVec 8 :=
  (condvarCodeSlot (a.toNat / 0x100))[a.toNat % 0x100]?.getD 0#8

@[expose] def condvarInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd == 0#64 then some { accMode := .rdonly, kind := .stdio }
  else if fd == 1#64 || fd == 2#64 then some { accMode := .wronly, kind := .stdio }
  else none

@[expose] def condvarInitState : Arm64.State :=
  { sp  := condvarStackTop
  , pc  := condvarMainAddr
  , mem := AsmCore.Mem.ofFn condvarInitBytes condvarInitPerm
  , os  := { fs := AsmCore.Process.initFsState {} }
  , cpu := CpuProfile.armv8_1 }

/-- Termination postcondition: clean exit (`signal = none`, empty `stdout`/`stderr`), exit code
`42` when `SYS_clone` spawned the producer or `11` (`EAGAIN`) when `SYS_clone` failed. -/
@[expose] def condvarExitSpec (_ms' : MtState) (term : TermOutcome) (_tr : List Arm64.Effect) : Prop :=
  ∃ out : ProcessOutcome,
    term = .exited out ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
    (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

/-- Outcome postcondition for `condvar_example_partialRunsTo`. -/
@[expose] def condvarOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
  (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end

/-! ## Section 2: BI Combinators, Initial State Well-Formedness, and Memory Carving -/

private abbrev CondvarExtra : Nat → Iris.GFunctor := consExtra ExclTokUR emptyExtra
private def condvarLockNs : AtomSep.MtIris.Namespace := nsLeft nsRoot
private def condvarCvNs   : AtomSep.MtIris.Namespace := nsRight nsRoot
private abbrev condvarStop : MtState → List Arm64.Effect → Prop := termStop condvarExitSpec
private abbrev condvarWp (tid : Tid) (pc : BitVec 64) : MtIPropFor CondvarExtra :=
  wpStop Program.pureMem condvarStop tid ⊤ pc

/-- Shared mutex-protected invariant: either `ready = 0` or (`ready = 1 ∧ data = 42`). -/
private def sharedInv : MtIPropFor CondvarExtra :=
  iprop(∃ (ready data : BitVec 32), ⌜ready = 0#32 ∨ (ready = 1#32 ∧ data = 42#32)⌝ ∗
    ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) data)

/-- Persistent bundle of all 9 loaded code segments plus `erasedTrace`. -/
private def condvarCodeCtx : MtIPropFor CondvarExtra :=
  iprop(codeWords condvarMainAddr condvarMainWords ∗ codeWords condvarProducerAddr condvarProducerWords ∗
        codeWords condvarFailAddr condvarFailWords ∗ codeWords condvarMutexNewAddr futexMutexNewWords ∗
        codeWords condvarMutexAcqAddr futexMutexAcquireWords ∗
        codeWords condvarMutexRelAddr futexMutexReleaseWords ∗
        codeWords condvarNewAddr condvarNewWords ∗ codeWords condvarSignalAddr condvarSignalWords ∗
        codeWords condvarWaitAddr condvarWaitWords ∗ erasedTrace)

private instance : Persistent condvarCodeCtx := by unfold condvarCodeCtx; infer_instance

private def condvarMainExitRes : MtIPropFor CondvarExtra :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) condvarInitState.os.fs.entries)))

private def mainSys : MtIPropFor CondvarExtra :=
  iprop(tpidrOwnAt mainTid .discard condvarInitState.tpidrEl0 ∗
        ownMtFrag (atTid mainTid (fragSigAltStack condvarInitState.os.sigAltStack)) ∗
        ownMtFrag (atTid mainTid (fragSigMask condvarInitState.os.sigMask)))

private theorem sep_of_eq {P Q : MtIPropFor CondvarExtra} (h : P = Q) : P ⊢ Q := h ▸ .rfl
private theorem sep_drop {A B C : MtIPropFor CondvarExtra} (h : B ⊢ C) : iprop(A ∗ B) ⊢ C :=
  BI.sep_elim_right.trans h
private theorem pers_dup {P : MtIPropFor CondvarExtra} [Persistent P] : P ⊢ iprop(P ∗ P) :=
  (BI.and_intro Persistent.persistent .rfl).trans
    (BI.persistently_and_imp_sep.trans (BI.sep_mono BI.persistently_elim .rfl))
private theorem wand_intro_r {P Q R : MtIPropFor CondvarExtra} (h : iprop(P ∗ Q) ⊢ R) :
    P ⊢ iprop(Q -∗ R) := BI.wand_intro_left (BI.sep_comm.1.trans h)
private theorem wand_elim_l {P Q R : MtIPropFor CondvarExtra} (h : P ⊢ iprop(Q -∗ R)) :
    iprop(P ∗ Q) ⊢ R := (BI.sep_mono h .rfl).trans BI.wand_elim_left
private theorem pure_sep_elim {φ : Prop} {P Q : MtIPropFor CondvarExtra} (h : φ → P ⊢ Q) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q := wand_elim_l <| BI.pure_elim' fun hp => wand_intro_r (sep_drop (h hp))
private theorem exists_sep_elim {α : Type} {Φ : α → MtIPropFor CondvarExtra}
    {P Q : MtIPropFor CondvarExtra} (h : ∀ x, iprop(Φ x ∗ P) ⊢ Q) : iprop((∃ x, Φ x) ∗ P) ⊢ Q :=
  wand_elim_l <| BI.exists_elim fun x => wand_intro_r (h x)
private theorem or_sep_elim {A B P Q : MtIPropFor CondvarExtra}
    (h1 : iprop(A ∗ P) ⊢ Q) (h2 : iprop(B ∗ P) ⊢ Q) : iprop((A ∨ B) ∗ P) ⊢ Q :=
  wand_elim_l <| BI.or_elim (wand_intro_r h1) (wand_intro_r h2)
private theorem pure_sep_intro {φ : Prop} {P : MtIPropFor CondvarExtra} (h : φ) :
    P ⊢ iprop(⌜φ⌝ ∗ P) := BI.emp_sep.2.trans (BI.sep_mono (BI.pure_intro h) .rfl)

private theorem sharedInv_pack {ready data : BitVec 32}
    (h : ready = 0#32 ∨ (ready = 1#32 ∧ data = 42#32)) :
    iprop(ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) data) ⊢ sharedInv := by
  unfold sharedInv
  refine (pure_sep_intro h).trans <| (BI.exists_intro (Ψ := fun d : BitVec 32 =>
      iprop(⌜ready = 0#32 ∨ (ready = 1#32 ∧ d = 42#32)⌝ ∗
            ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) d)) data).trans
    (BI.exists_intro (Ψ := fun r : BitVec 32 => iprop(∃ d : BitVec 32,
      ⌜r = 0#32 ∨ (r = 1#32 ∧ d = 42#32)⌝ ∗ ptsTo32 condvarReadyAddr (.own 1) r ∗
      ptsTo32 condvarDataAddr (.own 1) d)) ready)

private theorem sharedInv_elim {F Q : MtIPropFor CondvarExtra}
    (h : ∀ ready data : BitVec 32, (ready = 0#32 ∨ (ready = 1#32 ∧ data = 42#32)) →
      iprop(ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) data ∗ F) ⊢ Q) :
    iprop(sharedInv ∗ F) ⊢ Q :=
  exists_sep_elim fun ready => exists_sep_elim fun data =>
    (sep_of_eq (show _ = iprop(⌜ready = 0#32 ∨ (ready = 1#32 ∧ data = 42#32)⌝ ∗
      (ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) data ∗ F)) by ac_rfl)).trans <|
      pure_sep_elim (h ready data)

private theorem condvarInit_mem_perm (a : BitVec 64) :
    condvarInitState.mem.perm a = condvarInitPerm a := by
  simp [condvarInitState, Mem.ofFn, Mem.perm]; cases condvarInitPerm a <;> rfl
private theorem condvarInit_mem_isLazyFree (a : BitVec 64) :
    condvarInitState.mem.isLazyFree a = false := by
  simp [condvarInitState, Mem.ofFn, Mem.isLazyFree]; cases condvarInitPerm a <;> rfl
private theorem condvarInit_mem_read8 (a : BitVec 64) (p : Perm) (hp : condvarInitPerm a = some p) :
    condvarInitState.mem.read8 a = condvarInitBytes a := by
  simp [condvarInitState, Mem.ofFn, Mem.read8, hp]

private theorem condvarInit_userVaMapped : UserVaMapped condvarInitState.mem := by
  intro a hmapped
  rw [condvarInit_mem_perm] at hmapped; unfold condvarInitPerm at hmapped
  have hlt : a.toNat < 0x4000 := by
    by_cases h1 : 0x1000 ≤ a.toNat ∧ a.toNat < 0x1900; · omega
    simp only [h1, ↓reduceIte] at hmapped
    by_cases h2 : 0x2000 ≤ a.toNat ∧ a.toNat < 0x2010; · omega
    simp only [h2, ↓reduceIte] at hmapped
    by_cases h3 : 0x3fd0 ≤ a.toNat ∧ a.toNat < 0x4000; · omega
    simp [h3] at hmapped
  have hlim : (0x4000 : Nat) ≤ USER_VA_LIMIT := by decide
  omega

private theorem condvarInit_sigStateInv : SigStateInvCore condvarInitState.os :=
  ⟨by decide, by decide, rfl⟩
private noncomputable def condvarInitFrag : MachineFrag :=
  fragCpuProfile condvarInitState.cpu • fullStateFragAtConc .gib64 condvarInitState

private theorem condvarInitFrag_hwMon_eq :
    condvarInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨cpuProfileToBits condvarInitState.cpu⟩) } := by
  have hbase : (fullStateFragAtConc .gib64 condvarInitState).hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none } := by
    dsimp only [fullStateFragAtConc]; rw [fullStateFragAtCore_eq_struct]; rfl
  change (fragCpuProfile condvarInitState.cpu).hwMon • (fullStateFragAtConc .gib64 condvarInitState).hwMon = _
  rw [hbase]; rfl

private theorem machineRelProp_fragCpuProfile_op (s : Arm64.State) (c : CpuProfile) (f : MachineFrag)
    (hf : MachineRelProp s f) : MachineRelProp s (fragCpuProfile c • f) := by
  rw [machineRelProp_iff_linux] at hf ⊢
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ⟨hf.2.2.2.1.1, hf.2.2.2.1.2⟩, ?_⟩
  have hl : toLinux (fragCpuProfile c • f) = toLinux f := by
    rw [toLinux_op]; exact Iris.ORA.unit_left_id_L (x := toLinux f)
  rw [hl]; exact hf.2.2.2.2

private theorem condvarInit_fullState_rel :
    MtMachineRelProp (GhostMtState.ofSingle condvarInitState)
      (atTid mainTid condvarInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]
  refine ⟨machineRelProp_fragCpuProfile_op condvarInitState condvarInitState.cpu _
    (machineRelProp_fullStateFragAtConc .gib64 (s := condvarInitState) rfl rfl rfl), ?_, ?_⟩
  · change ✓ (fullStateFragAtConc .gib64 condvarInitState).exclMon
    dsimp only [fullStateFragAtConc]; rw [fullStateFragAtCore_eq_struct]
    exact exclMonUnknownOnly_valid exclMonUnknownOnly_unknown
  · rw [condvarInitFrag_hwMon_eq]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩
private theorem condvarInit_tpidrDiscard :
    MtTpidrDiscardOnly (atTid mainTid condvarInitFrag) := by
  rw [mtTpidrDiscardOnly_atTid_iff]; rfl
private theorem condvarInit_exclMonUnknown :
    MtExclMonUnknownOnly (atTid mainTid condvarInitFrag) := by
  rw [mtExclMonUnknownOnly_atTid_iff]
  change ExclMonUnknownOnly (fullStateFragAtConc .gib64 condvarInitState).exclMon
  dsimp only [fullStateFragAtConc]
  rw [fullStateFragAtCore_eq_struct]; exact exclMonUnknownOnly_unknown
private theorem condvarInit_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle condvarInitState)
      (atTid mainTid condvarInitFrag) := by
  have hhw0 := condvarInitFrag_hwMon_eq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm

private theorem ownMtFrag_fullStateFragAtConc_split :
    ownMtFrag (Extra := CondvarExtra) (atTid mainTid (fullStateFragAtConc .gib64 condvarInitState)) ⊢
      iprop(regsOwnAt mainTid (MachineRegs.ofState condvarInitState) ∗ mainSys ∗ condvarMainExitRes ∗
            ownMtFrag (atTid mainTid (memPoolFrag condvarInitState.mem (fun _ => true)))) := by
  have hfrag : ∀ s : Arm64.State, let op : MachineFrag → MachineFrag → MachineFrag := (· • ·)
      fullStateFragAtConc .gib64 s =
      op (fragStdin s.os.fs.stdin) (op (fragFdOwn 1#64 (.own 1) stdioOutFd) (op (fragFdOwn 2#64 (.own 1) stdioOutFd)
      (op (fragRegs (MachineRegs.ofState s)) (op (fragTpidr .discard s.tpidrEl0) (op (fragBrk s.os.brkStart s.os.brk)
      (op (fragPhysMem s.os.physMemAvail) (op (fragFdCredit (freeDynamicFds s.os.fs))
      (op (fragVaSlotsAt .gib64 (freeVaSlotsAtCore arm64LinuxCpuView.vaCfg .gib64 s.mem))
      (op (fragSigActions s.os.sigActions) (op (fragSigAltStack s.os.sigAltStack) (op (fragSigMask s.os.sigMask)
      (op (fragSigPending s.os.sigPending) (op (fragStdout (ProcessOutcome.traceStreamBytes .stdout s.os.trace))
      (op (fragStderr (ProcessOutcome.traceStreamBytes .stderr s.os.trace))
      (op (fragFsEntries (.own 1) s.os.fs.entries) (memPoolFrag s.mem (fun _ => true))))))))))))))))) := by
    intro s op
    have pushL : ∀ (a b : MachineFrag) (tp : BitVec 64), a.tpidr = none →
        ({ op a b with tpidr := some (DFrac.discard, toAgree (DiscreteVal.mk tp)) } : MachineFrag) =
          op a { b with tpidr := some (DFrac.discard, toAgree (DiscreteVal.mk tp)) } := fun a b tp ha => by
      refine MachineFragCore.ext rfl ?_ rfl rfl rfl rfl rfl
      change some _ = (a.tpidr • some (DFrac.discard, toAgree (DiscreteVal.mk tp)) : Option _); rw [ha]; rfl
    have pushTp : ∀ (tp : BitVec 64) (rest : MachineFrag), rest.tpidr = none →
        ({ op (fragTpidr (.own 1) tp) rest with tpidr := some (DFrac.discard, toAgree (DiscreteVal.mk tp)) } : MachineFrag) =
          op (fragTpidr .discard tp) rest := fun tp rest hr => by
      refine MachineFragCore.ext rfl ?_ rfl rfl rfl rfl rfl
      change some _ = (some (DFrac.discard, toAgree (DiscreteVal.mk tp)) • rest.tpidr : Option _); rw [hr]; rfl
    dsimp only [fullStateFragAtConc, fullStateFragAtCore, stateBaseFragAtCore, arm64LinuxCpuView]
    change ({ op (fragStdin s.os.fs.stdin) (op (fragFdOwn 1#64 (.own 1) stdioOutFd) (op (fragFdOwn 2#64 (.own 1) stdioOutFd)
      (op (fragRegs (MachineRegs.ofState s)) (op (fragTpidr (.own 1) s.tpidrEl0) _)))) with
        tpidr := some (DFrac.discard, toAgree (DiscreteVal.mk s.tpidrEl0)) } : MachineFrag) = _
    rw [pushL _ _ _ rfl, pushL _ _ _ rfl, pushL _ _ _ rfl, pushL _ _ _ rfl, pushTp _ _ rfl]; rfl
  rw [hfrag condvarInitState]; simp only [atTid_op, ownMtFrag_op, ← regsOwnAt_eq, ← tpidrOwnAt_eq]
  exact (sep_drop <| sep_drop <| sep_drop <| BI.sep_mono .rfl <| BI.sep_mono .rfl <|
    sep_drop <| sep_drop <| sep_drop <| sep_drop <| sep_drop <|
    BI.sep_mono .rfl <| BI.sep_mono .rfl <| sep_drop .rfl).trans
    (sep_of_eq (by unfold mainSys condvarMainExitRes; ac_rfl))

private def domAfter (lo : Nat) (a : BitVec 64) : Bool := decide (lo ≤ a.toNat)

private theorem memPoolFrag_carve_after (m : Memory) {lo nextLo len : Nat} {base : BitVec 64}
    (hlo : lo ≤ base.toNat) (hhi : base.toNat + len ≤ nextLo) (hbound : nextLo ≤ 2 ^ 64) :
    ownMtFrag (Extra := CondvarExtra) (atTid mainTid (memPoolFrag m (domAfter lo))) ⊢
      iprop(ownMtFrag (atTid mainTid (memPoolFrag m (rangeDom base len))) ∗
            ownMtFrag (atTid mainTid (memPoolFrag m (domAfter nextLo)))) := by
  have hsub1 : ∀ a : BitVec 64, rangeDom base len a = true → domAfter lo a = true := by
    intro a ha; simp only [rangeDom, rangeDomCore, domAfter, decide_eq_true_eq] at ha ⊢
    have := BitVec.toNat_sub a base; omega
  have hsub2 : ∀ a : BitVec 64, domAfter nextLo a = true →
      (domAfter lo a && !rangeDom base len a) = true := by
    intro a ha; simp only [Bool.and_eq_true, Bool.not_eq_true', domAfter, rangeDom, rangeDomCore,
      decide_eq_true_eq, decide_eq_false_iff_not] at ha ⊢
    have := BitVec.toNat_sub a base; exact ⟨by omega, by omega⟩
  rw [memPoolFrag_carve m hsub1,
      memPoolFrag_carve m (dom := fun a => domAfter lo a && !rangeDom base len a) hsub2]
  simp only [atTid_op, ownMtFrag_op]; exact BI.sep_mono .rfl BI.sep_elim_left

private theorem carveCodeSlot (slot lo nextLo : Nat) (base : BitVec 64) (ws : List (BitVec 32))
    (hslot : condvarCodeSlot slot = wordsToBytes ws := by rfl)
    (hbase : base.toNat = slot * 0x100 := by decide) (hrx : 0x10 ≤ slot ∧ slot < 0x19 := by decide)
    (hlo : lo ≤ base.toNat := by decide) (hsz : 4 * ws.length ≤ 0x100 := by decide)
    (hhi : base.toNat + 4 * ws.length ≤ nextLo := by decide) (hbound : nextLo ≤ 2 ^ 64 := by decide) :
    ownMtFrag (Extra := CondvarExtra) (atTid mainTid (memPoolFrag condvarInitState.mem (domAfter lo))) ⊢
      iprop(codeWords base ws ∗ ownMtFrag (atTid mainTid (memPoolFrag condvarInitState.mem (domAfter nextLo)))) := by
  have hlen := wordsToBytes_length ws
  refine (memPoolFrag_carve_after condvarInitState.mem hlo (by omega) hbound).trans (BI.sep_mono ?_ .rfl)
  have hbytes : ∀ (i : Nat) (hi : i < (wordsToBytes ws).length),
      condvarInitState.mem.perm (base + BitVec.ofNat 64 i) = some Perm.rx ∧
      condvarInitState.mem.isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      condvarInitState.mem.read8 (base + BitVec.ofNat 64 i) = (wordsToBytes ws)[i]'hi := by
    intro i hi
    have ha : (base + BitVec.ofNat 64 i).toNat = slot * 0x100 + i := by simp [BitVec.toNat_add]; omega
    have hperm : condvarInitPerm (base + BitVec.ofNat 64 i) = some Perm.rx := by
      unfold condvarInitPerm; rw [ha]
      simp [show 0x1000 ≤ slot * 0x100 + i ∧ slot * 0x100 + i < 0x1900 by omega]
    refine ⟨(condvarInit_mem_perm _).trans hperm, condvarInit_mem_isLazyFree _,
      (condvarInit_mem_read8 _ Perm.rx hperm).trans ?_⟩
    unfold condvarInitBytes
    rw [ha, show (slot * 0x100 + i) / 0x100 = slot by omega,
        show (slot * 0x100 + i) % 0x100 = i by omega, hslot, List.getElem?_eq_getElem hi]; rfl
  rw [← hlen, memPoolFrag_range_rx condvarInitState.mem base (wordsToBytes ws) (by omega) hbytes]
  simp only [atTid_op, ownMtFrag_op]; exact BI.sep_elim_left.trans (codeWords_of_frag base ws (by omega))

private theorem carveRwZero (lo nextLo : Nat) (addr : BitVec 64)
    (hlo : lo ≤ addr.toNat := by decide) (hhi : addr.toNat + 4 ≤ nextLo := by decide)
    (hbound : nextLo ≤ 2 ^ 64 := by decide)
    (hrange : (0x2000 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x2010) ∨
              (0x3fd0 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x4000) := by decide) :
    ownMtFrag (Extra := CondvarExtra) (atTid mainTid (memPoolFrag condvarInitState.mem (domAfter lo))) ⊢
      iprop(ptsTo32 addr (.own 1) 0#32 ∗
            ownMtFrag (atTid mainTid (memPoolFrag condvarInitState.mem (domAfter nextLo)))) := by
  have hle0 : ∀ (i : Nat) (hi : i < (leBytes32 0#32).length), (leBytes32 0#32)[i]'hi = 0#8 := by decide
  refine (memPoolFrag_carve_after condvarInitState.mem (len := 4) hlo hhi hbound).trans (BI.sep_mono ?_ .rfl)
  have hlen4 : (leBytes32 0#32).length = 4 := leBytes32_length 0#32
  have hrw' : ∀ (i : Nat) (hi : i < (leBytes32 0#32).length),
      condvarInitState.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      condvarInitState.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      condvarInitState.mem.read8 (addr + BitVec.ofNat 64 i) = (leBytes32 0#32)[i]'hi := by
    intro i hi
    have ha : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by simp [BitVec.toNat_add]; omega
    have hperm : condvarInitPerm (addr + BitVec.ofNat 64 i) = some Perm.rw := by
      unfold condvarInitPerm; rw [ha]; rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [show ¬(0x1000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x1900) by omega,
              show 0x2000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x2010 by omega]
      · simp [show ¬(0x1000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x1900) by omega,
              show ¬(0x2000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x2010) by omega,
              show 0x3fd0 ≤ addr.toNat + i ∧ addr.toNat + i < 0x4000 by omega]
    refine ⟨(condvarInit_mem_perm _).trans hperm, condvarInit_mem_isLazyFree _,
      (condvarInit_mem_read8 _ Perm.rw hperm).trans ?_⟩
    unfold condvarInitBytes; rw [ha]
    have hslot : condvarCodeSlot ((addr.toNat + i) / 0x100) = [] := by
      have hge : 0x20 ≤ (addr.toNat + i) / 0x100 := by rcases hrange with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      cases hq : (addr.toNat + i) / 0x100 with
      | zero => omega
      | succ n => unfold condvarCodeSlot; split <;> first | rfl | omega
    rw [hslot]; exact (hle0 i hi).symm
  rw [← hlen4, memPoolFrag_range_rw condvarInitState.mem addr (leBytes32 0#32) (by omega) hrw',
      ← ptsTo32_eq_atTid mainTid]

private theorem condvarInit_mem_carve :
    ownMtFrag (Extra := CondvarExtra) (atTid mainTid (memPoolFrag condvarInitState.mem (fun _ => true))) ⊢
      iprop(codeWords condvarMainAddr condvarMainWords ∗ codeWords condvarProducerAddr condvarProducerWords ∗
            codeWords condvarFailAddr condvarFailWords ∗ codeWords condvarMutexNewAddr futexMutexNewWords ∗
            codeWords condvarMutexAcqAddr futexMutexAcquireWords ∗
            codeWords condvarMutexRelAddr futexMutexReleaseWords ∗
            codeWords condvarNewAddr condvarNewWords ∗ codeWords condvarSignalAddr condvarSignalWords ∗
            codeWords condvarWaitAddr condvarWaitWords ∗
            ptsTo32 condvarMutexAddr (.own 1) 0#32 ∗ ptsTo32 condvarCvAddr (.own 1) 0#32 ∗
            ptsTo32 condvarReadyAddr (.own 1) 0#32 ∗ ptsTo32 condvarDataAddr (.own 1) 0#32 ∗
            condvarWaitFrame condvarStackTop) := by
  have hdom0 : (fun _ : BitVec 64 => true) = domAfter 0 := by funext a; simp [domAfter]
  rw [hdom0]
  have stepC : ∀ {A B C D : MtIPropFor CondvarExtra},
      (A ⊢ iprop(B ∗ C)) → (C ⊢ D) → (A ⊢ iprop(B ∗ D)) := fun h1 h2 => h1.trans (BI.sep_mono .rfl h2)
  refine stepC (carveCodeSlot 0x10 0 0x1100 condvarMainAddr condvarMainWords) <|
    stepC (carveCodeSlot 0x11 0x1100 0x1200 condvarProducerAddr condvarProducerWords) <|
    stepC (carveCodeSlot 0x12 0x1200 0x1300 condvarFailAddr condvarFailWords) <|
    stepC (carveCodeSlot 0x13 0x1300 0x1400 condvarMutexNewAddr futexMutexNewWords) <|
    stepC (carveCodeSlot 0x14 0x1400 0x1500 condvarMutexAcqAddr futexMutexAcquireWords) <|
    stepC (carveCodeSlot 0x15 0x1500 0x1600 condvarMutexRelAddr futexMutexReleaseWords) <|
    stepC (carveCodeSlot 0x16 0x1600 0x1700 condvarNewAddr condvarNewWords) <|
    stepC (carveCodeSlot 0x17 0x1700 0x1800 condvarSignalAddr condvarSignalWords) <|
    stepC (carveCodeSlot 0x18 0x1800 0x2000 condvarWaitAddr condvarWaitWords) <|
    stepC (carveRwZero 0x2000 0x2004 condvarMutexAddr) <| stepC (carveRwZero 0x2004 0x2008 condvarCvAddr) <|
    stepC (carveRwZero 0x2008 0x200c condvarReadyAddr) <| stepC (carveRwZero 0x200c 0x3fd0 condvarDataAddr) <|
    (stepC (carveRwZero 0x3fd0 0x3fd4 (condvarStackTop - 48#64)) <| stepC (carveRwZero 0x3fd4 0x3fd8 (condvarStackTop - 44#64)) <|
     stepC (carveRwZero 0x3fd8 0x3fdc (condvarStackTop - 40#64)) <| stepC (carveRwZero 0x3fdc 0x3fe0 (condvarStackTop - 36#64)) <|
     stepC (carveRwZero 0x3fe0 0x3fe4 (condvarStackTop - 32#64)) <| stepC (carveRwZero 0x3fe4 0x3fe8 (condvarStackTop - 28#64)) <|
     stepC (carveRwZero 0x3fe8 0x3fec (condvarStackTop - 24#64)) <| stepC (carveRwZero 0x3fec 0x3ff0 (condvarStackTop - 20#64)) <|
     stepC (carveRwZero 0x3ff0 0x3ff4 (condvarStackTop - 16#64)) <|
     (carveRwZero 0x3ff4 0x3ff8 (condvarStackTop - 12#64)).trans BI.sep_elim_left).trans <|
    (sep_of_eq (by ac_rfl)).trans
      (condvarWaitFrame_of_ptsTo32 condvarStackTop 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32)

/-! ## Section 3: Stepping Combinators, Thread WPs, and Closed Adequacy -/

private theorem sd4 {A B C D E Q : MtIPropFor CondvarExtra} (h : E ⊢ Q) : iprop(A ∗ B ∗ C ∗ D ∗ E) ⊢ Q :=
  sep_drop <| sep_drop <| sep_drop <| sep_drop h
private theorem ctx_erased : condvarCodeCtx ⊢ erasedTrace := sd4 <| sd4 BI.sep_elim_right
private theorem ctx_proj_trace {P : MtIPropFor CondvarExtra} (h : condvarCodeCtx ⊢ P) :
    condvarCodeCtx ⊢ iprop(P ∗ erasedTrace) := pers_dup.trans (BI.sep_mono h ctx_erased)
private theorem ctx_mnew : condvarCodeCtx ⊢ codeWords condvarMutexNewAddr futexMutexNewWords := sep_drop <| sep_drop <| sep_drop BI.sep_elim_left
private theorem ctx_macq : condvarCodeCtx ⊢ codeWords condvarMutexAcqAddr futexMutexAcquireWords := sd4 BI.sep_elim_left
private theorem ctx_mrel : condvarCodeCtx ⊢ codeWords condvarMutexRelAddr futexMutexReleaseWords := sd4 <| sep_drop BI.sep_elim_left
private theorem ctx_cnew : condvarCodeCtx ⊢ codeWords condvarNewAddr condvarNewWords := sd4 <| sep_drop <| sep_drop BI.sep_elim_left
private theorem ctx_csig : condvarCodeCtx ⊢ codeWords condvarSignalAddr condvarSignalWords := sd4 <| sep_drop <| sep_drop <| sep_drop BI.sep_elim_left
private theorem ctx_cwait : condvarCodeCtx ⊢ codeWords condvarWaitAddr condvarWaitWords := sd4 <| sd4 BI.sep_elim_left
private theorem ctx_mainWord (i : Nat) {w : BitVec 32} (hg : condvarMainWords[i]? = some w := by rfl) :
    condvarCodeCtx ⊢ iprop(codeWord (condvarMainAddr + BitVec.ofNat 64 (4 * i)) w ∗ erasedTrace) :=
  ctx_proj_trace (BI.sep_elim_left.trans (codeWords_lookup i hg rfl))
private theorem ctx_prodWord (i : Nat) {w : BitVec 32} (hg : condvarProducerWords[i]? = some w := by rfl) :
    condvarCodeCtx ⊢ iprop(codeWord (condvarProducerAddr + BitVec.ofNat 64 (4 * i)) w ∗ erasedTrace) :=
  ctx_proj_trace ((sep_drop BI.sep_elim_left).trans (codeWords_lookup i hg rfl))
private theorem ctx_failWord (i : Nat) {w : BitVec 32} (hg : condvarFailWords[i]? = some w := by rfl) :
    condvarCodeCtx ⊢ iprop(codeWord (condvarFailAddr + BitVec.ofNat 64 (4 * i)) w ∗ erasedTrace) :=
  ctx_proj_trace ((sep_drop <| sep_drop BI.sep_elim_left).trans (codeWords_lookup i hg rfl))

private theorem stepPure {tid : Tid} {pc pc' : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {F : MtIPropFor CondvarExtra}
    (hcode : condvarCodeCtx ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb'))
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid rb' ∗ F) ⊢ condvarWp tid pc')
    (halign : pc.toNat % 4 = 0 := by decide) (hdec : Arm64.decode word = some inst := by decide)
    (hpure : isPureRegInstr inst = true := by rfl) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid pc :=
  wpStop_step_run_lc (R := iprop(condvarCodeCtx ∗ F)) (wpOneStep_evalPure halign hdec hpure heval)
    ((BI.sep_mono (pers_dup.trans (BI.sep_mono hcode .rfl)) .rfl).trans (sep_of_eq (by ac_rfl)))
    (BI.sep_elim_right.trans ((sep_of_eq (by ac_rfl)).trans hcont))
private theorem stepMovz {tid : Tid} {pc : BitVec 64} {word : BitVec 32}
    (w : RegWidth) (rd : BitVec 5) (imm : BitVec 16) {rb : MachineRegs} {F : MtIPropFor CondvarExtra}
    (hcode : condvarCodeCtx ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid (rb.writeReg w (.gpr rd) (BitVec.zeroExtend 64 imm)) ∗ F) ⊢
      condvarWp tid (pc + 4#64)) (halign : pc.toNat % 4 = 0 := by decide)
    (hdec : Arm64.decode word = some (.moveWide w .MOVZ (.gpr rd) imm 0) := by decide) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid pc :=
  stepPure hcode (by simp [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure]) hcont halign hdec rfl
private theorem stepBl {tid : Tid} {pc retPc target : BitVec 64} {word : BitVec 32} (off : BitVec 64)
    {rb : MachineRegs} {F : MtIPropFor CondvarExtra}
    (hcode : condvarCodeCtx ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid { rb with x30 := retPc } ∗ F) ⊢ condvarWp tid target)
    (halign : pc.toNat % 4 = 0 := by decide) (hdec : Arm64.decode word = some (.bl off) := by decide)
    (hret : pc + 4#64 = retPc := by decide) (htgt : pc + off = target := by decide) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid pc :=
  stepPure hcode (by simp [AtomSep.evalPureInstr?, MachineRegs.writeReg64, MachineRegs.writeGpr,
    hret, htgt]) hcont halign hdec rfl
private theorem stepB {tid : Tid} {pc target : BitVec 64} {word : BitVec 32} (off : BitVec 64)
    {rb : MachineRegs} {F : MtIPropFor CondvarExtra}
    (hcode : condvarCodeCtx ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid target)
    (halign : pc.toNat % 4 = 0 := by decide) (hdec : Arm64.decode word = some (.b off) := by decide)
    (htgt : pc + off = target := by decide) : iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid pc :=
  stepPure hcode (by simp [AtomSep.evalPureInstr?, htgt]) hcont halign hdec rfl
private theorem stepCbz {tid : Tid} {pc target : BitVec 64} {word : BitVec 32}
    (w : RegWidth) (isNz : Bool) (rt : BitVec 5) (off : BitVec 64) {rb : MachineRegs} {F : MtIPropFor CondvarExtra}
    (hcode : condvarCodeCtx ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid target)
    (halign : pc.toNat % 4 = 0 := by decide) (hdec : Arm64.decode word = some (.cbz w isNz (.gpr rt) off) := by decide)
    (htgt : (if (if isNz then rb.readReg w (.gpr rt) != 0#64 else rb.readReg w (.gpr rt) == 0#64)
             then pc + off else pc + 4#64) = target := by rfl) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid pc :=
  stepPure hcode (by simp [AtomSep.evalPureInstr?] at htgt ⊢; exact htgt) hcont halign hdec rfl
private theorem stepTbnz {tid : Tid} {pc target : BitVec 64} {word : BitVec 32}
    (w : RegWidth) (rt : BitVec 5) (bit : Nat) (off : BitVec 64) {rb : MachineRegs} {F : MtIPropFor CondvarExtra}
    (hcode : condvarCodeCtx ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (htgt : (if (rb.readReg64 (.gpr rt)).getLsbD bit then pc + off else pc + 4#64) = target)
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid target)
    (halign : pc.toNat % 4 = 0 := by decide) (hdec : Arm64.decode word = some (.tbz w true (.gpr rt) bit off) := by decide) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ condvarWp tid pc :=
  stepPure hcode (by simp [AtomSep.evalPureInstr?, htgt]) hcont halign hdec rfl
private theorem stepLdr32 {tid : Tid} {pc ea : BitVec 64} {word v : BitVec 32}
    (rn rt : Reg) {dq : DFrac} {rb : MachineRegs} {F : MtIPropFor CondvarExtra}
    (hcode : condvarCodeCtx ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v ∗ F) ⊢
      condvarWp tid (pc + 4#64)) (halign : pc.toNat % 4 = 0 := by decide)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.Offset rn 0#64)) := by decide)
    (hne : rn ≠ .sp := by decide) (hea : rb.readReg64 rn = ea := by rfl) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ F) ⊢ condvarWp tid pc :=
  wpStop_step_run_lc (R := iprop(condvarCodeCtx ∗ F))
    (wpOneStep_ldr32 (v := v) (dq := dq) halign hdec hne (by rw [hea, BitVec.add_zero]))
    ((BI.sep_mono (pers_dup.trans (BI.sep_mono hcode .rfl)) .rfl).trans (sep_of_eq (by ac_rfl)))
    (BI.sep_elim_right.trans ((sep_of_eq (by ac_rfl)).trans hcont))
private theorem stepStr32 {tid : Tid} {pc ea : BitVec 64} {word old val : BitVec 32}
    (rn rt : Reg) {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor CondvarExtra}
    (hcode : condvarCodeCtx ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) val ∗ exclMonAt tid none ∗ F) ⊢
      condvarWp tid (pc + 4#64)) (halign : pc.toNat % 4 = 0 := by decide)
    (hdec : Arm64.decode word = some (.str .W32 rt (.Offset rn 0#64)) := by decide)
    (hne : rn ≠ .sp := by decide) (hea : rb.readReg64 rn = ea := by rfl)
    (hval : BitVec.truncate 32 (rb.readReg64 rt) = val := by rfl) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ F) ⊢ condvarWp tid pc := by
  refine wpStop_step_run_lc (R := iprop(condvarCodeCtx ∗ F))
    (wpOneStep_str32 (old := old) (r := r) halign hdec hne (by rw [hea, BitVec.add_zero]))
    ((BI.sep_mono (pers_dup.trans (BI.sep_mono hcode .rfl)) .rfl).trans (sep_of_eq (by ac_rfl))) ?_
  rw [hval]; exact BI.sep_elim_right.trans ((sep_of_eq (by ac_rfl)).trans hcont)

private theorem sep_assoc5 {A B C D E K : MtIPropFor CondvarExtra} :
    iprop((A ∗ B ∗ C ∗ D ∗ E) ∗ K) ⊢ iprop(A ∗ B ∗ C ∗ D ∗ E ∗ K) := sep_of_eq (by ac_rfl)
private theorem sep_assoc6 {A B C D E F K : MtIPropFor CondvarExtra} :
    iprop((A ∗ B ∗ C ∗ D ∗ E ∗ F) ∗ K) ⊢ iprop(A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ K) := sep_of_eq (by ac_rfl)
private theorem sep_assoc7 {A B C D E F G K : MtIPropFor CondvarExtra} :
    iprop((A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G) ∗ K) ⊢ iprop(A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ K) := sep_of_eq (by ac_rfl)
private theorem call_mutex_new {tid : Tid} {rb : MachineRegs} {r : ExclRes} {old : BitVec 32}
    {F : MtIPropFor CondvarExtra} (retPc : BitVec 64)
    (hcont : ∀ γ : Iris.GName, iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
      isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ F) ⊢ condvarWp tid retPc)
    (hx0 : rb.x0 = condvarMutexAddr := by rfl) (hx30 : rb.x30 = retPc := by rfl) :
    iprop(mtCpuLse ∗ condvarCodeCtx ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 condvarMutexAddr (.own 1) old ∗
      sharedInv ∗ F) ⊢ condvarWp tid condvarMutexNewAddr := by
  have hnew := futexMutex_newLock (Extra := CondvarExtra) (m := .div) (prog := Program.pureMem)
    (stop := condvarStop) (tid := tid) (N := condvarLockNs) (E := ⊤) (l := condvarMutexAddr)
    (newPc := condvarMutexNewAddr) (old := old) (R := sharedInv) (rb := rb) (r := r)
    (by decide) (by decide) (by decide) hx0
  simp only [wpModeStop_div] at hnew
  refine (BI.sep_mono .rfl (BI.sep_mono (pers_dup.trans (BI.sep_mono (ctx_proj_trace ctx_mnew) .rfl)) .rfl)).trans <|
    (sep_of_eq (show _ = iprop((mtCpuLse ∗ codeWords condvarMutexNewAddr futexMutexNewWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 condvarMutexAddr (.own 1) old ∗ sharedInv) ∗
      (condvarCodeCtx ∗ F)) by ac_rfl)).trans <| (BI.sep_mono .rfl ?_).trans (sep_assoc7.trans hnew)
  refine BI.forall_intro fun γ => wand_intro_r <| wand_intro_r <| wand_intro_r ?_
  rw [hx30]; exact (sep_of_eq (by ac_rfl)).trans (hcont γ)
private theorem call_condvar_new {tid : Tid} {rb : MachineRegs} {r : ExclRes} {old : BitVec 32}
    {F : MtIPropFor CondvarExtra} (retPc : BitVec 64)
    (hcont : iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
      isCondvar condvarCvNs condvarCvAddr ∗ F) ⊢ condvarWp tid retPc)
    (hx0 : rb.x0 = condvarCvAddr := by rfl) (hx30 : rb.x30 = retPc := by rfl) :
    iprop(mtCpuLse ∗ condvarCodeCtx ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 condvarCvAddr (.own 1) old ∗ F) ⊢
      condvarWp tid condvarNewAddr := by
  have hnew := condvar_new (Extra := CondvarExtra) (m := .div) (prog := Program.pureMem)
    (stop := condvarStop) (tid := tid) (N := condvarCvNs) (E := ⊤) (cv := condvarCvAddr)
    (newPc := condvarNewAddr) (old := old) (rb := rb) (r := r) (by decide) (by decide) (by decide) hx0
  simp only [wpModeStop_div] at hnew
  refine (BI.sep_mono .rfl (BI.sep_mono (pers_dup.trans (BI.sep_mono (ctx_proj_trace ctx_cnew) .rfl)) .rfl)).trans <|
    (sep_of_eq (show _ = iprop((mtCpuLse ∗ codeWords condvarNewAddr condvarNewWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 condvarCvAddr (.own 1) old) ∗
      (condvarCodeCtx ∗ F)) by ac_rfl)).trans <| (BI.sep_mono .rfl ?_).trans (sep_assoc6.trans hnew)
  refine wand_intro_r <| wand_intro_r <| wand_intro_r ?_
  rw [hx30]; exact (sep_of_eq (by ac_rfl)).trans hcont
private theorem call_condvar_signal {tid : Tid} {rb : MachineRegs} {r : ExclRes} (retPc : BitVec 64)
    (hcont : ∀ rb', PreservesCalleeRegs rb rb' →
      iprop(condvarCodeCtx ∗ regsOwnAt tid rb' ∗ exclMonAt tid none) ⊢ condvarWp tid retPc)
    (hx0 : rb.x0 = condvarCvAddr := by rfl) (hx30 : rb.x30 = retPc := by rfl) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ isCondvar condvarCvNs condvarCvAddr) ⊢
      condvarWp tid condvarSignalAddr := by
  have hsig := condvar_signal_frame (Extra := CondvarExtra) (m := .div) (prog := Program.pureMem)
    (stop := condvarStop) (tid := tid) (N := condvarCvNs) (E := ⊤) (cv := condvarCvAddr)
    (sigPc := condvarSignalAddr) (P := iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      isCondvar condvarCvNs condvarCvAddr)) (F := condvarCodeCtx) (rb := rb) (r := r)
    rfl (by decide) (Namespace.sub_top _) hx0
  simp only [wpModeStop_div] at hsig
  exact hsig ((BI.sep_mono (pers_dup.trans (BI.sep_mono (ctx_proj_trace ctx_csig) .rfl)) .rfl).trans
    (sep_of_eq (by ac_rfl))) (fun rb' hpres => by rw [hx30]; exact (sep_of_eq (by ac_rfl)).trans (hcont rb' hpres))
private theorem call_mutex_acq {tid : Tid} {γ : Iris.GName} {rb : MachineRegs} {r : ExclRes}
    {F : MtIPropFor CondvarExtra} (retPc : BitVec 64)
    (hcont : ∀ rb', PreservesCalleeRegs rb rb' →
      iprop(condvarCodeCtx ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
        isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ futexMutexLocked γ ∗ sharedInv ∗ F) ⊢
      condvarWp tid retPc) (hx0 : rb.x0 = condvarMutexAddr := by rfl) (hx30 : rb.x30 = retPc := by rfl) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ F) ⊢ condvarWp tid condvarMutexAcqAddr := by
  refine (futexMutex_isLock (Extra := CondvarExtra)).acquire_frame (prog := Program.pureMem)
    (stop := condvarStop) (tid := tid) (N := condvarLockNs) (E := ⊤) (γ := γ) (l := condvarMutexAddr)
    (acqPc := condvarMutexAcqAddr) (R := sharedInv)
    (F := iprop(condvarCodeCtx ∗ isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ F))
    (rb := rb) (r := r) rfl (by decide) (Namespace.sub_top _) hx0 ?_ ?_
  · simp only [futexMutex_isLock_acquireWords, futexMutex_isLock_isLock, futexMutex_isLock_permit]
    exact (BI.sep_mono (pers_dup.trans (BI.sep_mono (ctx_proj_trace ctx_macq) .rfl))
      (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono pers_dup .rfl)))).trans
      (sep_of_eq (by rw [BI.emp_sep.to_eq]; ac_rfl))
  · intro rb' hpres; simp only [futexMutex_isLock_locked]; rw [hx30]
    exact (sep_of_eq (by ac_rfl)).trans (hcont rb' hpres)
private theorem call_mutex_rel {tid : Tid} {γ : Iris.GName} {rb : MachineRegs} {r : ExclRes}
    {F : MtIPropFor CondvarExtra} (retPc : BitVec 64)
    (hcont : ∀ rb', PreservesCalleeRegs rb rb' →
      iprop(condvarCodeCtx ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ F) ⊢ condvarWp tid retPc)
    (hx0 : rb.x0 = condvarMutexAddr := by rfl) (hx30 : rb.x30 = retPc := by rfl) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ futexMutexLocked γ ∗ sharedInv ∗ F) ⊢
      condvarWp tid condvarMutexRelAddr := by
  refine (futexMutex_isLock (Extra := CondvarExtra)).release_frame_div (prog := Program.pureMem)
    (stop := condvarStop) (tid := tid) (N := condvarLockNs) (E := ⊤) (γ := γ) (l := condvarMutexAddr)
    (relPc := condvarMutexRelAddr) (R := sharedInv) (F := iprop(condvarCodeCtx ∗ F))
    (rb := rb) (r := r) rfl (by decide) (Namespace.sub_top _) hx0 ?_ ?_
  · simp only [futexMutex_isLock_releaseWords, futexMutex_isLock_isLock, futexMutex_isLock_locked]
    exact (BI.sep_mono (pers_dup.trans (BI.sep_mono (ctx_proj_trace ctx_mrel) .rfl)) .rfl).trans
      (sep_of_eq (by ac_rfl))
  · intro rb' hpres; simp only [futexMutex_isLock_permit]; rw [hx30]
    exact (sep_of_eq (by rw [BI.emp_sep.to_eq]; ac_rfl)).trans (hcont rb' hpres)

private theorem with_regs {tid : Tid} {rb : MachineRegs} {F Q : MtIPropFor CondvarExtra}
    (h : ∀ rb', rb' = rb → iprop(condvarCodeCtx ∗ regsOwnAt tid rb' ∗ F) ⊢ Q) :
    iprop(condvarCodeCtx ∗ regsOwnAt tid rb ∗ F) ⊢ Q := h rb rfl
private theorem rot12_34 {A B C D F Q : MtIPropFor CondvarExtra}
    (h : iprop(C ∗ D ∗ A ∗ B ∗ F) ⊢ Q) : iprop(A ∗ B ∗ C ∗ D ∗ F) ⊢ Q := (sep_of_eq (by ac_rfl)).trans h
private theorem rot34 {A B C D F Q : MtIPropFor CondvarExtra}
    (h : iprop(A ∗ B ∗ D ∗ C ∗ F) ⊢ Q) : iprop(A ∗ B ∗ C ∗ D ∗ F) ⊢ Q := (sep_of_eq (by ac_rfl)).trans h
private theorem swap35 {A B C D E F Q : MtIPropFor CondvarExtra}
    (h : iprop(A ∗ B ∗ E ∗ D ∗ C ∗ F) ⊢ Q) : iprop(A ∗ B ∗ C ∗ D ∗ E ∗ F) ⊢ Q := (sep_of_eq (by ac_rfl)).trans h
private theorem rot46 {A B C D E F G Q : MtIPropFor CondvarExtra}
    (h : iprop(A ∗ B ∗ C ∗ E ∗ F ∗ D ∗ G) ⊢ Q) : iprop(A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G) ⊢ Q := (sep_of_eq (by ac_rfl)).trans h
private theorem rot36 {A B C D E F G Q : MtIPropFor CondvarExtra}
    (h : iprop(A ∗ B ∗ D ∗ E ∗ F ∗ C ∗ G) ⊢ Q) : iprop(A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G) ⊢ Q := (sep_of_eq (by ac_rfl)).trans h
private theorem packShared34 {ready data : BitVec 32} {A B F Q : MtIPropFor CondvarExtra}
    (hinv : ready = 0#32 ∨ (ready = 1#32 ∧ data = 42#32)) (h : iprop(A ∗ B ∗ sharedInv ∗ F) ⊢ Q) :
    iprop(A ∗ B ∗ ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) data ∗ F) ⊢ Q :=
  (sep_of_eq (show _ = iprop((ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) data) ∗
    (A ∗ B ∗ F)) by ac_rfl)).trans ((BI.sep_mono (sharedInv_pack hinv) .rfl).trans ((sep_of_eq (by ac_rfl)).trans h))
private theorem packShared35 {ready data : BitVec 32} {A B D F Q : MtIPropFor CondvarExtra}
    (hinv : ready = 0#32 ∨ (ready = 1#32 ∧ data = 42#32)) (h : iprop(A ∗ B ∗ D ∗ sharedInv ∗ F) ⊢ Q) :
    iprop(A ∗ B ∗ ptsTo32 condvarReadyAddr (.own 1) ready ∗ D ∗ ptsTo32 condvarDataAddr (.own 1) data ∗ F) ⊢ Q :=
  (sep_of_eq (show _ = iprop((ptsTo32 condvarReadyAddr (.own 1) ready ∗ ptsTo32 condvarDataAddr (.own 1) data) ∗
    (A ∗ B ∗ D ∗ F)) by ac_rfl)).trans ((BI.sep_mono (sharedInv_pack hinv) .rfl).trans ((sep_of_eq (by ac_rfl)).trans h))
private theorem wand_feed {A B R Q : MtIPropFor CondvarExtra} (h : iprop(B ∗ R) ⊢ Q) :
    iprop((A -∗ B) ∗ A ∗ R) ⊢ Q := BI.sep_assoc.2.trans ((BI.sep_mono BI.wand_elim_left .rfl).trans h)
private theorem loop_unpack {A1 A2 A3 A4 A5 A6 R7 R8 R9 S P1 P2 P3 P4 P5 Retry Q : MtIPropFor CondvarExtra}
    (h : iprop(P1 ∗ S ∗ P2 ∗ R7 ∗ R8 ∗ R9 ∗ A5 ∗ P3 ∗ P4 ∗ P5 ∗ Retry) ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ R7 ∗ R8 ∗ R9 ∗ S ∗ (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5) ∗ Retry) ⊢ Q :=
  (sep_of_eq (show _ = iprop((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A6) ∗ (P1 ∗ S ∗ P2 ∗ R7 ∗ R8 ∗ R9 ∗ A5 ∗ P3 ∗ P4 ∗ P5 ∗ Retry))
    by ac_rfl)).trans (sep_drop h)
private theorem loop_prep_retry {C R S E L M Mt W Ex Retry Q : MtIPropFor CondvarExtra}
    (h : iprop(Retry ∗ R ∗ E ∗ L ∗ S ∗ W ∗ (C ∗ Mt ∗ Ex)) ⊢ Q) :
    iprop(C ∗ R ∗ S ∗ E ∗ L ∗ M ∗ Mt ∗ W ∗ Ex ∗ Retry) ⊢ Q :=
  (sep_of_eq (show _ = iprop(M ∗ (Retry ∗ R ∗ E ∗ L ∗ S ∗ W ∗ (C ∗ Mt ∗ Ex))) by ac_rfl)).trans (sep_drop h)
private theorem loop_prep_done {C R Pr Pd E L M Mt W Ex Retry Q : MtIPropFor CondvarExtra}
    (h : iprop(C ∗ R ∗ Pr ∗ Pd ∗ E ∗ M ∗ L ∗ Mt ∗ Ex) ⊢ Q) :
    iprop(C ∗ R ∗ Pr ∗ Pd ∗ E ∗ L ∗ M ∗ Mt ∗ W ∗ Ex ∗ Retry) ⊢ Q :=
  (sep_of_eq (show _ = iprop((W ∗ Retry) ∗ (C ∗ R ∗ Pr ∗ Pd ∗ E ∗ M ∗ L ∗ Mt ∗ Ex)) by ac_rfl)).trans (sep_drop h)
private theorem loop_ret_step {R E L S W C Mt Ex NextLoop Q : MtIPropFor CondvarExtra}
    (h : iprop(C ∗ R ∗ E ∗ L ∗ S ∗ W ∗ Mt ∗ Ex ∗ NextLoop) ⊢ Q) :
    iprop((((((R ∗ E) ∗ L) ∗ S) ∗ W) ∗ (C ∗ Mt ∗ Ex)) ∗ NextLoop) ⊢ Q := (sep_of_eq (by ac_rfl)).trans h
private theorem loop_reenter {C R E L S W Mt Ex NextLoop Q : MtIPropFor CondvarExtra}
    (h : iprop(NextLoop ∗ R ∗ E ∗ L ∗ S ∗ (C ∗ Mt ∗ W ∗ Ex)) ⊢ Q) :
    iprop(C ∗ R ∗ E ∗ L ∗ S ∗ W ∗ Mt ∗ Ex ∗ NextLoop) ⊢ Q := (sep_of_eq (by ac_rfl)).trans h

/-- Clone-failure stub at `0x1200`: exits with code `11` (`EAGAIN`) while still single-threaded. -/
private theorem fail_stub_wp (rb : MachineRegs) :
    iprop(condvarCodeCtx ∗ regsOwnAt mainTid rb ∗ singleThread (.own 1) ∗ condvarMainExitRes) ⊢
      condvarWp mainTid condvarFailAddr := by
  refine stepMovz .W64 0#5 11#16 (ctx_failWord 0) <| stepMovz .W64 8#5 94#16 (ctx_failWord 1) <|
    (BI.sep_mono (ctx_failWord 2) .rfl).trans <| (sep_of_eq (by unfold condvarMainExitRes; ac_rfl)).trans <|
    wpStop_exit_group_single (prog := Program.pureMem) (Φ_exit := condvarExitSpec) rfl (by decide) rfl ?_
  intro _ _ _
  have hexit : ((rb.writeReg .W64 (.gpr 0#5) (BitVec.zeroExtend 64 11#16)).writeReg
      .W64 (.gpr 8#5) (BitVec.zeroExtend 64 94#16)).x0 &&& 255#64 = 11#64 := by
    change 11#64 &&& 255#64 = 11#64; decide
  exact ⟨_, rfl, rfl, rfl, rfl, Or.inr hexit⟩

/-- Producer thread (`2 ≤ childTid`) at `0x1100`: acquires mutex, sets `data := 42` and `ready := 1`,
releases mutex, calls `condvar_signal`, and exits via `SYS_exit(0)`. -/
private theorem producer_wp {childTid : Tid} (hchild : 2 ≤ childTid)
    (γ : Iris.GName) (rb : MachineRegs) (r : ExclRes) :
    iprop(condvarCodeCtx ∗ regsOwnAt childTid rb ∗ exclMonAt childTid r ∗
          isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗
          isCondvar condvarCvNs condvarCvAddr) ⊢ condvarWp childTid condvarProducerAddr := by
  refine stepMovz .W64 0#5 0x2000#16 (ctx_prodWord 0) <|
    stepBl (retPc := 0x1108#64) (target := condvarMutexAcqAddr) 0x2fc#64 (ctx_prodWord 1) <|
    call_mutex_acq (0x1108#64) fun rb1 _ =>
    (sep_of_eq (show _ = iprop(sharedInv ∗ (condvarCodeCtx ∗ regsOwnAt childTid rb1 ∗ exclMonAt childTid none ∗
      isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ futexMutexLocked γ ∗
      isCondvar condvarCvNs condvarCvAddr)) by ac_rfl)).trans <| sharedInv_elim fun ready data _ =>
    (sep_of_eq (show _ = iprop(condvarCodeCtx ∗ regsOwnAt childTid rb1 ∗ ptsTo32 condvarDataAddr (.own 1) data ∗
      exclMonAt childTid none ∗ ptsTo32 condvarReadyAddr (.own 1) ready ∗
      isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ futexMutexLocked γ ∗
      isCondvar condvarCvNs condvarCvAddr) by ac_rfl)).trans <|
    stepMovz .W64 1#5 0x200c#16 (ctx_prodWord 2) <| stepMovz .W32 2#5 42#16 (ctx_prodWord 3) <|
    stepStr32 (val := 42#32) (.gpr 1#5) (.gpr 2#5) (ctx_prodWord 4) <| swap35 <|
    stepMovz .W64 1#5 0x2008#16 (ctx_prodWord 5) <| stepMovz .W32 2#5 1#16 (ctx_prodWord 6) <|
    stepStr32 (val := 1#32) (.gpr 1#5) (.gpr 2#5) (ctx_prodWord 7) <|
    stepMovz .W64 0#5 0x2000#16 (ctx_prodWord 8) <|
    stepBl (retPc := 0x1128#64) (target := condvarMutexRelAddr) 0x3dc#64 (ctx_prodWord 9) <|
    packShared35 (Or.inr ⟨rfl, rfl⟩) <| rot46 <| call_mutex_rel (0x1128#64) fun rb2 _ =>
    stepMovz .W64 0#5 0x2004#16 (ctx_prodWord 10) <|
    stepBl (retPc := 0x1130#64) (target := condvarSignalAddr) 0x5d4#64 (ctx_prodWord 11) <|
    call_condvar_signal (0x1130#64) fun rb3 _ =>
    stepMovz .W64 0#5 0#16 (ctx_prodWord 12) <| stepMovz .W64 8#5 93#16 (ctx_prodWord 13) <|
    (BI.sep_mono (ctx_prodWord 14) BI.sep_elim_left).trans <| (sep_of_eq (by ac_rfl)).trans <|
    wpStop_exit_thread (prog := Program.pureMem) (stop := condvarStop) rfl
      (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) rfl

/-- Consumer post-loop exit path at `0x1058`: loads `[dataAddr]` (`42`) into callee-saved `w19`,
releases mutex, moves `w0 := w19`, and exits via `SYS_exit_group(42)`. -/
private theorem consumer_done_wp (γ : Iris.GName) (rb : MachineRegs) (r : ExclRes) :
    iprop(condvarCodeCtx ∗ regsOwnAt mainTid rb ∗
          ptsTo32 condvarReadyAddr (.own 1) 1#32 ∗ ptsTo32 condvarDataAddr (.own 1) 42#32 ∗
          exclMonAt mainTid r ∗ isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗
          futexMutexLocked γ ∗ multiThreaded ∗ condvarMainExitRes) ⊢ condvarWp mainTid condvarDoneAddr := by
  refine stepMovz .W64 1#5 0x200c#16 (ctx_mainWord 22) <| rot34 <|
    stepLdr32 (.gpr 1#5) (.gpr 19#5) (ctx_mainWord 23) <|
    stepMovz .W64 0#5 0x2000#16 (ctx_mainWord 24) <|
    stepBl (retPc := 0x1068#64) (target := condvarMutexRelAddr) 0x49c#64 (ctx_mainWord 25) <|
    rot34 <| packShared34 (Or.inr ⟨rfl, rfl⟩) <| rot36 <| call_mutex_rel (0x1068#64) fun rb2 hpres => ?_
  have hx19 : rb2.x19 = 42#64 := hpres.x19_eq
  have heval_orr : AtomSep.evalPureInstr? (condvarMainAddr + BitVec.ofNat 64 (4 * 26))
      (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) rb2 =
      some (0x106c#64, { rb2 with x0 := 42#64 }) := by
    change some (0x1068#64 + 4#64, { rb2 with x0 := BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 0#32 |||
        shiftVal .W32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x19)) .LSL 0)))) }) = _
    rw [hx19]; congr 2
  refine stepPure (ctx_mainWord 26) heval_orr <| stepMovz .W64 8#5 94#16 (ctx_mainWord 27) <|
    (BI.sep_mono (ctx_mainWord 28) (BI.sep_mono .rfl BI.sep_elim_right)).trans <|
    (sep_of_eq (by unfold condvarMainExitRes; ac_rfl)).trans <|
    wpStop_exit_group_multi (prog := Program.pureMem) (Φ_exit := condvarExitSpec) rfl (by decide) rfl ?_
  intro _ _ _
  have hexit : (({ rb2 with x0 := 42#64 }).writeReg .W64 (.gpr 8#5)
      (BitVec.zeroExtend 64 94#16)).x0 &&& 255#64 = 42#64 := by
    change 42#64 &&& 255#64 = 42#64; decide
  exact ⟨_, rfl, rfl, rfl, rfl, Or.inl hexit⟩

/-- Consumer wait loop at `0x1034`, verified via `condvar_wait_loop`. -/
private theorem consumer_loop_wp (γ : Iris.GName) (rb : MachineRegs) (r : ExclRes) :
    iprop(condvarCodeCtx ∗ isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗
          isCondvar condvarCvNs condvarCvAddr ∗ multiThreaded ∗ condvarMainExitRes ∗
          condvarWaitFrame condvarStackTop ∗ ⌜rb.sp = condvarStackTop⌝ ∗
          regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗ futexMutexLocked γ ∗ sharedInv) ⊢
      condvarWp mainTid condvarLoopAddr := by
  let Inv : MachineRegs → ExclRes → MtIPropFor CondvarExtra := fun rb' _ =>
    iprop(⌜rb'.sp = condvarStackTop⌝ ∗ condvarCodeCtx ∗ multiThreaded ∗
          condvarWaitFrame condvarStackTop ∗ condvarMainExitRes)
  have hloop := condvar_wait_loop (futexMutex_isLock (Extra := CondvarExtra))
    (prog := Program.pureMem) (stop := condvarStop) (tid := mainTid)
    (N := condvarCvNs) (Nlock := condvarLockNs) (E := ⊤) (γ := γ)
    (cv := condvarCvAddr) (l := condvarMutexAddr) (waitPc := condvarWaitAddr)
    (relPc := condvarMutexRelAddr) (acqPc := condvarMutexAcqAddr) (loopPc := condvarLoopAddr)
    (R := sharedInv) Inv rfl (by decide) (by decide) (by decide)
    (Namespace.sub_top _) (Namespace.sub_top _) ?_ rb r
  · simp only [futexMutex_isLock_releaseWords, futexMutex_isLock_acquireWords,
      futexMutex_isLock_isLock, futexMutex_isLock_locked] at hloop
    have hcode : condvarCodeCtx ⊢
        iprop(codeWords condvarWaitAddr condvarWaitWords ∗
              codeWords condvarMutexRelAddr futexMutexReleaseWords ∗
              codeWords condvarMutexAcqAddr futexMutexAcquireWords ∗ erasedTrace) :=
      pers_dup.trans (BI.sep_mono ctx_cwait (pers_dup.trans (BI.sep_mono ctx_mrel (ctx_proj_trace ctx_macq))))
    exact (BI.sep_mono (pers_dup.trans (BI.sep_mono hcode .rfl)) .rfl).trans <|
      (sep_of_eq (by dsimp only [Inv]; ac_rfl)).trans hloop
  · intro rb0 r0; simp only [futexMutex_isLock_locked, futexMutex_isLock_isLock, Inv]
    refine loop_unpack <| pure_sep_elim fun hsp0 => sharedInv_elim fun ready data hinv =>
      rot12_34 <| stepMovz .W64 1#5 0x2008#16 (ctx_mainWord 13) <|
      stepLdr32 (.gpr 1#5) (.gpr 2#5) (ctx_mainWord 14) ?_
    rcases hinv with rfl | ⟨rfl, rfl⟩
    · refine stepCbz (target := 0x1040#64) .W32 true 2#5 0x1c#64 (ctx_mainWord 15) <|
        stepMovz .W64 0#5 0x2004#16 (ctx_mainWord 16) <| stepMovz .W64 1#5 0x2000#16 (ctx_mainWord 17) <|
        stepMovz .W64 2#5 0x1500#16 (ctx_mainWord 18) <| stepMovz .W64 3#5 0x1400#16 (ctx_mainWord 19) <|
        stepBl (retPc := 0x1054#64) (target := condvarWaitAddr) 0x7b0#64 (ctx_mainWord 20) <|
        with_regs fun rb_w hrb_w => packShared34 (Or.inl rfl) <| loop_prep_retry ?_
      have hsp_w : rb_w.sp = condvarStackTop := by subst hrb_w; exact hsp0
      have hargs : rb_w.x0 = condvarCvAddr ∧ rb_w.x1 = condvarMutexAddr ∧
          rb_w.x2 = condvarMutexRelAddr ∧ rb_w.x3 = condvarMutexAcqAddr := by subst hrb_w; exact ⟨rfl, rfl, rfl, rfl⟩
      have hx30_w : rb_w.x30 = 0x1054#64 := by subst hrb_w; rfl
      let Fw : MtIPropFor CondvarExtra := iprop(condvarCodeCtx ∗ multiThreaded ∗ condvarMainExitRes)
      rw [← hsp_w]
      refine (BI.sep_mono (BI.forall_elim rb_w |>.trans (BI.forall_elim r0) |>.trans (BI.forall_elim Fw)) .rfl).trans ?_
      refine (BI.sep_mono .rfl (pure_sep_intro hargs)).trans <|
        wand_feed <| wand_feed <| wand_feed <| wand_feed <| wand_feed <| wand_feed <|
        BI.wand_elim_left.trans <| (BI.emp_sep.2.trans (BI.sep_mono ?_ .rfl)).trans BI.wand_elim_right
      refine BI.forall_intro fun rb' => BI.wand_intro_left <| pure_sep_elim fun hpres =>
        BI.wand_intro_left <| BI.sep_emp.1.trans <|
        wand_intro_r <| wand_intro_r <| wand_intro_r <| wand_intro_r <| wand_intro_r <| wand_intro_r ?_
      have hsp' : rb'.sp = condvarStackTop := hpres.sp_eq.trans hsp_w
      rw [hx30_w, hsp_w]
      refine loop_ret_step <| stepB (target := condvarLoopAddr) (-0x20#64) (ctx_mainWord 21) <| loop_reenter <|
        (BI.sep_mono (BI.forall_elim rb' |>.trans (BI.forall_elim (none : ExclRes))) .rfl).trans <|
        wand_feed <| wand_feed <| wand_feed <| wand_feed <| (BI.sep_mono .rfl (pure_sep_intro hsp')).trans <|
        (sep_of_eq (show _ = iprop((Inv rb' none -∗ condvarWp mainTid condvarLoopAddr) ∗ Inv rb' none)
          by dsimp only [Inv])).trans BI.wand_elim_left
    · exact stepCbz (target := condvarDoneAddr) .W32 true 2#5 0x1c#64 (ctx_mainWord 15) <|
        loop_prep_done (consumer_done_wp γ _ r0)

/-- Main closed program WP from `condvarInitState`. -/
private theorem condvar_program_wp :
    iprop(singleThread (.own 1) ∗
          ownMtFrag (Extra := CondvarExtra) (atTid mainTid condvarInitFrag) ∗
          erasedTrace ∗ exclMonAt mainTid none) ⊢
      wpGen Program.pureMem condvarExitSpec mainTid ⊤ condvarMainAddr := by
  rw [wpGen_eq]
  have hfrag_split : ownMtFrag (Extra := CondvarExtra) (atTid mainTid condvarInitFrag) ⊢
      iprop((mtCpuLse ∗ mtCpuLse) ∗ regsOwnAt mainTid (MachineRegs.ofState condvarInitState) ∗
            mainSys ∗ condvarMainExitRes ∗
            ownMtFrag (atTid mainTid (memPoolFrag condvarInitState.mem (fun _ => true)))) := by
    unfold condvarInitFrag
    rw [atTid_op, ownMtFrag_op, ← mtCpuProfileOwn_eq]
    exact BI.sep_mono ((mtCpuLse_of_profile (c := condvarInitState.cpu) rfl).trans pers_dup)
      ownMtFrag_fullStateFragAtConc_split
  refine (BI.sep_mono .rfl (BI.sep_mono hfrag_split .rfl)).trans <|
    (sep_of_eq (show _ = iprop(ownMtFrag (atTid mainTid (memPoolFrag condvarInitState.mem (fun _ => true))) ∗
      (singleThread (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none ∗
       regsOwnAt mainTid (MachineRegs.ofState condvarInitState) ∗ mainSys ∗ condvarMainExitRes ∗
       mtCpuLse ∗ mtCpuLse)) by ac_rfl)).trans <|
    (BI.sep_mono condvarInit_mem_carve .rfl).trans <|
    (sep_of_eq (show _ = iprop(condvarCodeCtx ∗ regsOwnAt mainTid (MachineRegs.ofState condvarInitState) ∗
      ptsTo32 condvarReadyAddr (.own 1) 0#32 ∗ ptsTo32 condvarDataAddr (.own 1) 0#32 ∗ exclMonAt mainTid none ∗
      ptsTo32 condvarMutexAddr (.own 1) 0#32 ∗ ptsTo32 condvarCvAddr (.own 1) 0#32 ∗
      condvarWaitFrame condvarStackTop ∗ singleThread (.own 1) ∗ mainSys ∗ condvarMainExitRes ∗
      mtCpuLse ∗ mtCpuLse)
      by unfold condvarCodeCtx; ac_rfl)).trans <|
    packShared34 (Or.inl rfl) <| stepMovz .W64 0#5 0x2000#16 (ctx_mainWord 0) <|
    stepBl (retPc := 0x1008#64) (target := condvarMutexNewAddr) 0x2fc#64 (ctx_mainWord 1) <|
    with_regs fun rb_m hrb_m =>
    (sep_of_eq (show _ = iprop(mtCpuLse ∗ condvarCodeCtx ∗ regsOwnAt mainTid rb_m ∗ exclMonAt mainTid none ∗
      ptsTo32 condvarMutexAddr (.own 1) 0#32 ∗ sharedInv ∗ (mtCpuLse ∗ ptsTo32 condvarCvAddr (.own 1) 0#32 ∗
      condvarWaitFrame condvarStackTop ∗ singleThread (.own 1) ∗ mainSys ∗ condvarMainExitRes)) by ac_rfl)).trans <|
    call_mutex_new (0x1008#64) (fun γ =>
    stepMovz .W64 0#5 0x2004#16 (ctx_mainWord 2) <|
    stepBl (retPc := 0x1010#64) (target := condvarNewAddr) 0x5f4#64 (ctx_mainWord 3) <|
    with_regs fun rb_cv hrb_cv =>
    (sep_of_eq (show _ = iprop(mtCpuLse ∗ condvarCodeCtx ∗ regsOwnAt mainTid rb_cv ∗ exclMonAt mainTid none ∗
      ptsTo32 condvarCvAddr (.own 1) 0#32 ∗ (isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗
      condvarWaitFrame condvarStackTop ∗ singleThread (.own 1) ∗ mainSys ∗ condvarMainExitRes)) by ac_rfl)).trans <|
    call_condvar_new (0x1010#64) (stepMovz .W64 0#5 0x0f00#16 (ctx_mainWord 4) ?_)
      (by subst hrb_cv; rfl) (by subst hrb_cv; rfl)) (by subst hrb_m; rfl) (by subst hrb_m; rfl)
  have heval_movk : AtomSep.evalPureInstr? (condvarMainAddr + BitVec.ofNat 64 (4 * 5))
      (.moveWide .W64 .MOVK (.gpr 0#5) 1#16 16)
      (rb_cv.writeReg .W64 (.gpr 0#5) (BitVec.zeroExtend 64 0x0f00#16)) =
      some (0x1018#64, { rb_cv with x0 := CLONE_THREAD_REQUIRED }) := by
    change some (0x1010#64 + 4#64 + 4#64, { rb_cv with x0 := (BitVec.zeroExtend 64 0x0f00#16 &&&
      ~~~(65535#64 <<< 16)) ||| (BitVec.zeroExtend 64 1#16 <<< 16) }) = _; congr 2
  refine stepPure (ctx_mainWord 5) heval_movk <| stepMovz .W64 1#5 0#16 (ctx_mainWord 6) <|
    stepMovz .W64 8#5 220#16 (ctx_mainWord 7) <| with_regs fun rb_c hrb_c => ?_
  have hrb_c_x0 : rb_c.x0 = CLONE_THREAD_REQUIRED := by subst hrb_c; rfl
  have hrb_c_x8 : rb_c.x8 = SYS_CLONE := by subst hrb_c; rfl
  have hrb_c_sp : rb_c.sp = condvarStackTop := by subst hrb_c; subst hrb_cv; subst hrb_m; rfl
  let syncRes : MtIPropFor CondvarExtra :=
    iprop(isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ isCondvar condvarCvNs condvarCvAddr)
  let childRegs : MachineRegs := { rb_c with x0 := 0#64, sp := if rb_c.x1 == 0#64 then rb_c.sp else rb_c.x1 }
  let childJunk : Tid → MtIPropFor CondvarExtra := fun childTid =>
    iprop(multiThreaded ∗ tpidrOwnAt childTid DFrac.discard
            (if (rb_c.x0 &&& CLONE_SETTLS) != 0#64 then rb_c.x3 else condvarInitState.tpidrEl0) ∗
          ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask condvarInitState.os.sigMask)) ∗
          ownMtFrag (atTid childTid (fragSigPending 0#64)))
  let parentOr : MtIPropFor CondvarExtra :=
    iprop((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
            multiThreaded ∗ regsOwnAt mainTid { rb_c with x0 := BitVec.ofNat 64 retTid }) ∨
          (∃ err : BitVec 64, singleThread (.own 1) ∗ regsOwnAt mainTid { rb_c with x0 := err } ∗
            ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝))
  have hclone := wpStop_clone_first (Extra := CondvarExtra) (prog := Program.pureMem)
    (stop := condvarStop) (tid := mainTid) (E := ⊤) (pc := 0x1020#64) (rb := rb_c) (dq := .discard)
    (tp := condvarInitState.tpidrEl0) (sas := condvarInitState.os.sigAltStack) (sm := condvarInitState.os.sigMask)
    rfl (by decide) hrb_c_x8 (by rw [hrb_c_x0]; decide) (by rw [hrb_c_x0]; decide)
    (by rw [hrb_c_x0]; decide) (by rw [hrb_c_x0]; decide)
  have hchild_wand : iprop(condvarCodeCtx ∗ syncRes) ⊢
      iprop(∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid childRegs ∗
              tpidrOwnAt childTid DFrac.discard
                (if (rb_c.x0 &&& CLONE_SETTLS) != 0#64 then rb_c.x3 else condvarInitState.tpidrEl0) ∗
              ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
              ownMtFrag (atTid childTid (fragSigMask condvarInitState.os.sigMask)) ∗
              ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗ exclMonAt childTid none) -∗
            wpStop Program.pureMem condvarStop childTid ⊤ (0x1020#64 + 4#64)) :=
    BI.forall_intro fun childTid => wand_intro_r <|
      (sep_of_eq (show _ = iprop(⌜2 ≤ childTid⌝ ∗ (condvarCodeCtx ∗ syncRes)) by ac_rfl)).trans <|
      pure_sep_elim fun hchild =>
      wand_intro_r <| (sep_of_eq (show _ = iprop(condvarCodeCtx ∗ regsOwnAt childTid childRegs ∗ exclMonAt childTid none ∗
        syncRes ∗ childJunk childTid) by dsimp only [childJunk]; ac_rfl)).trans <|
      stepCbz (target := condvarProducerAddr) .W64 false 0#5 0xdc#64 (ctx_mainWord 9) <|
      (sep_of_eq (show _ = iprop((condvarCodeCtx ∗ regsOwnAt childTid childRegs ∗ exclMonAt childTid none ∗ syncRes) ∗
        childJunk childTid) by ac_rfl)).trans <| BI.sep_elim_left.trans (producer_wp hchild γ childRegs none)
  have hparent_wand :
      iprop(condvarCodeCtx ∗ syncRes ∗ exclMonAt mainTid none ∗ condvarWaitFrame condvarStackTop ∗ condvarMainExitRes) ⊢
      iprop((parentOr ∗ mainSys ∗ erasedTrace) -∗ wpStop Program.pureMem condvarStop mainTid ⊤ (0x1020#64 + 4#64)) := by
    refine wand_intro_r <| (sep_of_eq (show _ = iprop(parentOr ∗ (mainSys ∗ erasedTrace ∗ condvarCodeCtx ∗
      syncRes ∗ exclMonAt mainTid none ∗ condvarWaitFrame condvarStackTop ∗ condvarMainExitRes)) by ac_rfl)).trans <|
      or_sep_elim ?_ ?_
    · refine exists_sep_elim fun retTid =>
        (sep_of_eq (show _ = iprop(⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
          (condvarCodeCtx ∗ regsOwnAt mainTid { rb_c with x0 := BitVec.ofNat 64 retTid } ∗
            exclMonAt mainTid none ∗ isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗
            isCondvar condvarCvNs condvarCvAddr ∗ multiThreaded ∗ condvarWaitFrame condvarStackTop ∗
            condvarMainExitRes ∗ (mainSys ∗ erasedTrace))) by dsimp only [syncRes]; ac_rfl)).trans <|
        pure_sep_elim fun ⟨hlo, hhi⟩ => ?_
      have hne0 : (BitVec.ofNat 64 retTid == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
        change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
      have hbit63 : (BitVec.ofNat 64 retTid)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      refine stepCbz (target := 0x1028#64) .W64 false 0#5 0xdc#64 (ctx_mainWord 9)
        (htgt := by change (if (BitVec.ofNat 64 retTid == 0#64) then _ else _) = _; simp [hne0]) <|
        stepTbnz (target := 0x102c#64) .W64 0#5 63 0x1d8#64 (ctx_mainWord 10)
          (by change (if (BitVec.ofNat 64 retTid).getLsbD 63 then _ else _) = _; simp [hbit63]) <|
        stepMovz .W64 0#5 0x2000#16 (ctx_mainWord 11) <|
        stepBl (retPc := condvarLoopAddr) (target := condvarMutexAcqAddr) 0x3d0#64 (ctx_mainWord 12) <|
        call_mutex_acq condvarLoopAddr fun rb' hpres =>
        (pure_sep_intro (hpres.sp_eq.trans hrb_c_sp)).trans <| (sep_of_eq (show _ = iprop((condvarCodeCtx ∗
          isFutexMutex condvarLockNs γ condvarMutexAddr sharedInv ∗ isCondvar condvarCvNs condvarCvAddr ∗
          multiThreaded ∗ condvarMainExitRes ∗ condvarWaitFrame condvarStackTop ∗ ⌜rb'.sp = condvarStackTop⌝ ∗
          regsOwnAt mainTid rb' ∗ exclMonAt mainTid none ∗ futexMutexLocked γ ∗ sharedInv) ∗
          (mainSys ∗ erasedTrace)) by ac_rfl)).trans <| BI.sep_elim_left.trans (consumer_loop_wp γ rb' none)
    · refine exists_sep_elim fun err =>
        (sep_of_eq (show _ = iprop(⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ (singleThread (.own 1) ∗
          regsOwnAt mainTid { rb_c with x0 := err } ∗ mainSys ∗ erasedTrace ∗ condvarCodeCtx ∗
          syncRes ∗ exclMonAt mainTid none ∗ condvarWaitFrame condvarStackTop ∗ condvarMainExitRes)) by ac_rfl)).trans <|
        pure_sep_elim fun herr =>
          (sep_of_eq (show _ = iprop((condvarCodeCtx ∗ regsOwnAt mainTid { rb_c with x0 := err } ∗
              singleThread (.own 1) ∗ condvarMainExitRes) ∗ (mainSys ∗ erasedTrace ∗ syncRes ∗
              exclMonAt mainTid none ∗ condvarWaitFrame condvarStackTop)) by ac_rfl)).trans <| BI.sep_elim_left.trans ?_
      rcases herr with rfl | rfl <;>
        exact stepCbz (target := 0x1028#64) .W64 false 0#5 0xdc#64 (ctx_mainWord 9) <|
          stepTbnz (target := condvarFailAddr) .W64 0#5 63 0x1d8#64 (ctx_mainWord 10)
            (by first | (change (if (-Arm64.EAGAIN).getLsbD 63 then _ else _) = _; decide)
                      | (change (if (-ENOMEM).getLsbD 63 then _ else _) = _; decide)) (fail_stub_wp _)
  exact (sep_of_eq (show _ = iprop(condvarCodeCtx ∗ syncRes ∗ (regsOwnAt mainTid rb_c ∗ exclMonAt mainTid none ∗
      condvarWaitFrame condvarStackTop ∗ singleThread (.own 1) ∗ mainSys ∗ condvarMainExitRes))
      by dsimp only [syncRes]; ac_rfl)).trans <|
    (BI.sep_mono (pers_dup.trans (BI.sep_mono (ctx_mainWord 8) pers_dup)) (BI.sep_mono pers_dup .rfl)).trans <|
    (sep_of_eq (show _ = iprop((codeWord (0x1020#64) svc0WordU ∗ regsOwnAt mainTid rb_c ∗ mainSys ∗
      singleThread (.own 1) ∗ erasedTrace) ∗ (condvarCodeCtx ∗ syncRes) ∗
      (condvarCodeCtx ∗ syncRes ∗ exclMonAt mainTid none ∗ condvarWaitFrame condvarStackTop ∗ condvarMainExitRes))
      by ac_rfl)).trans <|
    (BI.sep_mono .rfl (BI.sep_mono hchild_wand hparent_wand)).trans <|
    (sep_of_eq (by unfold mainSys; dsimp only [childRegs, parentOr]; ac_rfl)).trans hclone

public section

/-- Closed multi-threaded adequacy for the 2-thread mutex + condition-variable producer/consumer
program under `Program.pureMem`: every reachable state either still has a valid next step or cleanly
terminates (`signal = none`, empty `stdout`/`stderr`) with exit code `42` when `SYS_clone` spawned
the producer or `11` (`EAGAIN`) when `SYS_clone` failed. -/
theorem condvar_example_adequacy :
    ∀ ms' tr, MtStepsTrace Program.pureMem (MtState.ofSingle condvarInitState) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ condvarExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') :=
  mt_wpGen_adequacy_outcome_erased_excl (Extra := CondvarExtra) (prog := Program.pureMem)
    (Φ_exit := condvarExitSpec) (s0 := condvarInitState)
    (f0 := atTid mainTid condvarInitFrag)
    rfl condvarInit_userVaMapped condvarInit_sigStateInv condvarInit_fullState_rel
    condvarInit_tpidrDiscard (mtDitRel_atTid _ _ _) (condvar_program_wp.trans Iris.fupd_intro)
    condvarInit_exclMonUnknown (hhw := condvarInit_hwMonRel)

/-- Closed `ProcessPartialRunsTo` for the 2-thread mutex + condition-variable producer/consumer
program under `Program.pureMem`, via `mt_wp_adequacy_processPartialRunsTo_erased_excl`. -/
theorem condvar_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle condvarInitState)
      condvarOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := CondvarExtra)
    (prog := Program.pureMem) (post := condvarOutcomePost) (oom := fun _ => False)
    (tracePost := fun _ _ => True) (s0 := condvarInitState)
    (f0 := atTid mainTid condvarInitFrag)
    rfl condvarInit_userVaMapped condvarInit_sigStateInv condvarInit_fullState_rel
    condvarInit_tpidrDiscard (mtDitRel_atTid _ _ _) ?_ condvarInit_exclMonUnknown
    (hhw := condvarInit_hwMonRel)
  refine (condvar_program_wp.trans (wpGen_mono ?_ mainTid ⊤ condvarMainAddr)).trans Iris.fupd_intro
  intro ms term tr ⟨out, hterm, hsig, hout, herr, hcode⟩
  subst hterm; exact ⟨⟨hsig, hout, herr, hcode⟩, trivial⟩

end

end ProofLib.Arm64.Concurrent.Lib
