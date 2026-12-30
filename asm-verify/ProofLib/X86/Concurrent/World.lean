/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Process.MtSemantics
public import ProofLib.X86.Core.Regs
public import ProofLib.X86.Core.World
public import ProofLib.X86.Concurrent.Cameras
public import ProofLib.Core.LinuxWorld
public import Iris.Algebra.IProp
public import Iris.Algebra.Auth
public import Iris.Algebra.GenMap
public import Iris.BI.DerivedLaws
public import Iris.BI.DerivedLawsLater
public import Iris.BI.Updates
public import Iris.Instances.UPred.Instance
import ProofLib.Core.LinuxMemHelpers

/-!
# Unified Higher-Order Iris World & Multi-Threaded x86-64 Camera (`ProofLib.X86.Concurrent.World`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports).
- **Purpose**: Builds the higher-order step-indexed Iris base logic `X86MtIPropFor Extra` over an
  open 6-fixed-slot + user-extensible functor bundle `X86MtGF Extra`:
  - Slot 0: `AuthRF (GenMapOF (AgreeRF (LaterOF IdOF)))` — impredicative higher-order invariants.
  - Slot 1: `constOF CoPsetDisj` — enabled/disabled `CoPset` masks (`ownE`, `ownD`).
  - Slot 2: `constOF X86MtMachineUR` — authoritative `X86.Process.MtState` paired with per-thread
    `X86ThreadCpuFrag` (`regs`, `fsBase`, `gsBase`, `sigAltStack`, `sigMask`, `sigPending`) and
    shared `AtomSep.LinuxMemFrag` (reusing `x86VaSlotConfig`).
  - Slot 3: `constOF LaterCreditUR` — authoritative later credits (`ownLcAuth`, `ownLcFrag`).
  - Slot 4: `constOF SpawnUR` — view-coupled single-threaded / multi-threaded spawn token.
  - Slot 5: `constOF X86GhostUR` — general dynamic ghost heap (`AtomSep.GhostUR`).
  - Slots `n + 6`: open user-extensible base cameras `Extra n` via `InConstG Extra A` / `ownInG`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open AsmCore X86 X86.Process X86.World
open AtomSep (DiscreteVal ExclOptRel DfracAgreeOptRel LinuxMemFrag LinuxMemRel GhostUR)
open Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA View

/-! ## 1. Per-Thread CPU Fragment Camera (`X86ThreadCpuFrag`) -/

/-- Extract the architectural `X86Regs` register bank (`regs`, `xmms`, `rflags`, `mxcsr`)
    from a `ThreadState`. -/
@[expose, inline] def x86RegsOfThread (ts : ThreadState) : X86Regs where
  regs   := ts.regs
  xmms   := ts.xmms
  vecHi  := ts.vecHi
  rflags := ts.rflags
  mxcsr  := ts.mxcsr

private theorem core_mono_total {α : Type} [UCMRA α] {x y : α} (h : x ≼ y) :
    ORA.core x ≼ ORA.core y := by
  have hx : ORA.pcore x = some (ORA.core x) := ORA.pcore_eq_core x
  obtain ⟨cy, hcy, hinc⟩ := ORA.pcore_mono' h hx
  rw [ORA.pcore_eq_core y] at hcy
  exact (Option.some.inj hcy) ▸ hinc

private theorem option_op_eq_none_left {α : Type} [ORA α] {a b : Option α}
    (h : a • b = none) : a = none := by
  cases a with | none => rfl | some _ => cases b <;> cases h

/-- Discrete unital per-thread x86-64 CPU fragment camera (`regs`, `fsBase`, `gsBase`,
    `sigAltStack`, `sigMask`, `sigPending`). -/
@[ext]
structure X86ThreadCpuFrag where
  regs        : Option (Excl (DiscreteVal X86Regs)) := none
  fsBase      : Option (DFrac × Agree (DiscreteVal (BitVec 64))) := none
  gsBase      : Option (Excl (DiscreteVal (BitVec 64))) := none
  sigAltStack : Option (Excl (DiscreteVal SigAltStack)) := none
  sigMask     : Option (Excl (DiscreteVal (BitVec 64))) := none
  sigPending  : Option (Excl (DiscreteVal (BitVec 64))) := none

namespace X86ThreadCpuFrag

instance : Inhabited X86ThreadCpuFrag := ⟨{}⟩
instance : COFE X86ThreadCpuFrag := COFE.ofDiscrete X86ThreadCpuFrag
instance : OFE.Discrete X86ThreadCpuFrag := ⟨fun h => h⟩
instance (x : X86ThreadCpuFrag) : OFE.DiscreteE x := ⟨fun h => h⟩

@[expose] def ValidProp (f : X86ThreadCpuFrag) : Prop :=
  ✓ f.regs ∧ ✓ f.fsBase ∧ ✓ f.gsBase ∧ ✓ f.sigAltStack ∧ ✓ f.sigMask ∧ ✓ f.sigPending

@[expose] def coreVal (f : X86ThreadCpuFrag) : X86ThreadCpuFrag where
  regs := ORA.core f.regs; fsBase := ORA.core f.fsBase; gsBase := ORA.core f.gsBase
  sigAltStack := ORA.core f.sigAltStack; sigMask := ORA.core f.sigMask; sigPending := ORA.core f.sigPending

@[expose] def opVal (a b : X86ThreadCpuFrag) : X86ThreadCpuFrag where
  regs := a.regs • b.regs; fsBase := a.fsBase • b.fsBase; gsBase := a.gsBase • b.gsBase
  sigAltStack := a.sigAltStack • b.sigAltStack; sigMask := a.sigMask • b.sigMask
  sigPending := a.sigPending • b.sigPending

instance : CMRA X86ThreadCpuFrag :=
  CMRA.ofDiscreteTotal coreVal opVal ValidProp
    (by intro x y z; apply X86ThreadCpuFrag.ext <;> exact ORA.assoc)
    (by intro x y; apply X86ThreadCpuFrag.ext <;> exact ORA.comm)
    (by intro x; apply X86ThreadCpuFrag.ext <;> exact ORA.core_op _)
    (fun x => X86ThreadCpuFrag.ext
      (ORA.core_idem x.regs) (ORA.core_idem x.fsBase) (ORA.core_idem x.gsBase)
      (ORA.core_idem x.sigAltStack) (ORA.core_idem x.sigMask) (ORA.core_idem x.sigPending))
    (fun _ _ hv =>
      ⟨ORA.valid_op_left hv.1, ORA.valid_op_left hv.2.1, ORA.valid_op_left hv.2.2.1,
       ORA.valid_op_left hv.2.2.2.1, ORA.valid_op_left hv.2.2.2.2.1, ORA.valid_op_left hv.2.2.2.2.2⟩)
    (by
      intro x y
      obtain ⟨z1, hz1⟩ := core_mono_total (x := x.regs) (y := (opVal x y).regs) ⟨y.regs, rfl⟩
      obtain ⟨z2, hz2⟩ := core_mono_total (x := x.fsBase) (y := (opVal x y).fsBase) ⟨y.fsBase, rfl⟩
      obtain ⟨z3, hz3⟩ := core_mono_total (x := x.gsBase) (y := (opVal x y).gsBase) ⟨y.gsBase, rfl⟩
      obtain ⟨z4, hz4⟩ := core_mono_total (x := x.sigAltStack) (y := (opVal x y).sigAltStack) ⟨y.sigAltStack, rfl⟩
      obtain ⟨z5, hz5⟩ := core_mono_total (x := x.sigMask) (y := (opVal x y).sigMask) ⟨y.sigMask, rfl⟩
      obtain ⟨z6, hz6⟩ := core_mono_total (x := x.sigPending) (y := (opVal x y).sigPending) ⟨y.sigPending, rfl⟩
      exact ⟨⟨z1, z2, z3, z4, z5, z6⟩, X86ThreadCpuFrag.ext hz1 hz2 hz3 hz4 hz5 hz6⟩)

instance : Iris.ORA.Discrete X86ThreadCpuFrag where discrete_valid h := h

instance : UCMRA X86ThreadCpuFrag := UORA.ofUCMRAData {
  unit := {}, unit_valid := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  unit_left_id {x} := X86ThreadCpuFrag.ext
    (UORA.unit_left_id (x := x.regs)) (UORA.unit_left_id (x := x.fsBase))
    (UORA.unit_left_id (x := x.gsBase)) (UORA.unit_left_id (x := x.sigAltStack))
    (UORA.unit_left_id (x := x.sigMask)) (UORA.unit_left_id (x := x.sigPending))
  pcore_unit := rfl
}

@[simp] theorem unit_eq : (UORA.unit : X86ThreadCpuFrag) = {} := rfl
@[simp] theorem op_regs (a b : X86ThreadCpuFrag) : (a • b).regs = a.regs • b.regs := rfl
@[simp] theorem op_fsBase (a b : X86ThreadCpuFrag) : (a • b).fsBase = a.fsBase • b.fsBase := rfl
@[simp] theorem op_gsBase (a b : X86ThreadCpuFrag) : (a • b).gsBase = a.gsBase • b.gsBase := rfl

end X86ThreadCpuFrag

/-- Per-thread authoritative-fragment relation connecting concrete `ThreadState` to
    `X86ThreadCpuFrag` (pinning baseline empty `vecHi` and `kmasks` whenever `regs` is owned). -/
@[expose] def X86ThreadCpuRel (ts : ThreadState) (tf : X86ThreadCpuFrag) : Prop :=
  ExclOptRel (fun rb => x86RegsOfThread ts = rb ∧ ts.vecHi = VecHiFile.empty ∧ ts.kmasks = KMaskRegFile.empty) tf.regs ∧
  DfracAgreeOptRel ts.fsBase tf.fsBase ∧
  ExclOptRel (fun v => ts.gsBase = v) tf.gsBase ∧
  ExclOptRel (fun sas => ts.sigAltStack = sas) tf.sigAltStack ∧
  ExclOptRel (fun sm => ts.sigMask = sm) tf.sigMask ∧
  ExclOptRel (fun sp => ts.sigPending = sp) tf.sigPending

theorem x86ThreadCpuRel_valid {ts : ThreadState} {tf : X86ThreadCpuFrag}
    (h : X86ThreadCpuRel ts tf) : ✓ tf :=
  ⟨AtomSep.exclOptRel_valid h.1, AtomSep.dfracAgreeOptRel_valid h.2.1,
   AtomSep.exclOptRel_valid h.2.2.1, AtomSep.exclOptRel_valid h.2.2.2.1,
   AtomSep.exclOptRel_valid h.2.2.2.2.1, AtomSep.exclOptRel_valid h.2.2.2.2.2⟩

theorem x86ThreadCpuRel_mono_left {ts : ThreadState} {a b : X86ThreadCpuFrag}
    (h : X86ThreadCpuRel ts (a • b)) : X86ThreadCpuRel ts a :=
  ⟨AtomSep.exclOptRel_mono_left h.1, AtomSep.dfracAgreeOptRel_mono_left h.2.1,
   AtomSep.exclOptRel_mono_left h.2.2.1, AtomSep.exclOptRel_mono_left h.2.2.2.1,
   AtomSep.exclOptRel_mono_left h.2.2.2.2.1, AtomSep.exclOptRel_mono_left h.2.2.2.2.2⟩

/-! ## 2. Multi-Threaded x86-64 Machine Fragment Camera & `X86MtMachineUR` -/

/-- Unified multi-threaded x86-64 machine fragment camera: per-thread CPU fragments paired with
    shared `AtomSep.LinuxMemFrag`. -/
@[ext]
structure X86MtMachineFrag where
  threads : Tid → X86ThreadCpuFrag := fun _ => {}
  linux   : LinuxMemFrag := {}

namespace X86MtMachineFrag

instance : Inhabited X86MtMachineFrag := ⟨{}⟩
instance : COFE X86MtMachineFrag := COFE.ofDiscrete X86MtMachineFrag
instance : OFE.Discrete X86MtMachineFrag := ⟨fun h => h⟩
instance (x : X86MtMachineFrag) : OFE.DiscreteE x := ⟨fun h => h⟩

@[expose] def ValidProp (f : X86MtMachineFrag) : Prop := (∀ tid, ✓ f.threads tid) ∧ ✓ f.linux
@[expose] def coreVal (f : X86MtMachineFrag) : X86MtMachineFrag where
  threads := fun tid => ORA.core (f.threads tid); linux := ORA.core f.linux
@[expose] def opVal (a b : X86MtMachineFrag) : X86MtMachineFrag where
  threads := fun tid => a.threads tid • b.threads tid; linux := a.linux • b.linux

instance : CMRA X86MtMachineFrag :=
  CMRA.ofDiscreteTotal coreVal opVal ValidProp
    (fun _ _ _ => X86MtMachineFrag.ext (funext fun _ => ORA.assoc) ORA.assoc)
    (fun _ _ => X86MtMachineFrag.ext (funext fun _ => ORA.comm) ORA.comm)
    (fun x => X86MtMachineFrag.ext (funext fun t => ORA.core_op (x.threads t)) (ORA.core_op x.linux))
    (fun x => X86MtMachineFrag.ext (funext fun t => ORA.core_idem (x.threads t)) (ORA.core_idem x.linux))
    (fun _ _ hv => ⟨fun t => ORA.valid_op_left (hv.1 t), ORA.valid_op_left hv.2⟩)
    (by
      intro x y
      have hth : ∀ t, ∃ z : X86ThreadCpuFrag,
          ORA.core ((opVal x y).threads t) = ORA.core (x.threads t) • z :=
        fun t => core_mono_total (x := x.threads t) (y := (opVal x y).threads t) ⟨y.threads t, rfl⟩
      obtain ⟨zL, hzL⟩ := core_mono_total (x := x.linux) (y := (opVal x y).linux) ⟨y.linux, rfl⟩
      exact ⟨⟨fun t => Classical.choose (hth t), zL⟩,
        X86MtMachineFrag.ext (funext fun t => Classical.choose_spec (hth t)) hzL⟩)

instance : Iris.ORA.Discrete X86MtMachineFrag where discrete_valid h := h

instance : UCMRA X86MtMachineFrag := UORA.ofUCMRAData {
  unit := {}, unit_valid := ⟨fun _ => UORA.unit_valid, UORA.unit_valid⟩
  unit_left_id {x} := X86MtMachineFrag.ext
    (funext fun t => UORA.unit_left_id (x := x.threads t)) (UORA.unit_left_id (x := x.linux))
  pcore_unit := congrArg some (X86MtMachineFrag.ext (funext fun _ => rfl)
    (Option.some.inj (UORA.pcore_unit (α := LinuxMemFrag))))
}

@[simp] theorem unit_eq : (UORA.unit : X86MtMachineFrag) = {} := rfl
@[simp] theorem op_threads (a b : X86MtMachineFrag) (tid : Tid) :
    (a • b).threads tid = a.threads tid • b.threads tid := rfl
@[simp] theorem op_linux (a b : X86MtMachineFrag) : (a • b).linux = a.linux • b.linux := rfl

end X86MtMachineFrag

/-- Untrusted ghost multi-threaded state pairing the trusted `X86.Process.MtState` with a
    monotonic logical thread table `lthreads : Tid → Option (Tid × ThreadState)`.
    Each spawned thread allocates a fresh logical TID `ltid = nextLtid` (starting at `2`, with the
    initial thread at `mainTid = 1`) and freezes its `lthreads` entry on exit so OS TID reuse in
    `MtCloneStep` never invalidates historical or persistent Iris fragments. -/
@[ext]
structure GhostMtState where
  ms       : MtState
  lthreads : Tid → Option (Tid × ThreadState)
  nextLtid : Tid := 2

namespace GhostMtState

instance : Inhabited GhostMtState :=
  ⟨{ ms := default, lthreads := fun _ => none, nextLtid := 2 }⟩

/-- Embed a single-threaded `X86.State` as a 1-thread `GhostMtState` (`mainTid = 1`, `nextLtid = 2`). -/
@[expose] def ofSingle (s : X86.State) : GhostMtState where
  ms       := MtState.ofSingle s
  lthreads := fun t => if t == mainTid then some (mainTid, ThreadState.ofSingle s) else none
  nextLtid := mainTid + 1

@[expose] def shared (g : GhostMtState) : SharedState := g.ms.shared
@[expose] def threads (g : GhostMtState) (lt : Tid) : Option ThreadState := (g.lthreads lt).map Prod.snd
@[expose] def osTid (g : GhostMtState) (lt : Tid) : Option Tid := (g.lthreads lt).map Prod.fst
@[expose] def nextTid (g : GhostMtState) : Tid := g.nextLtid
@[expose] def procStatus (g : GhostMtState) : ExecStatus := g.ms.procStatus
@[expose] def toLinuxOsState (g : GhostMtState) : LinuxOsState := g.ms.toLinuxOsState
@[expose] def toThreadSingle (g : GhostMtState) (ts : ThreadState) : X86.State := g.ms.toThreadSingle ts

/-- Replace only the process-wide `shared` state, leaving `threads`, `lthreads`, and `nextLtid` intact. -/
@[expose] def withShared (g : GhostMtState) (sh : SharedState) : GhostMtState :=
  { g with ms := { g.ms with shared := sh } }

/-- Update logical thread `ltid` (and its mapped OS thread `os`) to `ts'`. -/
def setThread (g : GhostMtState) (ltid : Tid) (ts' : ThreadState) : GhostMtState :=
  match g.lthreads ltid with
  | some (os, _) =>
    { g with
      ms       := g.ms.setThread os ts'
      lthreads := fun t => if t == ltid then some (os, ts') else g.lthreads t }
  | none => g

/-- Apply a single-threaded step result `s'` of logical thread `ltid` (starting from `ts`) to both
    the trusted `MtState` (at `os`) and `lthreads ltid`. -/
def applyThreadSingle (g : GhostMtState) (ltid : Tid) (ts : ThreadState) (s' : X86.State) :
    GhostMtState :=
  match g.lthreads ltid with
  | some (os, _) =>
    let ts' : ThreadState := {
      regs          := s'.regs
      xmms          := s'.xmms
      vecHi         := s'.vecHi
      kmasks        := s'.kmasks
      rip           := s'.rip
      rflags        := s'.rflags
      mxcsr         := s'.mxcsr
      fsBase        := s'.fsBase
      gsBase        := s'.gsBase
      status        := s'.status
      sigAltStack   := s'.os.sigAltStack
      sigMask       := s'.os.sigMask
      sigPending    := s'.os.sigPending
      clearChildTid := ts.clearChildTid
      futexWait     := none
    }
    { g with
      ms       := g.ms.applyThreadSingle os ts s'
      lthreads := fun t => if t == ltid then some (os, ts') else g.lthreads t }
  | none => g

/-- Spawn a new logical thread `g.nextLtid` backed by existential OS TID `childOsTid`. -/
def spawnChild (g : GhostMtState) (ltid : Tid) (parentTs : ThreadState)
    (childOsTid : Tid) (childTs : ThreadState) (mem1 : Memory) : GhostMtState :=
  match g.lthreads ltid with
  | some (os, _) =>
    let childLtid := g.nextLtid
    let ms' : MtState := {
      shared := { g.ms.shared with mem := mem1 }
      threads := fun t =>
        if t == childOsTid then some childTs
        else if t == os then some parentTs
        else g.ms.threads t
    }
    { ms       := ms'
      lthreads := fun t =>
        if t == childLtid then some (childOsTid, childTs)
        else if t == ltid then some (os, parentTs)
        else g.lthreads t
      nextLtid := childLtid + 1 }
  | none => g

/-- Apply a `FUTEX_WAKE` transition waking live threads whose OS TIDs are in `woken`.
    Exited logical threads (`status ≠ .Running`) are left frozen even if their OS TID was reused. -/
def wakeThreads (g : GhostMtState) (ltid : Tid) (parentTs : ThreadState)
    (woken : List Tid) (wokenRcx wokenR11 : Tid → BitVec 64) : GhostMtState :=
  match g.lthreads ltid with
  | some (os, _) =>
    let ms' : MtState := {
      g.ms with
      threads := fun t =>
        if t == os then some parentTs
        else if t ∈ woken then
          (g.ms.threads t).map fun wts =>
            { (wts.syscallRet 0#64 wts.rip (wokenRcx t) (wokenR11 t)) with futexWait := none }
        else g.ms.threads t
    }
    { g with
      ms := ms'
      lthreads := fun t =>
        if t == ltid then some (os, parentTs)
        else match g.lthreads t with
          | some (os0, wts) =>
            if wts.status = .Running ∧ os0 ∈ woken then
              some (os0, { (wts.syscallRet 0#64 wts.rip (wokenRcx os0) (wokenR11 os0)) with futexWait := none })
            else some (os0, wts)
          | none => none }
  | none => g

@[simp] theorem ofSingle_ms (s : X86.State) : (ofSingle s).ms = MtState.ofSingle s := rfl
@[simp] theorem ofSingle_nextTid (s : X86.State) : (ofSingle s).nextTid = mainTid + 1 := rfl
@[simp] theorem ofSingle_nextLtid (s : X86.State) : (ofSingle s).nextLtid = mainTid + 1 := rfl
@[simp] theorem ofSingle_shared (s : X86.State) : (ofSingle s).shared = SharedState.ofSingle s := rfl
@[simp] theorem ofSingle_lthreads (s : X86.State) (t : Tid) :
    (ofSingle s).lthreads t = if t == mainTid then some (mainTid, ThreadState.ofSingle s) else none := rfl
theorem ofSingle_threads (s : X86.State) (t : Tid) :
    (ofSingle s).threads t = if t == mainTid then some (ThreadState.ofSingle s) else none := by
  unfold threads ofSingle; by_cases h : t = mainTid <;> simp [h]

@[simp] theorem withShared_ms (g : GhostMtState) (sh : SharedState) :
    (g.withShared sh).ms = { g.ms with shared := sh } := rfl
@[simp] theorem withShared_shared (g : GhostMtState) (sh : SharedState) :
    (g.withShared sh).shared = sh := rfl
@[simp] theorem withShared_lthreads (g : GhostMtState) (sh : SharedState) :
    (g.withShared sh).lthreads = g.lthreads := rfl
@[simp] theorem withShared_threads (g : GhostMtState) (sh : SharedState) (t : Tid) :
    (g.withShared sh).threads t = g.threads t := rfl
@[simp] theorem withShared_osTid (g : GhostMtState) (sh : SharedState) (t : Tid) :
    (g.withShared sh).osTid t = g.osTid t := rfl
@[simp] theorem withShared_nextLtid (g : GhostMtState) (sh : SharedState) :
    (g.withShared sh).nextLtid = g.nextLtid := rfl
@[simp] theorem withShared_nextTid (g : GhostMtState) (sh : SharedState) :
    (g.withShared sh).nextTid = g.nextTid := rfl

theorem threads_eq_some_iff {g : GhostMtState} {lt : Tid} {ts : ThreadState} :
    g.threads lt = some ts ↔ ∃ os, g.lthreads lt = some (os, ts) := by
  unfold threads
  cases h : g.lthreads lt with
  | none => simp
  | some p => rcases p with ⟨os, ts0⟩; simp [eq_comm]

theorem lthreads_eq_none_iff_threads_eq_none {g : GhostMtState} {lt : Tid} :
    g.lthreads lt = none ↔ g.threads lt = none := by
  unfold threads; cases g.lthreads lt <;> simp

theorem osTid_eq_some_of_lthreads {g : GhostMtState} {lt os : Tid} {ts : ThreadState}
    (h : g.lthreads lt = some (os, ts)) : g.osTid lt = some os := by
  simp [osTid, h]

theorem threads_eq_some_of_lthreads {g : GhostMtState} {lt os : Tid} {ts : ThreadState}
    (h : g.lthreads lt = some (os, ts)) : g.threads lt = some ts := by
  simp [threads, h]

theorem setThread_ms_of_some {g : GhostMtState} {ltid os : Tid} {ts ts' : ThreadState}
    (h : g.lthreads ltid = some (os, ts)) :
    (g.setThread ltid ts').ms = g.ms.setThread os ts' := by
  simp [setThread, h]

@[simp] theorem setThread_shared (g : GhostMtState) (ltid : Tid) (ts' : ThreadState) :
    (g.setThread ltid ts').shared = g.shared := by
  unfold setThread shared; cases g.lthreads ltid <;> rfl

@[simp] theorem setThread_nextLtid (g : GhostMtState) (ltid : Tid) (ts' : ThreadState) :
    (g.setThread ltid ts').nextLtid = g.nextLtid := by
  unfold setThread; cases g.lthreads ltid <;> rfl

@[simp] theorem setThread_nextTid (g : GhostMtState) (ltid : Tid) (ts' : ThreadState) :
    (g.setThread ltid ts').nextTid = g.nextTid := setThread_nextLtid g ltid ts'

theorem setThread_lthreads_of_some {g : GhostMtState} {ltid os : Tid} {ts ts' : ThreadState}
    (h : g.lthreads ltid = some (os, ts)) (t : Tid) :
    (g.setThread ltid ts').lthreads t = if t == ltid then some (os, ts') else g.lthreads t := by
  simp [setThread, h]

theorem setThread_threads_of_some {g : GhostMtState} {ltid os : Tid} {ts ts' : ThreadState}
    (h : g.lthreads ltid = some (os, ts)) (t : Tid) :
    (g.setThread ltid ts').threads t = if t == ltid then some ts' else g.threads t := by
  unfold threads; rw [setThread_lthreads_of_some h]; by_cases ht : t = ltid <;> simp [ht]

theorem setThread_threads_self_of_some {g : GhostMtState} {ltid : Tid} {ts ts' : ThreadState}
    (h : g.threads ltid = some ts) :
    (g.setThread ltid ts').threads ltid = some ts' := by
  obtain ⟨os, hos⟩ := threads_eq_some_iff.mp h
  simp [setThread_threads_of_some hos]

theorem setThread_threads_ne (g : GhostMtState) {ltid t : Tid} (ts' : ThreadState)
    (hne : t ≠ ltid) : (g.setThread ltid ts').threads t = g.threads t := by
  unfold setThread threads
  cases h : g.lthreads ltid with
  | none => rfl
  | some p => simp [hne]

theorem applyThreadSingle_ms_of_some {g : GhostMtState} {ltid os : Tid} {ts : ThreadState}
    {s' : X86.State} (h : g.lthreads ltid = some (os, ts)) :
    (g.applyThreadSingle ltid ts s').ms = g.ms.applyThreadSingle os ts s' := by
  simp [applyThreadSingle, h]

@[simp] theorem applyThreadSingle_nextLtid (g : GhostMtState) (ltid : Tid) (ts : ThreadState)
    (s' : X86.State) : (g.applyThreadSingle ltid ts s').nextLtid = g.nextLtid := by
  unfold applyThreadSingle; cases g.lthreads ltid <;> rfl

@[simp] theorem applyThreadSingle_nextTid (g : GhostMtState) (ltid : Tid) (ts : ThreadState)
    (s' : X86.State) : (g.applyThreadSingle ltid ts s').nextTid = g.nextTid :=
  applyThreadSingle_nextLtid g ltid ts s'

theorem applyThreadSingle_lthreads_of_some {g : GhostMtState} {ltid os : Tid} {ts : ThreadState}
    {s' : X86.State} (h : g.lthreads ltid = some (os, ts)) (t : Tid) :
    (g.applyThreadSingle ltid ts s').lthreads t =
      if t == ltid then
        some (os, {
          regs := s'.regs, xmms := s'.xmms, vecHi := s'.vecHi, kmasks := s'.kmasks,
          rip := s'.rip, rflags := s'.rflags, mxcsr := s'.mxcsr, fsBase := s'.fsBase,
          gsBase := s'.gsBase, status := s'.status, sigAltStack := s'.os.sigAltStack,
          sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
          clearChildTid := ts.clearChildTid, futexWait := none })
      else g.lthreads t := by
  simp [applyThreadSingle, h]

theorem applyThreadSingle_threads_of_some {g : GhostMtState} {ltid os : Tid} {ts : ThreadState}
    {s' : X86.State} (h : g.lthreads ltid = some (os, ts)) (t : Tid) :
    (g.applyThreadSingle ltid ts s').threads t =
      if t == ltid then
        some {
          regs := s'.regs, xmms := s'.xmms, vecHi := s'.vecHi, kmasks := s'.kmasks,
          rip := s'.rip, rflags := s'.rflags, mxcsr := s'.mxcsr, fsBase := s'.fsBase,
          gsBase := s'.gsBase, status := s'.status, sigAltStack := s'.os.sigAltStack,
          sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
          clearChildTid := ts.clearChildTid, futexWait := none }
      else g.threads t := by
  unfold threads; rw [applyThreadSingle_lthreads_of_some h]; by_cases ht : t = ltid <;> simp [ht]

theorem applyThreadSingle_threads_ne (g : GhostMtState) {ltid t : Tid} (ts : ThreadState)
    (s' : X86.State) (hne : t ≠ ltid) :
    (g.applyThreadSingle ltid ts s').threads t = g.threads t := by
  unfold applyThreadSingle threads
  cases h : g.lthreads ltid with
  | none => rfl
  | some p => simp [hne]

theorem spawnChild_ms_of_some {g : GhostMtState} {ltid os : Tid} {ts parentTs childTs : ThreadState}
    {childOsTid : Tid} {mem1 : Memory} (h : g.lthreads ltid = some (os, ts)) :
    (g.spawnChild ltid parentTs childOsTid childTs mem1).ms =
      { shared := { g.ms.shared with mem := mem1 }
        threads := fun t =>
          if t == childOsTid then some childTs
          else if t == os then some parentTs
          else g.ms.threads t } := by
  simp [spawnChild, h]

theorem spawnChild_shared_of_some {g : GhostMtState} {ltid os : Tid} {ts parentTs childTs : ThreadState}
    {childOsTid : Tid} {mem1 : Memory} (h : g.lthreads ltid = some (os, ts)) :
    (g.spawnChild ltid parentTs childOsTid childTs mem1).shared =
      { g.shared with mem := mem1 } := by
  simp [spawnChild, shared, h]

theorem spawnChild_nextLtid_of_some {g : GhostMtState} {ltid os : Tid} {ts parentTs childTs : ThreadState}
    {childOsTid : Tid} {mem1 : Memory} (h : g.lthreads ltid = some (os, ts)) :
    (g.spawnChild ltid parentTs childOsTid childTs mem1).nextLtid = g.nextLtid + 1 := by
  simp [spawnChild, h]

theorem spawnChild_nextTid_of_some {g : GhostMtState} {ltid os : Tid} {ts parentTs childTs : ThreadState}
    {childOsTid : Tid} {mem1 : Memory} (h : g.lthreads ltid = some (os, ts)) :
    (g.spawnChild ltid parentTs childOsTid childTs mem1).nextTid = g.nextTid + 1 :=
  spawnChild_nextLtid_of_some h

theorem spawnChild_lthreads_of_some {g : GhostMtState} {ltid os : Tid} {ts parentTs childTs : ThreadState}
    {childOsTid : Tid} {mem1 : Memory} (h : g.lthreads ltid = some (os, ts)) (t : Tid) :
    (g.spawnChild ltid parentTs childOsTid childTs mem1).lthreads t =
      if t == g.nextLtid then some (childOsTid, childTs)
      else if t == ltid then some (os, parentTs)
      else g.lthreads t := by
  simp [spawnChild, h]

theorem spawnChild_threads_of_some {g : GhostMtState} {ltid os : Tid} {ts parentTs childTs : ThreadState}
    {childOsTid : Tid} {mem1 : Memory} (h : g.lthreads ltid = some (os, ts)) (t : Tid) :
    (g.spawnChild ltid parentTs childOsTid childTs mem1).threads t =
      if t == g.nextLtid then some childTs
      else if t == ltid then some parentTs
      else g.threads t := by
  unfold threads; rw [spawnChild_lthreads_of_some h]
  by_cases hc : t = g.nextLtid
  · simp [hc]
  · rw [beq_false_of_ne hc]
    by_cases hp : t = ltid <;> simp [hp]

theorem wakeThreads_ms_of_some {g : GhostMtState} {ltid os : Tid} {ts parentTs : ThreadState}
    {woken : List Tid} {wokenRcx wokenR11 : Tid → BitVec 64}
    (h : g.lthreads ltid = some (os, ts)) :
    (g.wakeThreads ltid parentTs woken wokenRcx wokenR11).ms =
      { g.ms with
        threads := fun t =>
          if t == os then some parentTs
          else if t ∈ woken then
            (g.ms.threads t).map fun wts =>
              { (wts.syscallRet 0#64 wts.rip (wokenRcx t) (wokenR11 t)) with futexWait := none }
          else g.ms.threads t } := by
  simp [wakeThreads, h]

@[simp] theorem wakeThreads_shared (g : GhostMtState) (ltid : Tid) (parentTs : ThreadState)
    (woken : List Tid) (wokenRcx wokenR11 : Tid → BitVec 64) :
    (g.wakeThreads ltid parentTs woken wokenRcx wokenR11).shared = g.shared := by
  unfold wakeThreads shared; cases g.lthreads ltid <;> rfl

@[simp] theorem wakeThreads_nextLtid (g : GhostMtState) (ltid : Tid) (parentTs : ThreadState)
    (woken : List Tid) (wokenRcx wokenR11 : Tid → BitVec 64) :
    (g.wakeThreads ltid parentTs woken wokenRcx wokenR11).nextLtid = g.nextLtid := by
  unfold wakeThreads; cases g.lthreads ltid <;> rfl

@[simp] theorem wakeThreads_nextTid (g : GhostMtState) (ltid : Tid) (parentTs : ThreadState)
    (woken : List Tid) (wokenRcx wokenR11 : Tid → BitVec 64) :
    (g.wakeThreads ltid parentTs woken wokenRcx wokenR11).nextTid = g.nextTid :=
  wakeThreads_nextLtid g ltid parentTs woken wokenRcx wokenR11

theorem wakeThreads_lthreads_of_some {g : GhostMtState} {ltid os : Tid} {ts parentTs : ThreadState}
    {woken : List Tid} {wokenRcx wokenR11 : Tid → BitVec 64}
    (h : g.lthreads ltid = some (os, ts)) (t : Tid) :
    (g.wakeThreads ltid parentTs woken wokenRcx wokenR11).lthreads t =
      if t == ltid then some (os, parentTs)
      else match g.lthreads t with
        | some (os0, wts) =>
          if wts.status = .Running ∧ os0 ∈ woken then
            some (os0, { (wts.syscallRet 0#64 wts.rip (wokenRcx os0) (wokenR11 os0)) with futexWait := none })
          else some (os0, wts)
        | none => none := by
  unfold wakeThreads; rw [h]; rfl

end GhostMtState

/-- Coupling invariant between the ghost logical thread table `g.lthreads` and the trusted
    operational state `g.ms`:
    1. Logical `mainTid` always maps to OS `mainTid`.
    2. Every live logical thread `(lt, os, ts)` has `1 ≤ os < PID_MAX_LIMIT` and `g.ms.threads os = some ts`.
    3. Live logical threads map injectively to OS TIDs.
    4. Every live OS thread is witnessed by some logical thread in `g.lthreads`. -/
@[expose] def GhostMtCoupled (g : GhostMtState) : Prop :=
  (∀ lt os ts, g.lthreads lt = some (os, ts) → (os = mainTid ↔ lt = mainTid)) ∧
  (∀ lt os ts, g.lthreads lt = some (os, ts) → ts.status = .Running →
    1 ≤ os ∧ os < X86.Process.PID_MAX_LIMIT ∧ g.ms.threads os = some ts) ∧
  (∀ lt1 lt2 os ts1 ts2,
    g.lthreads lt1 = some (os, ts1) → ts1.status = .Running →
    g.lthreads lt2 = some (os, ts2) → ts2.status = .Running → lt1 = lt2) ∧
  (∀ os ts, g.ms.threads os = some ts → ts.status = .Running →
    ∃ lt, g.lthreads lt = some (os, ts))

/-- Compatibility of a ghost transition `g → g'` for logical thread `ltid`: `nextLtid` either stays
    unchanged or increments by `1`, and every other existing logical thread `t < g.nextLtid` either
    keeps its exact `ThreadState`, was woken from `FUTEX_WAIT`, or was requeued between wait queues. -/
@[expose] def GhostStepCompat (g g' : GhostMtState) (ltid : Tid) : Prop :=
  (g'.nextLtid = g.nextLtid ∨ g'.nextLtid = g.nextLtid + 1) ∧
  ∀ t, t ≠ ltid → t < g.nextLtid →
    g'.threads t = g.threads t ∨
    (∃ ts0 uaddr rcx' r11',
      g.threads t = some ts0 ∧ ts0.status = .Running ∧ ts0.futexWait = some uaddr ∧
      g'.threads t = some { (ts0.syscallRet 0#64 ts0.rip rcx' r11') with futexWait := none }) ∨
    (∃ ts0 uaddr uaddr2,
      g.threads t = some ts0 ∧ ts0.status = .Running ∧ ts0.futexWait = some uaddr ∧
      g'.threads t = some { ts0 with futexWait := some uaddr2 })

theorem ghostMtCoupled_ofSingle (s : X86.State) : GhostMtCoupled (GhostMtState.ofSingle s) := by
  refine ⟨fun lt os ts h => ?_, fun lt os ts h _ => ?_, fun lt1 lt2 os ts1 ts2 h1 _ h2 _ => ?_,
    fun os ts h _ => ?_⟩
  · simp only [GhostMtState.ofSingle] at h
    by_cases hlt : lt = mainTid
    · subst hlt; simp at h; exact ⟨fun _ => rfl, fun _ => h.1.symm⟩
    · simp [hlt] at h
  · simp only [GhostMtState.ofSingle] at h
    by_cases hlt : lt = mainTid
    · subst hlt; simp at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨Nat.le_refl _, by decide, by simp [GhostMtState.ofSingle, MtState.ofSingle]⟩
    · simp [hlt] at h
  · simp only [GhostMtState.ofSingle] at h1 h2
    by_cases hlt1 : lt1 = mainTid <;> by_cases hlt2 : lt2 = mainTid <;> simp [hlt1, hlt2] at h1 h2
    exact hlt1.trans hlt2.symm
  · simp only [GhostMtState.ofSingle, MtState.ofSingle] at h
    by_cases hos : os = mainTid
    · subst hos; simp at h; subst h; exact ⟨mainTid, by simp [GhostMtState.ofSingle]⟩
    · simp [hos] at h

theorem ghostMtCoupled_withShared {g : GhostMtState} (hc : GhostMtCoupled g) (sh : SharedState) :
    GhostMtCoupled (g.withShared sh) := hc

theorem ghostMtCoupled_setThread {g : GhostMtState} {ltid os : Tid} {ts ts' : ThreadState}
    (hc : GhostMtCoupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running) :
    GhostMtCoupled (g.setThread ltid ts') := by
  have ⟨hos1, hosLim, _⟩ := hc.2.1 ltid os ts hl hrun
  refine ⟨fun lt os0 ts0 h0 => ?_, fun lt os0 ts0 h0 hr0 => ?_,
    fun lt1 lt2 os0 ts1 ts2 h1 hr1 h2 hr2 => ?_, fun os0 ts0 h0 hr0 => ?_⟩
  · rw [GhostMtState.setThread_lthreads_of_some hl] at h0
    by_cases hm : lt = ltid
    · subst hm; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
      rw [← h0.1]; exact hc.1 lt os ts hl
    · rw [beq_false_of_ne hm] at h0; exact hc.1 lt os0 ts0 h0
  · rw [GhostMtState.setThread_lthreads_of_some hl] at h0
    rw [GhostMtState.setThread_ms_of_some hl]
    by_cases hlt : lt = ltid
    · subst hlt; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      exact ⟨hos1, hosLim, by simp [MtState.setThread]⟩
    · rw [beq_false_of_ne hlt] at h0
      have ⟨h1, hlim, hms⟩ := hc.2.1 lt os0 ts0 h0 hr0
      have hne_os : os0 ≠ os := fun heq => hlt (hc.2.2.1 lt ltid os0 ts0 ts h0 hr0 (heq ▸ hl) hrun)
      exact ⟨h1, hlim, by simp [MtState.setThread, hne_os, hms]⟩
  · rw [GhostMtState.setThread_lthreads_of_some hl] at h1 h2
    by_cases ht1 : lt1 = ltid <;> by_cases ht2 : lt2 = ltid
    · exact ht1.trans ht2.symm
    · subst ht1; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
      rw [beq_false_of_ne ht2] at h2
      rcases h1 with ⟨rfl, rfl⟩
      exact absurd (hc.2.2.1 lt2 lt1 os ts2 ts h2 hr2 hl hrun) ht2
    · subst ht2; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
      rw [beq_false_of_ne ht1] at h1
      rcases h2 with ⟨rfl, rfl⟩
      exact absurd (hc.2.2.1 lt1 lt2 os ts1 ts h1 hr1 hl hrun) ht1
    · rw [beq_false_of_ne ht1] at h1; rw [beq_false_of_ne ht2] at h2
      exact hc.2.2.1 lt1 lt2 os0 ts1 ts2 h1 hr1 h2 hr2
  · rw [GhostMtState.setThread_ms_of_some hl] at h0
    simp only [MtState.setThread] at h0
    by_cases hos0 : os0 = os
    · subst hos0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h0; subst h0
      exact ⟨ltid, by rw [GhostMtState.setThread_lthreads_of_some hl]; simp⟩
    · rw [beq_false_of_ne hos0] at h0
      obtain ⟨lt, hlt⟩ := hc.2.2.2 os0 ts0 h0 hr0
      have hne_lt : lt ≠ ltid := fun heq => by
        subst heq; rw [hl] at hlt; cases hlt; exact hos0 rfl
      exact ⟨lt, by rw [GhostMtState.setThread_lthreads_of_some hl]; simp [hne_lt, hlt]⟩

theorem ghostMtCoupled_applyThreadSingle {g : GhostMtState} {ltid os : Tid} {ts : ThreadState}
    {s' : X86.State} (hc : GhostMtCoupled g) (hl : g.lthreads ltid = some (os, ts))
    (hrun : ts.status = .Running) :
    GhostMtCoupled (g.applyThreadSingle ltid ts s') := by
  have ⟨hos1, hosLim, _⟩ := hc.2.1 ltid os ts hl hrun
  refine ⟨fun lt os0 ts0 h0 => ?_, fun lt os0 ts0 h0 hr0 => ?_,
    fun lt1 lt2 os0 ts1 ts2 h1 hr1 h2 hr2 => ?_, fun os0 ts0 h0 hr0 => ?_⟩
  · rw [GhostMtState.applyThreadSingle_lthreads_of_some hl] at h0
    by_cases hm : lt = ltid
    · subst hm; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
      rw [← h0.1]; exact hc.1 lt os ts hl
    · rw [beq_false_of_ne hm] at h0; exact hc.1 lt os0 ts0 h0
  · rw [GhostMtState.applyThreadSingle_lthreads_of_some hl] at h0
    rw [GhostMtState.applyThreadSingle_ms_of_some hl]
    by_cases hlt : lt = ltid
    · subst hlt; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      exact ⟨hos1, hosLim, by simp [MtState.applyThreadSingle]⟩
    · rw [beq_false_of_ne hlt] at h0
      have ⟨h1, hlim, hms⟩ := hc.2.1 lt os0 ts0 h0 hr0
      have hne_os : os0 ≠ os := fun heq => hlt (hc.2.2.1 lt ltid os0 ts0 ts h0 hr0 (heq ▸ hl) hrun)
      exact ⟨h1, hlim, by simp [MtState.applyThreadSingle, hne_os, hms]⟩
  · rw [GhostMtState.applyThreadSingle_lthreads_of_some hl] at h1 h2
    by_cases ht1 : lt1 = ltid <;> by_cases ht2 : lt2 = ltid
    · exact ht1.trans ht2.symm
    · subst ht1; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
      rw [beq_false_of_ne ht2] at h2
      rcases h1 with ⟨rfl, rfl⟩
      exact absurd (hc.2.2.1 lt2 lt1 os ts2 ts h2 hr2 hl hrun) ht2
    · subst ht2; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
      rw [beq_false_of_ne ht1] at h1
      rcases h2 with ⟨rfl, rfl⟩
      exact absurd (hc.2.2.1 lt1 lt2 os ts1 ts h1 hr1 hl hrun) ht1
    · rw [beq_false_of_ne ht1] at h1; rw [beq_false_of_ne ht2] at h2
      exact hc.2.2.1 lt1 lt2 os0 ts1 ts2 h1 hr1 h2 hr2
  · rw [GhostMtState.applyThreadSingle_ms_of_some hl] at h0
    simp only [MtState.applyThreadSingle] at h0
    by_cases hos0 : os0 = os
    · subst hos0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h0; subst h0
      exact ⟨ltid, by rw [GhostMtState.applyThreadSingle_lthreads_of_some hl]; simp⟩
    · rw [beq_false_of_ne hos0] at h0
      obtain ⟨lt, hlt⟩ := hc.2.2.2 os0 ts0 h0 hr0
      have hne_lt : lt ≠ ltid := fun heq => by
        subst heq; rw [hl] at hlt; cases hlt; exact hos0 rfl
      exact ⟨lt, by rw [GhostMtState.applyThreadSingle_lthreads_of_some hl]; simp [hne_lt, hlt]⟩

theorem ghostMtCoupled_spawnChild {g : GhostMtState} {ltid os childOsTid : Tid}
    {ts parentTs childTs : ThreadState} {mem1 : Memory}
    (hc : GhostMtCoupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running)
    (hge2 : 2 ≤ g.nextLtid) (hfresh : ∀ t, g.nextLtid ≤ t → g.lthreads t = none)
    (hchildNe0 : childOsTid ≠ 0) (hchildNeMain : childOsTid ≠ mainTid)
    (hchildLim : childOsTid < X86.Process.PID_MAX_LIMIT)
    (hchildDead : ∀ ts', g.ms.threads childOsTid = some ts' → ts'.status ≠ .Running) :
    GhostMtCoupled (g.spawnChild ltid parentTs childOsTid childTs mem1) := by
  have ⟨hos1, hosLim, hms_os⟩ := hc.2.1 ltid os ts hl hrun
  have hlt_ltid : ltid < g.nextLtid := Classical.byContradiction fun hge => by
    have hnone := hfresh ltid (Nat.le_of_not_lt hge)
    rw [hl] at hnone; cases hnone
  have hne_child_os : childOsTid ≠ os := fun heq => hchildDead ts (heq ▸ hms_os) hrun
  have hne_main_next : mainTid ≠ g.nextLtid := by unfold Tid mainTid at *; omega
  have hchild1 : 1 ≤ childOsTid := Nat.pos_of_ne_zero hchildNe0
  refine ⟨fun lt os0 ts0 h0 => ?_, fun lt os0 ts0 h0 hr0 => ?_,
    fun lt1 lt2 os0 ts1 ts2 h1 hr1 h2 hr2 => ?_, fun os0 ts0 h0 hr0 => ?_⟩
  · rw [GhostMtState.spawnChild_lthreads_of_some hl] at h0
    by_cases hcn : lt = g.nextLtid
    · subst hcn; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      exact ⟨fun h => absurd h hchildNeMain, fun h => absurd h.symm hne_main_next⟩
    · simp only [beq_false_of_ne hcn, Bool.false_eq_true, ↓reduceIte] at h0
      by_cases hm : lt = ltid
      · subst hm; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
        rw [← h0.1]; exact hc.1 lt os ts hl
      · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte] at h0; exact hc.1 lt os0 ts0 h0
  · rw [GhostMtState.spawnChild_lthreads_of_some hl] at h0
    rw [GhostMtState.spawnChild_ms_of_some hl]
    by_cases hcn : lt = g.nextLtid
    · subst hcn; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩; exact ⟨hchild1, hchildLim, by simp⟩
    · simp only [beq_false_of_ne hcn, Bool.false_eq_true, ↓reduceIte] at h0
      by_cases hlt : lt = ltid
      · subst hlt; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        exact ⟨hos1, hosLim, by simp [hne_child_os.symm]⟩
      · simp only [beq_false_of_ne hlt, Bool.false_eq_true, ↓reduceIte] at h0
        have ⟨h1, hlim, hms⟩ := hc.2.1 lt os0 ts0 h0 hr0
        have hne_c : os0 ≠ childOsTid := fun heq => hchildDead ts0 (heq ▸ hms) hr0
        have hne_p : os0 ≠ os := fun heq => hlt (hc.2.2.1 lt ltid os0 ts0 ts h0 hr0 (heq ▸ hl) hrun)
        exact ⟨h1, hlim, by simp [hne_c, hne_p, hms]⟩
  · rw [GhostMtState.spawnChild_lthreads_of_some hl] at h1 h2
    by_cases hc1 : lt1 = g.nextLtid <;> by_cases hc2 : lt2 = g.nextLtid
    · exact hc1.trans hc2.symm
    · subst hc1; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩; simp only [beq_false_of_ne hc2, Bool.false_eq_true, ↓reduceIte] at h2
      by_cases hp2 : lt2 = ltid
      · subst hp2; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
        exact absurd h2.1.symm hne_child_os
      · simp only [beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte] at h2
        exact absurd hr2 (hchildDead ts2 (hc.2.1 lt2 childOsTid ts2 h2 hr2).2.2)
    · subst hc2; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩; simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hp1 : lt1 = ltid
      · subst hp1; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
        exact absurd h1.1.symm hne_child_os
      · simp only [beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte] at h1
        exact absurd hr1 (hchildDead ts1 (hc.2.1 lt1 childOsTid ts1 h1 hr1).2.2)
    · simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [beq_false_of_ne hc2, Bool.false_eq_true, ↓reduceIte] at h2
      by_cases hp1 : lt1 = ltid <;> by_cases hp2 : lt2 = ltid
      · exact hp1.trans hp2.symm
      · subst hp1; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
        simp only [beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte] at h2; rcases h1 with ⟨rfl, rfl⟩
        exact absurd (hc.2.2.1 lt2 lt1 os ts2 ts h2 hr2 hl hrun) hp2
      · subst hp2; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
        simp only [beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte] at h1; rcases h2 with ⟨rfl, rfl⟩
        exact absurd (hc.2.2.1 lt1 lt2 os ts1 ts h1 hr1 hl hrun) hp1
      · simp only [beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte] at h2
        exact hc.2.2.1 lt1 lt2 os0 ts1 ts2 h1 hr1 h2 hr2
  · rw [GhostMtState.spawnChild_ms_of_some hl] at h0
    simp only at h0
    by_cases hco : os0 = childOsTid
    · subst hco; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h0; subst h0
      exact ⟨g.nextLtid, by rw [GhostMtState.spawnChild_lthreads_of_some hl]; simp⟩
    · simp only [beq_false_of_ne hco, Bool.false_eq_true, ↓reduceIte] at h0
      by_cases hpo : os0 = os
      · subst hpo; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h0; subst h0
        exact ⟨ltid, by rw [GhostMtState.spawnChild_lthreads_of_some hl]; simp [Nat.ne_of_lt hlt_ltid]⟩
      · simp only [beq_false_of_ne hpo, Bool.false_eq_true, ↓reduceIte] at h0
        obtain ⟨lt, hlt⟩ := hc.2.2.2 os0 ts0 h0 hr0
        have hlt_lt : lt < g.nextLtid := Classical.byContradiction fun hge => by
          have hnone := hfresh lt (Nat.le_of_not_lt hge); rw [hlt] at hnone; cases hnone
        have hne_lt : lt ≠ ltid := fun heq => by subst heq; rw [hl] at hlt; cases hlt; exact hpo rfl
        exact ⟨lt, by rw [GhostMtState.spawnChild_lthreads_of_some hl]; simp [Nat.ne_of_lt hlt_lt, hne_lt, hlt]⟩

theorem ghostMtCoupled_wakeThreads {g : GhostMtState} {ltid os : Tid} {ts parentTs : ThreadState}
    {woken : List Tid} {wokenRcx wokenR11 : Tid → BitVec 64}
    (hc : GhostMtCoupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running)
    (hnot_self : os ∉ woken) :
    GhostMtCoupled (g.wakeThreads ltid parentTs woken wokenRcx wokenR11) := by
  have ⟨hos1, hosLim, _⟩ := hc.2.1 ltid os ts hl hrun
  refine ⟨fun lt os0 ts0 h0 => ?_, fun lt os0 ts0 h0 hr0 => ?_,
    fun lt1 lt2 os0 ts1 ts2 h1 hr1 h2 hr2 => ?_, fun os0 ts0 h0 hr0 => ?_⟩
  · rw [GhostMtState.wakeThreads_lthreads_of_some hl] at h0
    by_cases hm : lt = ltid
    · subst hm; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
      rw [← h0.1]; exact hc.1 lt os ts hl
    · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte] at h0
      cases hm0 : g.lthreads lt with
      | none => rw [hm0] at h0; cases h0
      | some p =>
        rcases p with ⟨osM, tsM⟩; simp only [hm0] at h0
        by_cases hw : tsM.status = .Running ∧ osM ∈ woken
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
          rw [← h0.1]; exact hc.1 lt osM tsM hm0
        · rw [ite_eq_right (fun hc => absurd hc hw)] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
          rw [← h0.1]; exact hc.1 lt osM tsM hm0
  · rw [GhostMtState.wakeThreads_lthreads_of_some hl] at h0
    rw [GhostMtState.wakeThreads_ms_of_some hl]
    by_cases hlt : lt = ltid
    · subst hlt; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩; exact ⟨hos1, hosLim, by simp⟩
    · simp only [beq_false_of_ne hlt, Bool.false_eq_true, ↓reduceIte] at h0
      cases hlt0 : g.lthreads lt with
      | none => rw [hlt0] at h0; cases h0
      | some p =>
        rcases p with ⟨osM, tsM⟩; simp only [hlt0] at h0
        by_cases hw : tsM.status = .Running ∧ osM ∈ woken
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
          rcases h0 with ⟨rfl, rfl⟩
          have ⟨h1, hlim, hms⟩ := hc.2.1 lt osM tsM hlt0 hw.1
          have hne_os : osM ≠ os := fun heq => hnot_self (heq ▸ hw.2)
          exact ⟨h1, hlim, by simp [hne_os, hw.2, hms]⟩
        · rw [ite_eq_right (fun hc => absurd hc hw)] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
          rcases h0 with ⟨rfl, rfl⟩
          have hnotmem : osM ∉ woken := fun hmem => hw ⟨hr0, hmem⟩
          have ⟨h1, hlim, hms⟩ := hc.2.1 lt osM tsM hlt0 hr0
          have hne_os : osM ≠ os := fun heq => hlt (hc.2.2.1 lt ltid osM tsM ts hlt0 hr0 (heq ▸ hl) hrun)
          exact ⟨h1, hlim, by simp [hne_os, hnotmem, hms]⟩
  · have h_orig : ∀ lt os0 ts0,
        (g.wakeThreads ltid parentTs woken wokenRcx wokenR11).lthreads lt = some (os0, ts0) →
        ts0.status = .Running →
        ∃ tsOld, g.lthreads lt = some (os0, tsOld) ∧ tsOld.status = .Running := by
      intro lt os0 ts0 h0 hr0
      rw [GhostMtState.wakeThreads_lthreads_of_some hl] at h0
      by_cases hlt : lt = ltid
      · subst hlt; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, _⟩; exact ⟨ts, hl, hrun⟩
      · simp only [beq_false_of_ne hlt, Bool.false_eq_true, ↓reduceIte] at h0
        cases hlt0 : g.lthreads lt with
        | none => rw [hlt0] at h0; cases h0
        | some p =>
          rcases p with ⟨osM, tsM⟩; simp only [hlt0] at h0
          by_cases hw : tsM.status = .Running ∧ osM ∈ woken
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
            exact ⟨tsM, by rw [h0.1], hw.1⟩
          · rw [ite_eq_right (fun hc => absurd hc hw)] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
            exact ⟨tsM, by rw [h0.1], h0.2.symm ▸ hr0⟩
    obtain ⟨ts1', h1', hr1'⟩ := h_orig lt1 os0 ts1 h1 hr1
    obtain ⟨ts2', h2', hr2'⟩ := h_orig lt2 os0 ts2 h2 hr2
    exact hc.2.2.1 lt1 lt2 os0 ts1' ts2' h1' hr1' h2' hr2'
  · rw [GhostMtState.wakeThreads_ms_of_some hl] at h0
    simp only at h0
    by_cases hos0 : os0 = os
    · subst hos0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h0; subst h0
      exact ⟨ltid, by rw [GhostMtState.wakeThreads_lthreads_of_some hl]; simp⟩
    · simp only [beq_false_of_ne hos0, Bool.false_eq_true, ↓reduceIte] at h0
      by_cases hmem : os0 ∈ woken
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)] at h0
        cases hms0 : g.ms.threads os0 with
        | none => rw [hms0] at h0; cases h0
        | some wts =>
          rw [hms0] at h0; simp only [Option.map_some, Option.some.injEq] at h0; subst h0
          have hrunW : wts.status = .Running := hr0
          obtain ⟨lt, hlt⟩ := hc.2.2.2 os0 wts hms0 hrunW
          have hne_lt : lt ≠ ltid := fun heq => by subst heq; rw [hl] at hlt; cases hlt; exact hos0 rfl
          refine ⟨lt, ?_⟩
          rw [GhostMtState.wakeThreads_lthreads_of_some hl]
          simp only [beq_false_of_ne hne_lt, Bool.false_eq_true, ↓reduceIte, hlt]
          exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hrunW, hmem⟩)
      · rw [ite_eq_right (fun hc => absurd hc hmem)] at h0
        obtain ⟨lt, hlt⟩ := hc.2.2.2 os0 ts0 h0 hr0
        have hne_lt : lt ≠ ltid := fun heq => by subst heq; rw [hl] at hlt; cases hlt; exact hos0 rfl
        refine ⟨lt, ?_⟩
        rw [GhostMtState.wakeThreads_lthreads_of_some hl]
        simp only [beq_false_of_ne hne_lt, Bool.false_eq_true, ↓reduceIte, hlt]
        exact ite_eq_right (fun hc => absurd hc.2 hmem)

theorem ghostMtCoupled_noOtherLiveThreads_iff {g : GhostMtState} {ltid os : Tid} {ts : ThreadState}
    (hc : GhostMtCoupled g) (hl : g.lthreads ltid = some (os, ts)) (hrun : ts.status = .Running) :
    g.ms.noOtherLiveThreads os ↔
      ∀ lt ts0, lt ≠ ltid → g.threads lt = some ts0 → ts0.status ≠ .Running := by
  constructor
  · intro hno lt ts0 hne hlt hr0
    obtain ⟨os0, hos0⟩ := GhostMtState.threads_eq_some_iff.mp hlt
    have ⟨_, _, hms0⟩ := hc.2.1 lt os0 ts0 hos0 hr0
    have hne_os : os0 ≠ os := fun heq => hne (hc.2.2.1 lt ltid os0 ts0 ts hos0 hr0 (heq ▸ hl) hrun)
    exact hno os0 ts0 hne_os hms0 hr0
  · intro hno os0 ts0 hne_os hms0 hr0
    obtain ⟨lt, hlt⟩ := hc.2.2.2 os0 ts0 hms0 hr0
    have hne_lt : lt ≠ ltid := fun heq => by subst heq; rw [hl] at hlt; cases hlt; exact hne_os rfl
    exact hno lt ts0 hne_lt (GhostMtState.threads_eq_some_of_lthreads hlt) hr0

theorem ghostStepCompat_refl (g : GhostMtState) (ltid : Tid) : GhostStepCompat g g ltid :=
  ⟨Or.inl rfl, fun _ _ _ => Or.inl rfl⟩

theorem ghostStepCompat_setThread (g : GhostMtState) (ltid : Tid) (ts' : ThreadState) :
    GhostStepCompat g (g.setThread ltid ts') ltid :=
  ⟨Or.inl (GhostMtState.setThread_nextLtid g ltid ts'),
   fun _ hne _ => Or.inl (GhostMtState.setThread_threads_ne g ts' hne)⟩

theorem ghostStepCompat_applyThreadSingle (g : GhostMtState) (ltid : Tid) (ts : ThreadState)
    (s' : X86.State) : GhostStepCompat g (g.applyThreadSingle ltid ts s') ltid :=
  ⟨Or.inl (GhostMtState.applyThreadSingle_nextLtid g ltid ts s'),
   fun _ hne _ => Or.inl (GhostMtState.applyThreadSingle_threads_ne g ts s' hne)⟩

theorem ghostStepCompat_withShared_setThread (g : GhostMtState) (sh : SharedState)
    (ltid : Tid) (ts' : ThreadState) :
    GhostStepCompat g ((g.withShared sh).setThread ltid ts') ltid :=
  ⟨Or.inl (by simp), fun t hne _ => Or.inl (by rw [GhostMtState.setThread_threads_ne _ _ hne]; rfl)⟩

theorem ghostStepCompat_spawnChild {g : GhostMtState} {ltid os : Tid} {ts parentTs childTs : ThreadState}
    {childOsTid : Tid} {mem1 : Memory} (hl : g.lthreads ltid = some (os, ts)) :
    GhostStepCompat g (g.spawnChild ltid parentTs childOsTid childTs mem1) ltid :=
  ⟨Or.inr (GhostMtState.spawnChild_nextLtid_of_some hl), fun t hne hlt =>
    Or.inl (by rw [GhostMtState.spawnChild_threads_of_some hl]; simp [Nat.ne_of_lt hlt, hne])⟩

theorem ghostStepCompat_wakeThreads {g : GhostMtState} {ltid os : Tid} {ts parentTs : ThreadState}
    {uaddr : BitVec 64} {woken : List Tid} {wokenRcx wokenR11 : Tid → BitVec 64}
    (hc : GhostMtCoupled g) (hl : g.lthreads ltid = some (os, ts))
    (hwoken : ∀ wt ∈ woken, ∃ wts, g.ms.threads wt = some wts ∧ wts.status = .Running ∧
      wts.futexWait = some uaddr) :
    GhostStepCompat g (g.wakeThreads ltid parentTs woken wokenRcx wokenR11) ltid := by
  refine ⟨Or.inl (GhostMtState.wakeThreads_nextLtid g ltid parentTs woken wokenRcx wokenR11),
    fun t hne _ => ?_⟩
  cases hlt : g.lthreads t with
  | none =>
    left; unfold GhostMtState.threads
    simp only [GhostMtState.wakeThreads_lthreads_of_some hl, beq_false_of_ne hne,
      Bool.false_eq_true, ↓reduceIte, hlt]
  | some p =>
    rcases p with ⟨os0, ts0⟩
    by_cases hw : ts0.status = .Running ∧ os0 ∈ woken
    · right; left
      obtain ⟨wts, hmsW, _, hfwW⟩ := hwoken os0 hw.2
      have hms0 := (hc.2.1 t os0 ts0 hlt hw.1).2.2
      rw [hms0] at hmsW; cases hmsW
      refine ⟨ts0, uaddr, wokenRcx os0, wokenR11 os0,
        GhostMtState.threads_eq_some_of_lthreads hlt, hw.1, hfwW, ?_⟩
      unfold GhostMtState.threads
      rw [GhostMtState.wakeThreads_lthreads_of_some hl]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hlt]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]; rfl
    · left
      unfold GhostMtState.threads
      rw [GhostMtState.wakeThreads_lthreads_of_some hl]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hlt]
      rw [ite_eq_right (fun hc => absurd hc hw)]

/-- Multi-threaded signal/rlimit state invariant. -/
@[expose] def X86MtSigStateInv (g : GhostMtState) : Prop :=
  g.shared.rlimits = {} ∧
  ∀ t ts, g.threads t = some ts →
    (ts.sigPending &&& ~~~ts.sigMask) = 0#64 ∧
    (ts.sigPending &&& ~~~SIGABRT_MASK) = 0#64

/-- Predicate ensuring shared `LinuxMemFrag` does not own per-thread signal fields. -/
@[expose] def SharedLinuxOnly (l : LinuxMemFrag) : Prop :=
  l.os.sigAltStack = none ∧ l.os.sigMask = none ∧ l.os.sigPending = none

/-- Authoritative-fragment relation tying ghost multi-threaded state `GhostMtState` to
    `X86MtMachineFrag`. -/
@[expose] def X86MtMachineRelProp (g : GhostMtState) (frag : X86MtMachineFrag) : Prop :=
  X86UserVaMapped g.shared.mem ∧
  X86MtSigStateInv g ∧
  (∀ tid, frag.threads tid ≠ {} →
    ∃ ts, g.threads tid = some ts ∧ X86ThreadCpuRel ts (frag.threads tid)) ∧
  SharedLinuxOnly frag.linux ∧
  LinuxMemRel x86VaSlotConfig g.shared.mem g.toLinuxOsState frag.linux

theorem x86MtMachineRelProp_unit (g : GhostMtState)
    (hva : X86UserVaMapped g.shared.mem) (hsig : X86MtSigStateInv g) :
    X86MtMachineRelProp g {} :=
  ⟨hva, hsig, fun _ hne => absurd rfl hne, ⟨rfl, rfl, rfl⟩,
   AtomSep.linuxMemRel_unit x86VaSlotConfig g.shared.mem g.toLinuxOsState⟩

theorem x86MtMachineRelProp_valid {g : GhostMtState} {frag : X86MtMachineFrag}
    (h : X86MtMachineRelProp g frag) : ✓ frag := by
  refine ⟨fun tid => ?_, AtomSep.linuxMemRel_valid h.2.2.2.2⟩
  by_cases hne : frag.threads tid = {}
  · rw [hne]; exact UORA.unit_valid
  · obtain ⟨_, _, htr⟩ := h.2.2.1 tid hne; exact x86ThreadCpuRel_valid htr

theorem x86MtMachineRelProp_mono_left {g : GhostMtState} {a b : X86MtMachineFrag}
    (h : X86MtMachineRelProp g (a • b)) : X86MtMachineRelProp g a := by
  refine ⟨h.1, h.2.1, fun tid hne => ?_,
    ⟨option_op_eq_none_left h.2.2.2.1.1, option_op_eq_none_left h.2.2.2.1.2.1,
     option_op_eq_none_left h.2.2.2.1.2.2⟩,
    AtomSep.linuxMemRel_mono_left h.2.2.2.2⟩
  have hne' : (a • b).threads tid ≠ {} := fun hab => hne (X86ThreadCpuFrag.ext
    (option_op_eq_none_left (congrArg X86ThreadCpuFrag.regs hab))
    (option_op_eq_none_left (congrArg X86ThreadCpuFrag.fsBase hab))
    (option_op_eq_none_left (congrArg X86ThreadCpuFrag.gsBase hab))
    (option_op_eq_none_left (congrArg X86ThreadCpuFrag.sigAltStack hab))
    (option_op_eq_none_left (congrArg X86ThreadCpuFrag.sigMask hab))
    (option_op_eq_none_left (congrArg X86ThreadCpuFrag.sigPending hab)))
  obtain ⟨ts, hts, htr⟩ := h.2.2.1 tid hne'
  exact ⟨ts, hts, x86ThreadCpuRel_mono_left htr⟩

/-- Step-indexed `ViewRel` for the multi-threaded x86-64 machine camera. -/
@[expose] def X86MtMachineViewRel : ViewRel (DiscreteVal GhostMtState) X86MtMachineFrag :=
  fun _ g f => X86MtMachineRelProp g.val f

instance instIsViewRelX86Mt : IsViewRel X86MtMachineViewRel :=
  IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq; exact x86MtMachineRelProp_mono_left hrel)
    (rel_validN := fun _ _ _ hrel => x86MtMachineRelProp_valid hrel)
    (rel_unit := fun _ =>
      ⟨⟨{ ms := { shared := {}, threads := fun _ => none }, lthreads := fun _ => none }⟩,
       x86MtMachineRelProp_unit _ (fun _ hm => by cases hm) ⟨rfl, fun _ _ h => nomatch h⟩⟩)

instance instIsViewRelDiscreteX86Mt : IsViewRelDiscrete X86MtMachineViewRel := ⟨fun _ _ _ h => h⟩

/-- Authoritative-fragment multi-threaded x86-64 machine camera. -/
abbrev X86MtMachineUR : Type := View X86MtMachineViewRel

/-! ## 3. Higher-Order Iris Functor Bundle (`X86MtGF`) & `X86MtIPropFor` -/

/-- Slot 0: impredicative invariant store (`Auth (GenMap (Agree (Later IPre)))`). -/
abbrev InvOF : COFE.OFunctorPre := Iris.Auth.AuthRF (GenMapOF (AgreeRF (LaterOF IdOF)))

/-- Slot 5: general dynamic ghost heap camera. -/
abbrev X86GhostUR : Type := GhostUR

/-- Canonical constant `Iris.GFunctor` constructor fixing the `UCMRA`-derived `RFunctorAffine`
    instance so `X86MtGF Extra i = ⟨constOF A⟩` holds by `rfl` for every slot. -/
@[expose, reducible] def constGF (A : Type) [Iris.UCMRA A] : Iris.GFunctor.{0, 0, 0} :=
  ⟨constOF A⟩

/-- Open unified Iris global functor bundle for x86-64 SC concurrency:
    6 fixed slots (`0..5`) + open user-extensible base cameras `Extra n` at `n + 6`. -/
@[expose, reducible] def X86MtGF (Extra : ExtraGF) : Iris.BundledGFunctors.{0, 0, 0}
  | 0 => ⟨InvOF⟩
  | 1 => constGF CoPsetDisj
  | 2 => constGF X86MtMachineUR
  | 3 => constGF LaterCreditUR
  | 4 => constGF SpawnUR
  | 5 => constGF X86GhostUR
  | n + 6 => Extra n

/-- Higher-order step-indexed Iris proposition type for x86-64 with user extension `Extra`. -/
abbrev X86MtIPropFor (Extra : ExtraGF) := Iris.IProp (X86MtGF Extra)

/-- Default closed Iris proposition type (`Extra := emptyExtra`). -/
abbrev X86MtIProp := X86MtIPropFor emptyExtra

abbrev InvGName : GName := 0
abbrev MaskGName : GName := 0
abbrev MachineGName : GName := 0
abbrev LcGName : GName := 0
abbrev SpawnGName : GName := 0
abbrev GhostGName : GName := 0

abbrev SlotElemFor (Extra : ExtraGF) (i : GType) :=
  (X86MtGF Extra i).F (IPre (X86MtGF Extra)) (IPre (X86MtGF Extra))
abbrev InvElemFor (Extra : ExtraGF) := SlotElemFor Extra 0
abbrev InvMapFor (Extra : ExtraGF) := GenMap (Agree (Later (IPre (X86MtGF Extra))))

private theorem uora_unit_right_id {α : Type} [UORA α] (x : α) : x • UORA.unit = x :=
  ORA.comm.trans UORA.unit_left_id

/-- Build an `IResUR (X86MtGF Extra)` with a single entry at functor slot `i` and ghost name `γ`. -/
def resAt {Extra : ExtraGF} (i : GType) (γ : GName) (x : SlotElemFor Extra i) :
    IResUR (X86MtGF Extra) :=
  fun j => if h : j = i then h ▸ GenMap.singleton γ x else GenMap.empty

theorem genMap_alter_car_eq {β : Type _} (g : GenMap β) (γ : Nat) (v : Option β) :
    (g.alter γ v).car γ = v := by simp [GenMap.alter, Iris.alter]

theorem genMap_alter_car_ne {β : Type _} (g : GenMap β) {γ k : Nat} (hne : k ≠ γ) (v : Option β) :
    (g.alter γ v).car k = g.car k := by
  have hne' : γ ≠ k := hne.symm; simp [GenMap.alter, Iris.alter, hne']

def setSlot {Extra : ExtraGF} (i : GType) (γ : GName) (x : SlotElemFor Extra i)
    (r : IResUR (X86MtGF Extra)) : IResUR (X86MtGF Extra) :=
  fun j => if h : j = i then h ▸ ((r i).alter γ (some x)) else r j

theorem resAt_apply_eq {Extra : ExtraGF} (i : GType) (γ : GName) (x : SlotElemFor Extra i) :
    (resAt (Extra := Extra) i γ x i).car γ = some x := by
  simp [resAt, GenMap.singleton_map_in]

theorem resAt_apply_ne_gname {Extra : ExtraGF} (i : GType) {γ k : GName} (hne : k ≠ γ)
    (x : SlotElemFor Extra i) :
    (resAt (Extra := Extra) i γ x i).car k = none := by
  simp [resAt, GenMap.singleton_map_none hne]

theorem resAt_apply_ne_slot {Extra : ExtraGF} {i j : GType} (hne : j ≠ i) (γ k : GName)
    (x : SlotElemFor Extra i) :
    (resAt (Extra := Extra) i γ x j).car k = none := by
  simp [resAt, hne, GenMap.empty_map_lookup]

theorem resAt_op {Extra : ExtraGF} (i : GType) (γ : GName) (x y : SlotElemFor Extra i) :
    resAt (Extra := Extra) i γ (x • y) = resAt i γ x • resAt i γ y := by
  funext j
  by_cases h : j = i
  · subst h; apply GenMap.ext; funext k
    change (resAt j γ (x • y) j).car k = (resAt j γ x j).car k • (resAt j γ y j).car k
    simp only [resAt, ↓reduceDIte]
    by_cases hk : k = γ
    · subst hk; simp [GenMap.singleton_map_in, ORA.op]
    · simp [GenMap.singleton_map_none hk, ORA.op]
  · apply GenMap.ext; funext k
    change (resAt i γ (x • y) j).car k = (resAt i γ x j).car k • (resAt i γ y j).car k
    simp [resAt, h, GenMap.empty_map_lookup, ORA.op]

theorem resAt_validN {Extra : ExtraGF} {n : Nat} {i : GType} {γ : GName}
    {x : SlotElemFor Extra i} :
    ✓{n} resAt (Extra := Extra) i γ x ↔ ✓{n} x := by
  constructor
  · intro hv; have h0 := hv i γ; simp only [resAt, ↓reduceDIte, GenMap.singleton_map_in] at h0; exact h0
  · intro hv j k
    by_cases h : j = i
    · subst h; simp only [resAt, ↓reduceDIte]
      by_cases hk : k = γ
      · subst hk; simp only [GenMap.singleton_map_in]; exact hv
      · simp only [GenMap.singleton_map_none hk]; trivial
    · simp only [resAt, h, ↓reduceDIte, GenMap.empty_map_lookup]; trivial

theorem resAt_coreIdFor {Extra : ExtraGF} {i : GType} {γ : GName}
    {x : SlotElemFor Extra i} [hx : CoreId x] :
    CoreId (resAt (Extra := Extra) i γ x) := by
  refine ⟨OFE.eq_dist.mpr fun n => ?_⟩
  rw [ORA.pcore_eq_core]
  change some (ORA.core (resAt i γ x)) ≡{n}≡ some (resAt i γ x)
  intro j k
  change ORA.core ((resAt i γ x j).car k) ≡{n}≡ (resAt i γ x j).car k
  by_cases h : j = i
  · subst h; simp only [resAt, ↓reduceDIte]
    by_cases hk : k = γ
    · subst hk; simp only [GenMap.singleton_map_in]
      change ORA.pcore x ≡{n}≡ some x
      exact OFE.Dist.of_eq hx.core_id
    · simp only [GenMap.singleton_map_none hk]; exact OFE.Dist.rfl
  · simp only [resAt, h, ↓reduceDIte, GenMap.empty_map_lookup]; exact OFE.Dist.rfl

theorem resAt_update {Extra : ExtraGF} {i : GType} {γ : GName}
    {x y : SlotElemFor Extra i} (hupd : x ~~> y) :
    resAt (Extra := Extra) i γ x ~~> resAt (Extra := Extra) i γ y := by
  intro n mz hv j k
  cases mz with
  | none => exact (resAt_validN.mpr (hupd n none (resAt_validN.mp hv))) j k
  | some z =>
    change ✓{n} ((resAt i γ y j).car k • (z j).car k)
    have hvjk : ✓{n} ((resAt i γ x j).car k • (z j).car k) := hv j k
    by_cases hj : j = i
    · subst hj; simp only [resAt, ↓reduceDIte] at hvjk ⊢
      by_cases hk : k = γ
      · subst hk; simp only [GenMap.singleton_map_in] at hvjk ⊢
        cases hzk : (z j).car k with
        | none => rw [hzk] at hvjk; exact hupd n none hvjk
        | some w => rw [hzk] at hvjk; exact hupd n (some w) hvjk
      · simp only [GenMap.singleton_map_none hk] at hvjk ⊢; exact hvjk
    · simp only [resAt, hj, ↓reduceDIte, GenMap.empty_map_lookup] at hvjk ⊢; exact hvjk

/-! ## 4. Unified Constant-Slot Ownership (`ownConstSlot` & `ownInG`) -/

section ConstSlot

local instance (g : Iris.GFunctor.{0, 0, 0}) : RFunctorContractive g.F := g.contractive

def castToG {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor.{0, 0, 0}}
    (h : g = ⟨constOF A⟩) (a : A) : g.F X X :=
  cast (congrArg (fun f : Iris.GFunctor.{0, 0, 0} => f.F X X) h).symm a

def castFromG {X : Type} [COFE X] {A : Type} [Iris.UCMRA A] {g : Iris.GFunctor.{0, 0, 0}}
    (h : g = ⟨constOF A⟩) (x : g.F X X) : A :=
  cast (congrArg (fun f : Iris.GFunctor.{0, 0, 0} => f.F X X) h) x

private theorem castFromG_castToG {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) (a : A) :
    castFromG (X := X) h (castToG (X := X) h a) = a := by subst h; rfl
private theorem castToG_castFromG {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) (x : g.F X X) :
    castToG (X := X) h (castFromG (X := X) h x) = x := by subst h; rfl
private theorem castFromG_op {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) (x y : g.F X X) :
    castFromG (X := X) h (x • y) = castFromG (X := X) h x • castFromG (X := X) h y := by subst h; rfl
private theorem castToG_op {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) (a b : A) :
    castToG (X := X) h (a • b) = castToG (X := X) h a • castToG (X := X) h b := by subst h; rfl
private theorem castFromG_pcore {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) (x : g.F X X) :
    (ORA.pcore x).map (castFromG (X := X) h) = ORA.pcore (castFromG (X := X) h x) := by
  subst h; change Option.map id (ORA.pcore x) = ORA.pcore x; exact congrFun Option.map_id _
private theorem castFromG_validN {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) {n : Nat} {x : g.F X X} (hv : ✓{n} x) :
    ✓{n} castFromG (X := X) h x := by subst h; exact hv
private theorem castToG_validN {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) {n : Nat} {a : A} (hv : ✓{n} a) :
    ✓{n} castToG (X := X) h a := by subst h; exact hv
private theorem castToG_dist {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) {n : Nat} {a b : A} (hd : a ≡{n}≡ b) :
    castToG (X := X) h a ≡{n}≡ castToG (X := X) h b := by subst h; exact hd
private theorem castFromG_dist {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) {n : Nat} {x y : g.F X X} (hd : x ≡{n}≡ y) :
    castFromG (X := X) h x ≡{n}≡ castFromG (X := X) h y := by subst h; exact hd
private theorem castFromG_ordN {X : Type} [COFE X] {A : Type} [Iris.UCMRA A]
    {g : Iris.GFunctor.{0, 0, 0}} (h : g = ⟨constOF A⟩) {n : Nat} {x y : g.F X X} (ho : x ≼ₒ{n} y) :
    castFromG (X := X) h x ≼ₒ{n} castFromG (X := X) h y := by subst h; exact ho

/-- Extract the element at constant `UCMRA` slot `(i, γ)`, defaulting `none` to `UORA.unit`. -/
def getConstSlot {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (r : IResUR (X86MtGF Extra)) : A :=
  match (r i).car γ with
  | none => UORA.unit
  | some x => castFromG h x

private theorem getConstSlot_op {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (r1 r2 : IResUR (X86MtGF Extra)) :
    getConstSlot i h γ (r1 • r2) = getConstSlot i h γ r1 • getConstSlot i h γ r2 := by
  unfold getConstSlot
  have hlk : ((r1 • r2) i).car γ = (r1 i).car γ • (r2 i).car γ := rfl
  rw [hlk]
  cases h1 : (r1 i).car γ with
  | none => cases (r2 i).car γ <;> exact (UORA.unit_left_id (α := A)).symm
  | some x =>
    cases h2 : (r2 i).car γ with
    | none => exact (uora_unit_right_id (castFromG h x)).symm
    | some y => exact castFromG_op h x y

private theorem getConstSlot_core {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (r : IResUR (X86MtGF Extra)) :
    getConstSlot i h γ (ORA.core r) = ORA.core (getConstSlot i h γ r) := by
  unfold getConstSlot
  have hlk : ((ORA.core r) i).car γ = ORA.core ((r i).car γ) := rfl
  rw [hlk]
  cases h1 : (r i).car γ with
  | none =>
    have hp : ORA.pcore (UORA.unit : A) = some UORA.unit := UORA.pcore_unit
    rw [ORA.pcore_eq_core] at hp; exact (Option.some.inj hp).symm
  | some x =>
    change (match ORA.pcore x with | none => UORA.unit | some c => castFromG h c) =
      ORA.core (castFromG h x)
    have hp := castFromG_pcore h x
    rw [ORA.pcore_eq_core (castFromG h x)] at hp
    cases hpx : ORA.pcore x with
    | none => rw [hpx] at hp; cases hp
    | some c => rw [hpx] at hp; exact Option.some.inj hp

private theorem getConstSlot_validN {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) {n : Nat} {r : IResUR (X86MtGF Extra)}
    (hv : ✓{n} r) : ✓{n} getConstSlot i h γ r := by
  unfold getConstSlot
  have hi : ✓{n} ((r i).car γ) := hv i γ
  cases h1 : (r i).car γ with
  | none => exact (UORA.unit_valid (α := A)).validN
  | some x => rw [h1] at hi; exact castFromG_validN h hi

private theorem getConstSlot_of_ordN {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) {n : Nat} {r1 r2 : IResUR (X86MtGF Extra)}
    (hord : r1 ≼ₒ{n} r2) :
    getConstSlot i h γ r1 ≼ₒ{n} getConstSlot i h γ r2 := by
  have hgi : (r1 i).car γ ≼ₒ{n} (r2 i).car γ := hord i γ
  unfold getConstSlot
  cases h1 : (r1 i).car γ with
  | none => exact Iris.IncOrd.incN_ordN ⟨getConstSlot i h γ r2, OFE.Dist.of_eq (UORA.unit_left_id (α := A)).symm⟩
  | some x =>
    cases h2 : (r2 i).car γ with
    | none => rw [h1, h2] at hgi; exact False.elim hgi
    | some y =>
      rw [h1, h2] at hgi
      cases hgi with
      | inl hd => exact ORA.ordN_of_dist (castFromG_dist h hd)
      | inr ho => exact castFromG_ordN h ho

/-- Unified unit-normalized ownership of `a : A` at any constant `UCMRA` slot `(i, γ)` (both fixed
    slots `1..5` and user-extensible `Extra` slots `n + 6`). -/
def ownConstSlot {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (a : A) : X86MtIPropFor Extra where
  holds := fun n r => a ≼ₒ{n} getConstSlot i h γ r.val
  mono := fun hm hord hle =>
    ORA.ordN_trans (ORA.ordN_of_ordN_le hle hm) (getConstSlot_of_ordN i h γ hord)

theorem ownConstSlot_unit {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) :
    ownConstSlot i h γ (UORA.unit : A) = (iprop(emp) : X86MtIPropFor Extra) :=
  Iris.BI.BiEntails.to_eq
    ⟨Iris.BI.Affine.affine,
     fun _ r _ => Iris.IncOrd.incN_ordN ⟨getConstSlot i h γ r.val, OFE.Dist.of_eq (UORA.unit_left_id (α := A)).symm⟩⟩

theorem ownConstSlot_op {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (a b : A) :
    ownConstSlot i h γ (a • b) = iprop(ownConstSlot i h γ a ∗ ownConstSlot i h γ b) := by
  apply Iris.BI.BiEntails.to_eq
  constructor
  · intro n r hord
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
    cases hlk : (r.val i).car γ with
    | none =>
      have hunit : getConstSlot i h γ r.val = UORA.unit := by simp [getConstSlot, hlk]
      rw [hunit] at hc
      refine ⟨r.val, UORA.unit, by rw [uora_unit_right_id], ?_, ?_⟩
      · exact Iris.IncOrd.incN_ordN ⟨b • c, by rw [hunit]; exact hc.trans (OFE.Dist.of_eq ORA.assoc.symm)⟩
      · have hu : getConstSlot i h γ (UORA.unit : IResUR (X86MtGF Extra)) = UORA.unit := by
          simp [getConstSlot, UORA.unit, GenMap.empty_map_lookup]
        exact Iris.IncOrd.incN_ordN ⟨a • c, by
          rw [hu]; exact hc.trans (OFE.Dist.of_eq (by rw [ORA.comm (x := a), ORA.assoc.symm]))⟩
    | some w =>
      let r1 : IResUR (X86MtGF Extra) := setSlot i γ (castToG h a) r.val
      let r2 : IResUR (X86MtGF Extra) := resAt i γ (castToG h (b • c))
      have hdist : r1 • r2 ≡{n}≡ r.val := by
        intro j k
        by_cases hj : j = i
        · subst hj
          by_cases hk : k = γ
          · subst hk
            have hw : getConstSlot j h k r.val = castFromG h w := by simp [getConstSlot, hlk]
            rw [hw] at hc
            change (r1 j).car k • (r2 j).car k ≡{n}≡ (r.val j).car k
            rw [hlk]; simp only [r1, r2, setSlot, resAt, ↓reduceDIte, genMap_alter_car_eq, GenMap.singleton_map_in]
            change some (ORA.op (castToG h a) (castToG h (b • c))) ≡{n}≡ some w
            rw [← castToG_op h, ORA.assoc, ← castToG_castFromG h w]
            exact castToG_dist h hc.symm
          · change (r1 j).car k • (r2 j).car k ≡{n}≡ (r.val j).car k
            simp only [r1, r2, setSlot, resAt, ↓reduceDIte, genMap_alter_car_ne _ hk, GenMap.singleton_map_none hk]
            cases (r.val j).car k <;> exact OFE.Dist.rfl
        · change (r1 j).car k • (r2 j).car k ≡{n}≡ (r.val j).car k
          simp only [r1, r2, setSlot, resAt, hj, ↓reduceDIte, GenMap.empty_map_lookup]
          cases (r.val j).car k <;> exact OFE.Dist.rfl
      refine ⟨r1, r2, ORA.ordN_of_dist hdist, ?_, ?_⟩
      · have h1 : getConstSlot i h γ r1 = a := by
          unfold getConstSlot r1 setSlot; simp only [↓reduceDIte, genMap_alter_car_eq, castFromG_castToG]
        change a ≼ₒ{n} getConstSlot i h γ r1; rw [h1]
      · have h2 : getConstSlot i h γ r2 = b • c := by
          unfold getConstSlot r2 resAt; simp only [↓reduceDIte, GenMap.singleton_map_in, castFromG_castToG]
        change b ≼ₒ{n} getConstSlot i h γ r2; rw [h2]
        exact Iris.IncOrd.incN_ordN ⟨c, OFE.Dist.rfl⟩
  · intro n r ⟨r1, r2, hord, h1, h2⟩
    obtain ⟨c1, hc1⟩ := OrdIncN.ordN_incN h1
    obtain ⟨c2, hc2⟩ := OrdIncN.ordN_incN h2
    have hop : a • b ≼ₒ{n} getConstSlot i h γ r1 • getConstSlot i h γ r2 := by
      refine Iris.IncOrd.incN_ordN ⟨c1 • c2, ?_⟩
      have hd1 : getConstSlot i h γ r1 • getConstSlot i h γ r2 ≡{n}≡
          (a • c1) • getConstSlot i h γ r2 := by
        rw [ORA.comm (x := getConstSlot i h γ r1), ORA.comm (x := a • c1)]
        exact ORA.op_ne.ne hc1
      refine (hd1.trans (ORA.op_ne.ne hc2)).trans (OFE.Dist.of_eq ?_)
      rw [← ORA.assoc (x := a), ORA.assoc (x := c1), ORA.comm (x := c1) (y := b),
          ← ORA.assoc (x := b), ORA.assoc (x := a)]
    rw [← getConstSlot_op] at hop
    exact ORA.ordN_trans hop (getConstSlot_of_ordN i h γ hord)

theorem ownConstSlot_valid {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [Iris.ORA.Discrete A]
    (i : GType) (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (a : A) :
    ownConstSlot i h γ a ⊢ (⌜✓ a⌝ : X86MtIPropFor Extra) := fun _ r hord =>
  Iris.ORA.Discrete.discrete_valid (ORA.validN_of_le (Nat.zero_le _)
    (ORA.validN_of_ordN hord (getConstSlot_validN i h γ r.property)))

theorem ownConstSlot_coreId_pers {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (a : A) [CoreId a] :
    ownConstSlot i h γ a ⊢ □ ownConstSlot i h γ a := by
  intro n r hord
  have hcore : ORA.core a = a := ORA.coreId_iff_core_eq_self.mp inferInstance
  have hmono : ORA.core a ≼ₒ{n} ORA.core (getConstSlot i h γ r.val) := ORA.core_ordN_core hord
  rw [hcore, ← getConstSlot_core i h γ r.val] at hmono
  exact ⟨(Iris.BI.Affine.affine (P := ownConstSlot i h γ a)) n r hord, hmono⟩

instance instPersistentOwnConstSlot {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (a : A) [CoreId a] :
    Persistent (ownConstSlot i h γ a) where
  persistent := (ownConstSlot_coreId_pers i h γ a).trans Iris.BI.affinely_elim

instance instTimelessOwnConstSlot {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [Iris.OFE.Discrete A]
    (i : GType) (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (a : A) :
    Timeless (ownConstSlot i h γ a) where
  timeless := fun n r hm => by
    cases n with
    | zero => exact Or.inl fun _ hlt => absurd hlt (Nat.not_lt_zero _)
    | succ m =>
      right
      obtain ⟨c, hc⟩ := OrdIncN.ordN_incN (hm m (Nat.lt_succ_self m))
      exact Iris.IncOrd.incN_ordN ⟨c, OFE.Dist.of_eq (Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _)))⟩

theorem ownConstSlot_update {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) {a b : A} (hupd : a ~~> b) :
    ownConstSlot i h γ a ⊢ |==> ownConstSlot i h γ b := by
  intro n r hord k rf hkn hvr
  obtain ⟨c, hc⟩ := OrdIncN.ordN_incN (ORA.ordN_of_ordN_le hkn hord)
  have hslot_rf : getConstSlot i h γ (r.val • rf) ≡{k}≡ a • (c • getConstSlot i h γ rf) := by
    rw [getConstSlot_op]
    have hd : getConstSlot i h γ r.val • getConstSlot i h γ rf ≡{k}≡
        (a • c) • getConstSlot i h γ rf := by
      rw [ORA.comm (x := getConstSlot i h γ r.val), ORA.comm (x := a • c)]; exact ORA.op_ne.ne hc
    exact hd.trans (OFE.Dist.of_eq ORA.assoc.symm)
  have hvy : ✓{k} (b • (c • getConstSlot i h γ rf)) :=
    hupd k (some (c • getConstSlot i h γ rf)) (ORA.validN_ne hslot_rf (getConstSlot_validN i h γ hvr))
  let r' : IResUR (X86MtGF Extra) := setSlot i γ (castToG h (b • c)) r.val
  refine ⟨r', ?_, ?_⟩
  · intro j m
    by_cases hj : j = i
    · subst hj
      by_cases hm : m = γ
      · subst hm
        have hlk : ((r' • rf) j).car m = some (castToG h (b • c)) • (rf j).car m := by
          change (r' j).car m • (rf j).car m = _; simp [r', setSlot, genMap_alter_car_eq]
        rw [hlk]
        cases hrf_lk : (rf j).car m with
        | none =>
          have hrf0 : getConstSlot j h m rf = UORA.unit := by simp [getConstSlot, hrf_lk]
          rw [hrf0, uora_unit_right_id] at hvy; exact castToG_validN h hvy
        | some z =>
          have hrfz : getConstSlot j h m rf = castFromG h z := by simp [getConstSlot, hrf_lk]
          rw [hrfz, ORA.assoc] at hvy
          change ✓{k} (ORA.op (castToG h (b • c)) z)
          rw [← castToG_castFromG h z, ← castToG_op h]; exact castToG_validN h hvy
      · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
        change ✓{k} ((r' j).car m • (rf j).car m); simpa [r', setSlot, genMap_alter_car_ne _ hm] using hv0
    · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
      change ✓{k} ((r' j).car m • (rf j).car m); simpa [r', setSlot, hj] using hv0
  · have hslot : getConstSlot i h γ r' = b • c := by
      unfold getConstSlot r' setSlot; simp only [↓reduceDIte, genMap_alter_car_eq, castFromG_castToG]
    change b ≼ₒ{k} getConstSlot i h γ r'; rw [hslot]
    exact Iris.IncOrd.incN_ordN ⟨c, OFE.Dist.rfl⟩

theorem ownConstSlot_alloc {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) {a : A} (hva : ✓ a) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, ownConstSlot i h γ a) := by
  intro n r _ k rf _ hvr
  obtain ⟨N1, _⟩ := (r.val i).bound
  obtain ⟨N2, hN2⟩ := (rf i).bound
  let γ : GName := max N1 N2
  have hrfγ : (rf i).car γ = none := hN2 γ (Nat.le_max_right _ _)
  let r' : IResUR (X86MtGF Extra) := setSlot i γ (castToG h a) r.val
  refine ⟨r', ?_, ownConstSlot i h γ a, ⟨γ, rfl⟩, ?_⟩
  · intro j m
    by_cases hj : j = i
    · subst hj
      by_cases hm : m = γ
      · subst hm
        change ✓{k} ((r' j).car γ • (rf j).car γ)
        simp only [r', setSlot, ↓reduceDIte, genMap_alter_car_eq, hrfγ]
        exact castToG_validN h hva.validN
      · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
        change ✓{k} ((r' j).car m • (rf j).car m); simpa [r', setSlot, genMap_alter_car_ne _ hm] using hv0
    · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
      change ✓{k} ((r' j).car m • (rf j).car m); simpa [r', setSlot, hj] using hv0
  · have hslot : getConstSlot i h γ r' = a := by
      unfold getConstSlot r' setSlot; simp only [↓reduceDIte, genMap_alter_car_eq, castFromG_castToG]
    change a ≼ₒ{k} getConstSlot i h γ r'; rw [hslot]

theorem ownM_resAt_to_ownConstSlot {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] (i : GType)
    (h : X86MtGF Extra i = ⟨constOF A⟩) (γ : GName) (a : A) :
    (UPred.ownM (M := IResUR (X86MtGF Extra)) (resAt (Extra := Extra) i γ (castToG h a)) :
      X86MtIPropFor Extra) ⊢ ownConstSlot i h γ a := by
  intro n r hord
  have hgi : (resAt (Extra := Extra) i γ (castToG h a) i).car γ ≼ₒ{n} (r.val i).car γ := hord i γ
  simp only [resAt, ↓reduceDIte, GenMap.singleton_map_in] at hgi
  change a ≼ₒ{n} getConstSlot i h γ r.val
  unfold getConstSlot
  cases hlk : (r.val i).car γ with
  | none => rw [hlk] at hgi; exact False.elim hgi
  | some w =>
    rw [hlk] at hgi
    cases hgi with
    | inl hd => rw [← castFromG_castToG (X := IPre (X86MtGF Extra)) h a]; exact ORA.ordN_of_dist (castFromG_dist h hd)
    | inr ho => rw [← castFromG_castToG (X := IPre (X86MtGF Extra)) h a]; exact castFromG_ordN h ho

/-- Unit-normalized ownership of `a : A` at ghost name `γ` inside any user-registered base camera
    `InConstG Extra A` (mounted at slot `inst.slot + 6`). -/
def ownInG {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A]
    (γ : GName) (a : A) : X86MtIPropFor Extra :=
  ownConstSlot (inst.slot + 6) inst.eq γ a

theorem ownInG_unit {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A] (γ : GName) :
    ownInG (Extra := Extra) (A := A) γ UORA.unit = (iprop(emp) : X86MtIPropFor Extra) :=
  ownConstSlot_unit (inst.slot + 6) inst.eq γ
theorem ownInG_op {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A] (γ : GName) (a b : A) :
    ownInG (Extra := Extra) γ (a • b) = iprop(ownInG γ a ∗ ownInG γ b) :=
  ownConstSlot_op (inst.slot + 6) inst.eq γ a b
theorem ownInG_split {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [InConstG Extra A] (γ : GName) (a b : A) :
    ownInG (Extra := Extra) γ (a • b) ⊢ iprop(ownInG γ a ∗ ownInG γ b) := by rw [ownInG_op]
theorem ownInG_combine {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [InConstG Extra A] (γ : GName) (a b : A) :
    iprop(ownInG (Extra := Extra) γ a ∗ ownInG γ b) ⊢ ownInG γ (a • b) := by rw [ownInG_op]
theorem ownInG_valid {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [Iris.ORA.Discrete A]
    [inst : InConstG Extra A] (γ : GName) (a : A) :
    ownInG (Extra := Extra) γ a ⊢ (⌜✓ a⌝ : X86MtIPropFor Extra) :=
  ownConstSlot_valid (inst.slot + 6) inst.eq γ a
theorem ownInG_valid_2 {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [Iris.ORA.Discrete A]
    [InConstG Extra A] (γ : GName) (a b : A) :
    iprop(ownInG (Extra := Extra) γ a ∗ ownInG γ b) ⊢ ⌜✓ (a • b)⌝ := by
  rw [← ownInG_op]; exact ownInG_valid γ (a • b)
theorem ownInG_coreId_pers {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A]
    (γ : GName) (a : A) [CoreId a] :
    ownInG (Extra := Extra) γ a ⊢ □ ownInG γ a :=
  ownConstSlot_coreId_pers (inst.slot + 6) inst.eq γ a
instance instPersistentOwnInG {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A]
    (γ : GName) (a : A) [CoreId a] : Persistent (ownInG (Extra := Extra) γ a) :=
  instPersistentOwnConstSlot (inst.slot + 6) inst.eq γ a
instance instTimelessOwnInG {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [Iris.OFE.Discrete A]
    [inst : InConstG Extra A] (γ : GName) (a : A) : Timeless (ownInG (Extra := Extra) γ a) :=
  instTimelessOwnConstSlot (inst.slot + 6) inst.eq γ a
theorem ownInG_update {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A]
    (γ : GName) {a b : A} (hupd : a ~~> b) :
    ownInG (Extra := Extra) γ a ⊢ |==> ownInG γ b :=
  ownConstSlot_update (inst.slot + 6) inst.eq γ hupd
theorem ownInG_update_2 {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [InConstG Extra A]
    (γ : GName) {a1 a2 b : A} (hupd : a1 • a2 ~~> b) :
    iprop(ownInG (Extra := Extra) γ a1 ∗ ownInG γ a2) ⊢ |==> ownInG γ b := by
  rw [← ownInG_op]; exact ownInG_update γ hupd
theorem ownInG_alloc {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [inst : InConstG Extra A]
    {a : A} (hva : ✓ a) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, ownInG (Extra := Extra) γ a) :=
  ownConstSlot_alloc (inst.slot + 6) inst.eq hva

end ConstSlot

/-! ## 5. Fixed-Slot Assertions (`ownE`, `ownMtStateAuth`, `ownMtFrag`, `lc`, `Spawn`) -/

def ownInvRaw {Extra : ExtraGF} (x : InvElemFor Extra) : X86MtIPropFor Extra :=
  UPred.ownM (resAt 0 InvGName x)
def ownMaskRaw {Extra : ExtraGF} (x : CoPsetDisj) : X86MtIPropFor Extra :=
  ownConstSlot 1 rfl MaskGName x
def ownE {Extra : ExtraGF} (E : CoPset) : X86MtIPropFor Extra := ownMaskRaw (.set E)
def ownMachineRaw {Extra : ExtraGF} (x : X86MtMachineUR) : X86MtIPropFor Extra :=
  ownConstSlot 2 rfl MachineGName x
def ownMtStateAuth {Extra : ExtraGF} (g : GhostMtState) : X86MtIPropFor Extra :=
  ownMachineRaw (●V (DiscreteVal.mk g))
def ownMtFrag {Extra : ExtraGF} (f : X86MtMachineFrag) : X86MtIPropFor Extra :=
  ownMachineRaw (◯V f)
def ownLcRaw {Extra : ExtraGF} (x : LaterCreditUR) : X86MtIPropFor Extra :=
  ownConstSlot (A := LaterCreditUR) 3 rfl LcGName x
def ownLcAuth {Extra : ExtraGF} (n : Nat) : X86MtIPropFor Extra := ownLcRaw (lcAuth n)
def ownLcFrag {Extra : ExtraGF} (n : Nat) : X86MtIPropFor Extra := ownLcRaw (lcFrag n)
abbrev lc {Extra : ExtraGF} (n : Nat) : X86MtIPropFor Extra := ownLcFrag (Extra := Extra) n
def ownSpawnRaw {Extra : ExtraGF} (x : SpawnUR) : X86MtIPropFor Extra :=
  ownConstSlot 4 rfl SpawnGName x
def ownSpawnAuth {Extra : ExtraGF} (isMulti : Bool) : X86MtIPropFor Extra :=
  ownSpawnRaw (spawnAuth isMulti)
def singleThread {Extra : ExtraGF} (dq : DFrac) : X86MtIPropFor Extra :=
  ownSpawnRaw (spawnSingle dq)
def multiThreaded {Extra : ExtraGF} : X86MtIPropFor Extra := ownSpawnRaw spawnMulti
def ownGhostRaw {Extra : ExtraGF} (g : X86GhostUR) : X86MtIPropFor Extra :=
  ownConstSlot 5 rfl GhostGName g

instance instTimelessOwnE {Extra : ExtraGF} (E : CoPset) : Timeless (ownE (Extra := Extra) E) :=
  instTimelessOwnConstSlot 1 rfl MaskGName (.set E)
instance instTimelessOwnMtStateAuth {Extra : ExtraGF} (g : GhostMtState) :
    Timeless (ownMtStateAuth (Extra := Extra) g) :=
  instTimelessOwnConstSlot 2 rfl MachineGName (●V (DiscreteVal.mk g))
instance instTimelessOwnMtFrag {Extra : ExtraGF} (f : X86MtMachineFrag) :
    Timeless (ownMtFrag (Extra := Extra) f) :=
  instTimelessOwnConstSlot 2 rfl MachineGName (◯V f)
instance instTimelessOwnLcAuth {Extra : ExtraGF} (n : Nat) :
    Timeless (ownLcAuth (Extra := Extra) n) := instTimelessOwnConstSlot (A := LaterCreditUR) 3 rfl LcGName (lcAuth n)
instance instTimelessOwnLcFrag {Extra : ExtraGF} (n : Nat) :
    Timeless (ownLcFrag (Extra := Extra) n) := instTimelessOwnConstSlot (A := LaterCreditUR) 3 rfl LcGName (lcFrag n)
instance instTimelessOwnSpawnAuth {Extra : ExtraGF} (isMulti : Bool) :
    Timeless (ownSpawnAuth (Extra := Extra) isMulti) :=
  instTimelessOwnConstSlot 4 rfl SpawnGName (spawnAuth isMulti)
instance instTimelessSingleThread {Extra : ExtraGF} (dq : DFrac) :
    Timeless (singleThread (Extra := Extra) dq) :=
  instTimelessOwnConstSlot 4 rfl SpawnGName (spawnSingle dq)
instance instTimelessMultiThreaded {Extra : ExtraGF} :
    Timeless (multiThreaded (Extra := Extra)) :=
  instTimelessOwnConstSlot 4 rfl SpawnGName spawnMulti

theorem ownInvRaw_eq {Extra : ExtraGF} (x : InvElemFor Extra) :
    ownInvRaw (Extra := Extra) x = UPred.ownM (resAt 0 InvGName x) := by rfl
theorem ownE_eq {Extra : ExtraGF} (E : CoPset) :
    ownE (Extra := Extra) E = ownConstSlot 1 rfl MaskGName (.set E) := by rfl
theorem ownLcAuth_eq {Extra : ExtraGF} (n : Nat) :
    ownLcAuth (Extra := Extra) n = ownConstSlot (A := LaterCreditUR) 3 rfl LcGName (lcAuth n) := by rfl

theorem ownM_resAt_mask_to_ownConstSlot {Extra : ExtraGF} (γ : GName) (x : CoPsetDisj) :
    (UPred.ownM (M := IResUR (X86MtGF Extra)) (resAt (Extra := Extra) 1 γ x) : X86MtIPropFor Extra) ⊢
      ownConstSlot 1 rfl γ x := by
  simpa [castToG] using ownM_resAt_to_ownConstSlot (Extra := Extra) 1 rfl γ x

theorem ownM_resAt_lc_to_ownLcAuth {Extra : ExtraGF} (k : Nat) :
    (UPred.ownM (M := IResUR (X86MtGF Extra)) (resAt (Extra := Extra) 3 LcGName (lcAuth k)) :
      X86MtIPropFor Extra) ⊢ ownLcAuth k := by
  simpa [castToG, ownLcAuth, ownLcRaw] using
    ownM_resAt_to_ownConstSlot (Extra := Extra) (A := LaterCreditUR) 3 rfl LcGName (lcAuth k)

theorem ownM_resAt_machine_to_auth_frag {Extra : ExtraGF} (g : GhostMtState) (f : X86MtMachineFrag) :
    (UPred.ownM (M := IResUR (X86MtGF Extra))
      (resAt (Extra := Extra) 2 MachineGName
        ((●V (DiscreteVal.mk g) : X86MtMachineUR) • (◯V f : X86MtMachineUR))) :
      X86MtIPropFor Extra) ⊢
      iprop(ownMtStateAuth g ∗ ownMtFrag f) := by
  have h0 := ownM_resAt_to_ownConstSlot (Extra := Extra) (A := X86MtMachineUR)
    2 rfl MachineGName ((●V (DiscreteVal.mk g) : X86MtMachineUR) • (◯V f : X86MtMachineUR))
  simp only [castToG] at h0
  rw [ownConstSlot_op] at h0
  exact h0

theorem ownM_resAt_spawn_to_auth_single {Extra : ExtraGF} (isMulti : Bool) (dq : DFrac) :
    (UPred.ownM (M := IResUR (X86MtGF Extra))
      (resAt (Extra := Extra) 4 SpawnGName (spawnAuth isMulti • spawnSingle dq)) :
      X86MtIPropFor Extra) ⊢
      iprop(ownSpawnAuth isMulti ∗ singleThread dq) := by
  have h0 := ownM_resAt_to_ownConstSlot (Extra := Extra) (A := SpawnUR)
    4 rfl SpawnGName (spawnAuth isMulti • spawnSingle dq)
  simp only [castToG] at h0
  rw [ownConstSlot_op] at h0
  exact h0

theorem ownE_empty {Extra : ExtraGF} :
    ownE (Extra := Extra) ∅ = (iprop(emp) : X86MtIPropFor Extra) := ownConstSlot_unit 1 rfl MaskGName
theorem ownE_union_of_disj {Extra : ExtraGF} {E1 E2 : CoPset} (h : coPsetDisjBool E1 E2 = true) :
    ownE (Extra := Extra) (E1 ∪ E2) = iprop(ownE E1 ∗ ownE E2) := by
  unfold ownE ownMaskRaw; rw [← CoPsetDisj.op_set_of_disj h]
  exact ownConstSlot_op 1 rfl MaskGName (.set E1) (.set E2)

theorem ownMtFrag_unit {Extra : ExtraGF} :
    ownMtFrag (Extra := Extra) {} = (iprop(emp) : X86MtIPropFor Extra) :=
  ownConstSlot_unit 2 rfl MachineGName
theorem ownMtFrag_op {Extra : ExtraGF} (a b : X86MtMachineFrag) :
    ownMtFrag (Extra := Extra) (a • b) = iprop(ownMtFrag a ∗ ownMtFrag b) :=
  ownConstSlot_op 2 rfl MachineGName (◯V a) (◯V b)
theorem ownMtFrag_coreId_pers {Extra : ExtraGF} (f : X86MtMachineFrag) [CoreId f] :
    ownMtFrag (Extra := Extra) f ⊢ □ ownMtFrag f :=
  ownConstSlot_coreId_pers 2 rfl MachineGName (◯V f : X86MtMachineUR)
instance instPersistentOwnMtFrag {Extra : ExtraGF} (f : X86MtMachineFrag) [CoreId f] :
    Persistent (ownMtFrag (Extra := Extra) f) where
  persistent := (ownMtFrag_coreId_pers f).trans Iris.BI.affinely_elim

theorem ownMtStateAuth_frag_agree {Extra : ExtraGF} (g : GhostMtState) (f : X86MtMachineFrag) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ownMtFrag f) ⊢ ⌜X86MtMachineRelProp g f⌝ := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownConstSlot_op 2 rfl MachineGName _ _]
  exact (ownConstSlot_valid 2 rfl MachineGName _).trans (Iris.BI.pure_mono fun hv =>
    (View.auth_one_op_frag_validN_iff (R := X86MtMachineViewRel) (n := 0)).mp (hv.validN (n := 0)))

theorem ownMtFrag_valid {Extra : ExtraGF} (f : X86MtMachineFrag) :
    ownMtFrag (Extra := Extra) f ⊢ ⌜∃ g : GhostMtState, X86MtMachineRelProp g f⌝ := by
  unfold ownMtFrag ownMachineRaw
  refine (ownConstSlot_valid 2 rfl MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  obtain ⟨g, hg⟩ := (View.frag_validN_iff (R := X86MtMachineViewRel) (n := 0)).mp (hv.validN (n := 0))
  exact ⟨g.val, hg⟩

theorem ownMtStateAuth_frag_update {Extra : ExtraGF} {g g' : GhostMtState} {f1 f2 : X86MtMachineFrag}
    (hupd : ∀ frame : X86MtMachineFrag,
      X86MtMachineRelProp g (f1 • frame) → X86MtMachineRelProp g' (f2 • frame)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ownMtFrag f1) ⊢
      |==> iprop(ownMtStateAuth g' ∗ ownMtFrag f2) := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownConstSlot_op 2 rfl MachineGName _ _, ← ownConstSlot_op 2 rfl MachineGName _ _]
  exact ownConstSlot_update 2 rfl MachineGName
    (View.auth_one_op_frag_update (R := X86MtMachineViewRel) fun _ frame hr => hupd frame hr)

theorem ownMtFrag_update {Extra : ExtraGF} {f1 f2 : X86MtMachineFrag}
    (hupd : ∀ (g : GhostMtState) (frame : X86MtMachineFrag),
      X86MtMachineRelProp g (f1 • frame) → X86MtMachineRelProp g (f2 • frame)) :
    ownMtFrag (Extra := Extra) f1 ⊢ |==> ownMtFrag f2 :=
  ownConstSlot_update 2 rfl MachineGName
    (View.frag_update (R := X86MtMachineViewRel) fun a _ frame hr => hupd a.val frame hr)

theorem ownLcFrag_zero {Extra : ExtraGF} :
    ownLcFrag (Extra := Extra) 0 = (iprop(emp) : X86MtIPropFor Extra) :=
  ownConstSlot_unit (A := LaterCreditUR) 3 rfl LcGName
theorem ownLcFrag_op {Extra : ExtraGF} (m n : Nat) :
    ownLcFrag (Extra := Extra) (m + n) = iprop(ownLcFrag m ∗ ownLcFrag n) := by
  unfold ownLcFrag ownLcRaw; rw [lcFrag_op]; exact ownConstSlot_op (A := LaterCreditUR) 3 rfl LcGName (lcFrag m) (lcFrag n)
theorem lc_split {Extra : ExtraGF} (m n : Nat) :
    lc (Extra := Extra) (m + n) ⊣⊢ iprop(lc m ∗ lc n) := by rw [lc, ownLcFrag_op]; exact .rfl
theorem ownLcAuth_frag_valid {Extra : ExtraGF} (m n : Nat) :
    iprop(ownLcAuth (Extra := Extra) m ∗ ownLcFrag n) ⊢ (⌜n ≤ m⌝ : X86MtIPropFor Extra) := by
  unfold ownLcAuth ownLcFrag ownLcRaw; rw [← ownConstSlot_op (A := LaterCreditUR) 3 rfl LcGName _ _]
  exact (ownConstSlot_valid (A := LaterCreditUR) 3 rfl LcGName _).trans (Iris.BI.pure_mono (lcAuth_op_lcFrag_valid_iff m n).mp)
theorem lc_alloc {Extra : ExtraGF} (m n : Nat) :
    ownLcAuth (Extra := Extra) m ⊢ |==> iprop(ownLcAuth (m + n) ∗ ownLcFrag n) := by
  unfold ownLcAuth ownLcFrag ownLcRaw; rw [← ownConstSlot_op (A := LaterCreditUR) 3 rfl LcGName _ _]
  exact ownConstSlot_update (A := LaterCreditUR) 3 rfl LcGName (lc_update_alloc m n)
theorem ownLc_consume {Extra : ExtraGF} (m n : Nat) :
    iprop(ownLcAuth (Extra := Extra) (m + n) ∗ ownLcFrag n) ⊢ |==> ownLcAuth m := by
  unfold ownLcAuth ownLcFrag ownLcRaw; rw [← ownConstSlot_op (A := LaterCreditUR) 3 rfl LcGName _ _]
  exact ownConstSlot_update (A := LaterCreditUR) 3 rfl LcGName (lc_update_consume m n)
theorem ownLc_consume_one {Extra : ExtraGF} (m : Nat) :
    iprop(ownLcAuth (Extra := Extra) (m + 1) ∗ ownLcFrag 1) ⊢ |==> ownLcAuth m :=
  ownLc_consume m 1

theorem singleThread_op {Extra : ExtraGF} (dq1 dq2 : DFrac) :
    singleThread (Extra := Extra) (dq1 • dq2) = iprop(singleThread dq1 ∗ singleThread dq2) := by
  unfold singleThread ownSpawnRaw; rw [spawnSingle_op]
  exact ownConstSlot_op 4 rfl SpawnGName (spawnSingle dq1) (spawnSingle dq2)
theorem singleThread_discard {Extra : ExtraGF} (q : Qp) :
    singleThread (Extra := Extra) (.own q) ⊢ |==> singleThread .discard :=
  ownConstSlot_update 4 rfl SpawnGName (spawnSingle_discard_update q)
instance instPersistentSingleThreadDiscard {Extra : ExtraGF} :
    Persistent (singleThread (Extra := Extra) .discard) :=
  instPersistentOwnConstSlot 4 rfl SpawnGName (spawnSingle .discard)
instance instPersistentMultiThreaded {Extra : ExtraGF} :
    Persistent (multiThreaded (Extra := Extra)) :=
  instPersistentOwnConstSlot 4 rfl SpawnGName spawnMulti
theorem singleThread_multi_false {Extra : ExtraGF} (dq : DFrac) :
    iprop(singleThread (Extra := Extra) dq ∗ multiThreaded) ⊢ (⌜False⌝ : X86MtIPropFor Extra) := by
  unfold singleThread multiThreaded ownSpawnRaw; rw [← ownConstSlot_op 4 rfl SpawnGName _ _]
  exact (ownConstSlot_valid 4 rfl SpawnGName _).trans (Iris.BI.pure_mono (spawnSingle_multi_invalid dq))
theorem spawnAuth_false_multi_false {Extra : ExtraGF} :
    iprop(ownSpawnAuth (Extra := Extra) false ∗ multiThreaded) ⊢ (⌜False⌝ : X86MtIPropFor Extra) := by
  unfold ownSpawnAuth multiThreaded ownSpawnRaw; rw [← ownConstSlot_op 4 rfl SpawnGName _ _]
  exact (ownConstSlot_valid 4 rfl SpawnGName _).trans (Iris.BI.pure_mono spawnAuth_false_multi_invalid)
theorem spawnAuth_true_single_false {Extra : ExtraGF} (dq : DFrac) :
    iprop(ownSpawnAuth (Extra := Extra) true ∗ singleThread dq) ⊢ (⌜False⌝ : X86MtIPropFor Extra) := by
  unfold ownSpawnAuth singleThread ownSpawnRaw; rw [← ownConstSlot_op 4 rfl SpawnGName _ _]
  exact (ownConstSlot_valid 4 rfl SpawnGName _).trans (Iris.BI.pure_mono (spawnAuth_true_single_invalid dq))
theorem spawn_to_multi {Extra : ExtraGF} :
    iprop(ownSpawnAuth (Extra := Extra) false ∗ singleThread (.own 1)) ⊢
      |==> iprop(ownSpawnAuth true ∗ multiThreaded) := by
  unfold ownSpawnAuth singleThread multiThreaded ownSpawnRaw
  rw [← ownConstSlot_op 4 rfl SpawnGName _ _, ← ownConstSlot_op 4 rfl SpawnGName _ _]
  exact ownConstSlot_update 4 rfl SpawnGName spawn_transition_update

/-! ## 6. Concrete x86-64 Machine Assertions & Frame-Preserving Updates -/

@[expose] def fragAtTid (tid : Tid) (tf : X86ThreadCpuFrag) : X86MtMachineFrag where
  threads := fun t => if t = tid then tf else {}; linux := {}
@[expose] def fragOfLinux (l : LinuxMemFrag) : X86MtMachineFrag where
  threads := fun _ => {}; linux := l
@[expose] def fragRegsAt (tid : Tid) (rb : X86Regs) : X86MtMachineFrag :=
  fragAtTid tid { regs := some (.excl ⟨rb⟩) }
@[expose] def fragFsBaseAt (tid : Tid) (dq : DFrac) (v : BitVec 64) : X86MtMachineFrag :=
  fragAtTid tid { fsBase := some (dq, toAgree ⟨v⟩) }
@[expose] def fragGsBaseAt (tid : Tid) (v : BitVec 64) : X86MtMachineFrag :=
  fragAtTid tid { gsBase := some (.excl ⟨v⟩) }
@[expose] def fragSigAltStackAt (tid : Tid) (sas : SigAltStack) : X86MtMachineFrag :=
  fragAtTid tid { sigAltStack := some (.excl ⟨sas⟩) }
@[expose] def fragSigMaskAt (tid : Tid) (sm : BitVec 64) : X86MtMachineFrag :=
  fragAtTid tid { sigMask := some (.excl ⟨sm⟩) }
@[expose] def fragSigPendingAt (tid : Tid) (sp : BitVec 64) : X86MtMachineFrag :=
  fragAtTid tid { sigPending := some (.excl ⟨sp⟩) }
@[expose] def fragMemPool (m : X86.Memory) (dom : BitVec 64 → Bool) : X86MtMachineFrag :=
  fragOfLinux (X86.World.fragMemPool m dom).linux

def regsOwnAt {Extra : ExtraGF} (tid : Tid) (rb : X86Regs) : X86MtIPropFor Extra := ownMtFrag (fragRegsAt tid rb)
def fsBaseOwnAt {Extra : ExtraGF} (tid : Tid) (dq : DFrac) (v : BitVec 64) : X86MtIPropFor Extra := ownMtFrag (fragFsBaseAt tid dq v)
def gsBaseOwnAt {Extra : ExtraGF} (tid : Tid) (v : BitVec 64) : X86MtIPropFor Extra := ownMtFrag (fragGsBaseAt tid v)
def sigAltStackOwnAt {Extra : ExtraGF} (tid : Tid) (sas : SigAltStack) : X86MtIPropFor Extra := ownMtFrag (fragSigAltStackAt tid sas)
def sigMaskOwnAt {Extra : ExtraGF} (tid : Tid) (sm : BitVec 64) : X86MtIPropFor Extra := ownMtFrag (fragSigMaskAt tid sm)
def sigPendingOwnAt {Extra : ExtraGF} (tid : Tid) (sp : BitVec 64) : X86MtIPropFor Extra := ownMtFrag (fragSigPendingAt tid sp)
def ptsToBytes {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) : X86MtIPropFor Extra :=
  ownMtFrag (fragOfLinux (LinuxMemFrag.fragPtsTo addr dq bs))
def ptsTo8 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) : X86MtIPropFor Extra := ptsToBytes addr dq [b]
def ptsTo32 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) : X86MtIPropFor Extra := ptsToBytes addr dq (AsmCore.leBytes32 v)
def ptsTo64 {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) : X86MtIPropFor Extra := ptsToBytes addr dq (AsmCore.leBytes64 v)
theorem ptsTo8_eq {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) :
    ptsTo8 (Extra := Extra) addr dq b = ptsToBytes addr dq [b] := by rfl
theorem ptsTo32_eq {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr dq v = ptsToBytes addr dq (AsmCore.leBytes32 v) := by rfl
theorem ptsTo64_eq {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr dq v = ptsToBytes addr dq (AsmCore.leBytes64 v) := by rfl
theorem ptsToBytes_eq {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr dq bs = ownMtFrag (fragOfLinux (LinuxMemFrag.fragPtsTo addr dq bs)) := by rfl
def ptsToUninit {Extra : ExtraGF} (addr : BitVec 64) (len : Nat) : X86MtIPropFor Extra := ownMtFrag (fragOfLinux (LinuxMemFrag.fragPtsToUninit addr len))
def codeBytes {Extra : ExtraGF} (addr : BitVec 64) (bs : List (BitVec 8)) : X86MtIPropFor Extra := ownMtFrag (fragOfLinux (LinuxMemFrag.fragCodeAt addr bs))
def stdinOwn {Extra : ExtraGF} (rem : List (BitVec 8)) : X86MtIPropFor Extra := ownMtFrag (fragOfLinux (LinuxMemFrag.fragStdin rem))
def stdoutOwn {Extra : ExtraGF} (bs : List (BitVec 8)) : X86MtIPropFor Extra := ownMtFrag (fragOfLinux (LinuxMemFrag.fragStdout bs))
def stderrOwn {Extra : ExtraGF} (bs : List (BitVec 8)) : X86MtIPropFor Extra := ownMtFrag (fragOfLinux (LinuxMemFrag.fragStderr bs))
def fsOwn {Extra : ExtraGF} (dq : DFrac) (entries : FsPath → Option FsEntry) : X86MtIPropFor Extra := ownMtFrag (fragOfLinux (LinuxMemFrag.fragFsEntries dq entries))
def memPool {Extra : ExtraGF} (m : X86.Memory) (dom : BitVec 64 → Bool) : X86MtIPropFor Extra := ownMtFrag (fragMemPool m dom)

theorem regsOwnAt_eq {Extra : ExtraGF} (tid : Tid) (rb : X86Regs) :
    regsOwnAt (Extra := Extra) tid rb = ownMtFrag (fragRegsAt tid rb) := by rfl
theorem fsBaseOwnAt_eq {Extra : ExtraGF} (tid : Tid) (dq : DFrac) (v : BitVec 64) :
    fsBaseOwnAt (Extra := Extra) tid dq v = ownMtFrag (fragFsBaseAt tid dq v) := by rfl
theorem gsBaseOwnAt_eq {Extra : ExtraGF} (tid : Tid) (v : BitVec 64) :
    gsBaseOwnAt (Extra := Extra) tid v = ownMtFrag (fragGsBaseAt tid v) := by rfl
theorem sigAltStackOwnAt_eq {Extra : ExtraGF} (tid : Tid) (sas : SigAltStack) :
    sigAltStackOwnAt (Extra := Extra) tid sas = ownMtFrag (fragSigAltStackAt tid sas) := by rfl
theorem sigMaskOwnAt_eq {Extra : ExtraGF} (tid : Tid) (sm : BitVec 64) :
    sigMaskOwnAt (Extra := Extra) tid sm = ownMtFrag (fragSigMaskAt tid sm) := by rfl
theorem sigPendingOwnAt_eq {Extra : ExtraGF} (tid : Tid) (sp : BitVec 64) :
    sigPendingOwnAt (Extra := Extra) tid sp = ownMtFrag (fragSigPendingAt tid sp) := by rfl
theorem ptsToUninit_eq {Extra : ExtraGF} (addr : BitVec 64) (len : Nat) :
    ptsToUninit (Extra := Extra) addr len = ownMtFrag (fragOfLinux (LinuxMemFrag.fragPtsToUninit addr len)) := by rfl
theorem codeBytes_eq {Extra : ExtraGF} (addr : BitVec 64) (bs : List (BitVec 8)) :
    codeBytes (Extra := Extra) addr bs = ownMtFrag (fragOfLinux (LinuxMemFrag.fragCodeAt addr bs)) := by rfl
theorem stdinOwn_eq {Extra : ExtraGF} (rem : List (BitVec 8)) :
    stdinOwn (Extra := Extra) rem = ownMtFrag (fragOfLinux (LinuxMemFrag.fragStdin rem)) := by rfl
theorem stdoutOwn_eq {Extra : ExtraGF} (bs : List (BitVec 8)) :
    stdoutOwn (Extra := Extra) bs = ownMtFrag (fragOfLinux (LinuxMemFrag.fragStdout bs)) := by rfl
theorem stderrOwn_eq {Extra : ExtraGF} (bs : List (BitVec 8)) :
    stderrOwn (Extra := Extra) bs = ownMtFrag (fragOfLinux (LinuxMemFrag.fragStderr bs)) := by rfl
theorem fsOwn_eq {Extra : ExtraGF} (dq : DFrac) (entries : FsPath → Option FsEntry) :
    fsOwn (Extra := Extra) dq entries = ownMtFrag (fragOfLinux (LinuxMemFrag.fragFsEntries dq entries)) := by rfl
theorem memPool_eq {Extra : ExtraGF} (m : X86.Memory) (dom : BitVec 64 → Bool) :
    memPool (Extra := Extra) m dom = ownMtFrag (fragMemPool m dom) := by rfl

instance {Extra : ExtraGF} (tid : Tid) (rb : X86Regs) : Timeless (regsOwnAt (Extra := Extra) tid rb) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (tid : Tid) (dq : DFrac) (v : BitVec 64) : Timeless (fsBaseOwnAt (Extra := Extra) tid dq v) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (tid : Tid) (v : BitVec 64) : Timeless (gsBaseOwnAt (Extra := Extra) tid v) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) : Timeless (ptsToBytes (Extra := Extra) addr dq bs) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) : Timeless (ptsTo8 (Extra := Extra) addr dq b) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) : Timeless (ptsTo32 (Extra := Extra) addr dq v) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) : Timeless (ptsTo64 (Extra := Extra) addr dq v) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (bs : List (BitVec 8)) : Timeless (codeBytes (Extra := Extra) addr bs) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (rem : List (BitVec 8)) : Timeless (stdinOwn (Extra := Extra) rem) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (bs : List (BitVec 8)) : Timeless (stdoutOwn (Extra := Extra) bs) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (bs : List (BitVec 8)) : Timeless (stderrOwn (Extra := Extra) bs) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (dq : DFrac) (entries : FsPath → Option FsEntry) : Timeless (fsOwn (Extra := Extra) dq entries) := instTimelessOwnMtFrag _
instance {Extra : ExtraGF} (m : X86.Memory) (dom : BitVec 64 → Bool) : Timeless (memPool (Extra := Extra) m dom) := instTimelessOwnMtFrag _

instance instCoreIdFragFsBaseDiscard (tid : Tid) (v : BitVec 64) : CoreId (fragFsBaseAt tid .discard v) where
  core_id := congrArg some (X86MtMachineFrag.ext
    (funext fun t => by
      change ORA.core ((fragFsBaseAt tid .discard v).threads t) = (fragFsBaseAt tid .discard v).threads t
      by_cases ht : t = tid <;> simp only [fragFsBaseAt, fragAtTid, ht, ↓reduceIte] <;> rfl)
    (Option.some.inj (UORA.pcore_unit (α := LinuxMemFrag))))

instance instCoreIdFragCodeBytes (addr : BitVec 64) (bs : List (BitVec 8)) :
    CoreId (fragOfLinux (LinuxMemFrag.fragCodeAt addr bs)) where
  core_id := congrArg some (X86MtMachineFrag.ext (funext fun _ => rfl) (by
    apply LinuxMemFrag.ext <;> try rfl
    funext a; change ORA.core ((LinuxMemFrag.fragCodeAt addr bs).codeMem a) = (LinuxMemFrag.fragCodeAt addr bs).codeMem a
    simp only [LinuxMemFrag.fragCodeAt]; split <;> (split <;> rfl)))

instance instCoreIdFragPtsToDiscard (addr : BitVec 64) (bs : List (BitVec 8)) :
    CoreId (fragOfLinux (LinuxMemFrag.fragPtsTo addr .discard bs)) where
  core_id := congrArg some (X86MtMachineFrag.ext (funext fun _ => rfl) (by
    apply LinuxMemFrag.ext <;> try rfl
    funext a; change ORA.core ((LinuxMemFrag.fragPtsTo addr .discard bs).dataMem a) = (LinuxMemFrag.fragPtsTo addr .discard bs).dataMem a
    simp only [LinuxMemFrag.fragPtsTo]; split <;> (split <;> rfl)))

instance instCoreIdFragFsDiscard (entries : FsPath → Option FsEntry) :
    CoreId (fragOfLinux (LinuxMemFrag.fragFsEntries .discard entries)) where
  core_id := congrArg some (X86MtMachineFrag.ext (funext fun _ => rfl) (by apply LinuxMemFrag.ext <;> rfl))

instance {Extra : ExtraGF} (tid : Tid) (v : BitVec 64) : Persistent (fsBaseOwnAt (Extra := Extra) tid .discard v) := instPersistentOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (bs : List (BitVec 8)) : Persistent (codeBytes (Extra := Extra) addr bs) := instPersistentOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (bs : List (BitVec 8)) : Persistent (ptsToBytes (Extra := Extra) addr .discard bs) := instPersistentOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (b : BitVec 8) : Persistent (ptsTo8 (Extra := Extra) addr .discard b) := instPersistentOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (v : BitVec 32) : Persistent (ptsTo32 (Extra := Extra) addr .discard v) := instPersistentOwnMtFrag _
instance {Extra : ExtraGF} (addr : BitVec 64) (v : BitVec 64) : Persistent (ptsTo64 (Extra := Extra) addr .discard v) := instPersistentOwnMtFrag _
instance {Extra : ExtraGF} (entries : FsPath → Option FsEntry) : Persistent (fsOwn (Extra := Extra) .discard entries) := instPersistentOwnMtFrag _

private theorem linuxMemRel_congr_sharedOnly {m : Memory} {os1 os2 : LinuxOsState} {l : LinuxMemFrag}
    (hsh : SharedLinuxOnly l)
    (hbrkS : os2.brkStart = os1.brkStart) (hbrk : os2.brk = os1.brk)
    (hphys : os2.physMemAvail = os1.physMemAvail) (hfs : os2.fs = os1.fs)
    (htr : os2.trace = os1.trace) (hsa : os2.sigActions = os1.sigActions)
    (hstk : os2.isStackByte = os1.isStackByte)
    (hrel : LinuxMemRel x86VaSlotConfig m os1 l) :
    LinuxMemRel x86VaSlotConfig m os2 l := by
  have hrel' := AtomSep.linuxMemRel_of_os_same
    (os' := { os2 with sigAltStack := os1.sigAltStack, sigMask := os1.sigMask, sigPending := os1.sigPending })
    hbrkS hbrk hphys hfs (by rw [htr]) (by rw [htr]) (by rw [htr]) hsa rfl rfl rfl hrel hstk
  rcases hrel' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, _, h17⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    by rw [hsh.1]; trivial, by rw [hsh.2.1]; trivial, by rw [hsh.2.2]; trivial, h17⟩

private theorem lift_setThread_update {Extra : ExtraGF} (g : GhostMtState) (tid : Tid)
    (ts ts' : ThreadState) (tfPre tfPost : X86ThreadCpuFrag)
    (hts : g.threads tid = some ts) (hnePre : tfPre ≠ {})
    (hsig' : (ts'.sigPending &&& ~~~ts'.sigMask) = 0#64 ∧ (ts'.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hcpu : ∀ fr : X86ThreadCpuFrag, X86ThreadCpuRel ts (tfPre • fr) → X86ThreadCpuRel ts' (tfPost • fr)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ownMtFrag (fragAtTid tid tfPre)) ⊢
      |==> iprop(ownMtStateAuth (g.setThread tid ts') ∗ ownMtFrag (fragAtTid tid tfPost)) := by
  obtain ⟨os, hos⟩ := GhostMtState.threads_eq_some_iff.mp hts
  refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hne : (fragAtTid tid tfPre • frame).threads tid ≠ {} := fun hab => by
    have heq : tfPre • frame.threads tid = {} := by simpa [fragAtTid] using hab
    exact hnePre (X86ThreadCpuFrag.ext
      (option_op_eq_none_left (congrArg X86ThreadCpuFrag.regs heq))
      (option_op_eq_none_left (congrArg X86ThreadCpuFrag.fsBase heq))
      (option_op_eq_none_left (congrArg X86ThreadCpuFrag.gsBase heq))
      (option_op_eq_none_left (congrArg X86ThreadCpuFrag.sigAltStack heq))
      (option_op_eq_none_left (congrArg X86ThreadCpuFrag.sigMask heq))
      (option_op_eq_none_left (congrArg X86ThreadCpuFrag.sigPending heq)))
  obtain ⟨ts0, hts0, htr0⟩ := hrel.2.2.1 tid hne
  rw [hts] at hts0; injection hts0 with hEq; subst hEq
  have hsigAll : X86MtSigStateInv (g.setThread tid ts') := by
    refine ⟨by rw [GhostMtState.setThread_shared]; exact hrel.2.1.1, fun t t0 ht0 => ?_⟩
    rw [GhostMtState.setThread_threads_of_some hos] at ht0
    by_cases ht : t = tid
    · subst ht; simp only [beq_self_eq_true, ↓reduceIte] at ht0
      injection ht0 with h; subst h; exact hsig'
    · rw [beq_false_of_ne ht] at ht0; exact hrel.2.1.2 t t0 ht0
  have hshFr : SharedLinuxOnly frame.linux := by simpa [fragAtTid] using hrel.2.2.2.1
  have hsh' : SharedLinuxOnly (fragAtTid tid tfPost • frame).linux := by simpa [fragAtTid] using hshFr
  have hlinIn : LinuxMemRel x86VaSlotConfig g.shared.mem g.toLinuxOsState frame.linux := by
    simpa [fragAtTid] using hrel.2.2.2.2
  have hlin' : LinuxMemRel x86VaSlotConfig (g.setThread tid ts').shared.mem
      (g.setThread tid ts').toLinuxOsState (fragAtTid tid tfPost • frame).linux := by
    have hms := GhostMtState.setThread_ms_of_some hos (ts' := ts')
    have hmem : (g.setThread tid ts').shared.mem = g.shared.mem := by rw [GhostMtState.setThread_shared]
    rw [hmem]
    simpa [fragAtTid] using linuxMemRel_congr_sharedOnly
      (os1 := g.toLinuxOsState) (os2 := (g.setThread tid ts').toLinuxOsState)
      hshFr
      (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [hms]; rfl)
      (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [hms]; rfl)
      (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [hms]; rfl)
      (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [hms]; rfl)
      (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [hms]; rfl)
      (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [hms]; rfl)
      (by unfold GhostMtState.toLinuxOsState MtState.toLinuxOsState; rw [hms]; rfl) hlinIn
  refine ⟨by rw [GhostMtState.setThread_shared]; exact hrel.1, hsigAll, fun t htne => ?_, hsh', hlin'⟩
  by_cases ht : t = tid
  · subst ht
    refine ⟨ts', by rw [GhostMtState.setThread_threads_of_some hos]; simp, ?_⟩
    have hpre : X86ThreadCpuRel ts (tfPre • frame.threads t) := by simpa [fragAtTid] using htr0
    simpa [fragAtTid] using hcpu (frame.threads t) hpre
  · obtain ⟨t0, ht0, htr⟩ := hrel.2.2.1 t (by simpa [fragAtTid, ht] using htne)
    exact ⟨t0, by rw [GhostMtState.setThread_threads_of_some hos]; simp [ht, ht0],
      by simpa [fragAtTid, ht] using htr⟩

theorem regsOwnAt_agree {Extra : ExtraGF} (g : GhostMtState) (tid : Tid) (rb : X86Regs) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ regsOwnAt tid rb) ⊢
      ⌜∃ ts, g.threads tid = some ts ∧ x86RegsOfThread ts = rb ∧
        ts.vecHi = VecHiFile.empty ∧ ts.kmasks = KMaskRegFile.empty⌝ := by
  refine (ownMtStateAuth_frag_agree g (fragRegsAt tid rb)).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hne : (fragRegsAt tid rb).threads tid ≠ {} := fun h => by
    have hr := congrArg X86ThreadCpuFrag.regs h; simp [fragRegsAt, fragAtTid] at hr
  obtain ⟨ts, hts, htr⟩ := hrel.2.2.1 tid hne
  exact ⟨ts, hts, by simpa [fragRegsAt, fragAtTid, ExclOptRel] using htr.1⟩

theorem regsOwnAt_update {Extra : ExtraGF} (g : GhostMtState) (tid : Tid) (ts ts' : ThreadState)
    (rb rb' : X86Regs) (hts : g.threads tid = some ts)
    (hregs' : x86RegsOfThread ts' = rb') (hvec' : ts'.vecHi = VecHiFile.empty)
    (hkm' : ts'.kmasks = KMaskRegFile.empty) (hfs' : ts'.fsBase = ts.fsBase)
    (hgs' : ts'.gsBase = ts.gsBase) (hsas' : ts'.sigAltStack = ts.sigAltStack)
    (hsm' : ts'.sigMask = ts.sigMask) (hsp' : ts'.sigPending = ts.sigPending)
    (hsig : (ts.sigPending &&& ~~~ts.sigMask) = 0#64 ∧ (ts.sigPending &&& ~~~SIGABRT_MASK) = 0#64) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ regsOwnAt tid rb) ⊢
      |==> iprop(ownMtStateAuth (g.setThread tid ts') ∗ regsOwnAt tid rb') :=
  lift_setThread_update g tid ts ts' { regs := some (.excl ⟨rb⟩) } { regs := some (.excl ⟨rb'⟩) }
    hts (fun h => by cases congrArg X86ThreadCpuFrag.regs h) (by rw [hsp', hsm']; exact hsig) fun fr htr => by
      have hfr := (AtomSep.exclOptRel_op_some_frame_none htr.1).1
      refine ⟨?_, by rw [hfs']; exact htr.2.1, by rw [hgs']; exact htr.2.2.1,
        by rw [hsas']; exact htr.2.2.2.1, by rw [hsm']; exact htr.2.2.2.2.1,
        by rw [hsp']; exact htr.2.2.2.2.2⟩
      change ExclOptRel _ ((some (.excl ⟨rb'⟩) : Option (Excl (DiscreteVal X86Regs))) • fr.regs)
      rw [hfr]; exact ⟨hregs', hvec', hkm'⟩

theorem fsBaseOwnAt_op {Extra : ExtraGF} (tid : Tid) (dq1 dq2 : DFrac) (v : BitVec 64) :
    fsBaseOwnAt (Extra := Extra) tid (dq1 • dq2) v =
      iprop(fsBaseOwnAt tid dq1 v ∗ fsBaseOwnAt tid dq2 v) := by
  unfold fsBaseOwnAt; rw [← ownMtFrag_op]; congr 1
  apply X86MtMachineFrag.ext
  · funext t; by_cases ht : t = tid
    · subst ht; simp only [X86MtMachineFrag.op_threads, fragFsBaseAt, fragAtTid, ↓reduceIte]
      apply X86ThreadCpuFrag.ext <;> try exact (UORA.unit_left_id).symm
      show some (dq1 • dq2, toAgree (DiscreteVal.mk v)) =
        some (dq1 • dq2, (toAgree (DiscreteVal.mk v) : Agree (DiscreteVal (BitVec 64))) • toAgree (DiscreteVal.mk v))
      rw [Agree.idemp]
    · simp only [X86MtMachineFrag.op_threads, fragFsBaseAt, fragAtTid, ht, ↓reduceIte]; rfl
  · exact (UORA.unit_left_id).symm

theorem fsBaseOwnAt_split {Extra : ExtraGF} (tid : Tid) (dq1 dq2 : DFrac) (v : BitVec 64) :
    fsBaseOwnAt (Extra := Extra) tid (dq1 • dq2) v ⊢
      iprop(fsBaseOwnAt tid dq1 v ∗ fsBaseOwnAt tid dq2 v) := by rw [fsBaseOwnAt_op]
theorem fsBaseOwnAt_combine {Extra : ExtraGF} (tid : Tid) (dq1 dq2 : DFrac) (v : BitVec 64) :
    iprop(fsBaseOwnAt (Extra := Extra) tid dq1 v ∗ fsBaseOwnAt tid dq2 v) ⊢
      fsBaseOwnAt tid (dq1 • dq2) v := by rw [fsBaseOwnAt_op]

theorem fsBaseOwnAt_agree {Extra : ExtraGF} (g : GhostMtState) (tid : Tid) (dq : DFrac) (v : BitVec 64) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ fsBaseOwnAt tid dq v) ⊢
      ⌜∃ ts, g.threads tid = some ts ∧ ts.fsBase = v⌝ := by
  refine (ownMtStateAuth_frag_agree g (fragFsBaseAt tid dq v)).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hne : (fragFsBaseAt tid dq v).threads tid ≠ {} := fun h => by
    have hf := congrArg X86ThreadCpuFrag.fsBase h; simp [fragFsBaseAt, fragAtTid] at hf
  obtain ⟨ts, hts, htr⟩ := hrel.2.2.1 tid hne
  have hfs : DfracAgreeOptRel ts.fsBase (some (dq, toAgree ⟨v⟩)) := by simpa [fragFsBaseAt, fragAtTid] using htr.2.1
  exact ⟨ts, hts, (congrArg DiscreteVal.val (Agree.toAgree_inj hfs.2)).symm⟩

theorem fsBaseOwnAt_update {Extra : ExtraGF} (g : GhostMtState) (tid : Tid) (ts : ThreadState)
    (v v' : BitVec 64) (hts : g.threads tid = some ts)
    (hsig : (ts.sigPending &&& ~~~ts.sigMask) = 0#64 ∧ (ts.sigPending &&& ~~~SIGABRT_MASK) = 0#64) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ fsBaseOwnAt tid (.own 1) v) ⊢
      |==> iprop(ownMtStateAuth (g.setThread tid { ts with fsBase := v' }) ∗ fsBaseOwnAt tid (.own 1) v') :=
  lift_setThread_update g tid ts { ts with fsBase := v' }
    { fsBase := some (.own 1, toAgree ⟨v⟩) } { fsBase := some (.own 1, toAgree ⟨v'⟩) }
    hts (fun h => by cases congrArg X86ThreadCpuFrag.fsBase h) hsig fun fr htr => by
      have hfr := (AtomSep.dfracAgreeOptRel_op_own_one_frame_none htr.2.1).1
      refine ⟨htr.1, ?_, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2⟩
      change DfracAgreeOptRel v' ((some (.own 1, toAgree ⟨v'⟩) : Option (DFrac × Agree (DiscreteVal (BitVec 64)))) • fr.fsBase)
      rw [hfr]; exact ⟨DFrac.valid_own_one, rfl⟩

theorem fsBaseOwnAt_persist {Extra : ExtraGF} (tid : Tid) (q : Qp) (v : BitVec 64) :
    fsBaseOwnAt (Extra := Extra) tid (.own q) v ⊢ |==> fsBaseOwnAt tid .discard v := by
  refine ownMtFrag_update fun ms frame hrel => ?_
  have hne : (fragFsBaseAt tid (.own q) v • frame).threads tid ≠ {} := fun hab => by
    have hf := congrArg X86ThreadCpuFrag.fsBase hab
    simp only [X86MtMachineFrag.op_threads, X86ThreadCpuFrag.op_fsBase, fragFsBaseAt, fragAtTid, ↓reduceIte] at hf
    cases h : (frame.threads tid).fsBase <;> rw [h] at hf <;> cases hf
  obtain ⟨ts, hts, htr0⟩ := hrel.2.2.1 tid hne
  refine ⟨hrel.1, hrel.2.1, fun t htne => ?_,
    by simpa [fragFsBaseAt, fragAtTid] using hrel.2.2.2.1,
    by simpa [fragFsBaseAt, fragAtTid] using hrel.2.2.2.2⟩
  by_cases ht : t = tid
  · subst ht
    simp only [X86MtMachineFrag.op_threads, fragFsBaseAt, fragAtTid, ↓reduceIte] at htr0 ⊢
    refine ⟨ts, hts, htr0.1, ?_, htr0.2.2.1, htr0.2.2.2.1, htr0.2.2.2.2.1, htr0.2.2.2.2.2⟩
    have h2 : DfracAgreeOptRel ts.fsBase
        ((some (.own q, toAgree ⟨v⟩) : Option (DFrac × Agree (DiscreteVal (BitVec 64)))) • (frame.threads t).fsBase) :=
      htr0.2.1
    change DfracAgreeOptRel ts.fsBase
      ((some (.discard, toAgree ⟨v⟩) : Option (DFrac × Agree (DiscreteVal (BitVec 64)))) • (frame.threads t).fsBase)
    cases hfa : (frame.threads t).fsBase with
    | none => rw [hfa] at h2; exact ⟨trivial, h2.2⟩
    | some p =>
      rcases p with ⟨dqf, agf⟩; rw [hfa] at h2
      exact ⟨Iris.ORA.Discrete.discrete_valid (DFrac.update_discard 0 (some dqf) h2.1.validN), h2.2⟩
  · obtain ⟨t0, ht0, htr⟩ := hrel.2.2.1 t (by simpa [fragFsBaseAt, fragAtTid, ht] using htne)
    exact ⟨t0, ht0, by simpa [fragFsBaseAt, fragAtTid, ht] using htr⟩

theorem gsBaseOwnAt_agree {Extra : ExtraGF} (g : GhostMtState) (tid : Tid) (v : BitVec 64) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ gsBaseOwnAt tid v) ⊢
      ⌜∃ ts, g.threads tid = some ts ∧ ts.gsBase = v⌝ := by
  refine (ownMtStateAuth_frag_agree g (fragGsBaseAt tid v)).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hne : (fragGsBaseAt tid v).threads tid ≠ {} := fun h => by
    have hg := congrArg X86ThreadCpuFrag.gsBase h; simp [fragGsBaseAt, fragAtTid] at hg
  obtain ⟨ts, hts, htr⟩ := hrel.2.2.1 tid hne
  exact ⟨ts, hts, by simpa [fragGsBaseAt, fragAtTid, ExclOptRel] using htr.2.2.1⟩

theorem gsBaseOwnAt_update {Extra : ExtraGF} (g : GhostMtState) (tid : Tid) (ts : ThreadState)
    (v v' : BitVec 64) (hts : g.threads tid = some ts)
    (hsig : (ts.sigPending &&& ~~~ts.sigMask) = 0#64 ∧ (ts.sigPending &&& ~~~SIGABRT_MASK) = 0#64) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ gsBaseOwnAt tid v) ⊢
      |==> iprop(ownMtStateAuth (g.setThread tid { ts with gsBase := v' }) ∗ gsBaseOwnAt tid v') :=
  lift_setThread_update g tid ts { ts with gsBase := v' }
    { gsBase := some (.excl ⟨v⟩) } { gsBase := some (.excl ⟨v'⟩) }
    hts (fun h => by cases congrArg X86ThreadCpuFrag.gsBase h) hsig fun fr htr => by
      have hfr := (AtomSep.exclOptRel_op_some_frame_none htr.2.2.1).1
      refine ⟨htr.1, htr.2.1, ?_, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2⟩
      change ExclOptRel _ ((some (.excl ⟨v'⟩) : Option (Excl (DiscreteVal (BitVec 64)))) • fr.gsBase)
      rw [hfr]; rfl

private theorem lift_linux_mem_write {Extra : ExtraGF} (g : GhostMtState) (m' : Memory)
    (lPre lPost : LinuxMemFrag) (hshPost : SharedLinuxOnly lPost)
    (hva' : X86UserVaMapped g.shared.mem → X86UserVaMapped m')
    (hupd : ∀ frame : LinuxMemFrag,
      LinuxMemRel x86VaSlotConfig g.shared.mem g.toLinuxOsState (lPre • frame) →
      LinuxMemRel x86VaSlotConfig m' g.toLinuxOsState (lPost • frame)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ownMtFrag (fragOfLinux lPre)) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := m' }) ∗
        ownMtFrag (fragOfLinux lPost)) := by
  refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hshFr : SharedLinuxOnly frame.linux :=
    ⟨option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.1),
     option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.2.1),
     option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.2.2)⟩
  have hshOut : SharedLinuxOnly (lPost • frame.linux) :=
    ⟨by change lPost.os.sigAltStack • frame.linux.os.sigAltStack = none; rw [hshPost.1, hshFr.1]; rfl,
     by change lPost.os.sigMask • frame.linux.os.sigMask = none; rw [hshPost.2.1, hshFr.2.1]; rfl,
     by change lPost.os.sigPending • frame.linux.os.sigPending = none; rw [hshPost.2.2, hshFr.2.2]; rfl⟩
  exact ⟨hva' hrel.1, hrel.2.1, fun t htne => hrel.2.2.1 t (by simpa [fragOfLinux] using htne),
    hshOut, hupd frame.linux hrel.2.2.2.2⟩

theorem ptsToBytes_nil {Extra : ExtraGF} (addr : BitVec 64) (dq : DFrac) :
    ptsToBytes (Extra := Extra) addr dq [] = (iprop(emp) : X86MtIPropFor Extra) := by
  have h : fragOfLinux (LinuxMemFrag.fragPtsTo addr dq []) = ({} : X86MtMachineFrag) := by
    apply X86MtMachineFrag.ext <;> rfl
  unfold ptsToBytes; rw [h]; exact ownMtFrag_unit

theorem ptsToBytes_append {Extra : ExtraGF} {addr : BitVec 64} {dq : DFrac}
    {bs1 bs2 : List (BitVec 8)} (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (bs1 ++ bs2) =
      iprop(ptsToBytes addr dq bs1 ∗ ptsToBytes (addr + BitVec.ofNat 64 bs1.length) dq bs2) := by
  unfold ptsToBytes; rw [← ownMtFrag_op]; congr 1
  exact X86MtMachineFrag.ext (funext fun _ => (UORA.unit_left_id).symm)
    (congrArg X86MachineFrag.linux (X86.World.fragPtsTo_append (addr := addr) (dq := dq) hlen))

theorem ptsToBytes_split_frac {Extra : ExtraGF} (addr : BitVec 64) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr (.own (q1 + q2)) bs =
      iprop(ptsToBytes addr (.own q1) bs ∗ ptsToBytes addr (.own q2) bs) := by
  unfold ptsToBytes; rw [← ownMtFrag_op]; congr 1
  exact X86MtMachineFrag.ext (funext fun _ => (UORA.unit_left_id).symm)
    (congrArg X86MachineFrag.linux (X86.World.fragPtsTo_add_frac addr q1 q2 bs))

theorem ptsToBytes_combine_frac {Extra : ExtraGF} (addr : BitVec 64) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    iprop(ptsToBytes (Extra := Extra) addr (.own q1) bs ∗ ptsToBytes addr (.own q2) bs) ⊢
      ptsToBytes addr (.own (q1 + q2)) bs := by rw [ptsToBytes_split_frac]

theorem ptsToBytes_read_agree {Extra : ExtraGF} (g : GhostMtState) (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsToBytes addr dq bs) ⊢
      ⌜g.shared.mem.canRead addr bs.length = true ∧ g.shared.mem.readBytes addr bs.length = bs⌝ :=
  (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel =>
    ⟨AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2, AtomSep.linuxMemRel_ptsTo_readBytes hrel.2.2.2.2⟩)

theorem ptsToBytes_agree {Extra : ExtraGF} {addr : BitVec 64} {dq1 dq2 : DFrac}
    {bs1 bs2 : List (BitVec 8)} (hlen : bs1.length = bs2.length) :
    iprop(ptsToBytes (Extra := Extra) addr dq1 bs1 ∗ ptsToBytes addr dq2 bs2) ⊢ ⌜bs1 = bs2⌝ := by
  unfold ptsToBytes; rw [← ownMtFrag_op]
  refine (ownMtFrag_valid _).trans (Iris.BI.pure_mono fun ⟨_, hrel⟩ => ?_)
  have h1 := AtomSep.linuxMemRel_ptsTo_readBytes (AtomSep.linuxMemRel_mono_left hrel.2.2.2.2)
  have h2 := AtomSep.linuxMemRel_ptsTo_readBytes (AtomSep.linuxMemRel_mono_right hrel.2.2.2.2)
  rw [← h1, hlen, h2]

theorem ptsToBytes_write_update {Extra : ExtraGF} (g : GhostMtState) (addr : BitVec 64)
    {oldBs newBs : List (BitVec 8)} (hlen : oldBs.length = newBs.length) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsToBytes addr (.own 1) oldBs) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := g.shared.mem.writeBytes addr newBs }) ∗
        ptsToBytes addr (.own 1) newBs) :=
  lift_linux_mem_write g (g.shared.mem.writeBytes addr newBs)
    (LinuxMemFrag.fragPtsTo addr (.own 1) oldBs) (LinuxMemFrag.fragPtsTo addr (.own 1) newBs)
    ⟨rfl, rfl, rfl⟩ (fun hva => AtomSep.LinuxMem.writeBytes_userVaMapped hva addr newBs)
    (fun _ hr => AtomSep.linuxMemRel_upd_ptsTo_writeBytes hlen hr)

theorem ptsTo8_split {Extra : ExtraGF} (addr : BitVec 64) (q1 q2 : Qp) (b : BitVec 8) :
    ptsTo8 (Extra := Extra) addr (.own (q1 + q2)) b = iprop(ptsTo8 addr (.own q1) b ∗ ptsTo8 addr (.own q2) b) :=
  ptsToBytes_split_frac addr q1 q2 [b]
theorem ptsTo8_combine {Extra : ExtraGF} (addr : BitVec 64) (q1 q2 : Qp) (b : BitVec 8) :
    iprop(ptsTo8 (Extra := Extra) addr (.own q1) b ∗ ptsTo8 addr (.own q2) b) ⊢ ptsTo8 addr (.own (q1 + q2)) b :=
  ptsToBytes_combine_frac addr q1 q2 [b]
theorem ptsTo8_agree {Extra : ExtraGF} (addr : BitVec 64) (dq1 dq2 : DFrac) (b1 b2 : BitVec 8) :
    iprop(ptsTo8 (Extra := Extra) addr dq1 b1 ∗ ptsTo8 addr dq2 b2) ⊢ ⌜b1 = b2⌝ :=
  (ptsToBytes_agree (addr := addr) (dq1 := dq1) (dq2 := dq2) (bs1 := [b1]) (bs2 := [b2]) rfl).trans
    (Iris.BI.pure_mono fun h => (List.cons.inj h).1)
theorem ptsTo8_read_agree {Extra : ExtraGF} (g : GhostMtState) (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsTo8 addr dq b) ⊢
      ⌜g.shared.mem.canRead addr 1 = true ∧ g.shared.mem.read8 addr = b⌝ := by
  refine (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => ?_)
  exact ⟨AtomSep.linuxMemRel_ptsTo_canRead hrel.2.2.2.2,
    by simpa using (AtomSep.linuxMemRel_ptsTo_bytes hrel.2.2.2.2 0 (by simp)).2.1⟩
theorem ptsTo8_write_update {Extra : ExtraGF} (g : GhostMtState) (addr : BitVec 64) (b b' : BitVec 8) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsTo8 addr (.own 1) b) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := g.shared.mem.writeBytes addr [b'] }) ∗
        ptsTo8 addr (.own 1) b') :=
  ptsToBytes_write_update g addr rfl

theorem ptsTo32_split {Extra : ExtraGF} (addr : BitVec 64) (q1 q2 : Qp) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr (.own (q1 + q2)) v = iprop(ptsTo32 addr (.own q1) v ∗ ptsTo32 addr (.own q2) v) :=
  ptsToBytes_split_frac addr q1 q2 (AsmCore.leBytes32 v)
theorem ptsTo32_combine {Extra : ExtraGF} (addr : BitVec 64) (q1 q2 : Qp) (v : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) addr (.own q1) v ∗ ptsTo32 addr (.own q2) v) ⊢ ptsTo32 addr (.own (q1 + q2)) v :=
  ptsToBytes_combine_frac addr q1 q2 (AsmCore.leBytes32 v)
theorem ptsTo32_read_agree {Extra : ExtraGF} (g : GhostMtState) (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsTo32 addr dq v) ⊢
      ⌜g.shared.mem.canRead addr 4 = true ∧ g.shared.mem.readBytes addr 4 = AsmCore.leBytes32 v⌝ :=
  ptsToBytes_read_agree g addr dq (AsmCore.leBytes32 v)
theorem ptsTo32_write_update {Extra : ExtraGF} (g : GhostMtState) (addr : BitVec 64) (v v' : BitVec 32) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsTo32 addr (.own 1) v) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := g.shared.mem.writeBytes addr (AsmCore.leBytes32 v') }) ∗
        ptsTo32 addr (.own 1) v') :=
  ptsToBytes_write_update g addr rfl

theorem ptsTo64_split {Extra : ExtraGF} (addr : BitVec 64) (q1 q2 : Qp) (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr (.own (q1 + q2)) v = iprop(ptsTo64 addr (.own q1) v ∗ ptsTo64 addr (.own q2) v) :=
  ptsToBytes_split_frac addr q1 q2 (AsmCore.leBytes64 v)
theorem ptsTo64_combine {Extra : ExtraGF} (addr : BitVec 64) (q1 q2 : Qp) (v : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) addr (.own q1) v ∗ ptsTo64 addr (.own q2) v) ⊢ ptsTo64 addr (.own (q1 + q2)) v :=
  ptsToBytes_combine_frac addr q1 q2 (AsmCore.leBytes64 v)
theorem ptsTo64_read_agree {Extra : ExtraGF} (g : GhostMtState) (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsTo64 addr dq v) ⊢
      ⌜g.shared.mem.canRead addr 8 = true ∧ g.shared.mem.readBytes addr 8 = AsmCore.leBytes64 v⌝ :=
  ptsToBytes_read_agree g addr dq (AsmCore.leBytes64 v)
theorem ptsTo64_write_update {Extra : ExtraGF} (g : GhostMtState) (addr : BitVec 64) (v v' : BitVec 64) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ ptsTo64 addr (.own 1) v) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := g.shared.mem.writeBytes addr (AsmCore.leBytes64 v') }) ∗
        ptsTo64 addr (.own 1) v') :=
  ptsToBytes_write_update g addr rfl

theorem codeBytes_nil {Extra : ExtraGF} (addr : BitVec 64) :
    codeBytes (Extra := Extra) addr [] = (iprop(emp) : X86MtIPropFor Extra) := by
  have h : fragOfLinux (LinuxMemFrag.fragCodeAt addr []) = ({} : X86MtMachineFrag) := by
    apply X86MtMachineFrag.ext <;> rfl
  unfold codeBytes; rw [h]; exact ownMtFrag_unit

theorem codeBytes_append {Extra : ExtraGF} {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    codeBytes (Extra := Extra) addr (bs1 ++ bs2) =
      iprop(codeBytes addr bs1 ∗ codeBytes (addr + BitVec.ofNat 64 bs1.length) bs2) := by
  unfold codeBytes; rw [← ownMtFrag_op]; congr 1
  exact X86MtMachineFrag.ext (funext fun _ => (UORA.unit_left_id).symm)
    (congrArg X86MachineFrag.linux (X86.World.fragCodeAt_append (addr := addr) hlen))

theorem stdinOwn_agree {Extra : ExtraGF} (g : GhostMtState) (rem : List (BitVec 8)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ stdinOwn rem) ⊢
      ⌜∃ pos : Nat, g.shared.fs.fds 0#64 = some (AtomSep.stdioStdinFd pos) ∧
        g.shared.fs.stdinPos = pos ∧ g.shared.fs.stdinQueue = [] ∧
        g.shared.fs.stdin.drop pos = rem⌝ :=
  (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => AtomSep.linuxMemRel_stdin_full hrel.2.2.2.2)

theorem stdinOwn_advance_update {Extra : ExtraGF} (g : GhostMtState)
    (rem rem' chunk : List (BitVec 8)) (pos' : Nat)
    (hdrop : g.shared.fs.stdin.drop pos' = rem') :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ stdinOwn rem) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with
            fs := (g.shared.fs.setStdinPos pos').setFd 0#64 (some (AtomSep.stdioStdinFd pos'))
            trace := g.shared.trace ++ TraceEvent.ofStdinBytes chunk }) ∗
        stdinOwn rem') := by
  refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hshFr : SharedLinuxOnly frame.linux :=
    ⟨option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.1),
     option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.2.1),
     option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.2.2)⟩
  have hshOut : SharedLinuxOnly (LinuxMemFrag.fragStdin rem' • frame.linux) :=
    ⟨by change none • frame.linux.os.sigAltStack = none; rw [hshFr.1]; rfl,
     by change none • frame.linux.os.sigMask = none; rw [hshFr.2.1]; rfl,
     by change none • frame.linux.os.sigPending = none; rw [hshFr.2.2]; rfl⟩
  exact ⟨hrel.1, hrel.2.1, fun t htne => hrel.2.2.1 t (by simpa [fragOfLinux] using htne),
    hshOut, AtomSep.linuxMemRel_upd_stdin_pos (chunk := chunk) hdrop hrel.2.2.2.2⟩

theorem stdoutOwn_agree {Extra : ExtraGF} (g : GhostMtState) (bs : List (BitVec 8)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ stdoutOwn bs) ⊢
      ⌜AsmCore.Process.ProcessOutcome.traceStreamBytes .stdout g.shared.trace = bs⌝ :=
  (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => AtomSep.linuxMemRel_stdout_eq hrel.2.2.2.2)

theorem stderrOwn_agree {Extra : ExtraGF} (g : GhostMtState) (bs : List (BitVec 8)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ stderrOwn bs) ⊢
      ⌜AsmCore.Process.ProcessOutcome.traceStreamBytes .stderr g.shared.trace = bs⌝ :=
  (ownMtStateAuth_frag_agree g _).trans (Iris.BI.pure_mono fun hrel => AtomSep.linuxMemRel_stderr_eq hrel.2.2.2.2)

theorem stdoutOwn_append_update {Extra : ExtraGF} (g : GhostMtState) (outBs bs : List (BitVec 8)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ stdoutOwn outBs) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with
            trace := g.shared.trace ++ TraceEvent.ofBytes .stdout bs }) ∗
        stdoutOwn (outBs ++ bs)) := by
  refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hshFr : SharedLinuxOnly frame.linux :=
    ⟨option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.1),
     option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.2.1),
     option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.2.2)⟩
  have hshOut : SharedLinuxOnly (LinuxMemFrag.fragStdout (outBs ++ bs) • frame.linux) :=
    ⟨by change none • frame.linux.os.sigAltStack = none; rw [hshFr.1]; rfl,
     by change none • frame.linux.os.sigMask = none; rw [hshFr.2.1]; rfl,
     by change none • frame.linux.os.sigPending = none; rw [hshFr.2.2]; rfl⟩
  exact ⟨hrel.1, hrel.2.1, fun t htne => hrel.2.2.1 t (by simpa [fragOfLinux] using htne),
    hshOut, AtomSep.linuxMemRel_upd_stdout_append hrel.2.2.2.2⟩

theorem stderrOwn_append_update {Extra : ExtraGF} (g : GhostMtState) (errBs bs : List (BitVec 8)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ stderrOwn errBs) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with
            trace := g.shared.trace ++ TraceEvent.ofBytes .stderr bs }) ∗
        stderrOwn (errBs ++ bs)) := by
  refine ownMtStateAuth_frag_update fun frame hrel => ?_
  have hshFr : SharedLinuxOnly frame.linux :=
    ⟨option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.1),
     option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.2.1),
     option_op_eq_none_left (by rw [ORA.comm]; exact hrel.2.2.2.1.2.2)⟩
  have hshOut : SharedLinuxOnly (LinuxMemFrag.fragStderr (errBs ++ bs) • frame.linux) :=
    ⟨by change none • frame.linux.os.sigAltStack = none; rw [hshFr.1]; rfl,
     by change none • frame.linux.os.sigMask = none; rw [hshFr.2.1]; rfl,
     by change none • frame.linux.os.sigPending = none; rw [hshFr.2.2]; rfl⟩
  exact ⟨hrel.1, hrel.2.1, fun t htne => hrel.2.2.1 t (by simpa [fragOfLinux] using htne),
    hshOut, AtomSep.linuxMemRel_upd_stderr_append hrel.2.2.2.2⟩

theorem memPool_false {Extra : ExtraGF} (m : X86.Memory) :
    memPool (Extra := Extra) m (fun _ => false) = (iprop(emp) : X86MtIPropFor Extra) := by
  have h : fragMemPool m (fun _ => false) = ({} : X86MtMachineFrag) := by
    apply X86MtMachineFrag.ext <;> rfl
  unfold memPool; rw [h]; exact ownMtFrag_unit

theorem memPool_carve {Extra : ExtraGF} (m : X86.Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPool (Extra := Extra) m dom =
      iprop(memPool m sub ∗ memPool m (fun a => dom a && !sub a)) := by
  unfold memPool; rw [← ownMtFrag_op]; congr 1
  exact X86MtMachineFrag.ext (funext fun _ => (UORA.unit_left_id).symm)
    (congrArg X86MachineFrag.linux (X86.World.fragMemPool_carve m hsub))

end X86.Concurrent
