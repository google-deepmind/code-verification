/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.FastExec
public import ProofLib.Arm64.FastExec.Runner
public import ProofLib.Arm64.FastExec.Chunked
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec

/-!
# Direct-ELF Descriptor Adapter & Partial Checkpoint Runners (`ElfFullSpecDirect`)

Compact `libsignal-cli` adapter over `ProofLib.Arm64.FastExec.{Runner,Chunked}`:
- `ElfFullSpecPlaced`: carries the pre-validated `FastElfCore.FastElfDesc`, raw ELF bytes, and
  static low-address ceiling (`staticLoEnd := 0x40000000`), replacing the legacy 16-shard
  `BinTree Line64` layout.
- `ElfFullValidElf`: ties `ElfFullSpecPlaced` to `(addrs, elf)` via `ElfImage.parse` and
  `FastElfCore.fastCheckElfDescFor`.
- Computable `initPartialStateForElf`, chunk runners (`runPartialChunkLHS`, `runPartialExactLHS`,
  `runPartialChunkRHS`), terminal checkers (`checkPartialFinalExited*`, `checkPartialFinalAborted*`),
  composable reachability (`ElfPartialReachable`, `ElfPartialReachableGuarded`), and turnkey
  `cliRunElf` soundness theorems.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect

public section

set_option autoImplicit false

open Arm64 (Effect Program State)
open Arm64.Process (ElfImage MonStepReachesTrace ProcessInputs)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome OutcomeMatchesProcess cliProcessInputs cliRunElf filesOf)
open ProofLib.Core.FastExec (
  FastMem FastRegion initElfStackFastMem initElfStackFastMem_noLazyFree
  initElfStackFastMem_permSound initElfStackFastMem_toMem_of_lookup
)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState FastOutcomeAgrees GuardedStaticMapped PartialReachable PartialReachableGuarded
  checkPartialAbortedNonEmptyStdout fastRunChunkPartial fastRunChunkPartial_mon_sound
  fastRunExactPartial fastRunExactPartial_mon_sound initElfPartialState
  initElfPartialStateFromRegs initElfPartialState_exclMon initElfPartialState_exists_loadState
  initElfPartialState_guardedStatic initElfPartialState_guardedStaticMapped isTerminatedStatus
  monStepReachesTrace_bind tryForkCbzPartial tryForkCbzPartial_stepReaches
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  CliTerminatesWith checkCliPartialAborted checkCliPartialAborted_sound
  checkCliPartialExited checkCliPartialExited_sound checkCliPartialExited0
  cliRunElf_of_monStepReachesTrace_cliTerminatesWith cliRunElf_of_partialReachable_aborted
  cliRunElf_of_partialReachable_exited cliRunElf_of_partialReachable_exited0
  exists_terminatedOutcome_of_agrees
)

/-! ## 1. ELF Descriptor Bundle & Validity Predicate -/

/-- Descriptor-based ELF bundle for direct-ELF (`Program.pureMem`) partial execution.
`baseSegs` carries pre-built lazy 4 KiB `FastRegion` trees verified against `elfBytes` once at
parse time so per-chunk `initPartialStateForElf` never unpacks `elfBytes` in kernel WHNF. -/
structure ElfFullSpecPlaced where
  desc        : FastElfCore.FastElfDesc
  elfBytes    : List (BitVec 8)
  baseSegs    : List FastRegion
  staticLoEnd : Nat := 0x40000000

/-- Validity invariant tying `fs : ElfFullSpecPlaced` to `(addrs, elf)` via `ElfImage.parse`,
`FastElfCore.fastCheckElfDescFor`, and exact cell-level `FastRegion.lookup` agreement for
`fs.baseSegs`. -/
@[expose] def ElfFullValidElf (_addrs : CliElfAddrs) (elf : ElfImage)
    (fs : ElfFullSpecPlaced) : Prop :=
  ElfImage.parse fs.elfBytes = .ok elf ∧
  FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg fs.elfBytes fs.desc = true ∧
  (∀ a : BitVec 64, FastRegion.lookup fs.baseSegs a = AsmCore.Snapshot.loadCellAt elf.segments a)

theorem elfFullValidElf_of_desc_ok {addrs : CliElfAddrs} {elf : ElfImage}
    {fs : ElfFullSpecPlaced}
    (hparse : ElfImage.parse fs.elfBytes = .ok elf)
    (hdesc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg fs.elfBytes fs.desc = true)
    (hlookup : ∀ a : BitVec 64,
      FastRegion.lookup fs.baseSegs a = AsmCore.Snapshot.loadCellAt elf.segments a) :
    ElfFullValidElf addrs elf fs :=
  ⟨hparse, hdesc, hlookup⟩

/-! ## 2. Computable Initializer & Partial Checkpoint Runners -/

/-- Partial checkpoint transformer mapping the initial `Arm64PartialFastState` to a checkpoint. -/
abbrev MkPartialCkpt : Type :=
  Arm64PartialFastState → Arm64PartialFastState

/-- Initial partial checkpoint (identity on `ps0`). -/
@[expose] def partialCkptInit : MkPartialCkpt :=
  fun ps0 => ps0

/-- Computably initialize an `Arm64PartialFastState` from `fs : ElfFullSpecPlaced` and `pinputs`
using the pre-built `fs.baseSegs` without unpacking `fs.elfBytes`. -/
@[expose] def initPartialStateForElf (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) :
    Option Arm64PartialFastState :=
  initElfPartialStateFromRegs fs.desc fs.baseSegs pinputs fs.staticLoEnd

private theorem initElfPartialStateFromRegs_replace_baseSegs
    {desc : FastElfCore.FastElfDesc} {baseSegs₁ baseSegs₂ : List FastRegion}
    {inputs : ProcessInputs} {staticLoEnd : Nat} {ps₁ : Arm64PartialFastState}
    (hinit : initElfPartialStateFromRegs desc baseSegs₁ inputs staticLoEnd = some ps₁) :
    ∃ (ps₂ : Arm64PartialFastState) (stackRegion : AsmCore.Snapshot.Region),
      initElfPartialStateFromRegs desc baseSegs₂ inputs staticLoEnd = some ps₂ ∧
      let stackBase := BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize)
      ps₁.fs.mem = initElfStackFastMem baseSegs₁ stackRegion stackBase inputs.init.stackSize ∧
      ps₂.fs.mem = initElfStackFastMem baseSegs₂ stackRegion stackBase inputs.init.stackSize ∧
      ps₁ = { ps₂ with fs := { ps₂.fs with mem := ps₁.fs.mem } } := by
  unfold initElfPartialStateFromRegs at hinit ⊢
  dsimp only at hinit ⊢
  split at hinit
  · cases hinit
  · next hc1 =>
    simp only [hc1]
    split at hinit
    · cases hinit
    · next hc2 =>
      simp only [hc2]
      cases hb : AsmCore.Process.buildInitialStackFor Arm64.Process.arm64ElfCfg desc.shellImg inputs with
      | error _ => rw [hb] at hinit; cases hinit
      | ok pair =>
        rcases pair with ⟨sp, stackRegion⟩
        rw [hb] at hinit
        dsimp only at hinit ⊢
        split at hinit
        · cases hinit
        · next hc3 =>
          simp only [hc3, Option.some.injEq] at hinit ⊢
          subst hinit
          refine ⟨_, stackRegion, rfl, rfl, rfl, rfl⟩

private theorem agrees_of_mem_toMem_eq
    {ρ : Nat → BitVec 64} {ps₂ : Arm64PartialFastState} {mem₁ : FastMem} {s : State}
    (hag₂ : ps₂.Agrees ρ s)
    (htoMem : mem₁.toMem = ps₂.fs.mem.toMem)
    (hps₁ : mem₁.PermSound)
    (hnl₁ : mem₁.NoLazyFree) :
    ({ ps₂ with fs := { ps₂.fs with mem := mem₁ } } : Arm64PartialFastState).Agrees ρ s := by
  have hlook : ∀ a, mem₁.lookup a = ps₂.fs.mem.lookup a := fun a =>
    congrArg (fun m : AsmCore.Memory => m.cells a) htoMem
  have hperm : ∀ a, mem₁.perm a = ps₂.fs.mem.perm a := fun a => by
    unfold FastMem.perm; rw [hlook a]
  have hvm : ∀ a, mem₁.vmMeta a = ps₂.fs.mem.vmMeta a := fun a => by
    unfold FastMem.vmMeta; rw [hlook a]
  have hread : ∀ a, mem₁.read8 a = ps₂.fs.mem.read8 a := fun a => by
    unfold FastMem.read8; rw [hlook a]
  exact {
    status            := hag₂.status
    pc                := hag₂.pc
    sp                := hag₂.sp
    tpidrEl0          := hag₂.tpidrEl0
    dit               := hag₂.dit
    exclFails         := hag₂.exclFails
    pstate            := hag₂.pstate
    fpsr              := hag₂.fpsr
    fpcr              := hag₂.fpcr
    gprs              := hag₂.gprs
    vregs             := hag₂.vregs
    fs                := hag₂.fs
    brkStart          := hag₂.brkStart
    brk               := hag₂.brk
    physMemAvail      := hag₂.physMemAvail
    trace             := hag₂.trace
    sigActions        := hag₂.sigActions
    sigAltStack       := hag₂.sigAltStack
    sigMask           := hag₂.sigMask
    sigPending        := hag₂.sigPending
    sigInv            := hag₂.sigInv
    userVa            := hag₂.userVa
    exclMonArch       := hag₂.exclMonArch
    exclMonIdsLt      := hag₂.exclMonIdsLt
    cpuFeat           := hag₂.cpuFeat
    cpuExact          := hag₂.cpuExact
    pendingMovprfx    := hag₂.pendingMovprfx
    mmapsWf           := hag₂.mmapsWf
    placementOk       := hag₂.placementOk
    mmapIdsLt         := hag₂.mmapIdsLt
    nextMmapIdLe      := hag₂.nextMmapIdLe
    gprTagsIdsLt      := hag₂.gprTagsIdsLt
    vregTagsIdsLt     := hag₂.vregTagsIdsLt
    memTagsIdsLt      := hag₂.memTagsIdsLt
    staticMem         := fun a ha hnot => by
      simpa only [hperm a, hvm a, hread a] using hag₂.staticMem a ha hnot
    mmapMem           := fun r hr hact off hoff => by
      simpa only [hperm, hvm, hread] using hag₂.mmapMem r hr hact off hoff
    relDisjointStatic := fun r hr hact off hoff => by
      simpa only [hperm] using hag₂.relDisjointStatic r hr hact off hoff
    shadowMapped      := fun r hr hact off hoff => by
      simpa only [hperm] using hag₂.shadowMapped r hr hact off hoff
    gapUnmapped       := hag₂.gapUnmapped
    shadowGapUnmapped := fun a h1 h2 => by
      simpa only [hperm] using hag₂.shadowGapUnmapped a h1 h2
    shadowFresh       := fun a h1 => by
      simpa only [hperm] using hag₂.shadowFresh a h1
    permSound         := hps₁
    noLazyFree        := hnl₁
    decCacheInv       := hag₂.decCacheInv
    brkBounds         := hag₂.brkBounds
    icacheSynced      := hag₂.icacheSynced
    noStackBelowHi    := hag₂.noStackBelowHi
  }

theorem initPartialStateForElf_exclMon
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {ps0 : Arm64PartialFastState}
    (hinit : initPartialStateForElf fs pinputs = some ps0) :
    ps0.exclMon = false := by
  obtain ⟨ps0', _, hinit', _, _, heq⟩ :=
    initElfPartialStateFromRegs_replace_baseSegs
      (baseSegs₂ := fs.desc.toFastRegions fs.elfBytes) hinit
  have hinit_orig : initElfPartialState fs.desc fs.elfBytes pinputs fs.staticLoEnd = some ps0' := by
    unfold initElfPartialState
    rw [ProofLib.Core.FastExec.forceFastRegions_eq]
    exact hinit'
  have hexcl' : ps0'.exclMon = false := initElfPartialState_exclMon hinit_orig
  exact (congrArg Arm64PartialFastState.exclMon heq).trans hexcl'

theorem initPartialStateForElf_sound
    {addrs : CliElfAddrs} {elf : ElfImage} {fs : ElfFullSpecPlaced}
    {pinputs : ProcessInputs} {cpu : Arm64.CpuProfile} {ps0 : Arm64PartialFastState}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs pinputs = some ps0)
    (hauxv : cpu.AuxvConsistent pinputs.init.auxv := by first | assumption | decide) :
    ∃ s0 : State,
      elf.loadState pinputs cpu = .ok s0 ∧
      ps0.Agrees (fun _ => 0#64) s0 ∧
      ps0.guardedStatic = [] ∧
      GuardedStaticMapped ps0 := by
  obtain ⟨ps0', stackRegion, hinit', hmem₁, hmem₂, heq⟩ :=
    initElfPartialStateFromRegs_replace_baseSegs
      (baseSegs₂ := fs.desc.toFastRegions fs.elfBytes) hinit
  have hinit_orig : initElfPartialState fs.desc fs.elfBytes pinputs fs.staticLoEnd = some ps0' := by
    unfold initElfPartialState
    rw [ProofLib.Core.FastExec.forceFastRegions_eq]
    exact hinit'
  obtain ⟨s0, hload, hag0'⟩ := initElfPartialState_exists_loadState hv.2.1 hv.1 hinit_orig hauxv
  have htoMem : ps0.fs.mem.toMem = ps0'.fs.mem.toMem := by
    rw [hmem₁, hmem₂,
      initElfStackFastMem_toMem_of_lookup fs.baseSegs elf.segments hv.2.2,
      initElfStackFastMem_toMem_of_lookup (fs.desc.toFastRegions fs.elfBytes) elf.segments
        (fs.desc.lookup_toFastRegions_eq_parseFor hv.2.1 hv.1)]
  have hps : ps0.fs.mem.PermSound := by rw [hmem₁]; exact initElfStackFastMem_permSound _ _ _ _
  have hnl : ps0.fs.mem.NoLazyFree := by rw [hmem₁]; exact initElfStackFastMem_noLazyFree _ _ _ _
  have hag0 : ps0.Agrees (fun _ => 0#64) s0 := by
    rw [heq]
    exact agrees_of_mem_toMem_eq hag0' htoMem hps hnl
  have hgs' : ps0'.guardedStatic = [] := initElfPartialState_guardedStatic hinit_orig
  have hgs : ps0.guardedStatic = [] :=
    (congrArg Arm64PartialFastState.guardedStatic heq).trans hgs'
  have hgm : GuardedStaticMapped ps0 := by
    intro p hp; rw [hgs] at hp; cases hp
  exact ⟨s0, hload, hag0, hgs, hgm⟩

/-- `ElfImage.loadState` computes the exact same initial memory regardless of `CpuProfile`. -/
theorem loadState_mem_eq_any_cpu
    {elf : ElfImage} {pinputs : ProcessInputs} {cpu1 cpu2 : Arm64.CpuProfile} {s1 : State}
    (hload1 : elf.loadState pinputs cpu1 = .ok s1) :
    ∃ s2 : State, elf.loadState pinputs cpu2 = .ok s2 ∧ s2.mem = s1.mem := by
  unfold Arm64.Process.ElfImage.loadState at hload1 ⊢
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hload1 ⊢
  cases hst : Arm64.Process.buildInitialStack elf pinputs with
  | error e =>
    rw [hst] at hload1
    split_ifs at hload1
  | ok p =>
    rw [hst] at hload1
    dsimp only at hload1 ⊢
    split_ifs at hload1 ⊢
    all_goals (injection hload1 with hs1; subst hs1; exact ⟨_, rfl, rfl⟩)

/-- Run a `2 ^ k`-step partial chunk from checkpoint `src` (clearing `decCache`). -/
@[expose] def runPartialChunkLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => fastRunChunkPartial k (src ps0)

/-- Run an exact `n`-step partial chunk (via binary doubling) from checkpoint `src`
(clearing `decCache`). -/
@[expose] def runPartialExactLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => fastRunExactPartial n (src ps0)

/-- Expected post-chunk checkpoint `dst` wrapped in `Option` for `rfl_kernel` matching. -/
@[expose] def runPartialChunkRHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => some (dst ps0)

/-- LHS of an explicit `cbz`/`cbnz` branch-fork equality check on checkpoint `src`. -/
@[expose] def runPartialForkLHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (src : MkPartialCkpt) : Option (Arm64PartialFastState × Arm64PartialFastState) :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => tryForkCbzPartial (src ps0)

/-- Expected post-fork checkpoints `(dst0, dst1)` wrapped in `Option` for `rfl_kernel` matching. -/
@[expose] def runPartialForkRHS (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst0 dst1 : MkPartialCkpt) : Option (Arm64PartialFastState × Arm64PartialFastState) :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => some (dst0 ps0, dst1 ps0)

/-! ## 3. Terminal Final-Chunk Checkers (Power-of-Two & Exact) -/

/-- Run a final `2 ^ k`-step partial chunk and check `.Exited code` with exact `stdout`, empty
`stderr`, and regular files matching `outFiles`. -/
@[expose] def checkPartialFinalExited (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial k (src ps0) with
    | none => false
    | some psf => checkCliPartialExited psf code outStdout outFiles

/-- Run a final `2 ^ k`-step partial chunk and check `.Exited 0#64` outcome. -/
@[expose] def checkPartialFinalExited0 (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  checkPartialFinalExited fs pinputs k src 0#64 outStdout outFiles

/-- Run a final `2 ^ k`-step partial chunk and check `SIGABRT` panic outcome (empty `stdout` and
`stderr ∈ cliAbortStderrBanners`). -/
@[expose] def checkPartialFinalAborted (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (k : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial k (src ps0) with
    | none => false
    | some psf => checkCliPartialAborted psf

/-- Run a final `2 ^ k`-step partial chunk and check `SIGABRT` with non-empty `stdout`. -/
@[expose] def checkPartialFinalAbortedNonEmptyStdout (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (k : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunChunkPartial k (src ps0) with
    | none => false
    | some psf => checkPartialAbortedNonEmptyStdout psf

/-- Run a final `n`-step partial chunk and check `.Exited code` outcome. -/
@[expose] def checkPartialFinalExactExited (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial n (src ps0) with
    | none => false
    | some psf => checkCliPartialExited psf code outStdout outFiles

/-- Run a final `n`-step partial chunk and check `.Exited 0#64` outcome. -/
@[expose] def checkPartialFinalExactExited0 (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  checkPartialFinalExactExited fs pinputs n src 0#64 outStdout outFiles

/-- Run a final `n`-step partial chunk and check `SIGABRT` panic outcome. -/
@[expose] def checkPartialFinalExactAborted (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (n : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial n (src ps0) with
    | none => false
    | some psf => checkCliPartialAborted psf

/-- Run a final `n`-step partial chunk and check `SIGABRT` with non-empty `stdout`. -/
@[expose] def checkPartialFinalExactAbortedNonEmptyStdout (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (n : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 =>
    match fastRunExactPartial n (src ps0) with
    | none => false
    | some psf => checkPartialAbortedNonEmptyStdout psf

/-! ## 4. Composable Reachability & Turnkey `cliRunElf` Bridges -/

/-- Composable multi-chunk `PartialReachable` predicate from `initPartialStateForElf` to `dst`. -/
@[expose] def ElfPartialReachable (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkPartialCkpt) : Prop :=
  ∀ ps0, initPartialStateForElf fs pinputs = some ps0 → PartialReachable ps0 (dst ps0)

/-- Guarded-static-preserving multi-chunk reachability predicate for Hoare-hook chains. -/
@[expose] def ElfPartialReachableGuarded (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (dst : MkPartialCkpt) : Prop :=
  ∀ ps0, initPartialStateForElf fs pinputs = some ps0 → PartialReachableGuarded ps0 (dst ps0)

theorem ElfPartialReachable.init {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfPartialReachable fs pinputs partialCkptInit :=
  fun ps0 _ => PartialReachable.refl ps0

theorem ElfPartialReachable.step_chunk {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfPartialReachable fs pinputs src)
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialReachable fs pinputs dst := by
  intro ps0 hinit
  unfold runPartialChunkLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (PartialReachable.of_fastRunChunkPartial hchunk)

theorem ElfPartialReachable.step_exact {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfPartialReachable fs pinputs src)
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialReachable fs pinputs dst := by
  intro ps0 hinit
  unfold runPartialExactLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (PartialReachable.of_fastRunExactPartial hchunk)

theorem ElfPartialReachableGuarded.init {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfPartialReachableGuarded fs pinputs partialCkptInit :=
  fun ps0 _ => PartialReachableGuarded.refl ps0

theorem ElfPartialReachableGuarded.step_chunk {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfPartialReachableGuarded fs pinputs src)
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialReachableGuarded fs pinputs dst := by
  intro ps0 hinit
  unfold runPartialChunkLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (PartialReachableGuarded.of_fastRunChunkPartial hchunk)

theorem ElfPartialReachableGuarded.step_exact {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfPartialReachableGuarded fs pinputs src)
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst) :
    ElfPartialReachableGuarded fs pinputs dst := by
  intro ps0 hinit
  unfold runPartialExactLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (PartialReachableGuarded.of_fastRunExactPartial hchunk)

theorem ElfPartialReachableGuarded.toPartialReachable {fs : ElfFullSpecPlaced}
    {pinputs : ProcessInputs} {dst : MkPartialCkpt}
    (h : ElfPartialReachableGuarded fs pinputs dst) :
    ElfPartialReachable fs pinputs dst :=
  fun ps0 hinit => (h ps0 hinit).toPartialReachable

theorem cliRunElf_of_partialReachable_exited_valid
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced} {realInp : Inputs}
    {ps0 psFinal : Arm64PartialFastState} {code : BitVec 64}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs (cliProcessInputs realInp) = some ps0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialExited psFinal code outStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited (code.toNat % 256) outStdout (filesOf outFiles)) :=
  cliRunElf_of_partialReachable_exited
    (fun _ _ hauxv =>
      let ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit hauxv
      ⟨s0, hload, hag0⟩)
    (initPartialStateForElf_exclMon hinit) hreach hchk

theorem cliRunElf_of_partialReachable_exited0_valid
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced} {realInp : Inputs}
    {ps0 psFinal : Arm64PartialFastState}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs (cliProcessInputs realInp) = some ps0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialExited0 psFinal outStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 outStdout (filesOf outFiles)) :=
  cliRunElf_of_partialReachable_exited_valid hv hinit hreach hchk

theorem cliRunElf_of_partialReachable_aborted_valid
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced} {realInp : Inputs}
    {ps0 psFinal : Arm64PartialFastState}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initPartialStateForElf fs (cliProcessInputs realInp) = some ps0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialAborted psFinal = true) :
    cliRunElf elf addrs realInp = some .aborted :=
  cliRunElf_of_partialReachable_aborted
    (fun _ _ hauxv =>
      let ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit hauxv
      ⟨s0, hload, hag0⟩)
    (initPartialStateForElf_exclMon hinit) hreach hchk

theorem cliRunElf_of_partialFinalExited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {exitCode : Nat} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExited fs fastInp k src code fastStdout outFiles = true)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp =
      some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hinp hstd hcode
  unfold checkPartialFinalExited at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunChunkPartial k (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact cliRunElf_of_partialReachable_exited_valid hv hinit
        ((hreach ps0 hinit).trans (PartialReachable.of_fastRunChunkPartial hrun)) hok

theorem cliRunElf_of_partialFinalExited0
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalExited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalAborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalAborted fs fastInp k src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  unfold checkPartialFinalAborted at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunChunkPartial k (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact cliRunElf_of_partialReachable_aborted_valid hv hinit
        ((hreach ps0 hinit).trans (PartialReachable.of_fastRunChunkPartial hrun)) hok

theorem cliRunElf_of_partialFinalExactExited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {exitCode : Nat} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExactExited fs fastInp n src code fastStdout outFiles = true)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp =
      some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hinp hstd hcode
  unfold checkPartialFinalExactExited at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunExactPartial n (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact cliRunElf_of_partialReachable_exited_valid hv hinit
        ((hreach ps0 hinit).trans (PartialReachable.of_fastRunExactPartial hrun)) hok

theorem cliRunElf_of_partialFinalExactExited0
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExactExited0 fs fastInp n src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_partialFinalExactExited hv hinp hstd hreach hok

theorem cliRunElf_of_partialFinalExactAborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfPartialReachable fs fastInp src)
    (hok : checkPartialFinalExactAborted fs fastInp n src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  unfold checkPartialFinalExactAborted at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunExactPartial n (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact cliRunElf_of_partialReachable_aborted_valid hv hinit
        ((hreach ps0 hinit).trans (PartialReachable.of_fastRunExactPartial hrun)) hok

/-! ## 5. Branching `ElfPartialEndsWith` Trees & Explicit `cbz` Fork Soundness -/

private theorem fetchMem_of_static_exec_local {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : State} {addr : BitVec 64}
    (hag : ps.Agrees ρ s)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hconc : ps.memTags.isRangeAllConc addr 4 = true)
    (hex : ps.fs.mem.toMem.canExec addr 4 = true) :
    s.mem.canExec addr 4 = true ∧
    s.mem.read32 addr = ps.fs.mem.toMem.read32 addr := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hex4 := ProofLib.Arm64.FastExec.DecCache.allPerm_four_iff.mp hex
  have hconc4 := ProofLib.Core.FastExec.PartialMemTags.isRangeAllConc_sound hconc
  have hbyte : ∀ j < 4,
      s.mem.perm (addr + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.perm (addr + BitVec.ofNat 64 j) ∧
      s.mem.read8 (addr + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.read8 (addr + BitVec.ofNat 64 j) := by
    intro j hj
    have hj_lt : (addr + BitVec.ofNat 64 j).toNat < Arm64.USER_VA_LIMIT := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hxj : (ps.fs.mem.perm (addr + BitVec.ofNat 64 j)).x = true := by
      rw [ProofLib.Core.FastExec.FastMem.perm_eq]; exact hex4 j hj
    have hmapj : (ps.fs.mem.perm (addr + BitVec.ofNat 64 j)).mapped = true := by
      cases hp : ps.fs.mem.perm (addr + BitVec.ofNat 64 j) with
      | none => rw [hp] at hxj; cases hxj
      | some _ => rfl
    have hno : ∀ r ∈ ps.mmaps, ¬ ProofLib.Core.FastExec.InActiveMmap ρ r (addr + BitVec.ofNat 64 j) := by
      intro r hr ⟨hact, hlo, hhi⟩
      have hlim_r : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT := (hag.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
      have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
      let off := (addr + BitVec.ofNat 64 j).toNat - (ρ r.id).toNat
      have hoff : off < r.len := by omega
      have ha_eq : ρ r.id + BitVec.ofNat 64 off = addr + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hnone := hag.relDisjointStatic r hr hact off hoff
      rw [ha_eq] at hnone; rw [hnone] at hmapj; cases hmapj
    obtain ⟨hperm, _, hread⟩ := hag.staticMem (addr + BitVec.ofNat 64 j) hj_lt hno
    have htag := hconc4 j hj
    have hb := hread hmapj
    rw [htag] at hb
    exact ⟨hperm.trans (ProofLib.Core.FastExec.FastMem.perm_eq ps.fs.mem _),
      hb.trans (ProofLib.Core.FastExec.FastMem.read8_eq ps.fs.mem _)⟩
  refine ⟨ProofLib.Arm64.FastExec.DecCache.allPerm_four_iff.mpr
    (fun j hj => by rw [(hbyte j hj).1]; exact hex4 j hj), ?_⟩
  unfold AsmCore.Mem.read32
  rw [(hbyte 0 (by omega)).2, (hbyte 1 (by omega)).2,
      (hbyte 2 (by omega)).2, (hbyte 3 (by omega)).2]

private theorem fetchDiamondInstr?_sound_local {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : State} {addr : BitVec 64} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hmod : addr.toNat % 4 = 0)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hfetch : ProofLib.Arm64.FastExec.fetchDiamondInstr? ps addr = some inst) :
    Program.pureMem.fetchMem s.mem addr = some inst := by
  unfold ProofLib.Arm64.FastExec.fetchDiamondInstr? at hfetch
  cases hget : ps.fs.decCache.get? addr with
  | some cached =>
    rw [hget] at hfetch; injection hfetch with hinst; subst hinst
    exact ProofLib.Arm64.FastExec.DecCache.fetchMem_of_get? hag.decCacheInv hget Program.pureMem
  | none =>
    rw [hget] at hfetch; dsimp only at hfetch
    by_cases hconc : ps.memTags.isRangeAllConc addr 4 = true
    · simp only [hconc, ↓reduceIte] at hfetch
      cases hfr : ps.fs.mem.fastRead32Exec? addr with
      | some w =>
        rw [hfr] at hfetch; dsimp only at hfetch
        obtain ⟨hex, _, hw_eq⟩ := ProofLib.Core.FastExec.FastMem.fastRead32Exec?_eq_some hag.permSound hfr
        obtain ⟨hcanExec_s, hread32_s⟩ := fetchMem_of_static_exec_local hag hlim hconc hex
        unfold Arm64.CpuProgram.fetchMem
        simp [hmod, hcanExec_s, hread32_s, ← hw_eq, hfetch]
      | none =>
        rw [hfr] at hfetch; dsimp only at hfetch
        by_cases hce : ps.fs.mem.fastCanExec addr 4 = true
        · simp only [hce, ↓reduceIte] at hfetch
          have hex : ps.fs.mem.toMem.canExec addr 4 = true := by
            rwa [ProofLib.Core.FastExec.FastMem.fastCanExec_eq hag.permSound] at hce
          obtain ⟨hcanExec_s, hread32_s⟩ := fetchMem_of_static_exec_local hag hlim hconc hex
          unfold Arm64.CpuProgram.fetchMem
          simp [hmod, hcanExec_s, hread32_s, ← ProofLib.Core.FastExec.FastMem.read32_eq, hfetch]
        · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hfetch; cases hfetch
    · simp only [hconc, Bool.false_eq_true, ↓reduceIte] at hfetch; cases hfetch

/-- Monitored guarded branch-splitting soundness for `tryForkCbzPartial` under `Program.pureMem`. -/
theorem tryForkCbzPartial_guarded_mon_sound {ρ : Nat → BitVec 64}
    {ps ps0 ps1 : Arm64PartialFastState} {mon : Bool} {s : State} {tr : List Effect}
    {Q : Bool → State → List Effect → Prop}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hfork : tryForkCbzPartial ps = some (ps0, ps1))
    (h0 : ∀ s' tr', ps0.Agrees ρ s' → (ps0.exclMon = true → mon = true) → s'.mem = s.mem →
      s.mem.KeepsFrozen s'.mem →
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps0 ∧ ProofLib.Arm64.FastExec.GuardedPreserved ps.guardedStatic s.mem s'.mem) →
      MonStepReachesTrace Program.pureMem Q mon s' tr')
    (h1 : ∀ s' tr', ps1.Agrees ρ s' → (ps1.exclMon = true → mon = true) → s'.mem = s.mem →
      s.mem.KeepsFrozen s'.mem →
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps1 ∧ ProofLib.Arm64.FastExec.GuardedPreserved ps.guardedStatic s.mem s'.mem) →
      MonStepReachesTrace Program.pureMem Q mon s' tr') :
    MonStepReachesTrace Program.pureMem Q mon s tr := by
  unfold tryForkCbzPartial at hfork
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at hfork; dsimp only [ProofLib.Arm64.FastExec.tryForkCbzPartialStatus] at hfork
    by_cases hpc : ((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) = true
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfork
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
      rcases hpc with ⟨hmod_b, hlim⟩
      have hmod : ps.fs.pc.toNat % 4 = 0 := by
        rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
      cases hfd : ProofLib.Arm64.FastExec.fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at hfork; cases hfork
      | some inst =>
        rw [hfd] at hfork; dsimp only [ProofLib.Arm64.FastExec.optBind] at hfork
        have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
          rw [hag.pc]; exact fetchDiamondInstr?_sound_local hag hmod hlim hfd
        obtain ⟨_, hmem_cbz, hgs0, hgs1, hfm0, hfm1, hor⟩ :=
          ProofLib.Arm64.FastExec.forkCbzPartial_sound hag hfork
        have hcbz : ∃ sf isNz rt offset, inst = .cbz sf isNz rt offset ∧
            ps0 = ps.setPc (ps.fs.pc + offset) ∧ ps1 = ps.advancePc := by
          unfold ProofLib.Arm64.FastExec.forkCbzPartial at hfork
          cases inst with
          | cbz sf isNz rt offset =>
            injection hfork with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            exact ⟨sf, isNz, rt, offset, rfl, rfl, rfl⟩
          | _ => cases hfork
        rcases hcbz with ⟨sf, isNz, rt, offset, rfl, rfl, rfl⟩
        have hne : Arm64.Instr.cbz sf isNz rt offset ≠ .system false 0#16 := fun h => by cases h
        have hrun : s.status = .Running := hag.status.trans hst
        have hfetchS : Program.pureMem.fetchState s = some (.cbz sf isNz rt offset) :=
          (hag.fetchState_eq_fetchMem Program.pureMem).trans hfetch
        have hrdy : Arm64.Process.arm64ExclMonReady Program.pureMem s mon := by
          unfold Arm64.Process.arm64ExclMonReady; rw [hfetchS]; trivial
        have hexec : (Arm64.execInst (.cbz sf isNz rt offset) s).Rel (Arm64.execInstPure (.cbz sf isNz rt offset) s) := by
          simp [Arm64.execInst, Arm64.execInstCore, hag.pendingMovprfx, Arm64.ExecResult.Rel]
        refine MonStepReachesTrace.step hrun hrdy
          ⟨Arm64.execInstPure (.cbz sf isNz rt offset) s, Arm64.Step.exec hrun hfetchS hne hexec⟩
          fun s' hs' => ?_
        have hnext_mon : Arm64.Process.arm64ExclMonNext Program.pureMem s s' mon = mon := by
          unfold Arm64.Process.arm64ExclMonNext; rw [hfetchS]
        rw [hnext_mon]
        have hs'_eq : s' = Arm64.execInstPure (.cbz sf isNz rt offset) s := by
          cases hs' with
          | exec _ hfetch' _ hrel =>
            rw [hfetchS] at hfetch'; injection hfetch' with hi; subst hi
            simp [Arm64.execInst, Arm64.execInstCore, hag.pendingMovprfx, Arm64.ExecResult.Rel] at hrel
            exact hrel
          | exec_svc _ hfetch' _ _ => rw [hfetchS] at hfetch'; cases hfetch'
          | exec_svc_movprfx _ hfetch' _ => rw [hfetchS] at hfetch'; cases hfetch'
          | halt_unmapped _ hfetch' => rw [hfetchS] at hfetch'; cases hfetch'
        subst hs'_eq
        have hkf : s.mem.KeepsFrozen (Arm64.execInstPure (.cbz sf isNz rt offset) s).mem := by
          rw [hmem_cbz]; exact ProofLib.Core.FastExec.keepsFrozen_refl s.mem
        have hgp : ProofLib.Arm64.FastExec.GuardedPreserved ps.guardedStatic s.mem
            (Arm64.execInstPure (.cbz sf isNz rt offset) s).mem :=
          ProofLib.Arm64.FastExec.GuardedPreserved.of_eq hmem_cbz
        rcases hor with hag0 | hag1
        · exact h0 _ _ hag0 hle hmem_cbz hkf fun hgm =>
            ⟨ProofLib.Arm64.FastExec.guardedStaticMapped_of_same_perm hgs0
              (fun _ _ hm => by rw [hfm0]; exact hm) hgm, hgp⟩
        · exact h1 _ _ hag1 hle hmem_cbz hkf fun hgm =>
            ⟨ProofLib.Arm64.FastExec.guardedStaticMapped_of_same_perm hgs1
              (fun _ _ hm => by rw [hfm1]; exact hm) hgm, hgp⟩
    · simp only [hpc, Bool.not_false, ↓reduceIte] at hfork; cases hfork
  | _ => rw [hst] at hfork; cases hfork

/-- Backward-inductive demonic termination tree rooted at checkpoint `src`: witnesses
`initPartialStateForElf fs pinputs = some ps0` and that every concrete state agreeing with
`src ps0` reaches `Q` under monitored `Program.pureMem` (supporting chunks, exact steps, and
explicit binary `cbz`/`cbnz` branch forks). -/
@[expose] def ElfPartialEndsWith (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs)
    (Q : State → Prop) (src : MkPartialCkpt) : Prop :=
  ∃ ps0 : Arm64PartialFastState,
    initPartialStateForElf fs pinputs = some ps0 ∧
    ∀ (ρ : Nat → BitVec 64) (s : State) (mon : Bool) (tr : List Effect),
      (src ps0).Agrees ρ s →
      ((src ps0).exclMon = true → mon = true) →
      MonStepReachesTrace Program.pureMem (fun _ sf _ => Q sf) mon s tr

private theorem elfPartialEndsWith_of_final
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src : MkPartialCkpt} {o : Outcome}
    {stepFn : Arm64PartialFastState → Option Arm64PartialFastState}
    {chkFn : Arm64PartialFastState → Bool}
    (hstep_sound : ∀ {ρ ps1 psf mon s tr}, ps1.Agrees ρ s → (ps1.exclMon = true → mon = true) →
      stepFn ps1 = some psf →
      MonStepReachesTrace Program.pureMem
        (fun mon' sf _ => (psf.exclMon = true → mon' = true) ∧
          ∃ ρ', psf.Agrees ρ' sf ∧ s.mem.KeepsFrozen sf.mem) mon s tr)
    (hchk_sound : ∀ {psf}, chkFn psf = true →
      isTerminatedStatus psf.fs.status = true ∧
      (∀ out, FastOutcomeAgrees psf out → OutcomeMatchesProcess o out))
    (hok : (match initPartialStateForElf fs pinputs with
      | none => false
      | some ps0 => match stepFn (src ps0) with | none => false | some psf => chkFn psf) = true) :
    ElfPartialEndsWith fs pinputs (CliTerminatesWith o) src := by
  cases hinit : initPartialStateForElf fs pinputs with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok; dsimp only at hok
    cases hrun : stepFn (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok; dsimp only at hok
      obtain ⟨hterm, hpost⟩ := hchk_sound hok
      refine ⟨ps0, hinit, fun ρ s mon tr hag hle => ?_⟩
      refine monStepReachesTrace_bind (hstep_sound hag hle hrun) fun _ sf _ ⟨_, ρ', hag', _⟩ => ?_
      obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
      exact .here ⟨out, hto, hpost out hoag⟩

theorem ElfPartialEndsWith.finalExited
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExited fs pinputs k src code outStdout outFiles = true) :
    ElfPartialEndsWith fs pinputs
      (CliTerminatesWith (.exited (code.toNat % 256) outStdout (filesOf outFiles))) src :=
  elfPartialEndsWith_of_final
    (fun hag hle hrun => fastRunChunkPartial_mon_sound hag hle hrun)
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialEndsWith.finalExited0
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExited0 fs pinputs k src outStdout outFiles = true) :
    ElfPartialEndsWith fs pinputs
      (CliTerminatesWith (.exited 0 outStdout (filesOf outFiles))) src :=
  ElfPartialEndsWith.finalExited hok

theorem ElfPartialEndsWith.finalAborted
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {k : Nat} {src : MkPartialCkpt}
    (hok : checkPartialFinalAborted fs pinputs k src = true) :
    ElfPartialEndsWith fs pinputs (CliTerminatesWith .aborted) src :=
  elfPartialEndsWith_of_final
    (fun hag hle hrun => fastRunChunkPartial_mon_sound hag hle hrun)
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialEndsWith.finalExactExited
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    {code : BitVec 64} {outStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExactExited fs pinputs n src code outStdout outFiles = true) :
    ElfPartialEndsWith fs pinputs
      (CliTerminatesWith (.exited (code.toNat % 256) outStdout (filesOf outFiles))) src :=
  elfPartialEndsWith_of_final
    (fun hag hle hrun => fastRunExactPartial_mon_sound hag hle hrun)
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialExited_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialEndsWith.finalExactExited0
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    {outStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hok : checkPartialFinalExactExited0 fs pinputs n src outStdout outFiles = true) :
    ElfPartialEndsWith fs pinputs
      (CliTerminatesWith (.exited 0 outStdout (filesOf outFiles))) src :=
  ElfPartialEndsWith.finalExactExited hok

theorem ElfPartialEndsWith.finalExactAborted
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {n : Nat} {src : MkPartialCkpt}
    (hok : checkPartialFinalExactAborted fs pinputs n src = true) :
    ElfPartialEndsWith fs pinputs (CliTerminatesWith .aborted) src :=
  elfPartialEndsWith_of_final
    (fun hag hle hrun => fastRunExactPartial_mon_sound hag hle hrun)
    (fun h => let ⟨_, ht, hp⟩ := checkCliPartialAborted_sound h; ⟨ht, hp⟩) hok

theorem ElfPartialEndsWith.step_chunk
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {Q : State → Prop}
    {k : Nat} {src dst : MkPartialCkpt}
    (hchunk : runPartialChunkLHS fs pinputs k src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfPartialEndsWith fs pinputs Q dst) :
    ElfPartialEndsWith fs pinputs Q src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  unfold runPartialChunkLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  refine ⟨ps0, hinit, fun ρ s mon tr hag hle => ?_⟩
  exact monStepReachesTrace_bind (fastRunChunkPartial_mon_sound hag hle hchunk)
    fun mon1 s1 tr1 ⟨hle1, ρ1, hag1, _⟩ => hcont ρ1 s1 mon1 tr1 hag1 hle1

theorem ElfPartialEndsWith.step_exact
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {Q : State → Prop}
    {n : Nat} {src dst : MkPartialCkpt}
    (hchunk : runPartialExactLHS fs pinputs n src = runPartialChunkRHS fs pinputs dst)
    (hrest : ElfPartialEndsWith fs pinputs Q dst) :
    ElfPartialEndsWith fs pinputs Q src := by
  obtain ⟨ps0, hinit, hcont⟩ := hrest
  unfold runPartialExactLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  refine ⟨ps0, hinit, fun ρ s mon tr hag hle => ?_⟩
  exact monStepReachesTrace_bind (fastRunExactPartial_mon_sound hag hle hchunk)
    fun mon1 s1 tr1 ⟨hle1, ρ1, hag1, _⟩ => hcont ρ1 s1 mon1 tr1 hag1 hle1

theorem ElfPartialEndsWith.fork
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {Q : State → Prop}
    {src dst0 dst1 : MkPartialCkpt}
    (hfork : runPartialForkLHS fs pinputs src = runPartialForkRHS fs pinputs dst0 dst1)
    (h0 : ElfPartialEndsWith fs pinputs Q dst0)
    (h1 : ElfPartialEndsWith fs pinputs Q dst1) :
    ElfPartialEndsWith fs pinputs Q src := by
  obtain ⟨ps0, hinit0, hcont0⟩ := h0
  obtain ⟨ps0', hinit1, hcont1⟩ := h1
  rw [hinit0] at hinit1
  injection hinit1 with hps
  subst hps
  unfold runPartialForkLHS runPartialForkRHS at hfork
  rw [hinit0] at hfork
  refine ⟨ps0, hinit0, fun ρ s mon tr hag hle => ?_⟩
  exact tryForkCbzPartial_guarded_mon_sound hag hle hfork
    (fun s' tr' hag0 hle0 _ _ _ => hcont0 ρ s' mon tr' hag0 hle0)
    (fun s' tr' hag1 hle1 _ _ _ => hcont1 ρ s' mon tr' hag1 hle1)

theorem cliRunElf_of_partialEndsWith_core
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs} {o : Outcome}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hends : ElfPartialEndsWith fs fastInp (CliTerminatesWith o) partialCkptInit) :
    cliRunElf elf addrs realInp = some o := by
  subst hinp
  obtain ⟨ps0, hinit, hcont⟩ := hends
  have hle0 : ps0.exclMon = true → false = true := by
    rw [initPartialStateForElf_exclMon hinit]; intro h; cases h
  refine cliRunElf_of_monStepReachesTrace_cliTerminatesWith fun _ _ hauxv => ?_
  obtain ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit hauxv
  exact ⟨s0, hload, hcont (fun _ => 0#64) s0 false [] hag0 hle0⟩

theorem cliRunElf_of_partialEndsWith_exited
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    {code : BitVec 64} {exitCode : Nat} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hends : ElfPartialEndsWith fs fastInp
      (CliTerminatesWith (.exited (code.toNat % 256) fastStdout (filesOf outFiles))) partialCkptInit)
    (hcode : code.toNat % 256 = exitCode := by rfl) :
    cliRunElf elf addrs realInp =
      some (.exited exitCode realStdout (filesOf outFiles)) := by
  subst hstd hcode
  exact cliRunElf_of_partialEndsWith_core hv hinp hends

theorem cliRunElf_of_partialEndsWith_exited0
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hends : ElfPartialEndsWith fs fastInp
      (CliTerminatesWith (.exited 0 fastStdout (filesOf outFiles))) partialCkptInit) :
    cliRunElf elf addrs realInp = some (.exited 0 realStdout (filesOf outFiles)) := by
  subst hstd
  exact cliRunElf_of_partialEndsWith_core hv hinp hends

theorem cliRunElf_of_partialEndsWith_aborted
    {elf : ElfImage} {addrs : CliElfAddrs} {fs : ElfFullSpecPlaced}
    {realInp : Inputs} {fastInp : ProcessInputs}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hends : ElfPartialEndsWith fs fastInp (CliTerminatesWith .aborted) partialCkptInit) :
    cliRunElf elf addrs realInp = some .aborted :=
  cliRunElf_of_partialEndsWith_core hv hinp hends

end

end Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect
