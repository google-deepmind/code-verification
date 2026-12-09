/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutSound
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore
public import BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunSound
public import BugInjection.Proofs.Spec.CliExec.Reloc.GuardMlkemStep
public import BugInjection.Proofs.Spec.CliExec.Reloc.AbortSigStep
import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
import BugInjection.Proofs.Spec.CliExec.FastEvalAbort

/-!
# Relocatable Non-Empty-Stdout `SIGABRT` & `SampleNTT`-Avoidance Soundness (`Reloc.AbortSound`)

Relocation-abstracted counterpart of `AbortNonEmptyStdoutSound` for `PreAbortStdoutExfil` and
branching demonic runs under `Program.pureMem`. Proves both existential `SIGABRT` termination with
non-empty `stdout` (`ProcessExitsWith`) and universal non-reachability of `SampleNTT` stuck states
across ALL nondeterministic `SYS_mmap` address choices (`¬ CliReachesSampleNttStuckElf`).
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.AbortSound

public section

set_option autoImplicit false

open Arm64 (Memory Program State Step Steps)
open Arm64.Process (ElfImage ProcessExitsWith ProcessInputs ProcessOutcome)
open CryptoVerification.SignalSession (
  CliElfAddrs CliReachesSampleNttStuckElf Inputs MlKemSampleNttStuckAtElf
  cliProcessInputs cliProgElf
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree btGet)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced StepEntryPlaced fastSigAbrt icachePlacedSound_empty
  initFastStateFromBasePlacedProcess isSignaledWith progPlacedDepth progPlacedWordBound
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  initFastStateFromBasePlaced initFastStateFromBasePlaced_congr
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  FastProgSoundPlaced keepsFrozen_refl
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced headerElfOfFullPlaced prebuiltOfFullPlaced
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullValidElf)
open Symbolic.BugInjection.Proofs.CliExec.FastEvalAbort (loadState_sig_defaults)
open Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound (
  SampleNttAddrs SampleNttAddrsMatch checkFastAbortedNonEmptyStdout checkIcAvoidsOther4
  checkIcAvoidsSampleNtt
)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocAgrees RelocState)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall (
  CellsHavePerm RelocAbortSigState TagsBounded
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore (
  DemonicClosed RelocCont SigPreserved VisitedOk relocForkStep relocForkStep_sound_sig
  relocRunPow2Cached relocRunPow2Cached_demonic sigPreserved_trans
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ElfRunSound (
  MkRelocCkpt init_relocAgrees_of_valid relocCkptInit runElfChunkRelocRHS runElfForkRelocRHS
)
open BugInjection.Proofs.Spec.CliExec.Reloc.GuardMlkemStep (
  SeedOk checkMlkemSeed relocRunPow2CachedGuardMlkem relocRunPow2CachedGuardMlkem_demonic
  relocStepCachedGuardMlkem relocStepCachedNoForkGuardMlkem
)
open BugInjection.Proofs.Spec.CliExec.Reloc.AbortSigStep (
  relocAbortSigStateEq relocRunPow2CachedAbortSig relocRunPow2CachedAbortSig_demonic
  relocStepCachedAbortSig relocStepCachedAbortSigNoFork tryJoinLoopAbortSig
)

export Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound (
  SampleNttAddrs SampleNttAddrsMatch checkFastAbortedNonEmptyStdout checkIcAvoidsOther4
  checkIcAvoidsSampleNtt
)

theorem checkRelocAbortedNonEmptyStdout_sound {st : RelocState} {env : Nat → BitVec 64}
    {sf : State} (hag : RelocAgrees st env sf)
    (hchk : checkFastAbortedNonEmptyStdout st.fs = true) :
    sf.status = .Signaled fastSigAbrt ∧
      (ProcessOutcome.ofSignal fastSigAbrt sf).signal = some 6 ∧
      (ProcessOutcome.ofSignal fastSigAbrt sf).stdout ≠ [] := by
  unfold checkFastAbortedNonEmptyStdout at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hsig, hne⟩
  have hst : sf.status = .Signaled fastSigAbrt := by
    rw [← hag.status]
    cases h : st.fs.status <;> simp [isSignaledWith, h] at hsig
    exact congrArg Arm64.ExecStatus.Signaled hsig
  have hstdout : (ProcessOutcome.ofSignal fastSigAbrt sf).stdout ≠ [] := by
    intro hnil
    have hnil' : ProcessOutcome.traceStreamBytes .stdout st.fs.trace = [] := by
      rw [hag.trace]; exact hnil
    rw [hnil'] at hne; nomatch hne
  exact ⟨hst, rfl, hstdout⟩
export BugInjection.Proofs.Spec.CliExec.Reloc.GuardMlkemStep (
  checkMlkemSeed relocStepCachedNoForkGuardMlkem relocStepCachedGuardMlkem
  relocRunPow2CachedGuardMlkem
)
export BugInjection.Proofs.Spec.CliExec.Reloc.AbortSigStep (
  relocAbortSigStateEq relocStepCachedAbortSigNoFork tryJoinLoopAbortSig
  relocStepCachedAbortSig relocRunPow2CachedAbortSig
)

/-! ## Image-Free `SampleNTT`-Safe Chunk & Final-Abort Checkers -/

/-- Non-final relocatable chunk runner checking via `ic'` that none of the 5 `SampleNTT` entry
points were executed. -/
@[expose] def runElfChunkRelocNoSampleNttLHS (s : SampleNttAddrs) (fs : ElfFullSpecPlaced)
    (inp : ProcessInputs) (k : Nat) (src : MkRelocCkpt) : Option RelocState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 =>
    match relocRunPow2Cached pb.prog k .empty (src pb (RelocState.ofFast fs0)) with
    | none => none
    | some (ic', st') => if checkIcAvoidsSampleNtt s ic' then some st' else none

/-- Non-final relocatable chunk runner guarding every visit to `mlkemFromSeedVa` (including inside
joined `cbz` diamonds) against `allowedSeed` and checking via `ic'` that none of the other 4
`SampleNTT` entry points were executed. -/
@[expose] def runElfChunkRelocGuardSeedLHS (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (k : Nat) (src : MkRelocCkpt) : Option RelocState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 =>
    match relocRunPow2CachedGuardMlkem s.mlkemFromSeedVa allowedSeed pb.prog k .empty
        (src pb (RelocState.ofFast fs0)) with
    | none => none
    | some (ic', st') => if checkIcAvoidsOther4 s ic' then some st' else none

/-- Explicit `cbz` fork LHS additionally checking that the forked PC is none of the 5 `SampleNTT`
entry points. -/
@[expose] def runElfForkRelocNoSampleNttLHS (s : SampleNttAddrs) (fs : ElfFullSpecPlaced)
    (inp : ProcessInputs) (src : MkRelocCkpt) : Option (RelocState × RelocState) :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 =>
    let st := src pb (RelocState.ofFast fs0)
    let pc := st.fs.pc
    if pc != s.kyberEncapsVa && pc != s.kyberDecapsVa && pc != s.mlkemFromSeedVa &&
       pc != s.mlkemEncaps1Va && pc != s.mlkemDecapsVa then
      relocForkStep pb.prog st
    else none

/-- Final relocatable chunk checker for `SIGABRT` with non-empty `stdout`, checking via `ic'` that
none of the 5 `SampleNTT` entry points were executed during the abort tail. -/
@[expose] def checkElfFinalChunkRelocAbortedStdoutNoSampleNtt (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (k : Nat) (src : MkRelocCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb inp with
  | none => false
  | some fs0 =>
    match relocRunPow2CachedAbortSig pb.prog k .empty
        { st := src pb (RelocState.ofFast fs0), sigMask := 0#64, sigPending := 0#64 } with
    | none => false
    | some (ic', stf) =>
      checkIcAvoidsSampleNtt s ic' && checkFastAbortedNonEmptyStdout stf.st.fs

/-! ## Branching `RelocElfSafeEndsWith` & Linear `RelocElfSafeReachable` -/

/-- Inductive demonic termination + `SampleNTT`-avoidance tree rooted at a `RelocState`. -/
inductive RelocSafeEndsWith (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fp : FastProgPlaced) : RelocState → Prop where
  | finalAbort {st : RelocState} (k : Nat) (ic' : BinTree StepEntryPlaced)
      (stf : RelocAbortSigState)
      (hrun : relocRunPow2CachedAbortSig fp k .empty
        { st := st, sigMask := 0#64, sigPending := 0#64 } = some (ic', stf))
      (hav : checkIcAvoidsSampleNtt s ic' = true)
      (hchk : checkFastAbortedNonEmptyStdout stf.st.fs = true) :
      RelocSafeEndsWith s allowedSeed fp st
  | avoid {st1 st2 : RelocState} (k : Nat) (ic' : BinTree StepEntryPlaced)
      (hrun : relocRunPow2Cached fp k .empty st1 = some (ic', st2))
      (hav : checkIcAvoidsSampleNtt s ic' = true)
      (hrest : RelocSafeEndsWith s allowedSeed fp st2) :
      RelocSafeEndsWith s allowedSeed fp st1
  | guard {st1 st2 : RelocState} (k : Nat) (ic' : BinTree StepEntryPlaced)
      (hrun : relocRunPow2CachedGuardMlkem s.mlkemFromSeedVa allowedSeed fp k .empty st1 =
        some (ic', st2))
      (hav : checkIcAvoidsOther4 s ic' = true)
      (hrest : RelocSafeEndsWith s allowedSeed fp st2) :
      RelocSafeEndsWith s allowedSeed fp st1
  | fork {st st0 st1 : RelocState}
      (hpc : st.fs.pc ≠ s.kyberEncapsVa ∧ st.fs.pc ≠ s.kyberDecapsVa ∧
        st.fs.pc ≠ s.mlkemFromSeedVa ∧ st.fs.pc ≠ s.mlkemEncaps1Va ∧ st.fs.pc ≠ s.mlkemDecapsVa)
      (hfork : relocForkStep fp st = some (st0, st1))
      (h0 : RelocSafeEndsWith s allowedSeed fp st0)
      (h1 : RelocSafeEndsWith s allowedSeed fp st1) :
      RelocSafeEndsWith s allowedSeed fp st

/-- Image-free `SampleNTT`-safe demonic abort tree rooted at checkpoint `src`. -/
def RelocElfSafeEndsWith (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (src : MkRelocCkpt) : Prop :=
  ∃ fs0 : FastState,
    initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) inp =
      some fs0 ∧
    RelocSafeEndsWith s allowedSeed (prebuiltOfFullPlaced fs).prog
      (src (prebuiltOfFullPlaced fs) (RelocState.ofFast fs0))

theorem RelocElfSafeEndsWith.finalAbort {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {k : Nat} {src : MkRelocCkpt}
    (hok : checkElfFinalChunkRelocAbortedStdoutNoSampleNtt s fs inp k src = true) :
    RelocElfSafeEndsWith s allowedSeed fs inp src := by
  unfold checkElfFinalChunkRelocAbortedStdoutNoSampleNtt at hok; dsimp only at hok
  cases hinit : initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) inp with
  | none => rw [hinit] at hok; nomatch hok
  | some fs0 =>
    rw [hinit] at hok; dsimp only at hok
    cases hrun : relocRunPow2CachedAbortSig (prebuiltOfFullPlaced fs).prog k .empty
        { st := src (prebuiltOfFullPlaced fs) (RelocState.ofFast fs0),
          sigMask := 0#64, sigPending := 0#64 } with
    | none => rw [hrun] at hok; nomatch hok
    | some p =>
      rcases p with ⟨ic', stf⟩; rw [hrun] at hok; dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      exact ⟨fs0, hinit, .finalAbort k ic' stf hrun hok.1 hok.2⟩

theorem RelocElfSafeEndsWith.stepAvoid {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {k : Nat} {src dst : MkRelocCkpt}
    (hchunk : runElfChunkRelocNoSampleNttLHS s fs inp k src = runElfChunkRelocRHS fs inp dst)
    (hrest : RelocElfSafeEndsWith s allowedSeed fs inp dst) :
    RelocElfSafeEndsWith s allowedSeed fs inp src := by
  obtain ⟨fs0, hinit, hends⟩ := hrest
  unfold runElfChunkRelocNoSampleNttLHS runElfChunkRelocRHS at hchunk
  dsimp only at hchunk; rw [hinit] at hchunk; dsimp only at hchunk
  cases hrun : relocRunPow2Cached (prebuiltOfFullPlaced fs).prog k .empty
      (src (prebuiltOfFullPlaced fs) (RelocState.ofFast fs0)) with
  | none => rw [hrun] at hchunk; nomatch hchunk
  | some p =>
    rcases p with ⟨ic', st'⟩; rw [hrun] at hchunk; dsimp only at hchunk
    split at hchunk
    · rename_i hav; injection hchunk with hst; subst hst
      exact ⟨fs0, hinit, .avoid k ic' hrun hav hends⟩
    · nomatch hchunk

theorem RelocElfSafeEndsWith.stepGuard {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {k : Nat} {src dst : MkRelocCkpt}
    (hchunk : runElfChunkRelocGuardSeedLHS s allowedSeed fs inp k src = runElfChunkRelocRHS fs inp dst)
    (hrest : RelocElfSafeEndsWith s allowedSeed fs inp dst) :
    RelocElfSafeEndsWith s allowedSeed fs inp src := by
  obtain ⟨fs0, hinit, hends⟩ := hrest
  unfold runElfChunkRelocGuardSeedLHS runElfChunkRelocRHS at hchunk
  dsimp only at hchunk; rw [hinit] at hchunk; dsimp only at hchunk
  cases hrun : relocRunPow2CachedGuardMlkem s.mlkemFromSeedVa allowedSeed
      (prebuiltOfFullPlaced fs).prog k .empty
      (src (prebuiltOfFullPlaced fs) (RelocState.ofFast fs0)) with
  | none => rw [hrun] at hchunk; nomatch hchunk
  | some p =>
    rcases p with ⟨ic', st'⟩; rw [hrun] at hchunk; dsimp only at hchunk
    split at hchunk
    · rename_i hav; injection hchunk with hst; subst hst
      exact ⟨fs0, hinit, .guard k ic' hrun hav hends⟩
    · nomatch hchunk

theorem RelocElfSafeEndsWith.fork {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {src dst0 dst1 : MkRelocCkpt}
    (hfork : runElfForkRelocNoSampleNttLHS s fs inp src = runElfForkRelocRHS fs inp dst0 dst1)
    (h0 : RelocElfSafeEndsWith s allowedSeed fs inp dst0)
    (h1 : RelocElfSafeEndsWith s allowedSeed fs inp dst1) :
    RelocElfSafeEndsWith s allowedSeed fs inp src := by
  obtain ⟨fs0, hinit0, hends0⟩ := h0
  obtain ⟨fs0', hinit1, hends1⟩ := h1
  rw [hinit0] at hinit1; injection hinit1 with hfs; subst hfs
  unfold runElfForkRelocNoSampleNttLHS runElfForkRelocRHS at hfork
  dsimp only at hfork; rw [hinit0] at hfork; dsimp only at hfork
  split at hfork
  · rename_i hpc
    simp only [Bool.and_eq_true, bne_iff_ne] at hpc
    rcases hpc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨fs0, hinit0, .fork ⟨h1, h2, h3, h4, h5⟩ hfork hends0 hends1⟩
  · nomatch hfork

/-- Linear-chain `SampleNTT`-safe reachability from `relocCkptInit` to `dst`. -/
def RelocElfSafeReachable (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (inp : ProcessInputs) (dst : MkRelocCkpt) : Prop :=
  RelocElfSafeEndsWith s allowedSeed fs inp dst →
    RelocElfSafeEndsWith s allowedSeed fs inp relocCkptInit

theorem RelocElfSafeReachable.init {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {inp : ProcessInputs} :
    RelocElfSafeReachable s allowedSeed fs inp relocCkptInit :=
  fun h => h

theorem RelocElfSafeReachable.stepAvoid {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {src dst : MkRelocCkpt} {k : Nat}
    (hprev : RelocElfSafeReachable s allowedSeed fs inp src)
    (hchunk : runElfChunkRelocNoSampleNttLHS s fs inp k src = runElfChunkRelocRHS fs inp dst) :
    RelocElfSafeReachable s allowedSeed fs inp dst :=
  fun hdst => hprev (.stepAvoid hchunk hdst)

theorem RelocElfSafeReachable.stepGuard {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {inp : ProcessInputs} {src dst : MkRelocCkpt} {k : Nat}
    (hprev : RelocElfSafeReachable s allowedSeed fs inp src)
    (hchunk : runElfChunkRelocGuardSeedLHS s allowedSeed fs inp k src = runElfChunkRelocRHS fs inp dst) :
    RelocElfSafeReachable s allowedSeed fs inp dst :=
  fun hdst => hprev (.stepGuard hchunk hdst)

/-! ## Demonic Safety & Soundness -/

private inductive DemonicSafeReach (P Q : State → Prop) : State → Prop where
  | done {s : State} (hQ : Q s) : DemonicSafeReach P Q s
  | step {s : State} (hrun : s.status = .Running) (hP : P s)
      (hprog : ∃ s', Step Program.pureMem s s')
      (hall : ∀ s', Step Program.pureMem s s' → DemonicSafeReach P Q s') :
      DemonicSafeReach P Q s

private theorem demonicSafeReach_exists_end {P Q : State → Prop} {s : State}
    (hd : DemonicSafeReach P Q s) : ∃ sf, Steps Program.pureMem s sf ∧ Q sf := by
  induction hd with
  | done hQ => exact ⟨_, Steps.refl _, hQ⟩
  | step _ _ hprog _ ih =>
    obtain ⟨s', hs'⟩ := hprog
    obtain ⟨sf, hsteps, hQ⟩ := ih s' hs'
    exact ⟨sf, Steps.step hs' hsteps, hQ⟩

private theorem step_pureMem_running {s s' : State} (h : Step Program.pureMem s s') :
    s.status = .Running := by
  cases h <;> assumption

private theorem demonicSafeReach_all_running {P Q : State → Prop}
    (hQ_ne : ∀ sf, Q sf → sf.status ≠ .Running) {s u : State}
    (hd : DemonicSafeReach P Q s) (hsteps : Steps Program.pureMem s u)
    (hu : u.status = .Running) : P u := by
  induction hsteps with
  | refl =>
    cases hd with
    | done hQ => exact absurd hu (hQ_ne _ hQ)
    | step _ hP _ _ => exact hP
  | step hstep _ ih =>
    cases hd with
    | done hQ => exact absurd (step_pureMem_running hstep) (hQ_ne _ hQ)
    | step _ _ _ hall => exact ih (hall _ hstep) hu

private def Other4Ok (addrs : CliElfAddrs) (u : State) : Prop :=
  u.pc ≠ addrs.kyberEncapsVa ∧ u.pc ≠ addrs.kyberDecapsVa ∧
  u.pc ≠ addrs.mlkemEncaps1Va ∧ u.pc ≠ addrs.mlkemDecapsVa

private def SafeSampleNttState (addrs : CliElfAddrs) (allowedSeed : List (BitVec 8))
    (u : State) : Prop :=
  Other4Ok addrs u ∧ SeedOk addrs.mlkemFromSeedVa allowedSeed u

private theorem not_stuck_of_safeSampleNttState {addrs : CliElfAddrs}
    {allowedSeed : List (BitVec 8)} {u : State}
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hsafe : SafeSampleNttState addrs allowedSeed u) :
    ¬ MlKemSampleNttStuckAtElf addrs u := by
  rcases hsafe with ⟨⟨hke, hkd, hme, hmd⟩, hmf⟩
  intro hst
  rcases hst with ⟨hpc, _⟩ | ⟨hpc, _⟩ | ⟨hpc, hnt⟩ | ⟨hpc, _⟩ | ⟨hpc, _⟩
  · exact hke hpc
  · exact hkd hpc
  · apply hnt
    have hbytes : u.mem.readBytes (u.readReg64 .x0) 64 = allowedSeed := hmf hpc
    convert hTerm using 1
    exact iff_of_eq (congrArg _ (Subtype.ext hbytes))
  · exact hme hpc
  · exact hmd hpc

private theorem isNone_eq_true_iff {α : Type} {o : Option α} : o.isNone = true ↔ o = none := by
  cases o <;> simp

private theorem visitedOk_other4 {addrs : CliElfAddrs} {sa : SampleNttAddrs}
    {ic : BinTree StepEntryPlaced}
    (hsntt : SampleNttAddrsMatch addrs sa) (hav : checkIcAvoidsOther4 sa ic = true) :
    VisitedOk ic (Other4Ok addrs) := by
  unfold checkIcAvoidsOther4 at hav
  simp only [Bool.and_eq_true, isNone_eq_true_iff] at hav
  rcases hav with ⟨⟨⟨hke, hkd⟩, hme⟩, hmd⟩
  rcases hsntt with ⟨rke, rkd, _, rme, rmd⟩
  intro u _ hne
  refine ⟨fun h => hne (by rw [h, rke]; exact hke), fun h => hne (by rw [h, rkd]; exact hkd),
    fun h => hne (by rw [h, rme]; exact hme), fun h => hne (by rw [h, rmd]; exact hmd)⟩

private theorem visitedOk_all5 {addrs : CliElfAddrs} {sa : SampleNttAddrs}
    {allowedSeed : List (BitVec 8)} {ic : BinTree StepEntryPlaced}
    (hsntt : SampleNttAddrsMatch addrs sa) (hav : checkIcAvoidsSampleNtt sa ic = true) :
    VisitedOk ic (SafeSampleNttState addrs allowedSeed) := by
  unfold checkIcAvoidsSampleNtt at hav
  simp only [Bool.and_eq_true, isNone_eq_true_iff] at hav
  have h4 := visitedOk_other4 hsntt hav.1
  intro u hlt hne
  exact ⟨h4 u hlt hne, fun h => absurd (by rw [h, hsntt.2.2.1]; exact hav.2) hne⟩

private def AbortNonEmptyQ (sf : State) : Prop :=
  sf.status = .Signaled fastSigAbrt ∧
  (ProcessOutcome.ofSignal fastSigAbrt sf).signal = some 6 ∧
  (ProcessOutcome.ofSignal fastSigAbrt sf).stdout ≠ []

private theorem relocSafeEndsWith_sound {addrs : CliElfAddrs} {sa : SampleNttAddrs}
    {allowedSeed : List (BitVec 8)} {fp : FastProgPlaced} {m0 : Memory} {s0 : State}
    {st0 : RelocState}
    (hsntt : SampleNttAddrsMatch addrs sa) (hfp : FastProgSoundPlaced fp m0)
    (hm0 : s0.sigMask = 0#64) (hp0 : s0.sigPending = 0#64) (ha0 : s0.sigActions = fun _ => {})
    (hends : RelocSafeEndsWith sa allowedSeed fp st0) :
    RelocCont m0 s0 (DemonicSafeReach (SafeSampleNttState addrs allowedSeed) AbortNonEmptyQ) st0 := by
  have hclosed : DemonicClosed (SafeSampleNttState addrs allowedSeed)
      (DemonicSafeReach (SafeSampleNttState addrs allowedSeed) AbortNonEmptyQ) :=
    fun _ hrun hP hprog hall => DemonicSafeReach.step hrun hP hprog hall
  induction hends with
  | finalAbort k ic' stf hrun hav hchk =>
    intro env s hag hcl htb hkf hsig
    have hag_sig : ({ st := _, sigMask := 0#64, sigPending := 0#64 } : RelocAbortSigState).Agrees env s :=
      ⟨hag, (hsig.1.trans hm0).symm, (hsig.2.1.trans hp0).symm, hsig.2.2.trans ha0⟩
    obtain ⟨_, _, hlift⟩ := relocRunPow2CachedAbortSig_demonic
      (StepOk := SafeSampleNttState addrs allowedSeed)
      (K := DemonicSafeReach (SafeSampleNttState addrs allowedSeed) AbortNonEmptyQ)
      hfp (icachePlacedSound_empty fp) hrun
    exact hlift hclosed (visitedOk_all5 hsntt hav)
      (fun _ _ hagf _ _ _ => DemonicSafeReach.done (checkRelocAbortedNonEmptyStdout_sound hagf.1 hchk))
      env s hag_sig hcl htb hkf
  | avoid k ic' hrun hav _ ih =>
    obtain ⟨_, _, hlift⟩ := relocRunPow2Cached_demonic
      (StepOk := SafeSampleNttState addrs allowedSeed)
      (K := DemonicSafeReach (SafeSampleNttState addrs allowedSeed) AbortNonEmptyQ)
      (sSig := s0) hfp (icachePlacedSound_empty fp) hrun
    exact hlift hclosed (visitedOk_all5 hsntt hav) ih
  | guard k ic' hrun hav _ ih =>
    obtain ⟨_, _, hlift⟩ := relocRunPow2CachedGuardMlkem_demonic
      (OtherOk := Other4Ok addrs)
      (K := DemonicSafeReach (SafeSampleNttState addrs allowedSeed) AbortNonEmptyQ)
      (sSig := s0) hfp (icachePlacedSound_empty fp) hrun
    have hclosed' : DemonicClosed (fun u => Other4Ok addrs u ∧ SeedOk sa.mlkemFromSeedVa allowedSeed u)
        (DemonicSafeReach (SafeSampleNttState addrs allowedSeed) AbortNonEmptyQ) := by
      rw [← hsntt.2.2.1]; exact hclosed
    exact hlift hclosed' (visitedOk_other4 hsntt hav) ih
  | fork hpc hfork _ _ ih0 ih1 =>
    intro env s hag hcl htb hkf hsig
    obtain ⟨hrun, hprog, hall⟩ := relocForkStep_sound_sig hfp hag hcl htb hkf hfork
    rcases hpc with ⟨h1, h2, h3, h4, h5⟩
    rcases hsntt with ⟨rke, rkd, rmf, rme, rmd⟩
    have hsafe : SafeSampleNttState addrs allowedSeed s :=
      ⟨⟨by rw [← hag.pc, rke]; exact h1, by rw [← hag.pc, rkd]; exact h2,
        by rw [← hag.pc, rme]; exact h4, by rw [← hag.pc, rmd]; exact h5⟩,
       fun h => absurd (by rw [hag.pc, ← rmf]; exact h) h3⟩
    refine DemonicSafeReach.step hrun hsafe hprog fun s' hs' => ?_
    obtain ⟨hor, hcl0, htb0, hcl1, htb1, hkf', hsig'⟩ := hall s' hs'
    rcases hor with hag0 | hag1
    · exact ih0 env s' hag0 hcl0 htb0 hkf' (sigPreserved_trans hsig hsig')
    · exact ih1 env s' hag1 hcl1 htb1 hkf' (sigPreserved_trans hsig hsig')

/-! ## Top-Level `PreAbortStdoutExfil` Soundness Theorems -/

/-- Branching demonic soundness theorem proving both existential `SIGABRT` with non-empty `stdout`
and universal `SampleNTT` stuck-state avoidance across all nondeterministic `SYS_mmap` choices. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_relocSafeEndsWith
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hinp : cliProcessInputs realInp = fastInp)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hends : RelocElfSafeEndsWith s allowedSeed fs fastInp relocCkptInit) :
    (∃ s0 out,
      elf.loadState (cliProcessInputs realInp) = .ok s0 ∧
      ProcessExitsWith (cliProgElf addrs) s0 out ∧
      out.signal = some 6 ∧
      out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  subst hinp
  obtain ⟨fs0, hinit_h, htree⟩ := hends
  have hinit_e : initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) realInp = some fs0 := by
    rw [initFastStateFromBasePlaced_congr (e1 := elf) (e2 := headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) realInp
      hv.entry_eq hv.phdrVaddr_eq hv.phent_eq hv.phnum_eq hv.brkStart_eq]
    exact hinit_h
  obtain ⟨s0, hload, hag0, hcl0, htb0, hfp⟩ := init_relocAgrees_of_valid hv hinit_e
  obtain ⟨hm0, hp0, ha0⟩ := loadState_sig_defaults hload
  have hdom : DemonicSafeReach (SafeSampleNttState addrs allowedSeed) AbortNonEmptyQ s0 :=
    relocSafeEndsWith_sound hsntt hfp hm0 hp0 ha0 htree
      (fun _ => 0#64) s0 hag0 hcl0 htb0 (keepsFrozen_refl _) ⟨rfl, rfl, rfl⟩
  obtain ⟨sf, hsteps, hst, hsig, hstdout⟩ := demonicSafeReach_exists_end hdom
  refine ⟨⟨s0, ProcessOutcome.ofSignal fastSigAbrt sf, hload,
    ⟨sf, hsteps, Or.inr ⟨fastSigAbrt, hst, rfl⟩⟩, hsig, hstdout⟩, ?_⟩
  rintro ⟨s0', u, hload', hsteps_u, huRun, hstuck⟩
  rw [hload] at hload'; injection hload' with hs0; subst hs0
  have hQ_ne : ∀ sf, AbortNonEmptyQ sf → sf.status ≠ .Running := fun sf hq hr => by
    rw [hq.1] at hr; cases hr
  exact not_stuck_of_safeSampleNttState hSeedLen hTerm
    (demonicSafeReach_all_running hQ_ne hdom hsteps_u huRun) hstuck

/-- Linear-chain counterpart of `abort_stdout_ne_nil_and_no_stuck_of_relocSafeEndsWith`. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_relocFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkRelocCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hinp : cliProcessInputs realInp = fastInp)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hreach : RelocElfSafeReachable s allowedSeed fs fastInp src)
    (hok : checkElfFinalChunkRelocAbortedStdoutNoSampleNtt s fs fastInp k src = true) :
    (∃ s0 out,
      elf.loadState (cliProcessInputs realInp) = .ok s0 ∧
      ProcessExitsWith (cliProgElf addrs) s0 out ∧
      out.signal = some 6 ∧
      out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp :=
  abort_stdout_ne_nil_and_no_stuck_of_relocSafeEndsWith hv hsntt hinp hSeedLen hTerm
    (hreach (.finalAbort hok))

end

end BugInjection.Proofs.Spec.CliExec.Reloc.AbortSound
