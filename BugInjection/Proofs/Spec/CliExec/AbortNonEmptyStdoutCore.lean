/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.FastEvalAbortCore

/-!
# Spec-Free Non-Empty-Stdout `SIGABRT` and `SampleNTT` PC-Avoidance Runners (`AbortNonEmptyStdoutCore`)

Pure `Arm64`-only executable definitions and chunk runners split out of
`AbortNonEmptyStdoutSound` so `PreAbortStdoutExfil/FastInputs.lean` and generated `Call*/C*.lean`
chunks depend on zero `LibsignalBinary.Specifications.*` or `BugInjection.Framework.*` modules.
Soundness bridges live in `AbortNonEmptyStdoutSound`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore

public section

set_option autoImplicit false

open Arm64.Process (ProcessInputs ProcessOutcome)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree btGet)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced StepEntryPlaced fastRunPow2CachedPlacedCore fastSigAbrt fastStepCachedPlacedCore
  initFastStateFromBasePlacedProcess isSignaledWith progPlacedDepth
)
open Symbolic.BugInjection.Proofs.CliExec.FastEvalAbortCore (
  fastEvalInstAbort fastEvalInstAbortB fastEvalInstAbortSigB fastEvalInstAbort_eq_batched
  fastRunPow2CachedPlacedAbortSig
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced MkCkpt ckptInit headerElfOfFullPlaced prebuiltOfFullPlaced
  runElfChunkPlacedRHS
)

/-- Image-free container holding the 5 `libcrux_ml_kem` `SampleNTT` entry-point virtual addresses
checked against `.symtab`-resolved `CliElfAddrs` in `AbortNonEmptyStdoutSound`. -/
structure SampleNttAddrs where
  kyberEncapsVa   : BitVec 64
  kyberDecapsVa   : BitVec 64
  mlkemFromSeedVa : BitVec 64
  mlkemEncaps1Va  : BitVec 64
  mlkemDecapsVa   : BitVec 64
  deriving DecidableEq, Repr

/-- Check that `fs` terminated by `SIGABRT` (`fastSigAbrt = 6#7`) with non-empty `stdout`. -/
@[expose] def checkFastAbortedNonEmptyStdout (fs : FastState) : Bool :=
  isSignaledWith fs.status fastSigAbrt &&
  !(ProcessOutcome.traceStreamBytes .stdout fs.trace).isEmpty

/-- Check via the depth-62 instruction cache `ic` that none of the 4 non-`from_seed` `SampleNTT`
entry points were executed during the chunk. -/
@[expose] def checkIcAvoidsOther4 (s : SampleNttAddrs) (ic : BinTree StepEntryPlaced) : Bool :=
  (btGet progPlacedDepth ic (s.kyberEncapsVa.toNat / 4)).isNone &&
  (btGet progPlacedDepth ic (s.kyberDecapsVa.toNat / 4)).isNone &&
  (btGet progPlacedDepth ic (s.mlkemEncaps1Va.toNat / 4)).isNone &&
  (btGet progPlacedDepth ic (s.mlkemDecapsVa.toNat / 4)).isNone

/-- Check via the depth-62 instruction cache `ic` that none of the 5 `SampleNTT` entry points were
executed during the chunk. -/
@[expose] def checkIcAvoidsSampleNtt (s : SampleNttAddrs) (ic : BinTree StepEntryPlaced) : Bool :=
  checkIcAvoidsOther4 s ic &&
  (btGet progPlacedDepth ic (s.mlkemFromSeedVa.toNat / 4)).isNone

/-- Single-step runner that guards visits to `mlkemFromSeedVa`: whenever `fs.pc = mlkemFromSeedVa`,
the 64 bytes read from `x0` must equal `allowedSeed`. -/
@[expose] def fastStepCachedPlacedGuardMlkem
    (evalF : Arm64.Instr → FastState → Option FastState)
    (mlkemFromSeedVa : BitVec 64) (allowedSeed : List (BitVec 8))
    (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced) (fs : FastState) :
    Option (BinTree StepEntryPlaced × FastState) :=
  match fs.status with
  | .Running =>
    if fs.pc == mlkemFromSeedVa then
      if fs.mem.readBytes (fs.readReg64 .x0) 64 == allowedSeed then
        fastStepCachedPlacedCore evalF fp ic fs
      else
        none
    else
      fastStepCachedPlacedCore evalF fp ic fs
  | _ => none

/-- Execute up to `2 ^ k` guarded steps by recursive doubling, populating `ic`. -/
@[expose] def fastRunPow2CachedPlacedGuardMlkem
    (evalF : Arm64.Instr → FastState → Option FastState)
    (mlkemFromSeedVa : BitVec 64) (allowedSeed : List (BitVec 8))
    (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → FastState → Option (BinTree StepEntryPlaced × FastState)
  | 0, ic, fs =>
    match fs.status with
    | .Running =>
      fastStepCachedPlacedGuardMlkem evalF mlkemFromSeedVa allowedSeed fp ic fs
    | _ => some (ic, fs)
  | k + 1, ic, fs =>
    match fs.status with
    | .Running =>
      match fastRunPow2CachedPlacedGuardMlkem evalF mlkemFromSeedVa allowedSeed fp k ic fs with
      | some (ic1, fs1) =>
        fastRunPow2CachedPlacedGuardMlkem evalF mlkemFromSeedVa allowedSeed fp k ic1 fs1
      | none => none
    | _ => some (ic, fs)

/-- Non-final chunk runner checking via `ic'` that none of the 5 `SampleNTT` entry points were
executed. -/
@[expose] def runElfChunkPlacedNoSampleNttLHS (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkCkpt) :
    Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some fs0 =>
    match fastRunPow2CachedPlacedCore fastEvalInstAbort pb.prog k .empty (src pb fs0) with
    | none => none
    | some (ic', fs') =>
      if checkIcAvoidsSampleNtt s ic' then some fs' else none

/-- Cache-line-batched counterpart of `runElfChunkPlacedNoSampleNttLHS`. -/
@[expose] def runElfChunkPlacedNoSampleNttLHSB (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkCkpt) :
    Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some fs0 =>
    match fastRunPow2CachedPlacedCore fastEvalInstAbortB pb.prog k .empty (src pb fs0) with
    | none => none
    | some (ic', fs') =>
      if checkIcAvoidsSampleNtt s ic' then some fs' else none

theorem runElfChunkPlacedNoSampleNttLHS_eq_batched (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkCkpt) :
    runElfChunkPlacedNoSampleNttLHS s fs pinputs k src =
      runElfChunkPlacedNoSampleNttLHSB s fs pinputs k src := by
  unfold runElfChunkPlacedNoSampleNttLHS runElfChunkPlacedNoSampleNttLHSB
  rw [fastEvalInstAbort_eq_batched]

/-- Non-final chunk runner checking `allowedSeed` at every `mlkemFromSeedVa` visit and checking
via `ic'` that none of the other 4 `SampleNTT` entry points were executed. -/
@[expose] def runElfChunkPlacedGuardSeedLHS (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkCkpt) :
    Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some fs0 =>
    match fastRunPow2CachedPlacedGuardMlkem fastEvalInstAbort
        s.mlkemFromSeedVa allowedSeed pb.prog k .empty (src pb fs0) with
    | none => none
    | some (ic', fs') =>
      if checkIcAvoidsOther4 s ic' then some fs' else none

/-- Cache-line-batched counterpart of `runElfChunkPlacedGuardSeedLHS`. -/
@[expose] def runElfChunkPlacedGuardSeedLHSB (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkCkpt) :
    Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => none
  | some fs0 =>
    match fastRunPow2CachedPlacedGuardMlkem fastEvalInstAbortB
        s.mlkemFromSeedVa allowedSeed pb.prog k .empty (src pb fs0) with
    | none => none
    | some (ic', fs') =>
      if checkIcAvoidsOther4 s ic' then some fs' else none

theorem runElfChunkPlacedGuardSeedLHS_eq_batched (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkCkpt) :
    runElfChunkPlacedGuardSeedLHS s allowedSeed fs pinputs k src =
      runElfChunkPlacedGuardSeedLHSB s allowedSeed fs pinputs k src := by
  unfold runElfChunkPlacedGuardSeedLHS runElfChunkPlacedGuardSeedLHSB
  rw [fastEvalInstAbort_eq_batched]

/-- Final chunk checker verifying both `checkIcAvoidsSampleNtt` on `ic'` and native `SIGABRT`
termination (`rt_sigprocmask` / `tkill` / `tgkill`) with non-empty `stdout`. -/
@[expose] def checkElfFinalChunkPlacedAbortedStdoutNoSampleNtt (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
  | none => false
  | some fs0 =>
    match fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSigB pb.prog k .empty
        { fs := src pb fs0, sigMask := 0#64, sigPending := 0#64 } with
    | none => false
    | some (ic', stf) =>
      checkIcAvoidsSampleNtt s ic' && checkFastAbortedNonEmptyStdout stf.fs

/-! ## Multi-Chunk Safe Reachability Predicate -/

inductive FastSafeReachablePlaced (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fp : FastProgPlaced) : FastState → FastState → Prop where
  | refl (fs : FastState) : FastSafeReachablePlaced s allowedSeed fp fs fs
  | pow2_avoid {fs1 fs2 : FastState} {k : Nat} {ic' : BinTree StepEntryPlaced}
      (hrun : fastRunPow2CachedPlacedCore fastEvalInstAbort fp k .empty fs1 = some (ic', fs2))
      (hav : checkIcAvoidsSampleNtt s ic' = true) :
      FastSafeReachablePlaced s allowedSeed fp fs1 fs2
  | pow2_guard {fs1 fs2 : FastState} {k : Nat} {ic' : BinTree StepEntryPlaced}
      (hrun : fastRunPow2CachedPlacedGuardMlkem fastEvalInstAbort
        s.mlkemFromSeedVa allowedSeed fp k .empty fs1 = some (ic', fs2))
      (hav : checkIcAvoidsOther4 s ic' = true) :
      FastSafeReachablePlaced s allowedSeed fp fs1 fs2
  | trans {fs1 fs2 fs3 : FastState}
      (h1 : FastSafeReachablePlaced s allowedSeed fp fs1 fs2)
      (h2 : FastSafeReachablePlaced s allowedSeed fp fs2 fs3) :
      FastSafeReachablePlaced s allowedSeed fp fs1 fs3

@[expose] def ElfCkptSafeReachablePlaced (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (dst : MkCkpt) : Prop :=
  ∀ fs0 : FastState,
    initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) pinputs =
      some fs0 →
    FastSafeReachablePlaced s allowedSeed (prebuiltOfFullPlaced fs).prog fs0
      (dst (prebuiltOfFullPlaced fs) fs0)

theorem ElfCkptSafeReachablePlaced.init (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs ckptInit := by
  intro fs0 _
  exact .refl fs0

theorem ElfCkptSafeReachablePlaced.stepAvoid {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkCkpt} {k : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfChunkPlacedNoSampleNttLHS s fs pinputs k src =
      runElfChunkPlacedRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro fs0 hinit
  have h1 := hprev fs0 hinit
  unfold runElfChunkPlacedNoSampleNttLHS runElfChunkPlacedRHS at hchunk
  dsimp only at hchunk
  rw [hinit] at hchunk
  dsimp only at hchunk
  cases hrun : fastRunPow2CachedPlacedCore fastEvalInstAbort
      (prebuiltOfFullPlaced fs).prog k .empty (src (prebuiltOfFullPlaced fs) fs0) with
  | none => rw [hrun] at hchunk; nomatch hchunk
  | some p =>
    rcases p with ⟨ic', fs'⟩
    rw [hrun] at hchunk
    dsimp only at hchunk
    cases hav : checkIcAvoidsSampleNtt s ic' with
    | false => rw [hav] at hchunk; nomatch hchunk
    | true =>
      rw [hav] at hchunk
      simp only [↓reduceIte, Option.some.injEq] at hchunk
      subst hchunk
      exact .trans h1 (.pow2_avoid hrun hav)

theorem ElfCkptSafeReachablePlaced.stepGuard {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkCkpt} {k : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfChunkPlacedGuardSeedLHS s allowedSeed fs pinputs k src =
      runElfChunkPlacedRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro fs0 hinit
  have h1 := hprev fs0 hinit
  unfold runElfChunkPlacedGuardSeedLHS runElfChunkPlacedRHS at hchunk
  dsimp only at hchunk
  rw [hinit] at hchunk
  dsimp only at hchunk
  cases hrun : fastRunPow2CachedPlacedGuardMlkem fastEvalInstAbort
      s.mlkemFromSeedVa allowedSeed (prebuiltOfFullPlaced fs).prog k .empty
      (src (prebuiltOfFullPlaced fs) fs0) with
  | none => rw [hrun] at hchunk; nomatch hchunk
  | some p =>
    rcases p with ⟨ic', fs'⟩
    rw [hrun] at hchunk
    dsimp only at hchunk
    cases hav : checkIcAvoidsOther4 s ic' with
    | false => rw [hav] at hchunk; nomatch hchunk
    | true =>
      rw [hav] at hchunk
      simp only [↓reduceIte, Option.some.injEq] at hchunk
      subst hchunk
      exact .trans h1 (.pow2_guard hrun hav)

end

end Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore
