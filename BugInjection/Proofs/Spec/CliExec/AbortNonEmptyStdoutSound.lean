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
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Spec.CliExec.FastEvalAbort
import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
import BugInjection.Proofs.Spec.CliExec.ElfRunDirectSound

/-!
# Sound Non-Empty-Stdout `SIGABRT` and `SampleNTT` PC-Avoidance Bridges (`Program.pureMem`)

Standalone soundness layer for direct-ELF checkpoint chains that terminate with `SIGABRT`
(`signal = some 6`) after writing non-empty bytes to `stdout` under hook-free `Program.pureMem`,
proving both `ProcessExitsWith` (with `signal = some 6` and `stdout ≠ []`) and
`¬ CliReachesSampleNttStuckElf`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound

public section

set_option autoImplicit false

open Arm64 (Memory Program Reg State Step Steps)
open Arm64.Process (ElfImage ProcessExitsWith ProcessOutcome)
open CryptoVerification.SignalSession (
  CliElfAddrs CliReachesSampleNttStuckElf Inputs MlKemSampleNttStuckAtElf
  cliProcessInputs cliProgElf
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree btGet btGet_btSet_ne btGet_btSet_same btSet withForcedBinTree_eq
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced ICachePlacedSound StepEntryPlaced btSetStepPlaced
  fastRunPow2CachedPlacedCore fastSigAbrt fastStepCachedPlacedCore fastStepCachedPlacedCore_eq
  icachePlacedSound_empty initFastStateFromBasePlaced isSignaledWith
  lookupStepEntryPlaced progPlacedDepth progPlacedWordBound
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  FastProgSoundPlaced keepsFrozen_refl
)
open Symbolic.BugInjection.Proofs.CliExec.FastEvalAbort (
  AbortSigState SigEq fastEvalInstAbort fastEvalInstAbortB fastEvalInstAbortSig
  fastEvalInstAbortSigB fastEvalInstAbortSig_eq_batched fastEvalInstAbort_eq_batched
  fastRunPow2CachedPlacedAbortSig fastRunPow2CachedPlacedAbortSig_mono
  fastStepCachedPlacedAbortSig_mono fastStepCachedPlacedAbortSig_sound
  fastStepPlacedCore_abort_sound_sig loadState_sig_defaults
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced MkCkpt ckptInit headerElfOfFullPlaced initFastStateFromBasePlaced_congr
  prebuiltOfFullPlaced runElfChunkPlacedRHS
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullValidElf)
open Symbolic.BugInjection.Proofs.CliExec.ElfRunDirectSound (
  initFastStateFromBaseElf_sound_of_valid
)

/-- Image-free container holding the 5 `libcrux_ml_kem` `SampleNTT` entry-point virtual addresses
used by `MlKemSampleNttStuckAtElf`. -/
structure SampleNttAddrs where
  kyberEncapsVa   : BitVec 64
  kyberDecapsVa   : BitVec 64
  mlkemFromSeedVa : BitVec 64
  mlkemEncaps1Va  : BitVec 64
  mlkemDecapsVa   : BitVec 64
  deriving DecidableEq, Repr

/-- Agreement between `.symtab`-resolved `addrs : CliElfAddrs` and `s : SampleNttAddrs`. -/
@[expose] def SampleNttAddrsMatch (addrs : CliElfAddrs) (s : SampleNttAddrs) : Prop :=
  addrs.kyberEncapsVa = s.kyberEncapsVa ∧
  addrs.kyberDecapsVa = s.kyberDecapsVa ∧
  addrs.mlkemFromSeedVa = s.mlkemFromSeedVa ∧
  addrs.mlkemEncaps1Va = s.mlkemEncaps1Va ∧
  addrs.mlkemDecapsVa = s.mlkemDecapsVa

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
    (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat) (src : MkCkpt) : Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 =>
    match fastRunPow2CachedPlacedCore fastEvalInstAbort pb.prog k .empty (src pb fs0) with
    | none => none
    | some (ic', fs') =>
      if checkIcAvoidsSampleNtt s ic' then some fs' else none

/-- Cache-line-batched counterpart of `runElfChunkPlacedNoSampleNttLHS`. -/
@[expose] def runElfChunkPlacedNoSampleNttLHSB (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat) (src : MkCkpt) : Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 =>
    match fastRunPow2CachedPlacedCore fastEvalInstAbortB pb.prog k .empty (src pb fs0) with
    | none => none
    | some (ic', fs') =>
      if checkIcAvoidsSampleNtt s ic' then some fs' else none

theorem runElfChunkPlacedNoSampleNttLHS_eq_batched (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat) (src : MkCkpt) :
    runElfChunkPlacedNoSampleNttLHS s fs inp k src =
      runElfChunkPlacedNoSampleNttLHSB s fs inp k src := by
  unfold runElfChunkPlacedNoSampleNttLHS runElfChunkPlacedNoSampleNttLHSB
  rw [fastEvalInstAbort_eq_batched]

/-- Non-final chunk runner checking `allowedSeed` at every `mlkemFromSeedVa` visit and checking
via `ic'` that none of the other 4 `SampleNTT` entry points were executed. -/
@[expose] def runElfChunkPlacedGuardSeedLHS (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat) (src : MkCkpt) : Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 =>
    match fastRunPow2CachedPlacedGuardMlkem fastEvalInstAbort
        s.mlkemFromSeedVa allowedSeed pb.prog k .empty (src pb fs0) with
    | none => none
    | some (ic', fs') =>
      if checkIcAvoidsOther4 s ic' then some fs' else none

/-- Cache-line-batched counterpart of `runElfChunkPlacedGuardSeedLHS`. -/
@[expose] def runElfChunkPlacedGuardSeedLHSB (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat) (src : MkCkpt) : Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 =>
    match fastRunPow2CachedPlacedGuardMlkem fastEvalInstAbortB
        s.mlkemFromSeedVa allowedSeed pb.prog k .empty (src pb fs0) with
    | none => none
    | some (ic', fs') =>
      if checkIcAvoidsOther4 s ic' then some fs' else none

theorem runElfChunkPlacedGuardSeedLHS_eq_batched (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat) (src : MkCkpt) :
    runElfChunkPlacedGuardSeedLHS s allowedSeed fs inp k src =
      runElfChunkPlacedGuardSeedLHSB s allowedSeed fs inp k src := by
  unfold runElfChunkPlacedGuardSeedLHS runElfChunkPlacedGuardSeedLHSB
  rw [fastEvalInstAbort_eq_batched]

/-- Final chunk checker verifying both `checkIcAvoidsSampleNtt` on `ic'` and native `SIGABRT`
termination (`rt_sigprocmask` / `tkill` / `tgkill`) with non-empty `stdout`. -/
@[expose] def checkElfFinalChunkPlacedAbortedStdoutNoSampleNtt (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat) (src : MkCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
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
    (fs : ElfFullSpecPlaced) (inp : Inputs) (dst : MkCkpt) : Prop :=
  ∀ fs0 : FastState,
    initFastStateFromBasePlaced (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) inp =
      some fs0 →
    FastSafeReachablePlaced s allowedSeed (prebuiltOfFullPlaced fs).prog fs0
      (dst (prebuiltOfFullPlaced fs) fs0)

theorem ElfCkptSafeReachablePlaced.init (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    {fs : ElfFullSpecPlaced} {inp : Inputs} :
    ElfCkptSafeReachablePlaced s allowedSeed fs inp ckptInit := by
  intro fs0 _
  exact .refl fs0

theorem ElfCkptSafeReachablePlaced.stepAvoid {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {inp : Inputs} {src dst : MkCkpt} {k : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs inp src)
    (hchunk : runElfChunkPlacedNoSampleNttLHS s fs inp k src = runElfChunkPlacedRHS fs inp dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs inp dst := by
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
    {fs : ElfFullSpecPlaced} {inp : Inputs} {src dst : MkCkpt} {k : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs inp src)
    (hchunk : runElfChunkPlacedGuardSeedLHS s allowedSeed fs inp k src =
      runElfChunkPlacedRHS fs inp dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs inp dst := by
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

/-! ## Private Path & Monotonicity Soundness Proofs -/

private theorem pureMem_step_status_running {s s' : State} (h : Step Program.pureMem s s') :
    s.status = .Running := by
  cases h <;> assumption

private theorem pureMem_step_det {s s1 s2 : State}
    (h1 : Step Program.pureMem s s1) (h2 : Step Program.pureMem s s2) : s1 = s2 := by
  cases h1 with
  | exec _ hf1 =>
    cases h2 with
    | exec _ hf2 => rw [hf1] at hf2; injection hf2 with heq; subst heq; rfl
    | halt_unmapped _ hf2 _ => rw [hf1] at hf2; cases hf2
    | extern _ hext _ _ => cases hext
    | extern_fault _ hext _ => cases hext
  | halt_unmapped _ hf1 _ =>
    cases h2 with
    | exec _ hf2 => rw [hf1] at hf2; cases hf2
    | halt_unmapped _ _ _ => rfl
    | extern _ hext _ _ => cases hext
    | extern_fault _ hext _ => cases hext
  | extern _ hext _ _ => cases hext
  | extern_fault _ hext _ => cases hext

private inductive StepsAllBefore (P : State → Prop) : State → State → Prop where
  | refl (s : State) : StepsAllBefore P s s
  | step {s s' sf : State} (hP : P s) (hs : Step Program.pureMem s s')
      (hrest : StepsAllBefore P s' sf) : StepsAllBefore P s sf

private theorem StepsAllBefore.to_steps {P : State → Prop} {s sf : State}
    (h : StepsAllBefore P s sf) : Steps Program.pureMem s sf := by
  induction h with
  | refl s => exact .refl s
  | step _ hs _ ih => exact .step hs ih

private theorem StepsAllBefore.trans {P : State → Prop} {s1 s2 s3 : State}
    (h1 : StepsAllBefore P s1 s2) (h2 : StepsAllBefore P s2 s3) :
    StepsAllBefore P s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step hP hs _ ih => exact .step hP hs (ih h2)

private theorem StepsAllBefore.all_reachable_running {P : State → Prop}
    {s0 sf u : State}
    (hpath : StepsAllBefore P s0 sf)
    (hsf : sf.status ≠ .Running)
    (hu : Steps Program.pureMem s0 u)
    (huRun : u.status = .Running) :
    P u := by
  induction hpath generalizing u with
  | refl s =>
    cases hu with
    | refl => exact absurd huRun hsf
    | step hstep _ => exact absurd (pureMem_step_status_running hstep) hsf
  | step hP hstep _ ih =>
    cases hu with
    | refl => exact hP
    | step hstep' hu' =>
      have heq := pureMem_step_det hstep hstep'
      subst heq
      exact ih hsf hu' huRun

private theorem btSetStepPlaced_eq_btSet (ic : BinTree StepEntryPlaced) (idx : Nat)
    (e : StepEntryPlaced) :
    btSetStepPlaced ic idx e = btSet progPlacedDepth ic idx e := by
  cases e <;> rfl

private theorem div4_lt_wordBound (pc : BitVec 64) : pc.toNat / 4 < progPlacedWordBound := by
  have hlt : pc.toNat < 2 ^ 64 := pc.isLt
  change pc.toNat / 4 < 2 ^ 62
  omega

private theorem btGet_btSet_none_imp {α : Type} {d k j : Nat} {tr : BinTree α} {v : α}
    (hk : k < 2 ^ d) (hj : j < 2 ^ d)
    (hnone : btGet d (btSet d tr k v) j = none) :
    k ≠ j ∧ btGet d tr j = none := by
  by_cases heq : k = j
  · subst heq
    rw [btGet_btSet_same d k tr v hk] at hnone
    nomatch hnone
  · rw [btGet_btSet_ne d k j tr v hk hj heq] at hnone
    exact ⟨heq, hnone⟩

private theorem fastStepCachedPlacedCore_mono
    {evalF : Arm64.Instr → FastState → Option FastState}
    {fp : FastProgPlaced} {ic ic' : BinTree StepEntryPlaced} {fs fs' : FastState}
    (h : fastStepCachedPlacedCore evalF fp ic fs = some (ic', fs')) :
    ∀ j < progPlacedWordBound,
      btGet progPlacedDepth ic' j = none →
      fs.pc.toNat / 4 ≠ j ∧ btGet progPlacedDepth ic j = none := by
  unfold fastStepCachedPlacedCore at h
  cases hst : fs.status <;> rw [hst] at h
  · dsimp only at h
    split at h
    · have hlt : fs.pc.toNat / 4 < progPlacedWordBound := div4_lt_wordBound fs.pc
      have hdiv : Nat.div fs.pc.toNat 4 = fs.pc.toNat / 4 := rfl
      rw [hdiv] at h
      cases hget : btGet progPlacedDepth ic (fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at h
        have hic_eq : ic' = ic := by
          cases e with
          | instr inst =>
            dsimp only at h
            cases hev : evalF inst fs <;> rw [hev] at h
            · nomatch h
            · injection h with hp; injection hp with h1 _; exact h1.symm
          | unmapped => nomatch h
        intro j _ hnone
        rw [hic_eq] at hnone
        refine ⟨fun heq => ?_, hnone⟩
        rw [heq] at hget
        rw [hnone] at hget
        nomatch hget
      | none =>
        rw [hget] at h
        simp only [withForcedBinTree_eq] at h
        have hic_eq : ic' = btSetStepPlaced ic (fs.pc.toNat / 4)
            (lookupStepEntryPlaced fp (fs.pc.toNat / 4)) := by
          cases he : lookupStepEntryPlaced fp (fs.pc.toNat / 4) with
          | instr inst =>
            rw [he] at h
            dsimp only at h
            cases hev : evalF inst fs <;> rw [hev] at h
            · nomatch h
            · injection h with hp; injection hp with h1 _; exact h1.symm
          | unmapped => rw [he] at h; nomatch h
        intro j hj hnone
        rw [hic_eq, btSetStepPlaced_eq_btSet] at hnone
        exact btGet_btSet_none_imp (d := progPlacedDepth) hlt hj hnone
    · nomatch h
  all_goals nomatch h

private theorem fastRunPow2CachedPlacedCore_mono
    {evalF : Arm64.Instr → FastState → Option FastState}
    {fp : FastProgPlaced} {k : Nat} {ic ic' : BinTree StepEntryPlaced} {fs fs' : FastState}
    (h : fastRunPow2CachedPlacedCore evalF fp k ic fs = some (ic', fs')) :
    ∀ j < progPlacedWordBound,
      btGet progPlacedDepth ic' j = none → btGet progPlacedDepth ic j = none := by
  induction k generalizing ic ic' fs fs' with
  | zero =>
    unfold fastRunPow2CachedPlacedCore at h
    cases hst : fs.status <;> rw [hst] at h
    · intro j hj hnone
      exact (fastStepCachedPlacedCore_mono h j hj hnone).2
    all_goals
      injection h with hp; injection hp with h1 _; subst h1
      intro _ _ hnone; exact hnone
  | succ n ih =>
    unfold fastRunPow2CachedPlacedCore at h
    cases hst : fs.status <;> rw [hst] at h
    · dsimp only at h
      cases hmid : fastRunPow2CachedPlacedCore evalF fp n ic fs with
      | none => rw [hmid] at h; nomatch h
      | some p =>
        rcases p with ⟨ic1, fs1⟩
        rw [hmid] at h
        intro j hj hnone
        exact ih hmid j hj (ih h j hj hnone)
    all_goals
      injection h with hp; injection hp with h1 _; subst h1
      intro _ _ hnone; exact hnone

private theorem fastStepCachedPlacedGuardMlkem_mono
    {evalF : Arm64.Instr → FastState → Option FastState}
    {va : BitVec 64} {seed : List (BitVec 8)}
    {fp : FastProgPlaced} {ic ic' : BinTree StepEntryPlaced} {fs fs' : FastState}
    (h : fastStepCachedPlacedGuardMlkem evalF va seed fp ic fs = some (ic', fs')) :
    fastStepCachedPlacedCore evalF fp ic fs = some (ic', fs') ∧
      (fs.pc = va → fs.mem.readBytes (fs.readReg64 .x0) 64 = seed) := by
  unfold fastStepCachedPlacedGuardMlkem at h
  cases hst : fs.status <;> rw [hst] at h
  · dsimp only at h
    cases hpc : (fs.pc == va) with
    | false =>
      rw [hpc] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨h, fun heq => ?_⟩
      rw [heq, beq_self_eq_true] at hpc
      cases hpc
    | true =>
      rw [hpc] at h
      simp only [↓reduceIte] at h
      cases hsd : (fs.mem.readBytes (fs.readReg64 .x0) 64 == seed) with
      | false => rw [hsd] at h; nomatch h
      | true =>
        rw [hsd] at h
        simp only [↓reduceIte] at h
        exact ⟨h, fun _ => eq_of_beq hsd⟩
  all_goals nomatch h

private theorem fastRunPow2CachedPlacedGuardMlkem_mono
    {evalF : Arm64.Instr → FastState → Option FastState}
    {va : BitVec 64} {seed : List (BitVec 8)}
    {fp : FastProgPlaced} {k : Nat} {ic ic' : BinTree StepEntryPlaced} {fs fs' : FastState}
    (h : fastRunPow2CachedPlacedGuardMlkem evalF va seed fp k ic fs = some (ic', fs')) :
    ∀ j < progPlacedWordBound,
      btGet progPlacedDepth ic' j = none → btGet progPlacedDepth ic j = none := by
  induction k generalizing ic ic' fs fs' with
  | zero =>
    unfold fastRunPow2CachedPlacedGuardMlkem at h
    cases hst : fs.status <;> rw [hst] at h
    · intro j hj hnone
      exact (fastStepCachedPlacedCore_mono (fastStepCachedPlacedGuardMlkem_mono h).1 j hj hnone).2
    all_goals
      injection h with hp; injection hp with h1 _; subst h1
      intro _ _ hnone; exact hnone
  | succ n ih =>
    unfold fastRunPow2CachedPlacedGuardMlkem at h
    cases hst : fs.status <;> rw [hst] at h
    · dsimp only at h
      cases hmid : fastRunPow2CachedPlacedGuardMlkem evalF va seed fp n ic fs with
      | none => rw [hmid] at h; nomatch h
      | some p =>
        rcases p with ⟨ic1, fs1⟩
        rw [hmid] at h
        intro j hj hnone
        exact ih hmid j hj (ih h j hj hnone)
    all_goals
      injection h with hp; injection hp with h1 _; subst h1
      intro _ _ hnone; exact hnone

private theorem pc_ne_of_div4_ne {a b : BitVec 64} (h : a.toNat / 4 ≠ b.toNat / 4) : a ≠ b :=
  fun heq => h (congrArg (fun x : BitVec 64 => x.toNat / 4) heq)

private theorem isNone_eq_true_iff {α : Type} {o : Option α} : o.isNone = true ↔ o = none := by
  cases o <;> simp

private theorem checkIcAvoidsOther4_iff {s : SampleNttAddrs} {ic : BinTree StepEntryPlaced}
    (h : checkIcAvoidsOther4 s ic = true) :
    btGet progPlacedDepth ic (s.kyberEncapsVa.toNat / 4) = none ∧
    btGet progPlacedDepth ic (s.kyberDecapsVa.toNat / 4) = none ∧
    btGet progPlacedDepth ic (s.mlkemEncaps1Va.toNat / 4) = none ∧
    btGet progPlacedDepth ic (s.mlkemDecapsVa.toNat / 4) = none := by
  unfold checkIcAvoidsOther4 at h
  simp only [Bool.and_eq_true, isNone_eq_true_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem checkIcAvoidsSampleNtt_iff {s : SampleNttAddrs} {ic : BinTree StepEntryPlaced}
    (h : checkIcAvoidsSampleNtt s ic = true) :
    btGet progPlacedDepth ic (s.kyberEncapsVa.toNat / 4) = none ∧
    btGet progPlacedDepth ic (s.kyberDecapsVa.toNat / 4) = none ∧
    btGet progPlacedDepth ic (s.mlkemEncaps1Va.toNat / 4) = none ∧
    btGet progPlacedDepth ic (s.mlkemDecapsVa.toNat / 4) = none ∧
    btGet progPlacedDepth ic (s.mlkemFromSeedVa.toNat / 4) = none := by
  unfold checkIcAvoidsSampleNtt at h
  simp only [Bool.and_eq_true, isNone_eq_true_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := checkIcAvoidsOther4_iff h.1
  exact ⟨h1, h2, h3, h4, h.2⟩

private def SafeSampleNttState (addrs : CliElfAddrs) (allowedSeed : List (BitVec 8))
    (u : State) : Prop :=
  u.pc ≠ addrs.kyberEncapsVa ∧
  u.pc ≠ addrs.kyberDecapsVa ∧
  u.pc ≠ addrs.mlkemEncaps1Va ∧
  u.pc ≠ addrs.mlkemDecapsVa ∧
  (u.pc = addrs.mlkemFromSeedVa → u.mem.readBytes (u.readReg64 .x0) 64 = allowedSeed)

private theorem not_stuck_of_safeSampleNttState {addrs : CliElfAddrs}
    {allowedSeed : List (BitVec 8)} {u : State}
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hsafe : SafeSampleNttState addrs allowedSeed u) :
    ¬ MlKemSampleNttStuckAtElf addrs u := by
  rcases hsafe with ⟨hke, hkd, hme, hmd, hmf⟩
  intro hst
  rcases hst with ⟨hpc, _⟩ | ⟨hpc, _⟩ | ⟨hpc, hnt⟩ | ⟨hpc, _⟩ | ⟨hpc, _⟩
  · exact hke hpc
  · exact hkd hpc
  · apply hnt
    have hbytes : u.mem.readBytes (u.readReg64 .x0) 64 = allowedSeed := hmf hpc
    convert hTerm using 1
    apply iff_of_eq
    apply congrArg
    apply Subtype.ext
    exact hbytes
  · exact hme hpc
  · exact hmd hpc

private theorem fastRunPow2Cached_avoid_sound
    {addrs : CliElfAddrs} {sa : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fp : FastProgPlaced} {m0 : Memory} {k : Nat}
    {ic ic' : BinTree StepEntryPlaced} {fs fsf : FastState} {st : State}
    (hsntt : SampleNttAddrsMatch addrs sa)
    (hfp : FastProgSoundPlaced fp m0)
    (hic : ICachePlacedSound fp ic)
    (hag : fs.Agrees st)
    (hkf : m0.KeepsFrozen st.mem)
    (hrun : fastRunPow2CachedPlacedCore fastEvalInstAbort fp k ic fs = some (ic', fsf))
    (hke : btGet progPlacedDepth ic' (sa.kyberEncapsVa.toNat / 4) = none)
    (hkd : btGet progPlacedDepth ic' (sa.kyberDecapsVa.toNat / 4) = none)
    (hme : btGet progPlacedDepth ic' (sa.mlkemEncaps1Va.toNat / 4) = none)
    (hmd : btGet progPlacedDepth ic' (sa.mlkemDecapsVa.toNat / 4) = none)
    (hmf : btGet progPlacedDepth ic' (sa.mlkemFromSeedVa.toNat / 4) = none) :
    ICachePlacedSound fp ic' ∧
    ∃ sf : State,
      StepsAllBefore (SafeSampleNttState addrs allowedSeed) st sf ∧
      fsf.Agrees sf ∧
      m0.KeepsFrozen sf.mem ∧
      SigEq sf st := by
  induction k generalizing ic ic' fs fsf st with
  | zero =>
    unfold fastRunPow2CachedPlacedCore at hrun
    cases hst : fs.status <;> rw [hst] at hrun
    · obtain ⟨hic', hstep⟩ := fastStepCachedPlacedCore_eq hic hrun
      have hmono := fastStepCachedPlacedCore_mono hrun
      obtain ⟨s', hsem, hag', hkf', hsig'⟩ :=
        fastStepPlacedCore_abort_sound_sig hfp hag hkf hstep
      rcases hsntt with ⟨eqKe, eqKd, eqMf, eqMe, eqMd⟩
      have hsafe : SafeSampleNttState addrs allowedSeed st := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [eqKe, ← hag.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.kyberEncapsVa) hke).1
        · rw [eqKd, ← hag.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.kyberDecapsVa) hkd).1
        · rw [eqMe, ← hag.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.mlkemEncaps1Va) hme).1
        · rw [eqMd, ← hag.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.mlkemDecapsVa) hmd).1
        · intro heq
          rw [eqMf, ← hag.pc] at heq
          exact absurd heq (pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.mlkemFromSeedVa) hmf).1)
      exact ⟨hic', s', .step hsafe hsem (.refl s'), hag', hkf', hsig'⟩
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, st, .refl st, hag, hkf, SigEq.refl st⟩
  | succ n ih =>
    unfold fastRunPow2CachedPlacedCore at hrun
    cases hst : fs.status <;> rw [hst] at hrun
    · dsimp only at hrun
      cases hmid : fastRunPow2CachedPlacedCore fastEvalInstAbort fp n ic fs with
      | none => rw [hmid] at hrun; nomatch hrun
      | some p =>
        rcases p with ⟨ic1, fs1⟩
        rw [hmid] at hrun
        have hm2 := fastRunPow2CachedPlacedCore_mono hrun
        have hke1 := hm2 _ (div4_lt_wordBound sa.kyberEncapsVa) hke
        have hkd1 := hm2 _ (div4_lt_wordBound sa.kyberDecapsVa) hkd
        have hme1 := hm2 _ (div4_lt_wordBound sa.mlkemEncaps1Va) hme
        have hmd1 := hm2 _ (div4_lt_wordBound sa.mlkemDecapsVa) hmd
        have hmf1 := hm2 _ (div4_lt_wordBound sa.mlkemFromSeedVa) hmf
        obtain ⟨hic1, s1, hst1, hag1, hkf1, hsig1⟩ := ih hic hag hkf hmid hke1 hkd1 hme1 hmd1 hmf1
        obtain ⟨hic2, sf, hst2, hagf, hkff, hsig2⟩ := ih hic1 hag1 hkf1 hrun hke hkd hme hmd hmf
        exact ⟨hic2, sf, hst1.trans hst2, hagf, hkff, hsig2.trans hsig1⟩
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, st, .refl st, hag, hkf, SigEq.refl st⟩

private theorem fastRunPow2Cached_guard_sound
    {addrs : CliElfAddrs} {sa : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fp : FastProgPlaced} {m0 : Memory} {k : Nat}
    {ic ic' : BinTree StepEntryPlaced} {fs fsf : FastState} {st : State}
    (hsntt : SampleNttAddrsMatch addrs sa)
    (hfp : FastProgSoundPlaced fp m0)
    (hic : ICachePlacedSound fp ic)
    (hag : fs.Agrees st)
    (hkf : m0.KeepsFrozen st.mem)
    (hrun : fastRunPow2CachedPlacedGuardMlkem fastEvalInstAbort
      sa.mlkemFromSeedVa allowedSeed fp k ic fs = some (ic', fsf))
    (hke : btGet progPlacedDepth ic' (sa.kyberEncapsVa.toNat / 4) = none)
    (hkd : btGet progPlacedDepth ic' (sa.kyberDecapsVa.toNat / 4) = none)
    (hme : btGet progPlacedDepth ic' (sa.mlkemEncaps1Va.toNat / 4) = none)
    (hmd : btGet progPlacedDepth ic' (sa.mlkemDecapsVa.toNat / 4) = none) :
    ICachePlacedSound fp ic' ∧
    ∃ sf : State,
      StepsAllBefore (SafeSampleNttState addrs allowedSeed) st sf ∧
      fsf.Agrees sf ∧
      m0.KeepsFrozen sf.mem ∧
      SigEq sf st := by
  induction k generalizing ic ic' fs fsf st with
  | zero =>
    unfold fastRunPow2CachedPlacedGuardMlkem at hrun
    cases hst : fs.status <;> rw [hst] at hrun
    · obtain ⟨hcore, hseed⟩ := fastStepCachedPlacedGuardMlkem_mono hrun
      obtain ⟨hic', hstep⟩ := fastStepCachedPlacedCore_eq hic hcore
      have hmono := fastStepCachedPlacedCore_mono hcore
      obtain ⟨s', hsem, hag', hkf', hsig'⟩ :=
        fastStepPlacedCore_abort_sound_sig hfp hag hkf hstep
      rcases hsntt with ⟨eqKe, eqKd, eqMf, eqMe, eqMd⟩
      have hsafe : SafeSampleNttState addrs allowedSeed st := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [eqKe, ← hag.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.kyberEncapsVa) hke).1
        · rw [eqKd, ← hag.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.kyberDecapsVa) hkd).1
        · rw [eqMe, ← hag.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.mlkemEncaps1Va) hme).1
        · rw [eqMd, ← hag.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.mlkemDecapsVa) hmd).1
        · intro heq
          have hpc : fs.pc = sa.mlkemFromSeedVa := hag.pc.trans (heq.trans eqMf)
          have hrb := hseed hpc
          rw [RadixMem.FastMem.readBytes_eq hag.mem, FastState.readReg64_eq hag .x0] at hrb
          exact hrb
      exact ⟨hic', s', .step hsafe hsem (.refl s'), hag', hkf', hsig'⟩
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, st, .refl st, hag, hkf, SigEq.refl st⟩
  | succ n ih =>
    unfold fastRunPow2CachedPlacedGuardMlkem at hrun
    cases hst : fs.status <;> rw [hst] at hrun
    · dsimp only at hrun
      cases hmid : fastRunPow2CachedPlacedGuardMlkem fastEvalInstAbort
          sa.mlkemFromSeedVa allowedSeed fp n ic fs with
      | none => rw [hmid] at hrun; nomatch hrun
      | some p =>
        rcases p with ⟨ic1, fs1⟩
        rw [hmid] at hrun
        have hm2 := fastRunPow2CachedPlacedGuardMlkem_mono hrun
        have hke1 := hm2 _ (div4_lt_wordBound sa.kyberEncapsVa) hke
        have hkd1 := hm2 _ (div4_lt_wordBound sa.kyberDecapsVa) hkd
        have hme1 := hm2 _ (div4_lt_wordBound sa.mlkemEncaps1Va) hme
        have hmd1 := hm2 _ (div4_lt_wordBound sa.mlkemDecapsVa) hmd
        obtain ⟨hic1, s1, hst1, hag1, hkf1, hsig1⟩ := ih hic hag hkf hmid hke1 hkd1 hme1 hmd1
        obtain ⟨hic2, sf, hst2, hagf, hkff, hsig2⟩ := ih hic1 hag1 hkf1 hrun hke hkd hme hmd
        exact ⟨hic2, sf, hst1.trans hst2, hagf, hkff, hsig2.trans hsig1⟩
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, st, .refl st, hag, hkf, SigEq.refl st⟩

private theorem fastSafeReachablePlaced_sound
    {addrs : CliElfAddrs} {sa : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fp : FastProgPlaced} {m0 : Memory} {fs0 fsf : FastState} {s0 : State}
    (hsntt : SampleNttAddrsMatch addrs sa)
    (hreach : FastSafeReachablePlaced sa allowedSeed fp fs0 fsf)
    (hfp : FastProgSoundPlaced fp m0)
    (hag : fs0.Agrees s0)
    (hkf : m0.KeepsFrozen s0.mem) :
    ∃ sf : State,
      StepsAllBefore (SafeSampleNttState addrs allowedSeed) s0 sf ∧
      fsf.Agrees sf ∧
      m0.KeepsFrozen sf.mem ∧
      SigEq sf s0 := by
  induction hreach generalizing s0 with
  | refl _ => exact ⟨s0, .refl s0, hag, hkf, SigEq.refl s0⟩
  | pow2_avoid hrun hav =>
    obtain ⟨hke, hkd, hme, hmd, hmf⟩ := checkIcAvoidsSampleNtt_iff hav
    exact (fastRunPow2Cached_avoid_sound hsntt hfp (icachePlacedSound_empty fp) hag hkf hrun
      hke hkd hme hmd hmf).2
  | pow2_guard hrun hav =>
    obtain ⟨hke, hkd, hme, hmd⟩ := checkIcAvoidsOther4_iff hav
    exact (fastRunPow2Cached_guard_sound hsntt hfp (icachePlacedSound_empty fp) hag hkf hrun
      hke hkd hme hmd).2
  | trans _ _ ih1 ih2 =>
    obtain ⟨sm, hst1, hagm, hkfm, hsigm⟩ := ih1 hag hkf
    obtain ⟨sf, hst2, hagf, hkff, hsigf⟩ := ih2 hagm hkfm
    exact ⟨sf, hst1.trans hst2, hagf, hkff, hsigf.trans hsigm⟩

private theorem fastRunPow2CachedAbortSig_avoid_sound
    {addrs : CliElfAddrs} {sa : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fp : FastProgPlaced} {m0 : Memory} {k : Nat}
    {ic ic' : BinTree StepEntryPlaced} {st stf : AbortSigState} {s : State}
    (hsntt : SampleNttAddrsMatch addrs sa)
    (hfp : FastProgSoundPlaced fp m0)
    (hic : ICachePlacedSound fp ic)
    (hag : st.Agrees s)
    (hkf : m0.KeepsFrozen s.mem)
    (hrun : fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig fp k ic st = some (ic', stf))
    (hke : btGet progPlacedDepth ic' (sa.kyberEncapsVa.toNat / 4) = none)
    (hkd : btGet progPlacedDepth ic' (sa.kyberDecapsVa.toNat / 4) = none)
    (hme : btGet progPlacedDepth ic' (sa.mlkemEncaps1Va.toNat / 4) = none)
    (hmd : btGet progPlacedDepth ic' (sa.mlkemDecapsVa.toNat / 4) = none)
    (hmf : btGet progPlacedDepth ic' (sa.mlkemFromSeedVa.toNat / 4) = none) :
    ICachePlacedSound fp ic' ∧
    ∃ sf : State,
      StepsAllBefore (SafeSampleNttState addrs allowedSeed) s sf ∧
      stf.Agrees sf ∧
      m0.KeepsFrozen sf.mem := by
  induction k generalizing ic ic' st stf s with
  | zero =>
    unfold fastRunPow2CachedPlacedAbortSig at hrun
    cases hst : st.fs.status <;> rw [hst] at hrun
    · have hmono := fastStepCachedPlacedAbortSig_mono hrun
      obtain ⟨hic', s', hsem, hag', hkf'⟩ :=
        fastStepCachedPlacedAbortSig_sound hfp hic hag hkf hrun
      rcases hsntt with ⟨eqKe, eqKd, eqMf, eqMe, eqMd⟩
      have hsafe : SafeSampleNttState addrs allowedSeed s := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [eqKe, ← hag.1.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.kyberEncapsVa) hke).1
        · rw [eqKd, ← hag.1.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.kyberDecapsVa) hkd).1
        · rw [eqMe, ← hag.1.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.mlkemEncaps1Va) hme).1
        · rw [eqMd, ← hag.1.pc]
          exact pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.mlkemDecapsVa) hmd).1
        · intro heq
          rw [eqMf, ← hag.1.pc] at heq
          exact absurd heq (pc_ne_of_div4_ne (hmono _ (div4_lt_wordBound sa.mlkemFromSeedVa) hmf).1)
      exact ⟨hic', s', .step hsafe hsem (.refl s'), hag', hkf'⟩
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, s, .refl s, hag, hkf⟩
  | succ n ih =>
    unfold fastRunPow2CachedPlacedAbortSig at hrun
    cases hst : st.fs.status <;> rw [hst] at hrun
    · dsimp only at hrun
      cases hmid : fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig fp n ic st with
      | none => rw [hmid] at hrun; nomatch hrun
      | some p =>
        rcases p with ⟨ic1, st1⟩
        rw [hmid] at hrun
        have hm2 := fastRunPow2CachedPlacedAbortSig_mono hrun
        have hke1 := hm2 _ (div4_lt_wordBound sa.kyberEncapsVa) hke
        have hkd1 := hm2 _ (div4_lt_wordBound sa.kyberDecapsVa) hkd
        have hme1 := hm2 _ (div4_lt_wordBound sa.mlkemEncaps1Va) hme
        have hmd1 := hm2 _ (div4_lt_wordBound sa.mlkemDecapsVa) hmd
        have hmf1 := hm2 _ (div4_lt_wordBound sa.mlkemFromSeedVa) hmf
        obtain ⟨hic1, s1, hst1, hag1, hkf1⟩ := ih hic hag hkf hmid hke1 hkd1 hme1 hmd1 hmf1
        obtain ⟨hic2, sf, hst2, hagf, hkff⟩ := ih hic1 hag1 hkf1 hrun hke hkd hme hmd hmf
        exact ⟨hic2, sf, hst1.trans hst2, hagf, hkff⟩
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, s, .refl s, hag, hkf⟩

theorem checkFastAbortedNonEmptyStdout_sound
    {fs : FastState} {sf : State}
    (hag : fs.Agrees sf)
    (hchk : checkFastAbortedNonEmptyStdout fs = true) :
    sf.status = .Signaled fastSigAbrt ∧
      (ProcessOutcome.ofSignal fastSigAbrt sf).signal = some 6 ∧
      (ProcessOutcome.ofSignal fastSigAbrt sf).stdout ≠ [] := by
  unfold checkFastAbortedNonEmptyStdout at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨hsig, hne⟩
  have hst : sf.status = .Signaled fastSigAbrt := by
    rw [← hag.status]
    cases h : fs.status <;> simp [isSignaledWith, h] at hsig
    exact congrArg Arm64.ExecStatus.Signaled hsig
  have hstdout : ProcessOutcome.traceStreamBytes .stdout sf.trace ≠ [] := by
    rw [← hag.trace]
    intro heq
    rw [heq] at hne
    nomatch hne
  exact ⟨hst, rfl, hstdout⟩

theorem abort_stdout_ne_nil_and_no_stuck_of_elfFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp fastInp : Inputs} {k : Nat} {src : MkCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hinp : realInp = fastInp)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hreach : ElfCkptSafeReachablePlaced s allowedSeed fs fastInp src)
    (hok : checkElfFinalChunkPlacedAbortedStdoutNoSampleNtt s fs fastInp k src = true) :
    (∃ s0 out,
      elf.loadState (cliProcessInputs realInp) = .ok s0 ∧
      ProcessExitsWith (cliProgElf addrs) s0 out ∧
      out.signal = some 6 ∧
      out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  subst hinp
  unfold checkElfFinalChunkPlacedAbortedStdoutNoSampleNtt at hok
  dsimp only at hok
  cases hinit_h : initFastStateFromBasePlaced (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs)
      realInp with
  | none => rw [hinit_h] at hok; nomatch hok
  | some fs0 =>
    rw [hinit_h] at hok
    dsimp only at hok
    have hinit_e : initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) realInp = some fs0 := by
      rw [initFastStateFromBasePlaced_congr (e1 := elf) (e2 := headerElfOfFullPlaced fs)
        (prebuiltOfFullPlaced fs) realInp
        hv.entry_eq hv.phdrVaddr_eq hv.phent_eq hv.phnum_eq hv.brkStart_eq,
        hinit_h]
    cases hrun : fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSigB
        (prebuiltOfFullPlaced fs).prog k .empty
        { fs := src (prebuiltOfFullPlaced fs) fs0, sigMask := 0#64, sigPending := 0#64 } with
    | none => rw [hrun] at hok; nomatch hok
    | some p =>
      rcases p with ⟨ic', stf⟩
      rw [hrun] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hav, hchk⟩
      rw [← fastEvalInstAbortSig_eq_batched] at hrun
      obtain ⟨s0, hload, hag0, hfp⟩ := initFastStateFromBaseElf_sound_of_valid hv hinit_e
      obtain ⟨hm0, hp0, ha0⟩ := loadState_sig_defaults hload
      obtain ⟨sm, hpath1, hagm, hkfm, hsigm⟩ :=
        fastSafeReachablePlaced_sound hsntt (hreach fs0 hinit_h) hfp hag0 (keepsFrozen_refl _)
      have hagm_sig :
          ({ fs := src (prebuiltOfFullPlaced fs) fs0,
             sigMask := 0#64, sigPending := 0#64 } : AbortSigState).Agrees sm :=
        ⟨hagm, (hsigm.1.trans hm0).symm, (hsigm.2.1.trans hp0).symm, hsigm.2.2.trans ha0⟩
      obtain ⟨hke, hkd, hme, hmd, hmf⟩ := checkIcAvoidsSampleNtt_iff hav
      obtain ⟨_, sf, hpath2, hagf, _⟩ :=
        fastRunPow2CachedAbortSig_avoid_sound hsntt hfp
          (icachePlacedSound_empty (prebuiltOfFullPlaced fs).prog)
          hagm_sig hkfm hrun hke hkd hme hmd hmf
      have hpath := hpath1.trans hpath2
      obtain ⟨hst, hsig, hstdout⟩ := checkFastAbortedNonEmptyStdout_sound hagf.1 hchk
      refine ⟨⟨s0, ProcessOutcome.ofSignal fastSigAbrt sf, hload,
        ⟨sf, hpath.to_steps, Or.inr ⟨fastSigAbrt, hst, rfl⟩⟩, hsig, hstdout⟩, ?_⟩
      rintro ⟨s0', u, hload', hsteps_u, huRun, hstuck⟩
      rw [hload] at hload'
      injection hload' with hs0
      subst hs0
      have hsf_ne : sf.status ≠ .Running := by
        rw [hst]
        intro h
        cases h
      have hsafe_u := hpath.all_reachable_running hsf_ne hsteps_u huRun
      exact not_stuck_of_safeSampleNttState hSeedLen hTerm hsafe_u hstuck

end

end Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound
