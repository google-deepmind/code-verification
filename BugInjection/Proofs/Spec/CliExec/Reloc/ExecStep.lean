/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
public import BugInjection.Proofs.Spec.CliExec.Reloc.StateEq
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval

/-!
# Lightweight Executable Relocatable Stepper (`Reloc.ExecStep`)

Defines the executable cached relocatable stepper (`withForcedRelocState`, `relocStepCachedNoFork`,
`tryJoinLoop`, `relocTryJoinCbzBy`, `relocTryJoinCbz`, `relocStepCached`, `relocRunPow2Cached`,
`relocRunChunkCached`, `relocForkStep`) without importing `PlacedExecSound`, `CliBinaryPq`,
`VCVio`, `DY`, or `Symbolic`, keeping `Reloc.ElfRunCore` and every generated `Ckpt*.lean` /
`C*.lean` chunk file small and fast to load.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep

public section

set_option autoImplicit false

open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree btGet withForcedBinTree withForcedBinTree_eq
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced StepEntryPlaced btSetStepPlaced lookupStepEntryPlaced progPlacedDepth
  progPlacedWordBound
)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocState)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu (relocForkCbz)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall (RelocAbortSigState)
open BugInjection.Proofs.Spec.CliExec.Reloc.StateEq (
  isReadOnlyRelocInst relocStateEq relocStateEqNoMem relocStateEq_eq
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval (relocEvalInst relocEvalInstAbortSig)

/-- Forces `RelocState` and its three provenance `BinTree`s (`gprTags`, `vregTags`, `memTags`) to
constructor WHNF so multi-step kernel reduction does not accumulate unforced tag thunks. -/
@[inline, expose] def withForcedRelocState {α : Type} (st : RelocState) (k : RelocState → α) : α :=
  match st with
  | ⟨fs, ⟨g, v, m, r, n⟩⟩ =>
    withForcedBinTree g fun g' =>
    withForcedBinTree v fun v' =>
    withForcedBinTree m fun m' =>
      k ⟨fs, ⟨g', v', m', r, n⟩⟩

@[simp] theorem withForcedRelocState_eq {α : Type} (st : RelocState) (k : RelocState → α) :
    withForcedRelocState st k = k st := by
  rcases st with ⟨fs, ⟨g, v, m, r, n⟩⟩
  simp [withForcedRelocState, withForcedBinTree_eq]

/-- Single non-forking cached step using `relocEvalInst`. -/
@[expose] def relocStepCachedNoFork (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (st : RelocState) : Option (BinTree StepEntryPlaced × RelocState) :=
  match st.fs.status with
  | .Running =>
    let va := st.fs.pc.toNat
    if va % 4 == 0 && decide (va / 4 < progPlacedWordBound) then
      let idx := va / 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        match relocEvalInst inst st with
        | some st' => withForcedRelocState st' fun st'' => some (ic, st'')
        | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            match relocEvalInst inst st with
            | some st' => withForcedRelocState st' fun st'' => some (ic', st'')
            | none => none
          | .unmapped => none
    else none
  | _ => none

/-- Single non-forking read-only cached step using `relocEvalInst` (only accepts instructions with
`isReadOnlyRelocInst inst = true`, guaranteeing `SameHeavyState`). -/
@[expose] def relocStepCachedNoForkReadOnly (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (st : RelocState) : Option (BinTree StepEntryPlaced × RelocState) :=
  match st.fs.status with
  | .Running =>
    let va := st.fs.pc.toNat
    if va % 4 == 0 && decide (va / 4 < progPlacedWordBound) then
      let idx := va / 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        if !isReadOnlyRelocInst inst then none
        else match relocEvalInst inst st with
        | some st' => withForcedRelocState st' fun st'' => some (ic, st'')
        | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            if !isReadOnlyRelocInst inst then none
            else match relocEvalInst inst st with
            | some st' => withForcedRelocState st' fun st'' => some (ic', st'')
            | none => none
          | .unmapped => none
    else none
  | _ => none

/-- Bounded reconvergence loop stepping whichever branch has smaller PC (up to `fuel` total steps)
until both branches reach the exact same `RelocState` (`relocStateEqNoMem st0 st1 = true`, sound
whenever `stepNoFork` preserves `SameHeavyState`). -/
@[expose] def tryJoinLoop
    (stepNoFork : FastProgPlaced → BinTree StepEntryPlaced → RelocState →
      Option (BinTree StepEntryPlaced × RelocState))
    (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → RelocState → RelocState →
      Option (BinTree StepEntryPlaced × RelocState)
  | fuel, ic, st0, st1 =>
    if st0.fs.pc == st1.fs.pc && relocStateEqNoMem st0 st1 then
      some (ic, st0)
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if st0.fs.pc.toNat ≤ st1.fs.pc.toNat then
          match stepNoFork fp ic st0 with
          | some (ic1, st0') => tryJoinLoop stepNoFork fp fuel' ic1 st0' st1
          | none => none
        else
          match stepNoFork fp ic st1 with
          | some (ic1, st1') => tryJoinLoop stepNoFork fp fuel' ic1 st0 st1'
          | none => none

/-- Attempt bounded `cbz`-diamond reconvergence (up to 64 total steps across both branches) under a
caller-provided read-only non-forking cached stepper. -/
@[expose] def relocTryJoinCbzBy
    (stepNoFork : FastProgPlaced → BinTree StepEntryPlaced → RelocState →
      Option (BinTree StepEntryPlaced × RelocState))
    (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced) (st0 st1 : RelocState) :
    Option (BinTree StepEntryPlaced × RelocState) :=
  tryJoinLoop stepNoFork fp 64 ic st0 st1

/-- Attempt bounded `cbz`-diamond reconvergence under `relocStepCachedNoForkReadOnly`. -/
@[expose] def relocTryJoinCbz (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (st0 st1 : RelocState) : Option (BinTree StepEntryPlaced × RelocState) :=
  relocTryJoinCbzBy relocStepCachedNoForkReadOnly fp ic st0 st1

/-- Single cached step on `RelocState`: tries `relocEvalInst`, and on failure tries `relocForkCbz`
followed by bounded reconvergence `relocTryJoinCbz`. -/
@[expose] def relocStepCached (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (st : RelocState) : Option (BinTree StepEntryPlaced × RelocState) :=
  match st.fs.status with
  | .Running =>
    let va := st.fs.pc.toNat
    if va % 4 == 0 && decide (va / 4 < progPlacedWordBound) then
      let idx := va / 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        match relocEvalInst inst st with
        | some st' => withForcedRelocState st' fun st'' => some (ic, st'')
        | none =>
          match relocForkCbz inst st with
          | some (st0, st1) => relocTryJoinCbz fp ic st0 st1
          | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            match relocEvalInst inst st with
            | some st' => withForcedRelocState st' fun st'' => some (ic', st'')
            | none =>
              match relocForkCbz inst st with
              | some (st0, st1) => relocTryJoinCbz fp ic' st0 st1
              | none => none
          | .unmapped => none
    else none
  | _ => none

/-- Execute up to `2 ^ k` relocatable steps by recursive doubling, threading the instruction cache. -/
@[expose] def relocRunPow2Cached (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → RelocState → Option (BinTree StepEntryPlaced × RelocState)
  | 0, ic, st =>
    match st.fs.status with
    | .Running => relocStepCached fp ic st
    | _ => some (ic, st)
  | k + 1, ic, st =>
    match st.fs.status with
    | .Running =>
      match relocRunPow2Cached fp k ic st with
      | some (ic1, st1) => relocRunPow2Cached fp k ic1 st1
      | none => none
    | _ => some (ic, st)

/-- Execute a `2 ^ k`-step relocatable chunk starting from an empty instruction cache. -/
@[expose] def relocRunChunkCached (fp : FastProgPlaced) (k : Nat) (st : RelocState) :
    Option RelocState :=
  match relocRunPow2Cached fp k .empty st with
  | some (_, st') => some st'
  | none => none

/-- Explicit `cbz` branch fork for non-reconverging tagged `cbz` sites. -/
@[expose] def relocForkStep (fp : FastProgPlaced) (st : RelocState) :
    Option (RelocState × RelocState) :=
  match st.fs.status with
  | .Running =>
    let va := st.fs.pc.toNat
    if va % 4 == 0 && decide (va / 4 < progPlacedWordBound) then
      match lookupStepEntryPlaced fp (va / 4) with
      | .instr inst => relocForkCbz inst st
      | .unmapped => none
    else none
  | _ => none

/-! ## Signal-Tracking Abort-Tail Cached Steppers -/

/-- Structural equality on `RelocAbortSigState`. -/
@[expose] def relocAbortSigStateEq (a b : RelocAbortSigState) : Bool :=
  a.sigMask == b.sigMask && a.sigPending == b.sigPending && relocStateEq a.st b.st

theorem relocAbortSigStateEq_eq {a b : RelocAbortSigState}
    (h : relocAbortSigStateEq a b = true) : a = b := by
  rcases a with ⟨st1, m1, p1⟩; rcases b with ⟨st2, m2, p2⟩
  simp only [relocAbortSigStateEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, h.1.2, relocStateEq_eq h.2]

/-- Fast structural equality on `RelocAbortSigState` omitting heavy memory/tag/OS-log fields. -/
@[expose] def relocAbortSigStateEqNoMem (a b : RelocAbortSigState) : Bool :=
  a.sigMask == b.sigMask && a.sigPending == b.sigPending && relocStateEqNoMem a.st b.st

/-- Single read-only non-forking cached step on `RelocAbortSigState`. -/
@[expose] def relocStepCachedAbortSigNoFork (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (ast : RelocAbortSigState) : Option (BinTree StepEntryPlaced × RelocAbortSigState) :=
  match ast.st.fs.status with
  | .Running =>
    let va := ast.st.fs.pc.toNat
    if va % 4 == 0 && decide (va / 4 < progPlacedWordBound) then
      let idx := va / 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        if !isReadOnlyRelocInst inst then none
        else match relocEvalInstAbortSig inst ast with
        | some ast' => some (ic, ast')
        | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            if !isReadOnlyRelocInst inst then none
            else match relocEvalInstAbortSig inst ast with
            | some ast' => some (ic', ast')
            | none => none
          | .unmapped => none
    else none
  | _ => none

/-- Bounded `cbz`-diamond reconvergence loop on `RelocAbortSigState` using `relocAbortSigStateEqNoMem`. -/
@[expose] def tryJoinLoopAbortSig (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → RelocAbortSigState → RelocAbortSigState →
      Option (BinTree StepEntryPlaced × RelocAbortSigState)
  | fuel, ic, ast0, ast1 =>
    if ast0.st.fs.pc == ast1.st.fs.pc && relocAbortSigStateEqNoMem ast0 ast1 then
      some (ic, ast0)
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if ast0.st.fs.pc.toNat ≤ ast1.st.fs.pc.toNat then
          match relocStepCachedAbortSigNoFork fp ic ast0 with
          | some (ic1, ast0') => tryJoinLoopAbortSig fp fuel' ic1 ast0' ast1
          | none => none
        else
          match relocStepCachedAbortSigNoFork fp ic ast1 with
          | some (ic1, ast1') => tryJoinLoopAbortSig fp fuel' ic1 ast0 ast1'
          | none => none

/-- Single cached step on `RelocAbortSigState` with bounded `cbz` reconvergence. -/
@[expose] def relocStepCachedAbortSig (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (ast : RelocAbortSigState) : Option (BinTree StepEntryPlaced × RelocAbortSigState) :=
  match ast.st.fs.status with
  | .Running =>
    let va := ast.st.fs.pc.toNat
    if va % 4 == 0 && decide (va / 4 < progPlacedWordBound) then
      let idx := va / 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        match relocEvalInstAbortSig inst ast with
        | some ast' => some (ic, ast')
        | none =>
          match relocForkCbz inst ast.st with
          | some (st0, st1) =>
            tryJoinLoopAbortSig fp 64 ic { ast with st := st0 } { ast with st := st1 }
          | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            match relocEvalInstAbortSig inst ast with
            | some ast' => some (ic', ast')
            | none =>
              match relocForkCbz inst ast.st with
              | some (st0, st1) =>
                tryJoinLoopAbortSig fp 64 ic' { ast with st := st0 } { ast with st := st1 }
              | none => none
          | .unmapped => none
    else none
  | _ => none

/-- Execute up to `2 ^ k` signal-tracking abort-tail steps by recursive doubling. -/
@[expose] def relocRunPow2CachedAbortSig (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → RelocAbortSigState →
      Option (BinTree StepEntryPlaced × RelocAbortSigState)
  | 0, ic, ast =>
    match ast.st.fs.status with
    | .Running => relocStepCachedAbortSig fp ic ast
    | _ => some (ic, ast)
  | k + 1, ic, ast =>
    match ast.st.fs.status with
    | .Running =>
      match relocRunPow2CachedAbortSig fp k ic ast with
      | some (ic1, ast1) => relocRunPow2CachedAbortSig fp k ic1 ast1
      | none => none
    | _ => some (ic, ast)

end

end BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep
