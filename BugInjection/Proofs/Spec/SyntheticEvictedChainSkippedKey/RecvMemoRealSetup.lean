/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoSetup -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs

/-!
# Real-Primitive Protocol Setup Normalization to `r0`

Reduces `r : ProtocolSetup` under `DefsReal.evictedCompFitsReal` to the reference setup `r0`
across trace, state, salt, trial, and collision predicates.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup

open scoped DY.Libsignal.Composed
open DY (Bytes ExecTrace)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost VisEntry PreKeyFields PreKeyRep Step
   setupTrace setupRandoms setupSent setupSecret setupPublic runTrace
   storedStates availableStates ownKeys principalTerms prefixTerms honestSaltsOf
   whisperTrials bobTrials MemoCollisionOn RecvCollisionOn)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanPreKeyRep cleanRecvTerm)

public section

set_option autoImplicit false

theorem r_alice_eq_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) : r.alice = "alice" :=
  hfit.2.1

theorem r_bob_eq_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) : r.bob = "bob" :=
  hfit.2.2.1

theorem r_withOpk_eq_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) : r.withOpk = false :=
  hfit.1.1.2.1

theorem setupTrace_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) :
    setupTrace r = setupTrace r0 := by
  unfold setupTrace
  rw [r_alice_eq_real hfit, r_bob_eq_real hfit, r_withOpk_eq_real hfit]
  rfl

theorem runTrace_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) (ss : List Step) :
    runTrace r ss = runTrace r0 ss := by
  unfold runTrace
  rw [setupTrace_eq_r0_real hfit]

theorem storedStates_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) (tr : ExecTrace) :
    storedStates r tr = storedStates r0 tr := by
  unfold storedStates
  rw [setupTrace_eq_r0_real hfit]

theorem availableStates_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) (tr : ExecTrace) :
    availableStates r tr = availableStates r0 tr := by
  unfold availableStates
  rw [storedStates_eq_r0_real hfit]

theorem honestSaltsOf_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) (ss : List Step) :
    honestSaltsOf r ss = honestSaltsOf r0 ss := by
  unfold honestSaltsOf
  rw [setupTrace_eq_r0_real hfit]

theorem setupSecret_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) (i : Nat) :
    setupSecret r i = setupSecret r0 i := by
  unfold setupSecret setupRandoms
  rw [setupTrace_eq_r0_real hfit]

theorem setupPublic_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) (i : Nat) :
    setupPublic r i = setupPublic r0 i := by
  unfold setupPublic setupSent
  rw [setupTrace_eq_r0_real hfit]

theorem cleanRecvTerm_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r)
    (cls : Nat → Nat) (spqrIdxs : Nat → UInt32) (k : Nat) :
    cleanRecvTerm r cls spqrIdxs k = cleanRecvTerm r0 cls spqrIdxs k := by
  unfold cleanRecvTerm
  rw [runTrace_eq_r0_real hfit]

theorem cleanPreKeyRep_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r)
    (cls : Nat → Nat) (spqrIdxs : Nat → UInt32) :
    cleanPreKeyRep r cls spqrIdxs = cleanPreKeyRep r0 cls spqrIdxs := by
  unfold cleanPreKeyRep
  rw [runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]

theorem principalTerms_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r)
    (tr : ExecTrace) (vis : List VisEntry) :
    principalTerms r tr vis = principalTerms r0 tr vis := by
  unfold principalTerms
  rw [storedStates_eq_r0_real hfit]

theorem prefixTerms_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r)
    (tr : ExecTrace) (vis : List VisEntry) :
    prefixTerms r tr vis = prefixTerms r0 tr vis := by
  unfold prefixTerms
  rw [principalTerms_eq_r0_real hfit]

theorem memoCollisionOn_eq_r0_real {i : ExternInterpretation} {iw : cliCompShape.Interp}
    {r : ProtocolSetup} (hfit : evictedCompFitsReal iw r)
    (S : OpaqueSymbolSemantics) (g : Ghost) (known : Bytes → Prop)
    (tr : ExecTrace) (vis : List VisEntry) (newTerms newPts : List Bytes) :
    MemoCollisionOn i r S g known tr vis newTerms newPts ↔
      MemoCollisionOn i r0 S g known tr vis newTerms newPts := by
  unfold MemoCollisionOn
  rw [prefixTerms_eq_r0_real hfit]

theorem ownKeys_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r)
    (tr : ExecTrace) (st : DY.Libsignal.TripleRatchet.TRState)
    (msg : DY.Libsignal.TripleRatchet.TRSignalMsg) :
    ownKeys r tr st msg = ownKeys r0 tr st msg := by
  unfold ownKeys
  rw [availableStates_eq_r0_real hfit]

theorem whisperTrials_eq_r0_real {i : ExternInterpretation} {iw : cliCompShape.Interp}
    {r : ProtocolSetup} (hfit : evictedCompFitsReal iw r)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr : ExecTrace) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg) :
    whisperTrials i r S g tr msg = whisperTrials i r0 S g tr msg := by
  unfold whisperTrials
  simp only [availableStates_eq_r0_real hfit, ownKeys_eq_r0_real hfit]

theorem bobTrials_eq_r0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r)
    (tr : ExecTrace) (p : PreKeyFields) (x : PreKeyRep)
    (msg : DY.Libsignal.TripleRatchet.TRSignalMsg) :
    bobTrials r tr p x msg = bobTrials r0 tr p x msg := by
  have hopk : r.withOpk = false := r_withOpk_eq_real hfit
  have hopk0 : r0.withOpk = false := rfl
  unfold bobTrials ProtocolSetup.ikAPubTerm ProtocolSetup.ikBPubTerm ProtocolSetup.spkSecTerm ProtocolSetup.ikBSecTerm ProtocolSetup.pqskSecTerm ProtocolSetup.opkSecTerm
  rw [hopk, hopk0]
  cases p.preKeyId <;>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.all_none,
      setupPublic_eq_r0_real hfit, setupSecret_eq_r0_real hfit]

theorem recvCollisionOn_eq_r0_real {i : ExternInterpretation} {iw : cliCompShape.Interp}
    {r : ProtocolSetup} (hfit : evictedCompFitsReal iw r)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr : ExecTrace) (vis : List VisEntry) (salts : List Bytes) (t : Bytes) :
    RecvCollisionOn i r S g tr vis salts t ↔
      RecvCollisionOn i r0 S g tr vis salts t := by
  unfold RecvCollisionOn
  cases DY.Libsignal.TripleRatchet.parseTrSignalMsg t with
  | none => exact memoCollisionOn_eq_r0_real hfit S g _ tr vis [t] []
  | some msg =>
    dsimp only
    rw [whisperTrials_eq_r0_real hfit, memoCollisionOn_eq_r0_real hfit]

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
