/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.G.XlateSteps -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
import Symbolic.Proofs.Swarm.UA.XlateInv

/-!
# Explanation Translation to Move Traces

Instantiates `Symbolic.Proofs.Swarm.UA.XlateInv` at `UAMode.full` to prove
`xlate_inv_b_of : BrkMovesExist -> XlateInvSpecB` and export the shared translation helpers.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.XlateInv

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup OpaqueSymbolSemantics Ghost Step
  VisEntry BundlePreKeyIds activeBundleIds BytesMatchEntry EventMatchesEntry RunMatches
  MatchesEvents StepsWF runSteps)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (XlateInvSpecB)
open Symbolic.Proofs.Swarm.UA.BI.G.XlateSteps (BrkMovesExist)

theorem matchesEvents_snoc_run1 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {s : Step} {ev : RunEvent} {v : List VisEntry}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEvents interp r S g tr ss evs vis)
    (hrm : RunMatches interp r S g (runSteps ss tr) s ev v (activeBundleIds evs)) :
    MatchesEvents interp r S g tr (ss ++ [s]) (evs ++ [.run ev]) (vis ++ v) :=
  Symbolic.Proofs.Swarm.UA.XlateInv.matchesEventsM_snoc_run1 (m := .full) h hrm

theorem stepsWF_split_append :
    ∀ (pre ss : List Step) (tr : ExecTrace),
      StepsWF (pre ++ ss) tr ↔ StepsWF pre tr ∧ StepsWF ss (runSteps pre tr) :=
  Symbolic.Proofs.Swarm.UA.XlateInv.stepsWF_split_append

theorem forall₂_rng_of_bytesMatchEntry {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds} :
    ∀ {pieces : List HwBytes} {drs : List VisEntry},
      List.Forall₂ (fun p ve => BytesMatchEntry interp r S g .rng p ve initIds) pieces drs →
      List.Forall₂ (EventMatchesEntry interp r S g) (pieces.map .rng) drs ∧
        (∀ vd ∈ drs, vd.kind = .rng) :=
  Symbolic.Proofs.Swarm.UA.XlateInv.forall₂_rng_of_bytesMatchEntry

theorem forall₂_append_join {α β : Type} {R : α → β → Prop} :
    ∀ {a₁ a₂ : List α} {b₁ b₂ : List β},
      List.Forall₂ R a₁ b₁ → List.Forall₂ R a₂ b₂ → List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) :=
  Symbolic.Proofs.Swarm.UA.XlateInv.forall₂_append_join

theorem schedFits_prefix {c₁ c₂ : List (Participant × Bool)}
    {who : List Participant} {ok : Nat → Bool}
    (h : SchedFits (c₁ ++ c₂) who ok) : SchedFits c₁ who ok :=
  Symbolic.Proofs.Swarm.UA.XlateInv.schedFits_prefix h

/-- Every clean `Explains` witness translates to a clean `ExplainsCli` witness with the same
`runTrace`, `honestSalts`, `prefixTerms`, and `plaintextTerms`, given `BrkMovesExist`. -/
theorem xlate_inv_b_of (hbrk : BrkMovesExist) : XlateInvSpecB :=
  Symbolic.Proofs.Swarm.UA.XlateInv.xlate_inv_m (m := .full) (fun _ => hbrk)

end Symbolic.Proofs.Swarm.UA.BI.G.XlateInv
