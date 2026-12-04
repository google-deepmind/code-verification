/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.Statement
import Symbolic.Proofs.Swarm.UA.Core.VariantDefs

/-!
# Collision Monotonicity and Rejected-Run Explanation Lemmas

Basic list-extension lemmas for `CollisionAfterExplainedPrefix`, `MatchesEvents`, `Explains` on
rejected runs, and `ReadCollisionCli`, instantiated from `UA.Core.VariantDefs`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.RAB.Base

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (ExecTrace)
open _root_.DY.Libsignal.HwEvents (RunEvent CliEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs
  (collisionAtCliM_append matchesEventsAtM_snoc_rejected matchesEventsM_snoc_rejected
   explainsM_snoc_rejected readCollisionCliM_append)

theorem collisionAtCli_append {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {evs : List CliEvent} (more : List CliEvent) (h : CollisionAfterExplainedPrefix interp r S evs) :
    CollisionAfterExplainedPrefix interp r S (evs ++ more) :=
  collisionAtCliM_append (m := .full) more h

theorem matchesEventsAt_snoc_rejected {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIds} {ev : RunEvent} (hrej : RunRejected ev)
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsAt interp r S g initIds tr ss evs vis) :
    MatchesEventsAt interp r S g initIds tr ss (evs ++ [.run ev]) vis :=
  matchesEventsAtM_snoc_rejected (m := .full) hrej h

theorem matchesEvents_snoc_rejected {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ev : RunEvent} (hrej : RunRejected ev) {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEvents interp r S g tr ss evs vis) :
    MatchesEvents interp r S g tr ss (evs ++ [.run ev]) vis :=
  matchesEventsM_snoc_rejected (m := .full) hrej h

/-- A rejected run extends an explanation with zero additional model steps. -/
theorem explains_snoc_rejected {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEvent} {ev : RunEvent}
    (hrej : RunRejected ev) (h : Explains interp r S g ss vis evs) :
    Explains interp r S g ss vis (evs ++ [.run ev]) :=
  explainsM_snoc_rejected (m := .full) hrej h

theorem readCollisionCli_append {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss₁ : List Step} {evs : List CliEvent} (ss₂ : List Step) (more : List CliEvent)
    (h : ReadCollisionCli interp r S g ss₁ evs) :
    ReadCollisionCli interp r S g (ss₁ ++ ss₂) (evs ++ more) :=
  readCollisionCliM_append (m := .full) ss₂ more h

end Symbolic.Proofs.Swarm.UA.BI.RAB.Base
