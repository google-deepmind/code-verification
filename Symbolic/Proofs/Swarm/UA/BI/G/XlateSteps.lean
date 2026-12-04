/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.XlateSteps -- proof-setup: allow-public-import

/-!
# Translation Accumulator Step Lemmas (`.full` Compatibility Re-Exports)

Thin `.full` instantiations and compatibility re-exports of `AccInvM`, `BrkMoveFor`,
`BrkMovesExist`, and the accumulator step lemmas from `Symbolic.Proofs.Swarm.UA.XlateSteps` and
`Symbolic.Proofs.Swarm.UA.Core.VariantDefs`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.XlateSteps

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal.HwEvents (MachineEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics
  Ghost Step Move VisEntry BundlePreKeyIds EnvMatches MatchesEventsAt MatchesEvents StepsWF Clean
  setupTrace runTrace runTraceMoves honestKeysFrom honestKeysOf eventIdx)
open Symbolic.Swarm.CREF (SemReady)
open Symbolic.Proofs.Swarm.UA.Defs (flatEvents)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (UAMode matchesEventsAtM_append_invisible
  matchesEventsM_append_invisible)
open Symbolic.Proofs.Swarm.UA.XlateSteps (VisSendPtEq AccInvM)

theorem matchesEventsAt_append_invisible {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Step} (hinv : ∀ x ∈ pre, x.cls = .invisible)
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEventsAt interp r S g initIds tr ss evs vis) :
    MatchesEventsAt interp r S g initIds tr (ss ++ pre) evs vis :=
  matchesEventsAtM_append_invisible (m := .full) hinv h

theorem matchesEvents_append_invisible {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Step} (hinv : ∀ x ∈ pre, x.cls = .invisible)
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (h : MatchesEvents interp r S g tr ss evs vis) :
    MatchesEvents interp r S g tr (ss ++ pre) evs vis :=
  matchesEventsM_append_invisible (m := .full) hinv h

abbrev AccInv (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool) (g : Ghost)
    (evs_acc : List CliEvent) (ss_acc : List Step) (vis_acc : List VisEntry)
    (τ : List MachineEvent) (ms : List Move) : Prop :=
  AccInvM .full interp r S who ok g evs_acc ss_acc vis_acc τ ms

theorem accInv_nil {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hwf : ProtocolSetupWF r) (hS : SemReady interp r S) (who : List Participant) (ok : Nat → Bool)
    {g : Ghost} (hcompat : _root_.DY.Libsignal.Composed.Refinement.GhostAndSemMatchSetup interp r S g) :
    AccInv interp r S who ok g [] [] [] [] [] :=
  Symbolic.Proofs.Swarm.UA.XlateSteps.accInvM_nil (m := .full) hwf hS who ok hcompat

theorem accInv_step_hidden {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc evs_new : List CliEvent} {ss_acc : List Step} {vis_acc v : List VisEntry}
    {τ : List MachineEvent} {ms : List Move} {m : Move} {s : Step}
    (h : AccInv interp r S who ok g evs_acc ss_acc vis_acc τ ms)
    (hnext : m.next (runTraceMoves r ms) = s.next (runTraceMoves r ms))
    (hvis : m.vis (runTraceMoves r ms) = [])
    (hppath : m.prekeyPath? = none) (hsload : m.stateLoad? = none)
    (hkm : ∀ tr : ExecTrace, honestKeysFrom tr [m] = [])
    (hks : ∀ tr : ExecTrace, honestKeysOf tr [s] = [])
    (hfe : flatEvents evs_new = [])
    (hvpt : VisSendPtEq [] v)
    (hcl : Clean interp r S who ok g (ms ++ [m]) τ)
    (hmev : MatchesEvents interp r S g (setupTrace r) (ss_acc ++ [s]) (evs_acc ++ evs_new)
      (vis_acc ++ v)) :
    AccInv interp r S who ok g (evs_acc ++ evs_new) (ss_acc ++ [s]) (vis_acc ++ v) τ
      (ms ++ [m]) :=
  Symbolic.Proofs.Swarm.UA.XlateSteps.accInvM_step_hidden (mode := .full) h hnext hvis hppath
    hsload hkm hks hfe hvpt hcl hmev

theorem accInv_step_network {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent} {ss_acc : List Step} {vis_acc : List VisEntry}
    {τ : List MachineEvent} {ms : List Move} (msg : _root_.DY.Bytes)
    (hpre : (Step.network msg).PreCond (runTrace r ss_acc))
    (h : AccInv interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    AccInv interp r S who ok g evs_acc (ss_acc ++ [.network msg]) vis_acc τ
      (ms ++ [.attackerSend msg]) :=
  Symbolic.Proofs.Swarm.UA.XlateSteps.accInvM_step_network (m := .full) msg hpre h

theorem accInv_step_invisible_list {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent}
    {pre rest : List Step} (hinv : ∀ x ∈ pre, x.cls = .invisible)
    {ss_acc : List Step} (hwf : StepsWF (pre ++ rest) (runTrace r ss_acc))
    {vis_acc : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (h : AccInv interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    ∃ ms', AccInv interp r S who ok g evs_acc (ss_acc ++ pre) vis_acc τ ms' :=
  Symbolic.Proofs.Swarm.UA.XlateSteps.accInvM_step_invisible_list (m := .full) (rest := rest)
    hinv hwf h

theorem exists_network_next_of_invert {s : Step} {tr : ExecTrace}
    (hs : (∃ h, s = .invertDH h) ∨ ∃ h, s = .invertKEM h) (hok : s.ok tr = true) :
    ∃ sk : _root_.DY.Bytes, s.next tr = (Step.network sk).next tr :=
  Symbolic.Proofs.Swarm.UA.XlateSteps.exists_network_next_of_invert hs hok

theorem accInv_step_invert {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent} {ev : EnvEvent} {s : Step} {ss_acc : List Step}
    {vis_acc v : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (hs : (∃ h, s = .invertDH h) ∨ ∃ h, s = .invertKEM h)
    (hok : s.ok (runTrace r ss_acc) = true)
    (hs_pre : s.PreCond (runTrace r ss_acc))
    (hfe : flatEvents [.env ev] = [])
    (hvpt : VisSendPtEq [] v)
    (hem : EnvMatches interp r S g (runTrace r ss_acc) s ev v)
    (h : AccInv interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    ∃ m, AccInv interp r S who ok g (evs_acc ++ [.env ev]) (ss_acc ++ [s]) (vis_acc ++ v) τ
      (ms ++ [m]) :=
  Symbolic.Proofs.Swarm.UA.XlateSteps.accInvM_step_invert hs hok hs_pre hfe hvpt hem h

abbrev BrkMoveFor := Symbolic.Proofs.Swarm.UA.Core.VariantDefs.BrkMoveFor

abbrev BrkMovesExist := Symbolic.Proofs.Swarm.UA.Core.VariantDefs.BrkMovesExist

theorem eventIdx_brk_none {s : Step} (hs : s = .breakDH ∨ s = .breakKEM)
    (p : _root_.DY.Libsignal.PQXDH.PQXDHEvent → Bool)
    (hpDH : p .BrokenDH = false) (hpKEM : p .BrokenKEM = false) (tr : ExecTrace) :
    eventIdx p tr (s.next tr) = none :=
  Symbolic.Proofs.Swarm.UA.XlateSteps.eventIdx_brk_none hs p hpDH hpKEM tr

theorem accInv_step_brk {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent} {ev : EnvEvent} {s : Step} {m : Move} {ss_acc : List Step}
    {vis_acc : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (hm : BrkMoveFor m s) (hs : s = .breakDH ∨ s = .breakKEM)
    (hs_pre : s.PreCond (runTrace r ss_acc))
    (hfe : flatEvents [.env ev] = [])
    (hem : EnvMatches interp r S g (runTrace r ss_acc) s ev [])
    (h : AccInv interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    AccInv interp r S who ok g (evs_acc ++ [.env ev]) (ss_acc ++ [s]) vis_acc τ (ms ++ [m]) :=
  Symbolic.Proofs.Swarm.UA.XlateSteps.accInvM_step_brk hm hs hs_pre hfe hem h

end Symbolic.Proofs.Swarm.UA.BI.G.XlateSteps
