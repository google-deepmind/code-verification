/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.PureCRel -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.Faithful -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
import Symbolic.Proofs.Swarm.CREF.TR.PureCanon
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.CREF.TR.SlotsZ6Pure
import Symbolic.Proofs.Swarm.CREF.Cli.World.XplTransferPure

/-!
# Quiet Trace Extension Transfer Lemmas

Defines `QuietExt` for trace extensions that add no session state, session PQXDH, Triple Ratchet,
or composed events, and proves invariance of `PureAliceInitPending`, `PureCRecRel`, `PureCRecRelH`,
`availableStates`, and `CHist`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.IniSndPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

namespace XplQuiet

open TripleRatchet (TREvent TRState)
open PQXDH (PQXDHEvent)

abbrev QStE := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev QTrE := ProtocolEvent.ExecEntryT TREvent
abbrev QCE := ProtocolEvent.ExecEntryT ComposedEvent

/-- `tr'` extends `tr` without adding session state, session PQXDH, Triple Ratchet, or composed events. -/
@[expose] def QuietExt (tr tr' : ExecTrace) : Prop :=
  tr ≤ tr' ∧ ∀ i, tr.length ≤ i → i < tr'.length →
    (tr'.at? i : Option QStE) = none ∧ Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.NonSessionPQAt tr' i ∧
      (tr'.at? i : Option QTrE) = none ∧ (tr'.at? i : Option QCE) = none

theorem quietExt_len {tr tr' : ExecTrace} (h : QuietExt tr tr') : tr.length ≤ tr'.length :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quietExt_len h

theorem quietExt_at?_lt {EntryT : Type} [TraceEntryHas EntryT ExecTrace.Entry] {tr tr' : ExecTrace}
    (h : QuietExt tr tr') {j : Nat} (hj : j < tr.length) :
    (tr'.at? j : Option EntryT) = tr.at? j :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quietExt_at?_lt h hj

theorem at?_none_of_ge {EntryT : Type} [TraceEntryHas EntryT ExecTrace.Entry]
    {tr : ExecTrace} {j : Nat} (hj : tr.length ≤ j) : (tr.at? j : Option EntryT) = none :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.at?_none_of_ge hj

theorem quietExt_refl (tr : ExecTrace) : QuietExt tr tr :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quietExt_refl tr

theorem quietExt_trans {tr₁ tr₂ tr₃ : ExecTrace} (h₁ : QuietExt tr₁ tr₂) (h₂ : QuietExt tr₂ tr₃) :
    QuietExt tr₁ tr₃ :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quietExt_trans h₁ h₂

theorem quietExt_of_noSessionEffect {tr : ExecTrace} {m : Move} (h : NoSessionEffect tr m) :
    QuietExt tr (m.next tr) :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quietExt_of_noSessionEffect h

theorem quietExt_of_movesFrom :
    ∀ (tr : ExecTrace) (δ : List Move), MovesFrom (fun tr m => NoSessionEffect tr m) tr δ →
      QuietExt tr (runMoves δ tr).1 :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quietExt_of_movesFrom

theorem quietExt_st {tr tr' : ExecTrace} (h : QuietExt tr tr') (j : Nat) :
    (tr'.at? j : Option QStE) = tr.at? j :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quietExt_st h j

theorem quietExt_tr {tr tr' : ExecTrace} (h : QuietExt tr tr') (j : Nat) :
    (tr'.at? j : Option QTrE) = tr.at? j :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quietExt_tr h j

theorem q_run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 =
      match (x.run tr).1 with
      | none => none
      | some a => ((f a).run (x.run tr).2.val).1 := by
  rw [Symbolic.Swarm.CREF.CliPure.PureXplQuiet.q_run_bind_fst]; cases (x.run tr).1 <;> rfl

theorem q_getGlobalState_fst (stateIdx : Nat) (tr : ExecTrace) :
    ((PersistentGlobalState.getGlobalState stateIdx :
      Traceful (PersistentLocalState.LocalState TRState)).run tr).1 =
      (tr.at? stateIdx : Option QStE).map (·.st) :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.q_getGlobalState_fst stateIdx tr

theorem quiet_getLocalState {tr tr' : ExecTrace} (h : QuietExt tr tr') (p : Participant)
    (stateIdx : Nat) :
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr').1 =
      ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_getLocalState h p stateIdx

theorem q_all_congr_mem {l : List Nat} {f g : Nat → Bool} (h : ∀ j ∈ l, f j = g j) :
    l.all f = l.all g :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.q_all_congr_mem h

theorem q_any_congr_mem {l : List Nat} {f g : Nat → Bool} (h : ∀ j ∈ l, f j = g j) :
    l.any f = l.any g :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.q_any_congr_mem h

theorem quiet_isCurrentSnapshot {tr tr' : ExecTrace} (h : QuietExt tr tr') (stateIdx : Nat) :
    TripleRatchet.isCurrentSnapshot tr' stateIdx = TripleRatchet.isCurrentSnapshot tr stateIdx :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_isCurrentSnapshot h stateIdx

theorem quiet_someEventOnTraceB {tr tr' : ExecTrace} (h : QuietExt tr tr') (P : TREvent → Bool) :
    (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) tr' P = (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) tr P :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_someEventOnTraceB h P

theorem quiet_eventLoggedAt {tr tr' : ExecTrace} (h : QuietExt tr tr') (ev : TREvent) (i : Nat) :
    tr'.EventLoggedAt ev i ↔ tr.EventLoggedAt ev i :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_eventLoggedAt h ev i

theorem quiet_getMessageSentAt {tr tr' : ExecTrace} (h : QuietExt tr tr') {i : Nat} {x : DY.Bytes}
    (hi : tr.getMessageSentAt i = some x) : tr'.getMessageSentAt i = some x :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_getMessageSentAt h hi

theorem quiet_bobDoneBaseKeys {tr tr' : ExecTrace} (h : QuietExt tr tr') :
    bobDoneBaseKeys tr' = bobDoneBaseKeys tr :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_bobDoneBaseKeys h

theorem quiet_trNsBound {r : ProtocolSetup} {ms ms' : List Move} {sent : List HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms')) (hns : TR.TRNsBound r ms sent) :
    TR.TRNsBound r ms' sent :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_trNsBound h hns

theorem quiet_trRecordStateInv {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {Z : TR.PureTRSlots} {g : Ghost} {ms ms' : List Move} {records : Participant → Option HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hrsi : TR.PureTRRecordStateInv interpretation r S Z g ms records) :
    TR.PureTRRecordStateInv interpretation r S Z g ms' records :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_trRecordStateInv h hrsi

theorem quiet_pureAliceInitPending {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {rec : HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hp : PureAliceInitPending interpretation r S g ms rec) :
    PureAliceInitPending interpretation r S g ms' rec :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_pureAliceInitPending h hp

theorem quiet_pureCRecRel {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {p : Participant} {b : HwBytes}
    (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hc : PureCRecRel interpretation r S g ms p b) :
    PureCRecRel interpretation r S g ms' p b :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_pureCRecRel h hc

theorem quiet_availableStates {r : ProtocolSetup} {tr tr' : ExecTrace} (h : QuietExt tr tr')
    {st : TRState}
    (hst : st ∈ DY.Libsignal.Composed.Refinement.availableStates r tr') :
    st ∈ DY.Libsignal.Composed.Refinement.availableStates r tr :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_availableStates h hst

theorem quiet_cHist {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms ms' : List Move} (h : QuietExt (runTraceMoves r ms) (runTraceMoves r ms'))
    (hc : CHist interpretation r S g ms) : CHist interpretation r S g ms' :=
  Symbolic.Swarm.CREF.CliPure.PureXplQuiet.quiet_cHist h hc

end XplQuiet

theorem ini_pureCRecRelH_mono {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ms ms' : List Move} {p : Participant} {b : HwBytes}
    (hf : ∀ b', PureCRecRel interp r S g ms p b' → PureCRecRel interp r S g' ms' p b')
    (h : PureCRecRelH interp r S g ms p b) :
    PureCRecRelH interp r S g' ms' p b := by
  rcases h with h | ⟨rr, hrr, hp, h⟩
  · exact Or.inl (hf b h)
  · exact Or.inr ⟨rr, hrr, hp, hf _ h⟩

end Symbolic.Swarm.CREF.CliPure.IniSndPure
