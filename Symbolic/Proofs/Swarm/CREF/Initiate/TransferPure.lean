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
public import Symbolic.Proofs.Swarm.CREF.Cli.World.XplTransferPure -- proof-setup: allow-public-import

/-!
# Quiet Trace Extension Transfer Lemmas

Re-exports `PureXplQuiet` under `IniSndPure.XplQuiet` and proves `ini_pureCRecRelH_mono`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.IniSndPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

namespace XplQuiet

abbrev QStE := PureXplQuiet.QStE
abbrev QTrE := PureXplQuiet.QTrE
abbrev QCE := PureXplQuiet.QCE
abbrev QuietExt := @PureXplQuiet.QuietExt
abbrev quietExt_len := @PureXplQuiet.quietExt_len
abbrev quietExt_at?_lt := @PureXplQuiet.quietExt_at?_lt
abbrev at?_none_of_ge := @PureXplQuiet.at?_none_of_ge
abbrev quietExt_refl := @PureXplQuiet.quietExt_refl
abbrev quietExt_trans := @PureXplQuiet.quietExt_trans
abbrev quietExt_of_noSessionEffect := @PureXplQuiet.quietExt_of_noSessionEffect
abbrev quietExt_of_movesFrom := @PureXplQuiet.quietExt_of_movesFrom
abbrev quietExt_st := @PureXplQuiet.quietExt_st
abbrev quietExt_tr := @PureXplQuiet.quietExt_tr
abbrev q_getGlobalState_fst := @PureXplQuiet.q_getGlobalState_fst
abbrev quiet_getLocalState := @PureXplQuiet.quiet_getLocalState
abbrev q_all_congr_mem := @PureXplQuiet.q_all_congr_mem
abbrev q_any_congr_mem := @PureXplQuiet.q_any_congr_mem
abbrev quiet_isCurrentSnapshot := @PureXplQuiet.quiet_isCurrentSnapshot
abbrev quiet_someEventOnTraceB := @PureXplQuiet.quiet_someEventOnTraceB
abbrev quiet_eventLoggedAt := @PureXplQuiet.quiet_eventLoggedAt
abbrev quiet_getMessageSentAt := @PureXplQuiet.quiet_getMessageSentAt
abbrev quiet_bobDoneBaseKeys := @PureXplQuiet.quiet_bobDoneBaseKeys
abbrev quiet_trNsBound := @PureXplQuiet.quiet_trNsBound
abbrev quiet_trRecordStateInv := @PureXplQuiet.quiet_trRecordStateInv
abbrev quiet_pureAliceInitPending := @PureXplQuiet.quiet_pureAliceInitPending
abbrev quiet_pureCRecRel := @PureXplQuiet.quiet_pureCRecRel
abbrev quiet_availableStates := @PureXplQuiet.quiet_availableStates
abbrev quiet_cHist := @PureXplQuiet.quiet_cHist

theorem q_run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) : ((x >>= f).run tr).1 =
      match (x.run tr).1 with
      | none => none
      | some a => ((f a).run (x.run tr).2.val).1 := by
  rw [PureXplQuiet.q_run_bind_fst]; cases (x.run tr).1 <;> rfl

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
