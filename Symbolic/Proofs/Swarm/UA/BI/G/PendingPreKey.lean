/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import all DY.Trace.Basic
import all DY.Trace.Monad
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState
import all DY.Actions.ProtocolEvent
import all DY.Actions.Random
public import Symbolic.Proofs.Swarm.UA.Defs
public import Symbolic.Proofs.Swarm.UA.PendingPreKey -- proof-setup: allow-public-import

/-!
# Pending PreKey Session Invariants under Break and Invert Events

Instantiates the parametric pending-prekey transport lemmas from `Symbolic.Proofs.Swarm.UA.PendingPreKey`
at `UAMode.full` and re-exports the pure trace invariants.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.PendingPreKey

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step VisEntry
  BundlePreKeyIds stepBundleIds activeBundleIds
  runSteps runTrace ModelRunWF MatchesEventsAt MatchesEvents EnvMatches)
open _root_.DY.Libsignal.Composed.Refinement.Cli (ReadCollisionCli)
open Symbolic.Proofs.Swarm.UA.Defs (AlicePendingKeysOn AliceNotPendingOn AliceRecordPendingInSession)

/-! ## Re-exported Pure Trace Lemmas -/

export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (HandshakeSessionValid handshakeSessionValid_nil handshakeSessionValid_reachable stepsWF_reachable stepsWF_le)
export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (modelRunWF_reachable ppkOf NoNewHsFrom NoNewRecvMKFrom pendingPreKey_eq_ppkOf)
export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (ppkOf_eq_none_of_initiator_false pendingPreKey_eq_none_of_initiator_false
   sessionHasDecrypted_of_le sessionHasDecrypted_mono_true sessionHasDecrypted_eq_false_of_current_and_noRecv)
export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (ppkOf_mono ppkOf_eq_of_noHs pendingPreKey_mono pendingPreKey_eq_of_sinfo bkNew_step)

/-! ## Pending Key Transport -/

export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (alicePendingKeysOn_ext aliceNotPendingOn_ext StepNoStartFor StepNoAliceInitOrRecv stepNoStartFor_of_invisible)
export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (stepNoStartFor_of_leak stepNoAliceInitOrRecv_of_invisible stepNoAliceInitOrRecv_of_leak noNewHs_step noNewRecvMK_step)
export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (noNewHs_runSteps noNewRecvMK_runSteps newBobSinfo_step_ua newBobSinfo_runSteps_ua aliceRecordPendingInSession_of_no_record)
export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (aliceRecordPendingInSession_of_not_pending trSt_iniAliceStartTr pendingPreKey_iniAliceStartTr
   alicePendingKeysOn_start alicePendingKeysOn_iniAliceStartTr)
export Symbolic.Proofs.Swarm.UA.PendingPreKey
  (aliceStart_ok_eq_iniAliceStartTr)

theorem stepNoStartFor_of_envMatches {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {s : Step} {ev : EnvEvent} {vis : List VisEntry}
    {alice : Participant} (hem : EnvMatches interp' r S g tr s ev vis) :
    StepNoStartFor alice s :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.stepNoStartFor_of_envMatchesM (m := .full) hem

theorem stepNoAliceInitOrRecv_of_envMatches {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {s : Step} {ev : EnvEvent}
    {vis : List VisEntry} {alice : Participant} (hem : EnvMatches interp' r S g tr s ev vis) :
    StepNoAliceInitOrRecv alice s :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.stepNoAliceInitOrRecv_of_envMatchesM (m := .full) hem

/-- A `MatchesEventsAt` suffix whose run events are never `init` and whose Alice `recv` runs have a
whisper-tagged input contains no `aliceStart r.alice ..` or `bobStart r.alice ..`. -/
theorem matchesEvents_noStart_alice {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} (hwf : ProtocolSetupWF r) :
    ∀ {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry},
      MatchesEventsAt interp' r S g initIds tr ss evs vis →
      (∀ ev, .run ev ∈ evs →
        (∀ p d, ev.cmd ≠ .init p d) ∧
        (ev.party = r.alice → ∀ p, ev.cmd = .recv p → ev.input.head? = some wireWhisperTag)) →
      ∀ s ∈ ss, StepNoStartFor r.alice s :=
  fun {_ _ _ _ _} hm hevs => Symbolic.Proofs.Swarm.UA.PendingPreKey.matchesEventsM_noStart_alice (m := .full) hwf hm hevs

theorem matchesEvents_noAliceInitOrRecv {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry},
      MatchesEventsAt interp' r S g initIds tr ss evs vis →
      (∀ ev, .run ev ∈ evs →
        (∀ p d, ev.cmd ≠ .init p d) ∧
        (ev.party = r.alice → ∀ p out, ev.cmd = .recv p → ev.exit ≠ some (0, out))) →
      ∀ s ∈ ss, StepNoAliceInitOrRecv r.alice s :=
  fun {_ _ _ _ _} hm hevs => Symbolic.Proofs.Swarm.UA.PendingPreKey.matchesEventsM_noAliceInitOrRecv (m := .full) hm hevs

theorem matchesEventsAt_split {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} (more : List CliEvent) :
    ∀ (evs : List CliEvent) {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      MatchesEventsAt interp r S g initIds tr ss (evs ++ more) vis →
      ∃ ss₁ ss₂ vis₁ vis₂, ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
        MatchesEventsAt interp r S g initIds tr ss₁ evs vis₁ ∧
        MatchesEventsAt interp r S g (evs.foldl stepBundleIds initIds) (runSteps ss₁ tr) ss₂ more vis₂ :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.matchesEventsAtM_split (m := .full) more

theorem matchesEvents_split {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} (more : List CliEvent) (evs : List CliEvent)
    {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (h : MatchesEvents interp r S g tr ss (evs ++ more) vis) :
    ∃ ss₁ ss₂ vis₁ vis₂, ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
      MatchesEvents interp r S g tr ss₁ evs vis₁ ∧
      MatchesEventsAt interp r S g (activeBundleIds evs) (runSteps ss₁ tr) ss₂ more vis₂ :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.matchesEventsM_split (m := .full) more evs h

theorem alicePendingKeysOn_of_matchesEvents {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIds} {ss₁ ss₂ : List Step} {evs₂ : List CliEvent} {vis₂ : List VisEntry}
    {bk kct : HwBytes}
    (hwf : ProtocolSetupWF r)
    (hrun : ModelRunWF r (ss₁ ++ ss₂))
    (hm : MatchesEventsAt interp' r S g initIds (runTrace r ss₁) ss₂ evs₂ vis₂)
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p out, ev.cmd = .recv p → ev.exit ≠ some (0, out)))
    (hap : AlicePendingKeysOn interp' S g r.alice (runTrace r ss₁) bk kct) :
    AlicePendingKeysOn interp' S g r.alice (runTrace r (ss₁ ++ ss₂)) bk kct :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.alicePendingKeysOn_of_matchesEventsM (m := .full) hwf hrun hm hevs hap

theorem aliceNotPendingOn_of_matchesEvents {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIds} {ss₁ ss₂ : List Step} {evs₂ : List CliEvent} {vis₂ : List VisEntry}
    (hwf : ProtocolSetupWF r)
    (hrun : ModelRunWF r (ss₁ ++ ss₂))
    (hm : MatchesEventsAt interp' r S g initIds (runTrace r ss₁) ss₂ evs₂ vis₂)
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p, ev.cmd = .recv p → ev.input.head? = some wireWhisperTag))
    (hnp : AliceNotPendingOn r.alice (runTrace r ss₁)) :
    AliceNotPendingOn r.alice (runTrace r (ss₁ ++ ss₂)) :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.aliceNotPendingOn_of_matchesEventsM (m := .full) hwf hrun hm hevs hnp

theorem alicePendingKeysOn_of_explains_append {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ evs₂ : List CliEvent} {bk kct : HwBytes}
    (hwf : ProtocolSetupWF r)
    (hex : _root_.DY.Libsignal.Composed.Refinement.Explains interp' r S g ss vis (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionCli interp' r S g ss (evs₁ ++ evs₂))
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p out, ev.cmd = .recv p → ev.exit ≠ some (0, out)))
    (hpre : ∀ ss₁ vis₁,
      _root_.DY.Libsignal.Composed.Refinement.Explains interp' r S g ss₁ vis₁ evs₁ →
      ¬ ReadCollisionCli interp' r S g ss₁ evs₁ →
      AlicePendingKeysOn interp' S g r.alice (runTrace r ss₁) bk kct) :
    AlicePendingKeysOn interp' S g r.alice (runTrace r ss) bk kct :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.alicePendingKeysOn_of_explainsM_append (m := .full) hwf hex hnrc hevs hpre

theorem aliceNotPendingOn_of_explains_append {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ evs₂ : List CliEvent}
    (hwf : ProtocolSetupWF r)
    (hex : _root_.DY.Libsignal.Composed.Refinement.Explains interp' r S g ss vis (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionCli interp' r S g ss (evs₁ ++ evs₂))
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p, ev.cmd = .recv p → ev.input.head? = some wireWhisperTag))
    (hpre : ∀ ss₁ vis₁,
      _root_.DY.Libsignal.Composed.Refinement.Explains interp' r S g ss₁ vis₁ evs₁ →
      ¬ ReadCollisionCli interp' r S g ss₁ evs₁ →
      AliceNotPendingOn r.alice (runTrace r ss₁)) :
    AliceNotPendingOn r.alice (runTrace r ss) :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.aliceNotPendingOn_of_explainsM_append (m := .full) hwf hex hnrc hevs hpre

theorem aliceRecordPendingInSession_of_explains_append {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs₁ evs₂ : List CliEvent} {records₁ records₂ : Participant → Option HwBytes}
    (hwf : ProtocolSetupWF r)
    (hex : _root_.DY.Libsignal.Composed.Refinement.Explains interp' r S g ss vis (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionCli interp' r S g ss (evs₁ ++ evs₂))
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p out, ev.cmd = .recv p → ev.exit ≠ some (0, out)))
    (hrec_eq : records₂ r.alice = records₁ r.alice)
    (hpre : ∀ ss₁ vis₁,
      _root_.DY.Libsignal.Composed.Refinement.Explains interp' r S g ss₁ vis₁ evs₁ →
      ¬ ReadCollisionCli interp' r S g ss₁ evs₁ →
      AliceRecordPendingInSession interp' r S g (runTrace r ss₁) records₁ (activeBundleIds evs₁)) :
    AliceRecordPendingInSession interp' r S g (runTrace r ss) records₂ (activeBundleIds (evs₁ ++ evs₂)) :=
  Symbolic.Proofs.Swarm.UA.PendingPreKey.aliceRecordPendingInSession_of_explainsM_append (m := .full)
    hwf hex hnrc hevs hrec_eq hpre

end Symbolic.Proofs.Swarm.UA.BI.G.PendingPreKey
