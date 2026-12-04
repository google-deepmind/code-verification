/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
public import Symbolic.Proofs.Swarm.CREF.RecvWire.ReadableBy2Pure -- proof-setup: allow-public-import
import all DY.Trace.Basic
import all DY.Trace.Monad
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState
import all DY.Actions.ProtocolEvent
import all DY.Actions.Random
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.UA.RecvStep

/-!
# Shared Whisper Receive Helpers

Instantiates `Symbolic.Proofs.Swarm.UA.RecvStep` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.RecvStep

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open _root_.DY.Libsignal.TripleRatchet (isCurrentSnapshot)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open _root_.DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step VisEntry Move
   StepsStateFaithful runTrace runTraceMoves runVis activeBundleIds BundlePreKeyIds
   Explains MatchedPrefix recvRepresentations recvRepresentationsOn honestSalts honestSaltsOf
   prefixTerms plaintextTerms MemoCollisionOn RecvCollision RecvCollisionOn
   ReselectCollision ReselectCollisionOn callStarts)
open _root_.DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn cliEntryEvents cliExitEvents runEventOf runInput ReadCollisionCli
   ModelAcceptsTermAfterAttackerSends)
open CryptoVerification.SignalSession (Address)
open Symbolic.Swarm.CREF.TR.Pure (WireRecCanon)
open Symbolic.Swarm.Coinsplit.Lift (CliLiveAtCli)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf flatEvents AliceRecordPendingInSession)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (UAInvB)

theorem schedFits_recv_call {c : CliCall} {peer : Address} {code : Nat} {out : HwBytes}
    {evs_pre : List CliEvent} {who : List Participant} {ok : Nat → Bool}
    (hcmd : c.cmd = .recv peer)
    (hfit : SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (code, out)))])) who ok) :
    SchedFits (callsOf evs_pre) who ok ∧
      who[(callStarts (flatEvents evs_pre)).length]? = some c.party ∧
      ok (callStarts (flatEvents evs_pre)).length = decide (code = 0) ∧
      flatEvents (evs_pre ++ [.run (runEventOf c (some (code, out)))]) =
        flatEvents evs_pre ++ (cliEntryEvents c ++ cliExitEvents c code out) :=
  Symbolic.Proofs.Swarm.UA.RecvStep.schedFits_recv_call hcmd hfit

theorem memoCollisionOn_iff_of_terms {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {known : _root_.DY.Bytes → Prop} {tr : ExecTrace} {vis₁ vis₂ : List VisEntry}
    {newTerms newPts : List _root_.DY.Bytes}
    (hpre : prefixTerms r tr vis₁ = prefixTerms r tr vis₂) (hpt : plaintextTerms vis₁ = plaintextTerms vis₂) :
    MemoCollisionOn interp r S g known tr vis₁ newTerms newPts ↔
      MemoCollisionOn interp r S g known tr vis₂ newTerms newPts :=
  Symbolic.Proofs.Swarm.UA.RecvStep.memoCollisionOn_iff_of_terms hpre hpt

theorem recvRepresentations_eq_of_trace {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {tr : ExecTrace} {b : HwBytes} (htr : runTraceMoves r ms = tr) :
    recvRepresentations interp r S g ms b = recvRepresentationsOn interp S g tr b :=
  Symbolic.Proofs.Swarm.UA.RecvStep.recvRepresentations_eq_of_trace htr

theorem recvCollision_iff_of_xlate {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {ss : List Step} {vis : List VisEntry} {t : _root_.DY.Bytes}
    (htr : runTraceMoves r ms = runTrace r ss) (hsalts : honestSalts r ms = honestSaltsOf r ss)
    (hpre : prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    RecvCollision interp r S g ms t ↔
      RecvCollisionOn interp r S g (runTrace r ss) vis (honestSaltsOf r ss) t :=
  Symbolic.Proofs.Swarm.UA.RecvStep.recvCollision_iff_of_xlate htr hsalts hpre hpt

theorem reselectCollision_iff_of_xlate {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {ss : List Step} {vis : List VisEntry} {t : _root_.DY.Bytes}
    (htr : runTraceMoves r ms = runTrace r ss) (hsalts : honestSalts r ms = honestSaltsOf r ss)
    (hpre : prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    ReselectCollision interp r S g ms t ↔
      ReselectCollisionOn interp r S g (runTrace r ss) vis (honestSaltsOf r ss) t :=
  Symbolic.Proofs.Swarm.UA.RecvStep.reselectCollision_iff_of_xlate htr hsalts hpre hpt

theorem aliceRecordPendingInSession_of_alice_canon {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs_pre : List CliEvent} {ev : RunEvent} {peer : Address} {out body : HwBytes}
    {records : Participant → Option HwBytes} {rec_out : HwBytes}
    {initIds : Option BundlePreKeyIds}
    (hwf : ProtocolSetupWF r)
    (hcmd : ev.cmd = .recv peer)
    (hp : ev.party = r.alice)
    (hexit : ev.exit = some (0, out))
    (hinp : ev.input = wireWhisperTag :: body)
    (hex : Explains interp r S g ss vis (evs_pre ++ [.run ev]))
    (hrole : Symbolic.Swarm.CREF.RoleSnapshots r (runTrace r ss))
    (hrec : records r.alice = some rec_out)
    (hwrc : WireRecCanon rec_out) :
    AliceRecordPendingInSession interp r S g (runTrace r ss) records initIds :=
  Symbolic.Proofs.Swarm.UA.RecvStep.aliceRecordPendingInSession_of_alice_canonM (mode := .full)
    hwf hcmd hp hexit hinp hex hrole hrec hwrc

/-- Preserves `AliceRecordPendingInSession` across a single whisper `recv` event whenever Alice's
leaked record bytes are unchanged and the event is not an accepting Alice `recv`. -/
theorem aliceRecordPendingInSession_whisper_same_record {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {evs_pre : List CliEvent} {ev : RunEvent}
    {peer : Address} {records₁ records₂ : Participant → Option HwBytes}
    (hwf : ProtocolSetupWF r) (hcmd : ev.cmd = .recv peer)
    (hno_alice_acc : ev.party = r.alice → ∀ out, ev.exit ≠ some (0, out))
    (hrec_eq : records₂ r.alice = records₁ r.alice)
    (hap_pre : ∀ g ss vis, Explains interp r S g ss vis evs_pre →
      ¬ ReadCollisionCli interp r S g ss evs_pre →
      AliceRecordPendingInSession interp r S g (runTrace r ss) records₁ (activeBundleIds evs_pre)) :
    ∀ g ss vis, Explains interp r S g ss vis (evs_pre ++ [.run ev]) →
      ¬ ReadCollisionCli interp r S g ss (evs_pre ++ [.run ev]) →
      AliceRecordPendingInSession interp r S g (runTrace r ss) records₂
        (activeBundleIds (evs_pre ++ [.run ev])) :=
  Symbolic.Proofs.Swarm.UA.RecvStep.aliceRecordPendingInSession_whisper_same_recordM (mode := .full)
    hwf hcmd hno_alice_acc hrec_eq hap_pre

/-- Closes `UAInvB` on a rejected whisper `recv` call once `CliLiveAtCli` is updated and Alice's
leaked record is unchanged. -/
theorem uaInv_recv_rejected {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t_clean t_clean' : CliTurn} {accepted' : List HwBytes} {evs_pre : List CliEvent}
    {c : CliCall} {peer : Address} {code : Nat} {out : HwBytes}
    (hwf : ProtocolSetupWF r) (hcmd : c.cmd = .recv peer) (hne : code ≠ 0)
    (_hhead : c.party = r.alice → (runInput c).head? = some wireWhisperTag)
    (hrec_alice : t_clean'.leakRecords r r.alice = t_clean.leakRecords r r.alice)
    (hlive' : CliLiveAtCli interp r S who ok t_clean' accepted'
      (flatEvents (evs_pre ++ [.run (runEventOf c (some (code, out)))])))
    (hap_pre : ∀ g ss vis, Explains interp r S g ss vis evs_pre →
      ¬ ReadCollisionCli interp r S g ss evs_pre →
      AliceRecordPendingInSession interp r S g (runTrace r ss) (t_clean.leakRecords r)
        (activeBundleIds evs_pre))
    (hex_pre : ∃ g ss vis, Explains interp r S g ss vis evs_pre ∧
      ¬ ReadCollisionCli interp r S g ss evs_pre) :
    UAInvB interp r S who ok t_clean' accepted'
      (evs_pre ++ [.run (runEventOf c (some (code, out)))]) :=
  Symbolic.Proofs.Swarm.UA.RecvStep.uaInvM_recv_rejected (mode := .full)
    hwf hcmd hne _hhead hrec_alice hlive' hap_pre hex_pre

theorem stepsStateFaithful_snoc_decrypt {r : ProtocolSetup} {ss : List Step}
    {ext : List _root_.DY.Bytes} {s : Step}
    (hsf : StepsStateFaithful r ss)
    (hcur : ∀ p k b, s.stateLoad? = some (p, k, b) →
      isCurrentSnapshot (runTrace r ss) k = true) :
    StepsStateFaithful r (ss ++ ext.map .network ++ [s]) :=
  Symbolic.Proofs.Swarm.UA.RecvStep.stepsStateFaithful_snoc_decrypt_gen hsf hcur

/-- Lifts `RecvDecryptRawWitness` on a whisper `recv` call to `ModelAcceptsTermAfterAttackerSends` on `Step` runs. -/
theorem acceptsViaCli_whisper_of_rawWitness {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs_pre : List CliEvent}
    {ms : List Move} {τ mid : List MachineEvent}
    {ev : RunEvent} {peer : Address} {body pt : HwBytes}
    (hex_pre : Explains interp r S g ss vis evs_pre)
    (hmp_pre : MatchedPrefix interp r S who g ms τ)
    (htr : runTraceMoves r ms = runTrace r ss)
    (hcmd : ev.cmd = .recv peer)
    (hexit : ev.exit = some (0, pt))
    (hinp : ev.input = wireWhisperTag :: body)
    (hcoins : ev.coins.length = 32)
    (hmid : mid = [] ∨ mid = [.rng ev.coins])
    (hw : Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.RecvDecryptRawWitness interp r S who g ms τ mid
      ev.party wireWhisperTag body body pt) :
    ∃ t_m ∈ recvRepresentationsOn interp S g (runTrace r ss) body,
      ModelAcceptsTermAfterAttackerSends interp r S g ss evs_pre ev t_m :=
  Symbolic.Proofs.Swarm.UA.RecvStep.acceptsViaCli_whisper_of_rawWitnessM (mode := .full)
    hex_pre hmp_pre htr hcmd hexit hinp hcoins hmid hw

end Symbolic.Proofs.Swarm.UA.BI.G.RecvStep
