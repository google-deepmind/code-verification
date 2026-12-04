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
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.Ghosts -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.Statement
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.UA.SendTransfer

/-!
# Send-Step Ghost Frame and Explanation Transfer

Instantiates `Symbolic.Proofs.Swarm.UA.SendTransfer` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.SendTransfer

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace Traceful)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent CliEvent)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open _root_.DY.Libsignal.Composed (reachability)
open _root_.DY.Libsignal.Composed.Refinement
  (Step VisEntry ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Explains
   activeBundleIds pendingPreKey runTrace SendMatches gamma)
open _root_.DY.Libsignal.Composed.Refinement.Cli (ReadCollisionCli)
open _root_.DY.Libsignal.TripleRatchet (TRState isCurrentSnapshot)
open CryptoVerification.SignalSession (Address)
open Symbolic.Swarm.CREF (SemReady)

attribute [local instance 2000]
  _root_.DY.Libsignal.Composed.instBytesFunctor_symbolic _root_.DY.Libsignal.Composed.instBytesLength_symbolic
  _root_.DY.Libsignal.Composed.instAttackerKnowledge_symbolic _root_.DY.Libsignal.Composed.instExecTraceTypes_symbolic
  _root_.DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic _root_.DY.Libsignal.Composed.instHasExecBytes
  _root_.DY.Libsignal.Composed.instHasExecEntryT _root_.DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  _root_.DY.Libsignal.Composed.instHasExecTrace _root_.DY.Libsignal.Composed.instHasSubF
  _root_.DY.Libsignal.Composed.instHasSubFAttackerKnowledge _root_.DY.Libsignal.Composed.instHasSubFLength
  _root_.DY.Libsignal.Composed.HasExecBytes.toPQXDHExecBytes _root_.DY.Libsignal.Composed.toTripleRatchet
  _root_.DY.Libsignal.Composed.toPQXDHSpqr

/-- `StampsLt` bound for `pendingPreKey` items `(ek, ct)` on a reachable trace `tr` with
`tr.length ≤ ts`. -/
theorem pendingPreKey_stampsLt_send {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts : Nat} {tr : ExecTrace} (hReach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    {stateIdx : Nat} {ek ct : _root_.DY.Bytes} (h : pendingPreKey tr stateIdx = some (ek, ct)) :
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ek ∧
    Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp S g ts ct :=
  Symbolic.Proofs.Swarm.UA.SendTransfer.pendingPreKey_stampsLt_send hReach hlen h

/-- Appending a `send` run event without extending `ss₀` preserves `¬ ReadCollisionCli`. -/
theorem not_readCollisionCli_snoc_send_rejected {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₀ : Ghost} {ss₀ : List Step} {evs_pre : List CliEvent} {ev₀ : RunEvent}
    {peer : Address} (hcmd₀ : ev₀.cmd = .send peer)
    (hnrc₀ : ¬ ReadCollisionCli interp r S g₀ ss₀ evs_pre) :
    ¬ ReadCollisionCli interp r S g₀ ss₀ (evs_pre ++ [.run ev₀]) :=
  Symbolic.Proofs.Swarm.UA.SendTransfer.not_readCollisionCliM_snoc_send_rejected
    (mode := .full) hcmd₀ hnrc₀

/-- Extends a clean `Explains` witness across an exit-`0` whisper `send` run. -/
theorem explains_and_clean_snoc_whisper {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry} {evs_pre : List CliEvent}
    {ev : RunEvent} {p : Participant} {peer : Address} {out coins : HwBytes}
    {stateIdx₀ : Nat} {st₀ : TRState}
    (hwf : ProtocolSetupWF r) (hReady : SemReady interp' r S)
    (hex₀ : Explains interp' r S g₀ ss₀ vis₀ evs_pre)
    (hnrc₀ : ¬ ReadCollisionCli interp' r S g₀ ss₀ evs_pre)
    (hp_ev : ev.party = p)
    (hcmd_ev : ev.cmd = .send peer)
    (hexit_ev : ev.exit = some (0, out))
    (hst₀ : ((_root_.DY.PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTrace r ss₀)).1 = some st₀)
    (hcur₀ : isCurrentSnapshot (runTrace r ss₀) stateIdx₀ = true)
    (hns₀ : st₀.ns ≠ _root_.DY.Libsignal.TripleRatchet.u32Max)
    (hppk₀ : pendingPreKey (runTrace r ss₀) stateIdx₀ = none)
    (hpref : coins <+: ev.coins)
    (hcoins_len : coins.length = 0 ∨ coins.length = 32 ∨ coins.length = 64)
    (hout : out = wireWhisperTag :: gamma interp' S
      (Symbolic.Swarm.CREF.SendWire.sendGhost g₀ (runTrace r ss₀).length ev.input coins)
      (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.encMsg st₀ coins.length
        (runTrace r ss₀).length)) :
    ∃ g' ss' vis',
      Explains interp' r S g' ss' vis' (evs_pre ++ [.run ev]) ∧
      ¬ ReadCollisionCli interp' r S g' ss' (evs_pre ++ [.run ev]) :=
  Symbolic.Proofs.Swarm.UA.SendTransfer.explains_and_clean_snoc_whisperM
    (mode := .full) hwf hReady hex₀ hnrc₀ hp_ev hcmd_ev hexit_ev hst₀ hcur₀ hns₀ hppk₀
    hpref hcoins_len hout

/-- Extends a clean `Explains` witness across an exit-`0` pending-PreKey `send` run. -/
theorem explains_and_clean_snoc_pending {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry} {evs_pre : List CliEvent}
    {ev : RunEvent} {p : Participant} {peer : Address} {out coins : HwBytes}
    {stateIdx₀ : Nat} {st₀ : TRState} {ek ct : _root_.DY.Bytes}
    (hwf : ProtocolSetupWF r) (hReady : SemReady interp' r S)
    (hex₀ : Explains interp' r S g₀ ss₀ vis₀ evs_pre)
    (hnrc₀ : ¬ ReadCollisionCli interp' r S g₀ ss₀ evs_pre)
    (hp_ev : ev.party = p)
    (hcmd_ev : ev.cmd = .send peer)
    (hexit_ev : ev.exit = some (0, out))
    (hst₀ : ((_root_.DY.PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTrace r ss₀)).1 = some st₀)
    (hcur₀ : isCurrentSnapshot (runTrace r ss₀) stateIdx₀ = true)
    (hns₀ : st₀.ns ≠ _root_.DY.Libsignal.TripleRatchet.u32Max)
    (hppk₀ : pendingPreKey (runTrace r ss₀) stateIdx₀ = some (ek, ct))
    (hpref : coins <+: ev.coins)
    (hcoins_len : coins.length = 0 ∨ coins.length = 32 ∨ coins.length = 64)
    (hsend : SendMatches interp' r S
      (Symbolic.Swarm.CREF.SendWire.sendPendingGhost g₀ (runTrace r ss₀).length ev.input coins)
      (activeBundleIds evs_pre)
      out
      [ek, ct,
        Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.encMsg st₀ coins.length
          (runTrace r ss₀).length]) :
    ∃ g' ss' vis',
      Explains interp' r S g' ss' vis' (evs_pre ++ [.run ev]) ∧
      ¬ ReadCollisionCli interp' r S g' ss' (evs_pre ++ [.run ev]) :=
  Symbolic.Proofs.Swarm.UA.SendTransfer.explains_and_clean_snoc_pendingM
    (mode := .full) hwf hReady hex₀ hnrc₀ hp_ev hcmd_ev hexit_ev hst₀ hcur₀ hns₀ hppk₀
    hpref hcoins_len hsend

end Symbolic.Proofs.Swarm.UA.BI.G.SendTransfer
