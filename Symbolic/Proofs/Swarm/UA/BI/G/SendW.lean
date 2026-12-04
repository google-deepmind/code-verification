/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
public import Symbolic.Proofs.Swarm.CREF.SendWire.Ghosts -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.UA.SendW

/-!
# Non-Pending Whisper Send Branch

Instantiates `Symbolic.Proofs.Swarm.UA.SendW.send_w_branchM` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.SendW

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant Traceful)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent CliEvent)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open _root_.DY.Libsignal.Composed.Refinement
  (Step VisEntry ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Explains
   pendingPreKey runTrace gamma)
open _root_.DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn DirectorySnapshot PqModelRel ReadCollisionCli peerOf
   BobCallAllowed FilesBounded InputsFor ModelAgree ExternContractsHoldCli)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A)
open _root_.DY.Libsignal.TripleRatchet (TRState isCurrentSnapshot)
open CryptoVerification.E2E (PEParams)
open CryptoVerification.SignalSession (Inputs Address)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (UASlotPostB XlateInvSpecB)
open Symbolic.Swarm.CREF (SemReady)
open Symbolic.Swarm.CREF.Cli (interpOfParams)

attribute [local instance 2000]
  _root_.DY.Libsignal.Composed.instBytesFunctor_symbolic _root_.DY.Libsignal.Composed.instBytesLength_symbolic
  _root_.DY.Libsignal.Composed.instAttackerKnowledge_symbolic _root_.DY.Libsignal.Composed.instExecTraceTypes_symbolic
  _root_.DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic _root_.DY.Libsignal.Composed.instHasExecBytes
  _root_.DY.Libsignal.Composed.instHasExecEntryT _root_.DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  _root_.DY.Libsignal.Composed.instHasExecTrace _root_.DY.Libsignal.Composed.instHasSubF
  _root_.DY.Libsignal.Composed.instHasSubFAttackerKnowledge _root_.DY.Libsignal.Composed.instHasSubFLength
  _root_.DY.Libsignal.Composed.HasExecBytes.toPQXDHExecBytes _root_.DY.Libsignal.Composed.toTripleRatchet
  _root_.DY.Libsignal.Composed.toPQXDHSpqr

/-- Step-level clean-explanation extension contract for an exit-`0` whisper `send` run. -/
@[expose] def WhisperEncryptStepSpec : Prop :=
  ∀ {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry} {evs_pre : List CliEvent}
    {ev : RunEvent} {p : Participant} {peer : Address} {out coins : HwBytes}
    {stateIdx₀ : Nat} {st₀ : TRState},
    ProtocolSetupWF r → SemReady interp' r S →
    Explains interp' r S g₀ ss₀ vis₀ evs_pre →
    ¬ ReadCollisionCli interp' r S g₀ ss₀ evs_pre →
    ev.party = p →
    ev.cmd = .send peer →
    ev.exit = some (0, out) →
    ((_root_.DY.PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTrace r ss₀)).1 = some st₀ →
    isCurrentSnapshot (runTrace r ss₀) stateIdx₀ = true →
    st₀.ns ≠ _root_.DY.Libsignal.TripleRatchet.u32Max →
    pendingPreKey (runTrace r ss₀) stateIdx₀ = none →
    coins <+: ev.coins →
    (coins.length = 0 ∨ coins.length = 32 ∨ coins.length = 64) →
    out = wireWhisperTag :: gamma interp' S
      (Symbolic.Swarm.CREF.SendWire.sendGhost g₀ (runTrace r ss₀).length ev.input coins)
      (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.encMsg st₀ coins.length
        (runTrace r ss₀).length) →
    ∃ g' ss' vis',
      Explains interp' r S g' ss' vis' (evs_pre ++ [.run ev]) ∧
      ¬ ReadCollisionCli interp' r S g' ss' (evs_pre ++ [.run ev])

/-- Advances `PqTurnSim1A` and `UAInvB` across an exit-`0` whisper `send` run (`¬ PureRecPending`). -/
theorem send_w_branch
    (hXInv : XlateInvSpecB)
    (hWStep : WhisperEncryptStepSpec)
    (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P) (hwf : ProtocolSetupWF r)
    {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {accepted : List HwBytes} {evs_pre : List CliEvent}
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hp : c.party = r.alice ∨ c.party = r.bob)
    (hcmd : c.cmd = .send (peerOf r c.party))
    (hbun : c.bundle = [])
    (hcoins : c.coins.length = 64)
    (hsb : c.stdin.length < 2 ^ 32)
    (hfb : FilesBounded (t.dirs c.party))
    (hbca : BobCallAllowed r t c)
    (hsent : t.sent.length < 2 ^ 32 - 1)
    (hrec_ne : t.records r c.party ≠ none)
    (hin : InputsFor c (t.dirs c.party) i)
    (hRel : PqModelRel interp P i (some (.exited code out files)))
    (hcode0 : code = 0)
    (hnpend_t : ∀ rec_, t_clean.leakRecords r c.party = some rec_ →
      ¬ Symbolic.Swarm.CREF.CliPure.SndPure.PureRecPending rec_) :
    UASlotPostB interp P r t t_clean c code out files accepted evs_pre :=
  Symbolic.Proofs.Swarm.UA.SendW.send_w_branchM (mode := .full) hXInv hWStep
    interp P r hext hagree hwf hsim hp hcmd hbun hcoins hsb hfb hbca hsent hrec_ne hin hRel
    hcode0 hnpend_t

end Symbolic.Proofs.Swarm.UA.BI.G.SendW
