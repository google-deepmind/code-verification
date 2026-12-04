/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.UA.Defs
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers

/-!
# Pre-Key Receive Slot Helpers

Instantiates `Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.SlotRpkNOHelpers

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent CliEvent)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup Ghost OpaqueSymbolSemantics Step VisEntry
  Move activeBundleIds ProtocolSetupWF Explains MatchesEvents ModelRunWF runTrace setupTrace
  PreKeyFields PreKeyRep KnownBaseKey KnownBaseKeyOn preKeyRepresentations preKeyRepresentationsOn
  BobSessionStartCollidesOrImplicitRejects BobSessionStartCollidesOrImplicitRejectsOn
  runTraceMoves runVis honestSalts honestSaltsOf prefixTerms plaintextTerms callStarts)
open _root_.DY.Libsignal.Composed.Refinement.Cli (CliTurn CliCall DirectorySnapshot runEventOf
  cliEntryEvents cliExitEvents ReadCollisionCli)
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A)
open CryptoVerification.E2E (PEParams)
open CryptoVerification.SignalSession (Address)
open Symbolic.Swarm.CREF (CBadSigmaFrame)
open Symbolic.Proofs.Swarm.UA.Defs (AliceRecordPendingInSession SchedFits callsOf flatEvents)

theorem schedFits_recv_call {c : CliCall} {peer : Address} {code : Nat} {out : HwBytes}
    {evs_pre : List CliEvent} {who : List Participant} {ok : Nat → Bool}
    (hcmd : c.cmd = .recv peer)
    (hfit : SchedFits (callsOf (evs_pre ++ [.run (runEventOf c (some (code, out)))])) who ok) :
    SchedFits (callsOf evs_pre) who ok ∧
      who[(callStarts (flatEvents evs_pre)).length]? = some c.party ∧
      ok (callStarts (flatEvents evs_pre)).length = decide (code = 0) ∧
      flatEvents (evs_pre ++ [.run (runEventOf c (some (code, out)))]) =
        flatEvents evs_pre ++ (cliEntryEvents c ++ cliExitEvents c code out) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers.schedFits_recv_call hcmd hfit

theorem preKeyRepresentations_iff_on {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {ss : List Step} {b : HwBytes}
    {x : PreKeyRep} (htr : runTraceMoves r ms = runTrace r ss) :
    x ∈ preKeyRepresentations interp r S g ms b ↔
      x ∈ preKeyRepresentationsOn interp r S g (runTrace r ss) b :=
  Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers.preKeyRepresentations_iff_on htr

theorem knownBaseKey_iff_on {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {ss : List Step} {p : PreKeyFields}
    (htr : runTraceMoves r ms = runTrace r ss) :
    KnownBaseKey interp r S g ms p ↔ KnownBaseKeyOn interp S g (runTrace r ss) p :=
  Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers.knownBaseKey_iff_on htr

theorem bobStartCollision_iff_on {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {ss : List Step}
    {vis : List VisEntry} {p : PreKeyFields} {x : PreKeyRep}
    (htr : runTraceMoves r ms = runTrace r ss)
    (hsalts : honestSalts r ms = honestSaltsOf r ss)
    (hpre : prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    BobSessionStartCollidesOrImplicitRejects interp r S g ms p x ↔
      BobSessionStartCollidesOrImplicitRejectsOn interp r S g (runTrace r ss) vis
        (honestSaltsOf r ss) p x :=
  Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers.bobStartCollision_iff_on htr hsalts hpre hpt

/-- Appending steps `δ` whose splits avoid `StepReadsCollisionOn` and a run event `ev₀` to an
explained prefix `evs_pre` preserves absence of `ReadCollisionCli`. -/
theorem not_readCollisionCli_snoc_noDecrypt_any {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₀ g' : Ghost} {ts : Nat} {ss₀ δ : List Step} {vis₀ : List VisEntry}
    {evs_pre : List CliEvent} {ev₀ : RunEvent}
    (hfr : CBadSigmaFrame g₀ g' ts)
    (hwf₀ : ModelRunWF r ss₀)
    (hme₀ : MatchesEvents interp r S g₀ (setupTrace r) ss₀ evs_pre vis₀)
    (hlen₀ : (runTrace r ss₀).length ≤ ts)
    (hδ : ∀ pre₁ m post₁ vis₁,
      δ = pre₁ ++ m :: post₁ →
      ¬ _root_.DY.Libsignal.Composed.Refinement.Cli.StepReadsCollisionOn interp r S g'
        (runTrace r (ss₀ ++ pre₁)) vis₁ (honestSaltsOf r (ss₀ ++ pre₁)) ev₀.input m)
    (hnrc₀ : ¬ ReadCollisionCli interp r S g₀ ss₀ evs_pre) :
    ¬ ReadCollisionCli interp r S g' (ss₀ ++ δ) (evs_pre ++ [.run ev₀]) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers.not_readCollisionCliM_snoc_noDecrypt_any
    (mode := .full) hfr hwf₀ hme₀ hlen₀ hδ hnrc₀

/-- Any clean explanation of `evs_pre ++ [.run ev]` for a Bob `recv` call preserves
`AliceRecordPendingInSession` across `CliTurn.after`. -/
theorem aliceRecordPendingInSession_bob_recv {interp' : ExternInterpretation}
    {P : PEParams} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {t t_clean t_clean' : CliTurn}
    {c : CliCall} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {accepted accepted' : List HwBytes} {evs_pre : List CliEvent} {peer : Address}
    (hwf : ProtocolSetupWF r)
    (hbob : c.party = r.bob)
    (hcmd : c.cmd = .recv peer)
    (hsim : PqTurnSim1A interp' P r t t_clean accepted)
    (hsim' : PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted')
    (hpre_pend : ∀ g ss vis, Explains interp' r S g ss vis evs_pre →
      ¬ ReadCollisionCli interp' r S g ss evs_pre →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean.leakRecords r)
        (activeBundleIds evs_pre)) :
    let ev := runEventOf c (some (code, out))
    ∀ g ss vis, Explains interp' r S g ss vis (evs_pre ++ [.run ev]) →
      ¬ ReadCollisionCli interp' r S g ss (evs_pre ++ [.run ev]) →
      AliceRecordPendingInSession interp' r S g (runTrace r ss) (t_clean'.leakRecords r)
        (activeBundleIds (evs_pre ++ [.run ev])) :=
  Symbolic.Proofs.Swarm.UA.SlotRpkNOHelpers.aliceRecordPendingInSession_bob_recvM
    (mode := .full) hwf hbob hcmd hsim hsim' hpre_pend

end Symbolic.Proofs.Swarm.UA.BI.G.SlotRpkNOHelpers
