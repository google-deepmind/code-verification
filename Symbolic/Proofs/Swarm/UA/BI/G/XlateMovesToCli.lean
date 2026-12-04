/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Defs
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.UA.XlateMovesToCli

/-!
# Lifting Move-Level Acceptance Witnesses to Step Explanations

Instantiates `Symbolic.Proofs.Swarm.UA.XlateMovesToCli.acceptsViaCliMoves_to_acceptsViaCliM`
at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.G.XlateMovesToCli

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup OpaqueSymbolSemantics Ghost Step
  VisEntry Move ProtocolSetupWF Explains parsePreKeyWire ecKey pubBytes secretBytes
  runTrace runTraceMoves)
open _root_.DY.Libsignal.Composed.Refinement.Cli (ExplainsCli
  ModelAcceptsTermAfterAttackerSends ModelAcceptsTermAfterAttackerSendsMoves)
open CryptoVerification.SignalSession (Address)
open Symbolic.Swarm.CREF (SemReady)
open Symbolic.Proofs.Swarm.UA.Defs (flatEvents callsOf SchedFits)

/-- On an accepted 32-byte-coins `recv` run `ev`, any `ModelAcceptsTermAfterAttackerSendsMoves`
extension of `(τ₁', g', ms')` lifts to a `ModelAcceptsTermAfterAttackerSends` extension of
`(g', ss')`. -/
theorem acceptsViaCliMoves_to_acceptsViaCli
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {ok : Nat → Bool} {evs : List CliEvent} {ev : RunEvent} {g' : Ghost} {ss' : List Step}
    {vis' : List VisEntry} {τ₁' : List MachineEvent} {ms' : List Move}
    {peer : Address} {out : HwBytes} {σ_rest : List MachineEvent} {t : _root_.DY.Bytes}
    (hwf : ProtocolSetupWF r) (hS : SemReady interp' r S)
    (hsched : SchedFits (callsOf (evs ++ [.run ev])) who ok)
    (hexp : Explains interp' r S g' ss' vis' evs)
    (hexp_c : ExplainsCli interp' r S who ok (flatEvents evs) τ₁' g' ms')
    (htr' : runTraceMoves r ms' = runTrace r ss')
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hcoins : ev.coins.length = 32)
    (hpk_hdr : ∀ p, parsePreKeyWire ev.input = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)))
    (hacc_m : ModelAcceptsTermAfterAttackerSendsMoves interp' r S who ok g' ms' τ₁' (.recv ev.input)
      (.rng ev.coins :: .accept out :: σ_rest) t) :
    ModelAcceptsTermAfterAttackerSends interp' r S g' ss' evs ev t :=
  Symbolic.Proofs.Swarm.UA.XlateMovesToCli.acceptsViaCliMoves_to_acceptsViaCliM (mode := .full)
    hwf hS hsched hexp hexp_c htr' hcmd hexit hcoins hpk_hdr hacc_m

end Symbolic.Proofs.Swarm.UA.BI.G.XlateMovesToCli
