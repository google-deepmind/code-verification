/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtNoCollisionReal
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NoFullExplainsReal
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvNoCollisionReal

/-!
# Spec-Half Disproof for `EvictedChainSkippedKeyCli`

Assembles `not_explains_full_real`, `not_nextEventCollides_send_real`, and
`not_nextEventCollides_recv_real` under `evictedCompFitsReal` and `RealSpqrMatch` to prove
`spec_half_real` and `not_signalSessionSecureReal_of_implHalf` for `EvictedChainSkippedKeyCli`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.Top

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs resolveCliElfAddrs)
open DY.Libsignal.Composed.Refinement (ProtocolSetup)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh NextEventCollides)
open Symbolic.BugInjection
  (cliCompShape cliCompShapeReal cliCompShapeRealSpec
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtNoCollisionReal
  (not_nextEventCollides_send_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NoFullExplainsReal
  (not_explains_full_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvNoCollisionReal
  (not_nextEventCollides_recv_real)

abbrev evictedCompFitsReal : cliCompShape.Interp → ProtocolSetup → Prop :=
  Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal.evictedCompFitsReal

theorem coinsFresh_evTrace_real :
    ∀ iw r, evictedCompFitsReal iw r →
      CoinsFresh r Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf evictedCompFitsReal
      Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace := by
  intro ⟨interp, W⟩ r hfit
  refine ⟨hfit.1.1.1, ?_⟩
  intro S hSpqr hor
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · exact not_explains_full_real r S g ss vis hfit hSpqr hex
  · cases hcmd : ev.cmd with
    | init _ _ | keygen _ _ =>
      unfold NextEventCollides at hcol
      rw [hcmd] at hcol
      exact hcol
    | send peer =>
      exact not_nextEventCollides_send_real r S g ss vis evs₁ ev evs₂ hfit hsplit hex ⟨peer, hcmd⟩ hcol
    | recv peer =>
      exact not_nextEventCollides_recv_real r S g ss vis evs₁ ev evs₂ hfit hSpqr
        (fun g' ss' vis' => not_explains_full_real r S g' ss' vis' hfit hSpqr)
        hsplit hex ⟨peer, hcmd⟩ hcol

theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf evictedCompFitsReal elf
        Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real hi coinsFresh_evTrace_real

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.Top
