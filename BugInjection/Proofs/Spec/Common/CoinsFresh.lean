/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.CompFitsSatisfiable
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Mutants.Synthetic.Bug07.Witness
public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Mutants.Synthetic.Bug09.Witness
public import BugInjection.Mutants.Synthetic.Bug14.Witness
public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Mutants.Synthetic.Bug16.Witness

/-!
# `CoinsFresh` Discharge Lemmas

Reduces `CoinsFresh` under `SetupMatches` to concrete duplicate-freedom of setup DH keys and trace
random draws, and discharges `CoinsFresh` for the composed and synthetic CLI bug-injection
witnesses under `CliSetupMatches` and `CliSetupMatchesPinned`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Common.CoinsFresh

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (ProtocolSetup secretBytes clamp)
open DY.Libsignal.Composed.Refinement.Cli (exitedZeroDraws setupDHSecrets CoinsFresh)
open Symbolic.BugInjection
  (PQXDHSpqrSetup SetupMatches cliCompShape CliSetupMatches)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned)

theorem setupDHSecrets_of_compFits {w : PQXDHSpqrSetup} {i : ExternInterpretation}
    {r : ProtocolSetup} (hf : SetupMatches w i r) (hw : w.withOpk = false := by rfl) :
    setupDHSecrets r = [clamp w.aliceId, clamp w.bobId, clamp w.spk] := by
  rcases hf with ⟨_, hopk, _, _, _, _, h0, h1, h2, _⟩
  rw [hw] at hopk
  simp [setupDHSecrets, hopk, h0, h1, h2]

/-- Reduces `CoinsFresh r τ` under `SetupMatches w i r` to duplicate-freedom on `(w, τ)`. -/
theorem coinsFresh_of_compFits {w : PQXDHSpqrSetup} {i : ExternInterpretation}
    {r : ProtocolSetup} {τ : List CliEvent} (hf : SetupMatches w i r)
    (hnd : ([clamp w.aliceId, clamp w.bobId, clamp w.spk] ++
      τ.flatMap fun | .run ev => exitedZeroDraws ev | .env _ => []).Nodup)
    (hw : w.withOpk = false := by rfl) :
    CoinsFresh r τ := by
  unfold CoinsFresh
  rwa [setupDHSecrets_of_compFits hf hw]

theorem setupDHSecrets_of_compFits_withOpk {w : PQXDHSpqrSetup} {i : ExternInterpretation}
    {r : ProtocolSetup} (hf : SetupMatches w i r) (hw : w.withOpk = true := by rfl) :
    setupDHSecrets r = [clamp w.aliceId, clamp w.bobId, clamp w.spk, clamp w.opk] := by
  rcases hf with ⟨_, hopk, _, _, _, _, h0, h1, h2, _⟩
  rw [hw] at hopk
  rcases hopk with ⟨hopk_r, _, h6⟩
  simp [setupDHSecrets, hopk_r, h0, h1, h2, h6]

/-- Reduces `CoinsFresh r τ` under `SetupMatches w i r` (`w.withOpk = true`) to duplicate-freedom
on `(w, τ)`. -/
theorem coinsFresh_of_compFits_withOpk {w : PQXDHSpqrSetup} {i : ExternInterpretation}
    {r : ProtocolSetup} {τ : List CliEvent} (hf : SetupMatches w i r)
    (hnd : ([clamp w.aliceId, clamp w.bobId, clamp w.spk, clamp w.opk] ++
      τ.flatMap fun | .run ev => exitedZeroDraws ev | .env _ => []).Nodup)
    (hw : w.withOpk = true := by rfl) :
    CoinsFresh r τ := by
  unfold CoinsFresh
  rwa [setupDHSecrets_of_compFits_withOpk hf hw]

theorem coinsFresh_unpinned_cheval26SmallSubgroupHighBitCli :
    ∀ iw r, CliSetupMatches Witnesses.Cheval26SmallSubgroupHighBitCli.setup iw r →
      CoinsFresh r Witnesses.Cheval26SmallSubgroupHighBitCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_cheval26SmallSubgroupHighBitCli :
    ∀ iw r, CliSetupMatchesPinned Witnesses.Cheval26SmallSubgroupHighBitCli.setup iw r →
      CoinsFresh r Witnesses.Cheval26SmallSubgroupHighBitCli.trace :=
  fun iw r hf => coinsFresh_unpinned_cheval26SmallSubgroupHighBitCli iw r ⟨hf.1.1, hf.2.1, hf.2.2⟩

theorem coinsFresh_unpinned_cheval26WeakStateIdx1Cli :
    ∀ iw r, CliSetupMatches Witnesses.Cheval26WeakStateIdx1Cli.setup iw r →
      CoinsFresh r Witnesses.Cheval26WeakStateIdx1Cli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_cheval26WeakStateIdx1Cli :
    ∀ iw r, CliSetupMatchesPinned Witnesses.Cheval26WeakStateIdx1Cli.setup iw r →
      CoinsFresh r Witnesses.Cheval26WeakStateIdx1Cli.trace :=
  fun iw r hf => coinsFresh_unpinned_cheval26WeakStateIdx1Cli iw r ⟨hf.1.1, hf.2.1, hf.2.2⟩

theorem coinsFresh_unpinned_evictedChainSkippedKeyCli :
    ∀ iw r, CliSetupMatches Synthetic.Witnesses.EvictedChainSkippedKeyCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_unpinned_implicitRejectMacCli :
    ∀ iw r, CliSetupMatches Synthetic.Witnesses.ImplicitRejectMacCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.ImplicitRejectMacCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_implicitRejectMacCli :
    ∀ iw r, CliSetupMatchesPinned Synthetic.Witnesses.ImplicitRejectMacCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.ImplicitRejectMacCli.trace :=
  fun iw r hf => coinsFresh_unpinned_implicitRejectMacCli iw r ⟨hf.1.1, hf.2.1, hf.2.2⟩

theorem coinsFresh_unpinned_promotedPrekeyHeadersCli :
    ∀ iw r, CliSetupMatches Synthetic.Witnesses.PromotedPrekeyHeadersCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.PromotedPrekeyHeadersCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_promotedPrekeyHeadersCli :
    ∀ iw r, CliSetupMatchesPinned Synthetic.Witnesses.PromotedPrekeyHeadersCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.PromotedPrekeyHeadersCli.trace :=
  fun iw r hf => coinsFresh_unpinned_promotedPrekeyHeadersCli iw r ⟨hf.1.1, hf.2.1, hf.2.2⟩

theorem coinsFresh_unpinned_zeroBaseKeyPqxdhCli :
    ∀ iw r, CliSetupMatches Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_zeroBaseKeyPqxdhCli :
    ∀ iw r, CliSetupMatchesPinned Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.ZeroBaseKeyPqxdhCli.trace :=
  fun iw r hf => coinsFresh_unpinned_zeroBaseKeyPqxdhCli iw r ⟨hf.1.1, hf.2.1, hf.2.2⟩

theorem coinsFresh_unpinned_prekeyStartV3AcceptCli :
    ∀ iw r, CliSetupMatches Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_prekeyStartV3AcceptCli :
    ∀ iw r, CliSetupMatchesPinned Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace :=
  fun iw r hf => coinsFresh_unpinned_prekeyStartV3AcceptCli iw r ⟨hf.1.1, hf.2.1, hf.2.2⟩

theorem coinsFresh_unpinned_skippedKeyReplayCli :
    ∀ iw r, CliSetupMatches Synthetic.Witnesses.SkippedKeyReplayCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.SkippedKeyReplayCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_skippedKeyReplayCli :
    ∀ iw r, CliSetupMatchesPinned Synthetic.Witnesses.SkippedKeyReplayCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.SkippedKeyReplayCli.trace :=
  fun iw r hf => coinsFresh_unpinned_skippedKeyReplayCli iw r ⟨hf.1.1, hf.2.1, hf.2.2⟩

theorem coinsFresh_unpinned_exit1EagerSessionCommitCli :
    ∀ iw r, CliSetupMatches Synthetic.Witnesses.Exit1EagerSessionCommitCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.Exit1EagerSessionCommitCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1 (by decide +kernel)

theorem coinsFresh_exit1EagerSessionCommitCli :
    ∀ iw r, CliSetupMatchesPinned Synthetic.Witnesses.Exit1EagerSessionCommitCli.setup iw r →
      CoinsFresh r Synthetic.Witnesses.Exit1EagerSessionCommitCli.trace :=
  fun iw r hf => coinsFresh_unpinned_exit1EagerSessionCommitCli iw r ⟨hf.1.1, hf.2.1, hf.2.2⟩

end Symbolic.BugInjection.Proofs.Common.CoinsFresh
