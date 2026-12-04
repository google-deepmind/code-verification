/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug33.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.DefsI0
import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.X25519Cert
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Real-Primitive Setup Compatibility & Public-Key Bridges for `natural-33-prekey-omitted-otpk-removal`

Defines `n33CompFitsRealPinned` (extending `CliSetupMatchesReal N33PrekeyOmittedOtpkRemovalCli.setup` with the
unrecorded setup draws `secretBytes r 3..5` and participant names `"alice"` / `"bob"` instantiated
by `compRecordsReal`) and proves X25519 `pubBytes` agreement between any `RealPrimsMatch`
interpretation and `keepOpkLookupPub` via `X25519Cert`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RealSetup

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup clamp pubBytes secretBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch realCliHooks)
open Symbolic.BugInjection
  (CliSetupMatchesReal PQXDHSpqrSetup cliCompShape fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (cliSetupMatchesReal_of_plausible compRecordsReal compRecordsReal_randomsAt
   pubBytes_of_realPrimsMatch)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0
  (keepOpkLookupPub keepOpkSecretIdx)

abbrev koSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.setup

/-- Real-primitive compatibility predicate strengthening `CliSetupMatchesReal w` with the
unrecorded setup draws `3..5` and participant names `"alice"` and `"bob"` realized by
`compRecordsReal`. -/
def CliSetupMatchesRealPinned (w : PQXDHSpqrSetup)
    (iw : CryptoProofLib.Refinement.ExternInterpretation ×
      CryptoVerification.SignalSession.CliHooks)
    (r : ProtocolSetup) : Prop :=
  CliSetupMatchesReal w iw r ∧
    (secretBytes r 3 = fillFresh 11 64 ∧
      secretBytes r 4 = fillFresh 16 64 ∧
      secretBytes r 5 = fillFresh 17 64) ∧
    (r.alice = "alice" ∧ r.bob = "bob")

abbrev n33CompFitsRealPinned : cliCompShape.Interp → ProtocolSetup → Prop :=
  CliSetupMatchesRealPinned koSetup

theorem compRecordsReal_secrets345 (interp : ExternInterpretation) :
    let r := compRecordsReal interp koSetup
    secretBytes r 3 = fillFresh 11 64 ∧
    secretBytes r 4 = fillFresh 16 64 ∧
    secretBytes r 5 = fillFresh 17 64 := by
  have hR := compRecordsReal_randomsAt interp koSetup
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [secretBytes, hR]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, koSetup,
      Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.setup])

theorem n33CompFitsRealPinned_of_admissible {interp : ExternInterpretation}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp) :
    n33CompFitsRealPinned (interp, realCliHooks) (compRecordsReal interp koSetup) := by
  refine ⟨cliSetupMatchesReal_of_plausible koSetup (by decide +kernel) hc hReal,
    compRecordsReal_secrets345 interp, rfl, rfl⟩

theorem n33CompFitsRealPinned_satisfiable :
    ∃ interp : ExternInterpretation,
      ExternContractsHoldCli interp ∧ RealPrimsMatch interp ∧
      n33CompFitsRealPinned (interp, realCliHooks) (compRecordsReal interp koSetup) := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  exact ⟨interp, hc, hReal, n33CompFitsRealPinned_of_admissible hc hReal⟩

theorem pubBytes_real_eq_keepOpkLookupPub {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {sk : HwBytes}
    (hsk : sk.length = 32) (hidx : (keepOpkSecretIdx (clamp sk)).isSome = true) :
    pubBytes interp sk = keepOpkLookupPub (clamp sk) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hidx
  rw [pubBytes_of_realPrimsMatch hReal hsk]
  exact (ImplTrace.X25519Cert.keepOpkLookupPub_eq_x25519Pubkey_of_secretIdx hi).symm

theorem pubBytes_real_aliceId {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    pubBytes interp koSetup.aliceId = keepOpkLookupPub (clamp koSetup.aliceId) :=
  pubBytes_real_eq_keepOpkLookupPub hReal (by decide +kernel) (by decide +kernel)

theorem pubBytes_real_bobId {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    pubBytes interp koSetup.bobId = keepOpkLookupPub (clamp koSetup.bobId) :=
  pubBytes_real_eq_keepOpkLookupPub hReal (by decide +kernel) (by decide +kernel)

theorem pubBytes_real_spk {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    pubBytes interp koSetup.spk = keepOpkLookupPub (clamp koSetup.spk) :=
  pubBytes_real_eq_keepOpkLookupPub hReal (by decide +kernel) (by decide +kernel)

theorem pubBytes_real_opk {interp : ExternInterpretation} (hReal : RealPrimsMatch interp) :
    pubBytes interp koSetup.opk = keepOpkLookupPub (clamp koSetup.opk) :=
  pubBytes_real_eq_keepOpkLookupPub hReal (by decide +kernel) (by decide +kernel)

/-- Real FIPS 197 AES-256-CBC encryption matching `RealPrimsMatch` / `realCliHooks`. -/
def n33AesPerm (k iv text : HwBytes) : HwBytes :=
  CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
    (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) text

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.RealSetup
