/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import BugInjection.Mutants.Natural.Bug33.Witness
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.DefsI0
import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.X25519Cert

/-!
# Lightweight `pubBytes` Real-Primitive Bridge for `N33PrekeyOmittedOtpkRemovalCli`

Proves `pubBytes interp sk = keepOpkLookupPub (clamp sk)` under `RealPrimsMatch interp` directly
from `X25519Cert` without importing `Swarm.CREF.Cli` `@[simp]` lemmas.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.RealPub

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (clamp pubBytes)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch realCliHooks)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0
  (keepOpkLookupPub keepOpkSecretIdx)

abbrev koSetup :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.setup

theorem pubBytes_real_eq_keepOpkLookupPub {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {sk : HwBytes}
    (hsk : sk.length = 32) (hidx : (keepOpkSecretIdx (clamp sk)).isSome = true) :
    pubBytes interp sk = keepOpkLookupPub (clamp sk) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hidx
  have hcl : (clamp sk).length = 32 := by simp [clamp, hsk]
  let v : List.Vector (BitVec 8) 32 := ⟨clamp sk, hcl⟩
  have hv : interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList] =
      some (realCliHooks.C.pubKey v).toList := hReal.2.2.2.2.1 v
  unfold pubBytes
  change (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList]).getD [] = _
  rw [hv, Option.getD_some]
  exact (X25519Cert.keepOpkLookupPub_eq_x25519Pubkey_of_secretIdx hi).symm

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

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.RealPub
