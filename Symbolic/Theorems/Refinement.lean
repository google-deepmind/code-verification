/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Specifications.Security.Readable
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrims

/-!
# Trace Refinement for the `libsignal-cli` Binary

**Trusted: the statement.**

Proves primitive admissibility (`real_prims_admissible`) and whole-process trace refinement and
progress (`comp_refines_cli`) for the SHA-256-pinned AArch64 `libsignal-cli` binary (`cliElfBytes`),
built by `lake build CliElfLib`. Executing unpatched from empty directories through ARM64 `keygen`,
out-of-band identity pinning, and public bundle transfer under `Program.pureMem` (with the six
`SampleNTT` divergence addresses resolved from `.symtab`), the binary refines the composed
PQXDH + SPQR + Triple Ratchet symbolic model up to cryptographic collisions, and every reachable
guarded call terminates unless it hits a non-terminating `SampleNTT` seed (`DEV-CLI22`).

Combined with `Symbolic/Theorems/ModelSecurity.lean` via `Symbolic/Theorems/RefinementPreservation.lean`,
this yields `Symbolic/Theorems/Security.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.Refinement

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (cliElfBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.PQXDH.Refinement (X25519TorsionShiftsRejected)
open DY.Libsignal.Composed.Refinement.Keygen (RealPrimsMatchKg X25519PubCanonicalKg)
open DY.Libsignal.Composed.Security.Readable (CompRefinesCliBinaryReadable)

/-- The primitives executed by the binary admit a symbolic interpretation obeying the X25519
(canonical public keys and 8-torsion rejection), AES-256-CBC, and HMAC algebraic laws. -/
theorem real_prims_admissible :
    ∃ interp : ExternInterpretation,
      (ExternCryptoLawsHold interp ∧
        X25519PubCanonicalKg interp ∧
        X25519TorsionShiftsRejected interp) ∧
      RealPrimsMatchKg interp :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.real_prims_admissible_proof

/-- Directory-opaque trace refinement and progress for the pinned `libsignal-cli` binary against
the composed symbolic model, up to cryptographic collisions and `SampleNTT` divergence. -/
theorem comp_refines_cli :
    CompRefinesCliBinaryReadable cliElfBytes :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.comp_refines_cli_readable_proof

end Proven.Refinement
