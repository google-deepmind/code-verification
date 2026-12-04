/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import Symbolic.Specifications.Refinement.ElfBinding
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrims

/-!
# Trace Refinement for the `libsignal-cli` Binary

**Trusted: the statement.**

Proves `real_prims_admissible` (`RealPrimsAdmissible`) and `comp_refines_cli`
(`CompRefinesCliBinary cliElfBytes`, `Symbolic/Specifications/Refinement/ElfBinding.lean`),
built by `lake build CliElfLib`. For the parsed AArch64 `libsignal-cli` ELF image (`cliElfBytes`,
`LibsignalBinary/Specifications/SignalSession/CliElf.lean`) executing from `emptyDirs` through
ARM64 `keygen` (`0 ≤ nA, nB ≤ 100`, arbitrary valid `(aliceAddr, bobAddr)`), raw byte-copy
out-of-band identity pinning (`pinPeerIdentity`), raw `public/` bundle copy (`bundleFromPublic`),
and closed `realOpaqueSem` under `Program.pureMem` (`cliRun elf`, zero initial memory patches,
zero instruction overrides, zero `RecordCodecs/Proto.lean`, zero `PqDir.lean`, zero existential
`SetupSymbolSemantics`), with its 6 `SampleNTT` addresses resolved fail-closed from `.symtab`
(`Obj.lookupUnique`), the binary refines the composed `PQXDH ∘ SPQR ∘ Triple Ratchet` symbolic
model at the real primitives up to cryptographic byte collisions, and every reachable guarded CLI
call either terminates with a process outcome or reaches a non-terminating `SampleNTT` matrix
seed (`CliElfProgress`, DEV-CLI22).

Combined with `Symbolic/Theorems/ModelSecurity.lean` via `comp_refinement_preservation_cli`
(`Symbolic/Theorems/RefinementPreservation.lean`), this yields `signal_session_secure`
(`Symbolic/Theorems/Security.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.Refinement

open CryptoVerification.SignalSession (cliElfBytes)
open DY.Libsignal.Composed.Refinement.Cli (CompRefinesCliBinary RealPrimsAdmissible)

/-- The closed primitives executed by the linked ELF (`realCliHooksKg`) obey the symbolic laws:
some extern interpretation satisfies `ExternContractsHoldKeygen` and agrees with `realCliHooksKg`
(`RealPrimsAdmissible`, `Symbolic/Specifications/Refinement/ElfBinding.lean`). -/
theorem real_prims_admissible :
    RealPrimsAdmissible :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.real_prims_admissible_proof

/-- Whole-process directory-opaque trace refinement and progress for the SHA-256-pinned
`libsignal-cli` AArch64 binary starting from `emptyDirs` through ARM64 `keygen`
(`0 ≤ nA, nB ≤ 100`, arbitrary valid `(aliceAddr, bobAddr)`), raw byte-copy out-of-band
identity pinning (`pinPeerIdentity`), raw `public/` bundle copy (`bundleFromPublic`), and closed
`realOpaqueSem` (`CompRefinesCliBinary cliElfBytes`,
`Symbolic/Specifications/Refinement/ElfBinding.lean`). -/
theorem comp_refines_cli :
    CompRefinesCliBinary cliElfBytes :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.comp_refines_cli_proof

end Proven.Refinement
