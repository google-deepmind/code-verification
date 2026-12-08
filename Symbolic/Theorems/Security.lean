/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import Symbolic.Specifications.Security.Readable
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrims

/-!
# Symbolic Security of the `libsignal-cli` Binary

**Trusted: the statement.**

Theorem 1: end-to-end symbolic security and progress for the SHA-256-pinned AArch64 `libsignal-cli`
binary (`cliElfBytes`, `LibsignalBinary/Specifications/SignalSession/CliElf.lean`), covering PQXDH
with SPQR V1 composed with the Triple Ratchet. Built by `lake build CliElfLib`; see
`Symbolic/README.md` for the proof architecture and `Computational/docs/TRUSTED_BASE.md` for the
trusted base.

Execution starts from empty party directories through ARM64 `keygen`, out-of-band identity pinning,
and public bundle transfer, directly on the loaded ELF image under `Program.pureMem` (including
stock Rust panic handling and CPU-feature probes against the pinned auxiliary vector; only the six
`SampleNTT` divergence addresses are resolved from `.symtab`). `signal_session_secure` combines:
- `Symbolic/Theorems/ModelSecurity.lean`: the ten protocol security properties in the composed
  symbolic model;
- `Symbolic/Theorems/Refinement.lean`: primitive admissibility, trace refinement, and binary
  progress up to cryptographic collisions and `SampleNTT` divergence;
- `Symbolic/Theorems/RefinementPreservation.lean`: transfer of all ten security properties across
  trace refinement.
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.Security

open CryptoVerification.SignalSession (cliElfBytes)
open DY.Libsignal.Composed.Security.Readable (SignalSessionSecureReadable)

/-- **Theorem 1.** Directory-opaque symbolic security (all ten handshake and ratchet properties) and
progress for the pinned `libsignal-cli` binary, up to cryptographic collisions and `SampleNTT`
divergence. -/
theorem signal_session_secure :
    SignalSessionSecureReadable cliElfBytes :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.signal_session_secure_readable_proof

end Proven.Security
