/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import Symbolic.Specifications.Security.Binary
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrims

/-!
# Symbolic Security of the `libsignal-cli` Binary

**Trusted: the statement.**

Main symbolic security theorem for the SHA-256-pinned AArch64 `libsignal-cli` binary
(`cliElfBytes`, `LibsignalBinary/Specifications/SignalSession/CliElf.lean`) at the real primitives,
starting from `emptyDirs` through ARM64 `keygen` (`0 ≤ nA, nB ≤ 100`, arbitrary valid
`(aliceAddr, bobAddr)`), raw byte-copy `pinPeerIdentity` / `bundleFromPublic`, dual-list
`CoinsFreshKeygen`, and closed `realOpaqueSem`, covering PQXDH session setup with SPQR V1 composed
with the Triple Ratchet. Built by `lake build CliElfLib`; see `Symbolic/README.md` for the proof
architecture.

`signal_session_secure` combines:
- `Symbolic/Theorems/ModelSecurity.lean`: the ten protocol security properties in the composed
  symbolic model;
- `Symbolic/Theorems/Refinement.lean` (`real_prims_admissible`, `comp_refines_cli`):
  real-primitive admissibility, trace refinement, and progress of `cliElfBytes` up to cryptographic
  collisions;
- `Symbolic/Theorems/RefinementPreservation.lean` (`comp_refinement_preservation_cli`):
  transfer of the ten security properties across trace refinement.

**Trusted computing base.** Every instruction executes directly from plain loaded ELF memory
(`ElfImage.loadState`, zero initial memory patches, zero instruction overrides under
`Program.pureMem`), including stock Rust `std` panics (running through musl `abort` to
`.Signaled 6`) and `aes`, `sha2`, `spqr`, and `std_detect` LSE CPU-feature probes against the pinned
auxv (`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`, `AT_RANDOM = 0^16`). Only the 6 `SampleNTT`
progress-exception addresses are resolved fail-closed from the pinned ELF's `.symtab`
(`Obj.lookupUnique` in
`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`; see
`Computational/docs/TRUSTED_BASE.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.Security

open CryptoVerification.SignalSession (cliElfBytes)
open DY.Libsignal.Composed.Security (SignalSessionSecure)

/-- Whole-process directory-opaque symbolic security and progress for the SHA-256-pinned
`libsignal-cli` AArch64 binary starting from `emptyDirs` through ARM64 `keygen`
(`0 ≤ nA, nB ≤ 100`), raw byte-copy `pinPeerIdentity` / `bundleFromPublic`, dual-list
`CoinsFreshKeygen`, and closed `realOpaqueSem` (`SignalSessionSecure cliElfBytes`,
`Symbolic/Specifications/Security/Binary.lean`). -/
theorem signal_session_secure :
    SignalSessionSecure cliElfBytes :=
  Symbolic.Proofs.TopLevelHelpers.Composed.Cli.signal_session_secure_proof

end Proven.Security
