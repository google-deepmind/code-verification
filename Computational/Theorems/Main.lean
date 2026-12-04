/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.SignalSession.CliElf
import Computational.Proofs.LibsignalCli.ElfHeadlinePq
import Computational.Proofs.WordRAM.Form1.Cli.CliHeadlineClosed
import Computational.Proofs.LibsignalCli.Keygen.Hop1FlatBound

/-!
# Lemma 4, Main Theorem, and Concrete `(t, ε) → (t', ε')` Corollaries on `libsignal-cli`

**Trusted: the statement.** Built by `lake build CliElfLib`. Each theorem below states an
ELF-direct proposition from `Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean`,
`HeadlineClean.lean`, `ConcreteProfiles.lean`, or
`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean` on the SHA-256-pinned AArch64 binary
`cliElfBytes` (`CliElf.lean`) under hook-free, unpatched `Program.pureMem` execution (1 GiB physical
memory, zero OOM excuse, only `DEV-CLI22` `SampleNTT` divergence excuse), proved unconditionally
(`0 sorry`, `std3`-only axioms). Kernel-checked `old ↔ new` equivalences with the pre-switchover
monolithic statements (including `cliBinaryKeygenSecure_iff_abstract`) live in
`Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`.

| Result | Theorem | Statement |
|---|---|---|
| Lemma 4 | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` | `CliPqxdhBinaryCorrect cliElfBytes` (`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`) |
| KEM-generic Main (intermediate) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary_any_kem` | `CliBinaryCorrectAndSecureAnyKem cliElfBytes` (`Computational/Specifications/LibsignalCli/HeadlineClean.lean`) |
| Main Theorem (`keygen`-backed) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary` | `CliBinaryKeygenSecure cliElfBytes` (`Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean`) |
| Concrete `(t, ε) → (t', ε')` (Clause 1, `keygen`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_concrete_secure_clause1` | `CliBinaryConcreteSecureClause1 cliElfBytes` (`Computational/Specifications/LibsignalCli/ConcreteProfiles.lean`) |
| Contrapositive Refutation (Clause 1, `keygen`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_attack_breaks_clause1` | `CliBinaryAttackBreaksClause1 cliElfBytes` (`Computational/Specifications/LibsignalCli/ConcreteProfiles.lean`) |
| Concrete `(t, ε) → (t', ε')` (Clause 2, `keygen`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_concrete_secure_clause2` | `CliBinaryConcreteSecureClause2 cliElfBytes` (`Computational/Specifications/LibsignalCli/ConcreteProfiles.lean`) |
| Contrapositive Refutation (Clause 2, `keygen`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_attack_breaks_clause2` | `CliBinaryAttackBreaksClause2 cliElfBytes` (`Computational/Specifications/LibsignalCli/ConcreteProfiles.lean`) |

**Standard-model post-quantum HNDL companions (`OracleComp`-level).** Unconditional end-to-end
standard-model post-quantum harvest-now-decrypt-later (HNDL) binary theorems on `cliElfBytes`
(straight-line, black-box, non-rewinding reductions, zero random oracle, `.revealDhSecrets` enabled,
zero Gap-DH/X25519/XEdDSA/CKA hardness assumptions, `0 sorry`, `std3`-only axioms) are proved in
`Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean`
(`libsignal_cli_pq_hndl_*_elf_binary*_proof`); formal promotion here awaits native `(w, T, D)`
Word-RAM cost-lifting (`HNDL-B1`, `HNDL-B2`).
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession

/-- **Lemma 4 (binary refinement)** (`CliPqxdhBinaryCorrect cliElfBytes`,
`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`). -/
theorem libsignal_cli_pq_binary_correct :
    CliPqxdhBinaryCorrect cliElfBytes :=
  libsignal_cli_pq_binary_correct_proof

end CryptoVerification.SignalSession

namespace CryptoVerification.LibsignalCli

open CryptoVerification.SignalSession (cliElfBytes)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryCorrectAndSecureAnyKem
  CliBinaryKeygenSecure)
open CryptoVerification.LibsignalCli.Concrete (CliBinaryConcreteSecureClause1
  CliBinaryAttackBreaksClause1 CliBinaryConcreteSecureClause2 CliBinaryAttackBreaksClause2)
open Computational.Proofs.WordRAM.Form1.Cli.CliHeadlineClosed (cliAbstractLinks_closed)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FlatBound (cliKeygenAbstractLinks_closed)

/-- **KEM-generic binary correctness and security (modular abstract Word-RAM, intermediate lemma)**
(`CliBinaryCorrectAndSecureAnyKem cliElfBytes`, `LibsignalCli/HeadlineClean.lean`). -/
theorem libsignal_cli_pq_secure_elf_binary_any_kem :
    CliBinaryCorrectAndSecureAnyKem cliElfBytes :=
  Abstract.libsignal_cli_pq_secure_elf_binary_any_kem_proof cliAbstractLinks_closed

/-- **Main Theorem (Clean `keygen`-backed, directory-opaque, L4-decoupled ELF-direct abstract
Word-RAM security, concrete Kyber-1024)** (`CliBinaryKeygenSecure cliElfBytes`,
`Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean`). `cliElfBytes` parses as an
AArch64 ELF image, and for every `keygen`-realizable setup `S` (`SetupMatchesKeygen S`:
`SetupFits32 S`, `S.N_recv = 1`, `S.N_opk ≤ 100`) and plaintext length `ℓ < 10^6`, satisfies
direct-style `CliKeygenRunnerSecure` (`TwoClauseSecurity`, zero `ForRuns` CPS) on `cliRun elf`
(`Program.pureMem` starting from plain `ElfImage.loadState` with a 1 GiB physical-memory budget),
starting from empty directories and running `libsignal-cli keygen` on `.initPrin` at
`realPEParamsWithKeygen`, concrete `X25519Pt`, concrete round-3 CRYSTALS-Kyber-1024
(`CryptoGames.MLKEM.kyber1024KemKeyGen`) with decapsulation failure parameter
`δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε` (DEV-PQ21), and the 2-oracle mathematical
interface `realMathOracles` (shrinking `UnreachedPqxdhPrimitives` from 7 to 2 while decoupling
`CliPqxdhElfCorrect` from the trusted statement closure; Clause 1 in the standard model and
Clause 2 under shared-RO `KeyIndRoSoundMPrimAt ... ε_ro` for `n ≤ ramWireMax`, DEV-CLI16, with no
`.OutOfMemory` premise and additive excused-abort term on divergent `SampleNTT` seeds
`CliReachesSampleNttStuckKeygen elf`, DEV-CLI22). -/
theorem libsignal_cli_pq_secure_elf_binary :
    CliBinaryKeygenSecure cliElfBytes :=
  Abstract.libsignal_cli_pq_secure_elf_binary_proof cliKeygenAbstractLinks_closed

/-- **Concrete `(t, ε) → (t', ε')` Main Corollary (Clause 1, `keygen`-backed, standard model)**
(`CliBinaryConcreteSecureClause1 cliElfBytes`, `LibsignalCli/ConcreteProfiles.lean`). -/
theorem libsignal_cli_pq_concrete_secure_clause1 :
    CliBinaryConcreteSecureClause1 cliElfBytes :=
  Abstract.libsignal_cli_pq_concrete_secure_clause1_proof cliKeygenAbstractLinks_closed

/-- **Contrapositive Refutation Main Corollary (Clause 1, `keygen`-backed, standard model):** any
admissible Word-RAM attack beating `epsTarget` on `cliElfBytes` (starting from empty directories via
`libsignal-cli keygen`) refutes a concrete primitive hardness claim
(`CliBinaryAttackBreaksClause1 cliElfBytes`, `LibsignalCli/ConcreteProfiles.lean`). -/
theorem libsignal_cli_pq_attack_breaks_clause1 :
    CliBinaryAttackBreaksClause1 cliElfBytes :=
  Abstract.libsignal_cli_pq_attack_breaks_clause1_proof cliKeygenAbstractLinks_closed

/-- **Concrete `(t, ε) → (t', ε')` Main Corollary (Clause 2, `keygen`-backed, shared lazy RO
`DEV-CLI16`)** (`CliBinaryConcreteSecureClause2 cliElfBytes`,
`LibsignalCli/ConcreteProfiles.lean`). -/
theorem libsignal_cli_pq_concrete_secure_clause2 :
    CliBinaryConcreteSecureClause2 cliElfBytes :=
  Abstract.libsignal_cli_pq_concrete_secure_clause2_proof cliKeygenAbstractLinks_closed

/-- **Contrapositive Refutation Main Corollary (Clause 2, `keygen`-backed, shared lazy RO
`DEV-CLI16`):** under `KeyIndRoSoundMPrimAt ... ε_ro`, any admissible Word-RAM attack beating
`epsTarget` on `cliElfBytes` (starting from empty directories via `libsignal-cli keygen`) witnesses
an explicit admissible adversary breaking one of the concrete PQXDH or session primitives
(`CliBinaryAttackBreaksClause2 cliElfBytes`, `LibsignalCli/ConcreteProfiles.lean`). -/
theorem libsignal_cli_pq_attack_breaks_clause2 :
    CliBinaryAttackBreaksClause2 cliElfBytes :=
  Abstract.libsignal_cli_pq_attack_breaks_clause2_proof cliKeygenAbstractLinks_closed

end CryptoVerification.LibsignalCli
