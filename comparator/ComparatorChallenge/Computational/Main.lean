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

/-!
# Comparator challenge: Lemma 4, Main Theorem, and Concrete Corollaries (`Computational/Theorems/Main.lean`)

**Trusted: the statements.** Amended under Option 1 canonical switchover (backed by the 23
kernel-checked `old ↔ new` `std3`-only equivalences in
`Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`, including
`cliBinaryKeygenSecure_iff_abstract` for the clean direct-style `keygen`-backed Main Theorem
`HeadlineKeygenClean` and the four `keygen`-backed concrete corollaries in `ConcreteProfiles`; see
`comparator/README.md`). Each theorem below has the same name and statement, byte for byte, as
`Computational/Theorems/Main.lean` (lake library `CliElfLib`), with `sorry` as its proof, and
imports only specification modules (`HeadlineClean`, `ConcreteProfiles`, `HeadlineKeygenClean`,
`CliBinaryPq`, and `CliElf` for `cliElfBytes`, with no proof module).
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession

theorem libsignal_cli_pq_binary_correct :
    CliPqxdhBinaryCorrect cliElfBytes :=
  sorry

end CryptoVerification.SignalSession

namespace CryptoVerification.LibsignalCli

open CryptoVerification.SignalSession (cliElfBytes)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryCorrectAndSecureAnyKem
  CliBinaryKeygenSecure)
open CryptoVerification.LibsignalCli.Concrete (CliBinaryConcreteSecureClause1
  CliBinaryAttackBreaksClause1 CliBinaryConcreteSecureClause2 CliBinaryAttackBreaksClause2)

theorem libsignal_cli_pq_secure_elf_binary_any_kem :
    CliBinaryCorrectAndSecureAnyKem cliElfBytes :=
  sorry

theorem libsignal_cli_pq_secure_elf_binary :
    CliBinaryKeygenSecure cliElfBytes :=
  sorry

theorem libsignal_cli_pq_concrete_secure_clause1 :
    CliBinaryConcreteSecureClause1 cliElfBytes :=
  sorry

theorem libsignal_cli_pq_attack_breaks_clause1 :
    CliBinaryAttackBreaksClause1 cliElfBytes :=
  sorry

theorem libsignal_cli_pq_concrete_secure_clause2 :
    CliBinaryConcreteSecureClause2 cliElfBytes :=
  sorry

theorem libsignal_cli_pq_attack_breaks_clause2 :
    CliBinaryAttackBreaksClause2 cliElfBytes :=
  sorry

end CryptoVerification.LibsignalCli
