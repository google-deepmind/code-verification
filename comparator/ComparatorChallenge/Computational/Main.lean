/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import Computational.Specifications.LibsignalCli.ConcreteBenchmark
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.SignalSession.CliElf

/-!
# Comparator challenge: binary theorems (`Computational/Theorems/Main.lean`)

**Trusted: the statements.** Each theorem below has the same name and statement as in
`Computational/Theorems/Main.lean` (lake library `CliElfLib`), with `sorry` as its proof, importing
only specification modules. See `comparator/README.md`.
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
open CryptoVerification.LibsignalCli.Readable (CliSecurePostQuantumHndl CliSecureRandomOracleHkdf
  CliSecureStandardModel)
open CryptoVerification.LibsignalCli.Benchmark (CliBinaryBenchmarkClause1
  CliBinaryBenchmarkClause2)

theorem libsignal_cli_pq_secure_standard_model :
    CliSecureStandardModel cliElfBytes :=
  sorry

theorem libsignal_cli_pq_secure_random_oracle_hkdf :
    CliSecureRandomOracleHkdf cliElfBytes :=
  sorry

theorem libsignal_cli_pq_secure_post_quantum_hndl :
    CliSecurePostQuantumHndl cliElfBytes :=
  sorry

theorem libsignal_cli_pq_benchmark_clause1 :
    CliBinaryBenchmarkClause1 cliElfBytes :=
  sorry

theorem libsignal_cli_pq_benchmark_clause2 :
    CliBinaryBenchmarkClause2 cliElfBytes :=
  sorry

end CryptoVerification.LibsignalCli
