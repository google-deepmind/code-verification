/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ConcreteBenchmark
import Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs
import Computational.Tests.Sanity.BenchmarkWellBehaved

/-!
# Axiom & Non-Vacuity Guards for the Concrete `T_A = 2 ^ 64` Benchmark Corollaries

**Checked by Lean.** Verifies:
1. Non-vacuity of the upgraded concrete benchmark budget
   (`w = 128`, `n = 2 ^ 16`, `T_A = 2 ^ 64`, `D_A = 2 ^ 32`, `∀ ℓ ≤ 1024`) via
   `benchmarkSetup_matchesKeygen`, `benchmarkCli_widthOK128_max`, and `benchmarkBudget_nonempty`;
2. Standard-3-only `#print axioms` purity (`[propext, Classical.choice, Quot.sound]` or subset)
   for every exported theorem in
   `Computational/Proofs/WordRAM/Abstract/ConcreteBenchmarkProofs.lean`, including
   `cli_benchmark_clause1`, `cli_benchmark_clause2`, and their `_of_elfCorrect` /
   `_of_wellBehaved` variants.
-/

public section

set_option autoImplicit false

namespace Computational.Tests.Guards.ConcreteBenchmark

open MainSecurity.Complexity (AdmissibleBudget CliAdvice)
open CryptoVerification.LibsignalCli.Benchmark (BenchmarkKemStatisticalAssumptions
  benchmarkMaxMsgLen benchmarkQueries)
open Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs (
  benchmarkBudget_nonempty benchmarkCli_widthOK128_max benchmarkDB_le benchmarkDPrim_le
  benchmarkDSessH_le benchmarkScenario benchmarkSetup_matchesKeygen benchmarkTKi_le benchmarkTPrim_le
  benchmarkTSess_le benchmark_kemFailureTerms_le benchmark_pqxdhTotalBound_le
  benchmark_sessionAbstractBound_le benchmark_sessionBoundSum_le cli_benchmark_clause1
  cli_benchmark_clause1_of_elfCorrect cli_benchmark_clause1_of_wellBehaved cli_benchmark_clause2
  cli_benchmark_clause2_of_elfCorrect cli_benchmark_clause2_of_wellBehaved
)

/-! ## Non-vacuity of the `T_A = 2 ^ 64, w = 128` concrete benchmark regime -/

example (hKem : BenchmarkKemStatisticalAssumptions) :
    Nonempty (AdmissibleBudget
      ((benchmarkScenario benchmarkMaxMsgLen le_rfl hKem).machineReq
        CliAdvice.default benchmarkQueries)) :=
  benchmarkBudget_nonempty benchmarkMaxMsgLen le_rfl hKem

/-! ## Standard-3 `#print axioms` guards (`ConcreteBenchmarkProofs`) -/

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkSetup_matchesKeygen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkSetup_matchesKeygen

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkCli_widthOK128_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkCli_widthOK128_max

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkTKi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkTKi_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkTSess_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkTSess_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkTPrim_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkTPrim_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkDB_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkDB_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkDPrim_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkDPrim_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkDSessH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkDSessH_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmarkBudget_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmarkBudget_nonempty

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmark_sessionAbstractBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmark_sessionAbstractBound_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmark_sessionBoundSum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmark_sessionBoundSum_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmark_kemFailureTerms_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmark_kemFailureTerms_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.benchmark_pqxdhTotalBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benchmark_pqxdhTotalBound_le

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.cli_benchmark_clause1_of_wellBehaved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cli_benchmark_clause1_of_wellBehaved

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.cli_benchmark_clause1_of_elfCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cli_benchmark_clause1_of_elfCorrect

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.cli_benchmark_clause1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cli_benchmark_clause1

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.cli_benchmark_clause2_of_wellBehaved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cli_benchmark_clause2_of_wellBehaved

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.cli_benchmark_clause2_of_elfCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cli_benchmark_clause2_of_elfCorrect

/--
info: 'Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs.cli_benchmark_clause2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cli_benchmark_clause2

/-! ## Standard-3 `#print axioms` guards (tightened `stdout`-exfiltration sanity refutations) -/

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.concreteExit1StdoutExfil_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Tests.Sanity.BenchmarkWellBehaved.concreteExit1StdoutExfil_refutes_concrete_guarantees

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.concreteOpkInitStdoutExfil_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Tests.Sanity.BenchmarkWellBehaved.concreteOpkInitStdoutExfil_refutes_concrete_guarantees

end Computational.Tests.Guards.ConcreteBenchmark
