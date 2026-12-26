/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.ReadableHeadline
public import Computational.Specifications.LibsignalCli.ReadableCommon
public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import Computational.Specifications.Pqxdh.Security.ReadableHeadline
public import Computational.Specifications.Session.ReadableHeadline
import Computational.Proofs.Hndl.CompCli.KeygenHndlAbstractBridge
import Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlLinks
import Computational.Proofs.LibsignalCli.ConcreteX25519Hop2
import Computational.Proofs.LibsignalCli.ProcessWellBehaved
import Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs

/-!
# Axiom Guards for Readable Computational Headlines

**Checked by Lean.** Verifies standard-3-only `#print axioms` purity
(`[propext, Classical.choice, Quot.sound]`) for every concrete X25519 hop-2 bound,
`cliProcessWellBehaved_of_elfCorrect`, all four kernel-checked `↔` readable headline equivalences,
and the `CliSecureStandardModel` / `CliSecureRandomOracleHkdf` / `CliSecurePostQuantumHndl`
derivations. Concrete `T_A = 2 ^ 64` benchmark guards live in
`Computational/Tests/Guards/ConcreteBenchmark.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Tests.Guards.ReadableHeadlines

/-! ## Standard-3 `#print axioms` guards (`ConcreteX25519Hop2`) -/

/--
info: 'Computational.Proofs.LibsignalCli.ConcreteX25519Hop2.spkSwapSpuriousStepTerm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.LibsignalCli.ConcreteX25519Hop2.spkSwapSpuriousStepTerm_eq

/--
info: 'Computational.Proofs.LibsignalCli.ConcreteX25519Hop2.spkSwapHiddenScalarGuessTerm_x25519_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.LibsignalCli.ConcreteX25519Hop2.spkSwapHiddenScalarGuessTerm_x25519_le

/--
info: 'Computational.Proofs.LibsignalCli.ConcreteX25519Hop2.spkSwapCreationPointHitTerm_x25519_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.LibsignalCli.ConcreteX25519Hop2.spkSwapCreationPointHitTerm_x25519_le

/--
info: 'Computational.Proofs.LibsignalCli.ConcreteX25519Hop2.hop2CreateCollTerm_x25519_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.LibsignalCli.ConcreteX25519Hop2.hop2CreateCollTerm_x25519_le

/-! ## Standard-3 `#print axioms` guard (`ProcessWellBehaved`) -/

/--
info: 'Computational.Proofs.LibsignalCli.ProcessWellBehaved.cliProcessWellBehaved_of_elfCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.LibsignalCli.ProcessWellBehaved.cliProcessWellBehaved_of_elfCorrect

/-! ## Standard-3 `#print axioms` guards (`ReadableHeadlineProofs`) -/

/--
info: 'Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.pqxdh_readable_iff_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.pqxdh_readable_iff_clean

/--
info: 'Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.session_readable_iff_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.session_readable_iff_clean

/--
info: 'Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.model_readable_iff_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.model_readable_iff_clean

/--
info: 'Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.cliSecure_std_and_ro_iff_keygenSecure_and_wellBehaved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.cliSecure_std_and_ro_iff_keygenSecure_and_wellBehaved

/--
info: 'Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.cli_secure_standard_model_of_correct_and_secure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.cli_secure_standard_model_of_correct_and_secure

/--
info: 'Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.cli_secure_random_oracle_hkdf_of_correct_and_secure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.cli_secure_random_oracle_hkdf_of_correct_and_secure

/-! ## Standard-3 `#print axioms` guards (Theorem 2c: Post-Quantum HNDL) -/

/--
info: 'Computational.Proofs.Hndl.CompCli.KeygenHndlAbstractBridge.cliSecurePostQuantumHndl_of_binaryCorrect_and_links' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.Hndl.CompCli.KeygenHndlAbstractBridge.cliSecurePostQuantumHndl_of_binaryCorrect_and_links

/--
info: 'Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlLinks.cliKeygenHndlAbstractLinks_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlLinks.cliKeygenHndlAbstractLinks_closed

end Computational.Tests.Guards.ReadableHeadlines
