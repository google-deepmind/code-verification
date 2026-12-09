/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure -- proof-setup: allow-public-import

/-!
# Attacker-Built Seed Exclusion via One-Sided Spine Peel

Proves `SeedSepAKRun` on reachable composed traces and derives
`G1cAttackerBuiltSeedExcl'` from `SeedSepAKRun` and `AliceKemLen32`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure

abbrev ikmHolesKemK_of_loggedIkmRk := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.ikmHolesKemK_of_loggedIkmRk
abbrev g1cAttackerBuiltSeedExcl'_of_seedSepAK_and_kem32 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.g1cAttackerBuiltSeedExcl'_of_seedSepAK_and_kem32
abbrev rcv_abs_of_matchedPrefix := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rcv_abs_of_matchedPrefix

end Symbolic.Swarm.CREF.CliPure
