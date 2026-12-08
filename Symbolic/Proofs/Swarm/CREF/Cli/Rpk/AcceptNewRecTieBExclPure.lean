/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.B3DefsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieBExclPure -- proof-setup: allow-public-import

/-!
# Receive-Branch Mismatch Exclusions

Aligns concrete receiver chains with `st.recv` under `StateRel` (`a2b_modelChain_of_binChain`),
and rules out two branch mismatches between the binary and the model explanation:
a cached skipped-key binary branch (`m.counter < ck.index`) paired with an RNG-free model `decrypt`
(`a2b_not_decrypt_of_binSkip`), and a DH-ratchet binary branch emitting `.rng` paired with a model
`decryptSkipped` (`a2b_not_decryptSkipped_of_rng`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

/-- Under `StateRel`, a concrete receiver chain at index `ci` with chain key `ck` corresponds to a
model `RecvChain` at `st.recv[ci]?` with matching index and concretized ratchet key. -/
abbrev a2b_modelChain_of_binChain := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_modelChain_of_binChain

/-- Rules out an RNG-free accepting model `decrypt` when the binary takes the cached skipped-key
branch (`m.counter < ck.index`). -/
abbrev a2b_not_decrypt_of_binSkip := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_not_decrypt_of_binSkip

/-- Rules out an accepting model `decryptSkipped` when the visible block contains an `.rng` event. -/
abbrev a2b_not_decryptSkipped_of_rng := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_not_decryptSkipped_of_rng

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
