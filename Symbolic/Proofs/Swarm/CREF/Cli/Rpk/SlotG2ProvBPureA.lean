/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.CaseSplit -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSendBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.TripleRatchetReprGhostDefs
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2ProvBPureA -- proof-setup: allow-public-import

/-!
# Skipped-Key MAC Authenticity and Variant Seed Exposure

Proves attacker-built seed exclusion, MAC case analysis over `whisperTrials`,
authentic decrypt representation or seed exposure, and variant-ratchet-key seed
exposure for logged `TREvent.SkippedKeyStored` seeds.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure

/-- Excludes `G1cOwnKeyCaseB3` for any logged `TREvent.SkippedKeyStored` seed not known to the attacker. -/
abbrev attackerBuiltSeed_false_skipped_stage1 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.attackerBuiltSeed_false_skipped_stage1

/-- Splits a non-colliding `SkippedKeyStored` MAC match into attacker-known seed,
honest-send match (`G1bHonestSendCaseB3`), or own-key match (`G1cOwnKeyCaseB3`). -/
abbrev g1a_case_split_byteSkippedSeed_stage1 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.g1a_case_split_byteSkippedSeed_stage1

abbrev recv_mac_authentic_or_seed_known_skipped_stage1 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.recv_mac_authentic_or_seed_known_skipped_stage1

/-- When `msg₀.ratchetKey` is an X25519 variant on a `SkippedKeyStored` trial, `seed` is attacker-known. -/
abbrev slotG2_seed_known_of_provB_variant_stage1 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.slotG2_seed_known_of_provB_variant_stage1

end Symbolic.Swarm.CREF.CliPure
