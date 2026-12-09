/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import

/-!
# Cached Skipped-Key Accept Helpers

State-relation preservation, skipped-key trace extraction, and forged-decrypt
representation lemmas for the cached skipped-key accept branch.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

/-! ## State relation and skipped-key extraction -/

abbrev stateRel_of_takeSkippedKey_tr_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.stateRel_of_takeSkippedKey_tr_g1

abbrev extract_skippedKeyStored_of_takeSkippedKey_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.extract_skippedKeyStored_of_takeSkippedKey_g1

abbrev attackerKnows_append_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.attackerKnows_append_g1

/-! ## Trace preservation across `decSkippedTr` -/

abbrev getLocalState_decSkippedTr_last_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.getLocalState_decSkippedTr_last_g1

abbrev isCurrentSnapshot_decSkippedTr_last_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.isCurrentSnapshot_decSkippedTr_last_g1

abbrev eventLoggedAt_append_of_lt_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.eventLoggedAt_append_of_lt_g1

abbrev eventLoggedAt_decSkippedTr_of_old_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.eventLoggedAt_decSkippedTr_of_old_g1

abbrev skippedKeyUsedB_decSkippedTr_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.skippedKeyUsedB_decSkippedTr_g1

abbrev receiverKeyUsedB_decSkippedTr_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.receiverKeyUsedB_decSkippedTr_g1

abbrev nodup_map_eraseIdx_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.nodup_map_eraseIdx_g1

abbrev nodup_and_lt_of_takeSkippedKey_tr_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.nodup_and_lt_of_takeSkippedKey_tr_g1

abbrev trKeyShape_with_spqr_g1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.trKeyShape_with_spqr_g1

/-! ## Forged decrypt representation and own-key bounds -/

abbrev forged_decrypt_rep_of_keysKnown_with_sendMsg_tr := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.forged_decrypt_rep_of_keysKnown_with_sendMsg_tr

abbrev forged_decrypt_rep_of_seedKnown_with_sendMsg_tr := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.forged_decrypt_rep_of_seedKnown_with_sendMsg_tr

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
