/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import

/-!
# Cross-Role SPQR `ownKeys` Salt Witnesses (`RecvSpqrRealExtra`)

Defines the 5 cross-role 32-byte SPQR salts produced when an initiator (`Alice`) stored state is
trial-evaluated in `whisperTrials` against an initiator-sent message at `k ∈ {7, 11, 15, 19, 23}`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra

open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (leBytesFast)

public section

set_option autoImplicit false

@[expose] def extraOwnSalt7 : List (BitVec 8) := leBytesFast 32 0xc928586f1832d7a1c5200fe46d1551f2c4c113e801d9c3f4d8ff8ea017c82e98
@[expose] def extraOwnSalt11 : List (BitVec 8) := leBytesFast 32 0x3c1c27c4c50d0cf1ae724cde81bbab9d5c7568a739cefc1f8ead20586857ffe7
@[expose] def extraOwnSalt15 : List (BitVec 8) := leBytesFast 32 0x486122c7641d2eff39e2362f47bab014421f1765083ee4358253b0052e1f3b87
@[expose] def extraOwnSalt19 : List (BitVec 8) := leBytesFast 32 0xb4857a41015017ae409fbac379e976bbd74d08c313a80bef6fbc5763eb469b4f
@[expose] def extraOwnSalt23 : List (BitVec 8) := leBytesFast 32 0x4281277db8e816c9e7700384988f8b1f60e8be356d489d48b5c6bb2bc92e4ef3

@[expose] def extraOwnSaltFor (k : Nat) : Option (List (BitVec 8)) :=
  if k = 7 then some extraOwnSalt7
  else if k = 11 then some extraOwnSalt11
  else if k = 15 then some extraOwnSalt15
  else if k = 19 then some extraOwnSalt19
  else if k = 23 then some extraOwnSalt23
  else none

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra
