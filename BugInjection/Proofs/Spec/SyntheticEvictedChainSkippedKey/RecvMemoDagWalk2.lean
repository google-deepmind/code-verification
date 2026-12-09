/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1

/-!
# Whisper and Replay Message Metadata

Defines `whisperMsgMeta` returning `(msg_ts, msg_sk_id)` for each `.recv` call `k`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2

open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1 (hrConfigMeta)

/-- `(msg_ts, msg_sk_id)` of the sender's ephemeral DH key for `.recv` call `k`. -/
def whisperMsgMeta (k : Nat) : Nat × Nat :=
  if k = 24 then (24, 67)
  else
    let mS := (hrConfigMeta ((k - 5) / 2)).1
    (mS.dhs_ts, mS.sk_id)

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2
