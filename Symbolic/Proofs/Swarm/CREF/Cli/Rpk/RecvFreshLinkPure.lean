/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Mathlib.Tactic.ToDual
public import Symbolic.Specifications.Model.Instance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompTrDHS
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkPureA
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import VCVio.Prelude.Core
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHProvPure

/-!
# Skipped-Key Usage Bounds on Reachable Composed Traces

Proves that every `TREvent.SkippedKeyUsed` event on a reachable composed trace
refers to a strictly earlier trace index (`skippedKeyUsedB tr k = false` for `tr.length ≤ k`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR

cref_open
open DY DY.Libsignal DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.LibsignalSession
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir KeyComponent setRecvChain recvChainFor
  createChain)
open DY.Libsignal.PQXDH (PQXDHEvent BundleHandles BobKeyHandles PreKeyMsgHandles serializedIk
  guardTrace)
open DY.Libsignal.TripleRatchet (TREvent TRState TRSignalMsg receiveSignalMsg verifyMacAndDecrypt
  ensureReceiverChain dhRatchetStep logSkippedKeys logMessageKeyAndStore messageEncrypt
  messageDecrypt messageDecryptSkipped exposeKey exposeSpqr exposeSkipped skippedKeyUsedB
  traceLength guardTrace)
open Symbolic.Swarm.CREF.TR.RecvDec
  (StEntry TREntry at?_append_of_lt at?_eq_none_of_le at?_append_non_entry
   logSkippedKeysTr logSkippedKeysTr_length at?_trEntry_logSkippedKeysTr_lt
   at?_trEntry_logSkippedKeysTr_add decTailTr decSkippedTr decRatchetPreTr trDhRatchetState)

section SkippedUsedLt

def TRSkippedUsedLt (tr : ExecTrace) : Prop :=
  ∀ s k i, tr.EventLoggedAt (TREvent.SkippedKeyUsed s k) i → k < tr.length
theorem trSkippedUsedLt_reachable {tr : ExecTrace} (h : tr.Reachable reachability) :
    TRSkippedUsedLt tr :=
  Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.trSkippedUsedLt_reachable h

/-- On any reachable composed trace `tr`, `skippedKeyUsedB tr k = false` for all `k` with `tr.length ≤ k`. -/
theorem skippedKeyUsedB_of_ge_length_tr {tr : ExecTrace} (hreach : tr.Reachable reachability)
    {k : Nat} (hle : tr.length ≤ k) : skippedKeyUsedB tr k = false :=
  Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.skippedKeyUsedB_of_ge_length_tr hreach hle

end SkippedUsedLt

end Symbolic.Swarm.CREF.CliPure.TR
