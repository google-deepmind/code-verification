/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SkippedNotJunkFixPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkKDefs
import Symbolic.Proofs.Swarm.CREF.TR.RecvCol -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SkippedProvBPureA
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkInvCons
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkK
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPureA -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPureA -- shake: keep
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.TripleRatchetReprGhostDefs
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure

/-!
# Skipped-Key Ratchet-Index Invariant and Fresh-Alias Exclusion

Proves reachability of `spb_ProvRIdx2Inv`, spine membership and skeleton uniqueness for
`SkippedKeyStored` seeds, and `skippedFreshAliasExclB_of_reach`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open
cref_open_tr
open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalSessionRepr
open CryptoVerification.LibsignalTripleRatchetRepr CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalProtoCodec
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain setRecvChain recvChainFor
  consumeMessageKey chainKeyAt kdfCk createChain)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry logSkippedKeysTr decTailTr run_bind_fst run_bind_snd at?_trEntry_logSkippedKeysTr_lt at?_trEntry_logSkippedKeysTr_add logSkippedKeysTr_length at?_eq_none_of_le
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Swarm.COMPOSED.CompTrace hiding run_bind_fst run_bind_snd NetE
open Symbolic.Swarm.COMPOSED.CompRatchet.TrDHS (InertOnNonTR)
open DY.DiffieHellman (dhPk)
open DY.Libsignal.PQXDH (serializedIk)
open DY.Libsignal.TripleRatchet (spqrB2A logSkippedKeys logMessageKeyAndStore verifyMacAndDecrypt)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry)
open Symbolic.Swarm.CREF.TR.RecvDecStep (prov_bind_getLocalState_tr prov_bind_ensureReceiverChain_tr
  mem_recv_of_recvChainFor_false)

section ProvRIdx2Proof

end ProvRIdx2Proof

theorem rIdx_eq_two_of_provB
    {tr : ExecTrace} (hreach : tr.Reachable reachability)
    {s : SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    {p_src : Participant} {st_src : TRState} {c₀ : RecvChain}
    (hlog : tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx srcIdx) skIdx)
    (hst_src : TR.G1.TRStateStoredAt p_src st_src srcIdx tr)
    (hc₀_mem : c₀ ∈ st_src.recv)
    (hrk₀ : c₀.ratchetKey = pk)
    (hlt : n < c₀.index) :
    rIdx = 2 :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.rIdx_eq_two_of_provB hreach hlog hst_src hc₀_mem hrk₀ hlt

theorem trStateStoredAt_of_mem_availableStates_provB {r₀ : ProtocolSetup} {tr : ExecTrace} {st : TRState}
    (hst : st ∈ availableStates r₀ tr) :
    ∃ p i, TR.G1.TRStateStoredAt p st i tr :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.trStateStoredAt_of_mem_availableStates_provB hst

/-- Honest skeleton uniqueness for a `SkippedKeyStored` seed `mkSeed`. -/
theorem honestSkelUniq_skipped
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move)
    (p₀ : Participant) (st_s st₀ : TRState) (msg₀ : TRSignalMsg)
    (mkSeed : DY.Bytes) (rIdx srcIdx skIdx : Nat)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g (runTraceMoves r₀ ms))
    (hst_s : st_s ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p₀) msg₀.ratchetKey msg₀.counter mkSeed rIdx srcIdx) skIdx)
    (hsh : (gamma' interpretation S g (kdfCk st_s.cks).2).shape =
      (gamma' interpretation S g mkSeed).shape) :
    (kdfCk st_s.cks).2 = mkSeed :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.honestSkelUniq_skipped interpretation r₀ S g ms p₀ st_s st₀ msg₀ mkSeed rIdx srcIdx skIdx hreach hKem32 hst_s hlog hsh

/-- Every `SkippedKeyStored` seed `mkSeed` on a reachable trace is a role-`false` `SpineRkK` term. -/
theorem spineRkK_of_skippedKeyStored
    (r₀ : ProtocolSetup) (ms : List Move) {s : SessionInfo} {pk mkSeed : DY.Bytes}
    {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hreach : (runTraceMoves r₀ ms).Reachable reachability)
    (hlog : (runTraceMoves r₀ ms).EventLoggedAt (TREvent.SkippedKeyStored s pk n mkSeed rIdx srcIdx) skIdx) :
    TR.G1.Spine.SpineRkK (·.AttackerKnows (runTraceMoves r₀ ms))
      (TR.G1.Spine.LoggedIkmRk (runTraceMoves r₀ ms)) false mkSeed :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_of_skippedKeyStored r₀ ms hreach hlog

/-- Proves `SkippedFreshAliasExclB` on reachable traces via `rIdx_eq_two_of_provB` and `saltDepth`. -/
theorem skippedFreshAliasExclB_of_reach
    (interpretation : ExternInterpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms₁ : List Move} {τ₁ : List MachineEvent}
    (hreach : (runTraceMoves r₀ ms₁).Reachable reachability) :
    SkippedFreshAliasExclB interpretation r₀ S g ms₁ τ₁ :=
  Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.skippedFreshAliasExclB_of_reach (τ₁ := τ₁) interpretation hreach

end Symbolic.Swarm.CREF.CliPure
