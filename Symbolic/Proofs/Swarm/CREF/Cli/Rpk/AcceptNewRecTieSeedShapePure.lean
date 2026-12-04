/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import DY.Bytes.Basic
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
import DY.EquationalTheory.KdfExtract
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPureA -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBExclPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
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
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure

/-!
# Term Equality for Byte-Equal Cached and Active Receive-Chain Seeds

Proves `a2b_seedEq_of_shapeRes`, showing that a logged skipped seed `seed_s` and an active
receive-chain seed `seed_c` with equal concretized bytes must be term-equal under
`¬ RecvCollision`, `A2bSeedShapeEqRes` (the equal-shape case), and `A2bSeedRkAliasRes`
(the ratchet-key aliasing case where `findRecvChain st.recv msg.ratchetKey = none`).
Distinct `gamma'` shapes trigger `RecvCollision` via `a2b_recvCollision_of_seed_shape_ne`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false
set_option linter.unusedVariables false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR hiding HsKeysOk TRStateStoredAt at?_append_self gamma_concat gamma_dhPk mem_availableStates_of_trStateStoredAt newRandoms_append_rnd runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain recvChainFor consumeMessageKey
  computeMac messageVersion hmac)
open DY.Libsignal.TripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.G1 Symbolic.Swarm.CREF.TR.G1.Spine

theorem a2b_memo_mem_trunc8 (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (x : DY.Bytes)
    {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g x).memo) :
    e ∈ (gamma' i S g (DY.Trunc.trunc8 x)).memo :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_memo_mem_trunc8 i S g x he

theorem a2b_memo_mem_computeMac_seed (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (salt seed ik1 ik2 w : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes}
    (he : e ∈ (gamma' i S g seed).memo) :
    e ∈ (gamma' i S g (computeMac (trMsgKeys salt seed).macKey ik1 ik2 w)).memo :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_memo_mem_computeMac_seed i S g salt seed ik1 ik2 w he

theorem a2b_self_memo_of_hmac (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {u k m : DY.Bytes}
    (hu : u = hmac k m) :
    (u, (gamma' i S g u).shape, gamma i S g u) ∈ (gamma' i S g u).memo :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_self_memo_of_hmac i S g hu

/-- Two `hmac`-headed seeds `seed_s` (in `msg.mac`) and `seed_c = recvSeed st msg` with equal
concretized bytes and distinct `gamma'` shapes produce a `MemoCollisionOn` witness for
`RecvCollision`. -/
theorem a2b_recvCollision_of_seed_shape_ne
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (acc : List MachineEvent) (t : DY.Bytes) (msg : TRSignalMsg)
    (st : TRState) (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (seed_s seed_c pqSalt ik1 ik2 ks ms_ kc mc : DY.Bytes)
    (hparse : parseTrSignalMsg t = some msg)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey ik1 ik2 msg.wire)
    (hseed_c : recvSeed st msg = some seed_c)
    (hs_form : seed_s = hmac ks ms_) (hc_form : seed_c = hmac kc mc)
    (hγ : gamma interpretation S g seed_c = gamma interpretation S g seed_s)
    (hsh : (gamma' interpretation S g seed_c).shape ≠ (gamma' interpretation S g seed_s).shape) :
    RecvCollision interpretation r₀ S g ms t :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_recvCollision_of_seed_shape_ne interpretation r₀ S g ms acc t msg st hst seed_s seed_c pqSalt ik1 ik2 ks ms_ kc mc hparse hmac_eq hseed_c hs_form hc_form hγ hsh

theorem a2b_consume_seed_hmac {c c' : RecvChain} {n : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c n = some (seed, c')) : ∃ k m, seed = hmac k m :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_consume_seed_hmac h

theorem a2b_skippedSeed_hmac {tr : ExecTrace} (hreach : tr.Reachable reachability)
    {skIdx rIdx_s srcIdx : Nat} {s : SessionInfo} {pk seed_s : DY.Bytes} {ctr : UInt32}
    (hsk : (tr.at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored s pk ctr seed_s rIdx_s srcIdx⟩) :
    ∃ k m, seed_s = hmac k m :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_skippedSeed_hmac hreach hsk

theorem a2b_recvSeed_of_find {st : TRState} {msg : TRSignalMsg} {c c' : RecvChain}
    {seed : DY.Bytes} (hver : msg.version = messageVersion)
    (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c')) :
    recvSeed st msg = some seed :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_recvSeed_of_find hver hfind hcons

/-- Hypothesis asserting `seed_s = seed_c` when `findRecvChain st.recv msg.ratchetKey = some c`
and `seed_c`, `seed_s` agree in both concretized bytes and `gamma'` shape. -/
@[expose] def A2bSeedShapeEqRes (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (acc : List MachineEvent) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState) (c c' : RecvChain) (t : DY.Bytes)
    (msg : TRSignalMsg) (skIdx rIdx_s srcIdx : Nat) (seed_s seed_c pqSalt : DY.Bytes)
    (body : HwBytes),
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 =
      some st →
    isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true →
    c ∈ st.recv →
    findRecvChain st.recv msg.ratchetKey = some c →
    t ∈ recvRepresentations interpretation r₀ S g ms body →
    parseTrSignalMsg t = some msg →
    msg.version = messageVersion →
    ¬ RecvCollision interpretation r₀ S g ms t →
    ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩ →
    msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire →
    consumeMessageKey c msg.counter = some (seed_c, c') →
    gamma interpretation S g seed_c = gamma interpretation S g seed_s →
    (gamma' interpretation S g seed_c).shape = (gamma' interpretation S g seed_s).shape →
    seed_s = seed_c

/-- Hypothesis asserting `seed_s = seed_c` when `findRecvChain st.recv msg.ratchetKey = none`
yet `c ∈ st.recv` has a byte-equal ratchet key and byte-equal consumed seed. -/
@[expose] def A2bSeedRkAliasRes (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (acc : List MachineEvent) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState) (c c' : RecvChain) (t : DY.Bytes)
    (msg : TRSignalMsg) (skIdx rIdx_s srcIdx : Nat) (seed_s seed_c pqSalt : DY.Bytes)
    (body : HwBytes),
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 =
      some st →
    isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true →
    c ∈ st.recv →
    findRecvChain st.recv msg.ratchetKey = none →
    t ∈ recvRepresentations interpretation r₀ S g ms body →
    parseTrSignalMsg t = some msg →
    msg.version = messageVersion →
    ¬ RecvCollision interpretation r₀ S g ms t →
    ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩ →
    msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire →
    gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey →
    consumeMessageKey c msg.counter = some (seed_c, c') →
    gamma interpretation S g seed_c = gamma interpretation S g seed_s →
    seed_s = seed_c

/-- Deduces `seed_s = seed_c` for byte-equal cached and active receive-chain seeds from
`¬ RecvCollision`, `A2bSeedShapeEqRes`, and `A2bSeedRkAliasRes`. -/
theorem a2b_seedEq_of_shapeRes
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (acc : List MachineEvent) (hrun : ModelRun r₀ ms)
    (hA : A2bSeedShapeEqRes interpretation r₀ S g ms acc)
    (hB : A2bSeedRkAliasRes interpretation r₀ S g ms acc)
    (p : Participant) (stateIdx : Nat) (st : TRState) (c c' : RecvChain) (t : DY.Bytes)
    (msg : TRSignalMsg) (skIdx rIdx_s srcIdx : Nat) (seed_s seed_c pqSalt : DY.Bytes)
    (body : HwBytes) (rec : RecordRec)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true)
    (hrel : StateRel interpretation S g st rec)
    (hnd : (rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup)
    (hver : msg.version = messageVersion)
    (hc : c ∈ st.recv)
    (hrep : t ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse : parseTrSignalMsg t = some msg)
    (hnc : ¬ RecvCollision interpretation r₀ S g ms t)
    (hsk : ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire)
    (hγrk : gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey)
    (hcons : consumeMessageKey c msg.counter = some (seed_c, c'))
    (hγ : gamma interpretation S g seed_c = gamma interpretation S g seed_s) :
    seed_s = seed_c :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_seedEq_of_shapeRes interpretation r₀ S g ms acc hrun hA hB p stateIdx st c c' t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt body rec hst hcur hrel hnd hver hc hrep hparse hnc hsk hmac_eq hγrk hcons hγ

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
