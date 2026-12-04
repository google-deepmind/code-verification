/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPureA -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.SlotsZ6Pure -- shake: keep
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.RecvWire.A2bSameOriginPure

/-!
# Same-Session Seed Equality from Shape Agreement

Proves `a2b_sameOrigin_seed_eq_core`: when two stored `TRState` values share the same
`SessionInfo`, equal `gamma'` shapes for an active receive-chain seed `seed_c` and a
logged skipped-key seed `seed_s` at `msg.ratchetKey` and `msg.counter` force
`seed_s = seed_c ∧ rIdx_s = c.rIdx`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR hiding NetE RndE TRStateStoredAt at?_append_of_lt gamma_concat gamma_dhPk kemDecap_eq_some_iff mem_availableStates_of_trStateStoredAt newRandoms_append_rnd proj_inj_eq runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd
open Symbolic.Swarm.CREF.TR.RecvDecStep

cref_open
cref_open_tr
attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain consumeMessageKey chainKeyAt
  kdfCk kdfRk createChain hmac zeroSalt hkdfBlock1 hkdfBlock2)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys pqxdhKdf)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED.CompRatchet

/-! ## Same-Session Uniqueness of `(ikm, dh₁)` -/

theorem compSessionAt_same_sinfo_eq {tr : ExecTrace} {s : SessionInfo} {d₁ d₂ : Nat}
    {ikm₁ ikm₂ dh₁ dh₂ : DY.Bytes}
    (hs₁ : CompSessionAt tr s d₁ ikm₁ dh₁)
    (hs₂ : CompSessionAt tr s d₂ ikm₂ dh₂) :
    ikm₁ = ikm₂ ∧ dh₁ = dh₂ :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.compSessionAt_same_sinfo_eq hs₁ hs₂

/-! ## Salt Depth under `gamma'` Shape -/

section SaltDepthSchedule

local notation "sd" => Symbolic.Swarm.COMPOSED.CompRatchet.saltDepth

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem a2b_saltDepth_shape_kdfRk_fst (rk dhOut : DY.Bytes) :
    sd (gamma' i S g (kdfRk rk dhOut).1).shape = sd (gamma' i S g rk).shape + 2 :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_kdfRk_fst i S g rk dhOut

theorem a2b_saltDepth_shape_kdfRk_snd (rk dhOut : DY.Bytes) :
    sd (gamma' i S g (kdfRk rk dhOut).2).shape = sd (gamma' i S g rk).shape + 2 :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_kdfRk_snd i S g rk dhOut

theorem a2b_saltDepth_shape_createChain_fst (rk pk sk : DY.Bytes) :
    sd (gamma' i S g (createChain rk pk sk).1).shape = sd (gamma' i S g rk).shape + 2 :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_createChain_fst i S g rk pk sk

theorem a2b_saltDepth_shape_pqxdhKdf_ck_eq_rk (ikm : DY.Bytes) :
    sd (gamma' i S g (pqxdhKdf ikm).ck).shape = sd (gamma' i S g (pqxdhKdf ikm).rk).shape :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_pqxdhKdf_ck_eq_rk i S g ikm

theorem a2b_saltDepth_shape_compRkSteps {dh₁ rk₀ rk : DY.Bytes} {d : Nat}
    (h : CompRkSteps dh₁ d rk₀ rk) :
    sd (gamma' i S g rk).shape = sd (gamma' i S g rk₀).shape + 2 * d :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_compRkSteps i S g h

theorem a2b_saltDepth_shape_compChainRootFrom1 {dh₁ ikm ck₀ : DY.Bytes} {m : Nat}
    (h : CompChainRootFrom1 dh₁ ikm m ck₀) :
    sd (gamma' i S g ck₀).shape = sd (gamma' i S g (pqxdhKdf ikm).rk).shape + 2 * m :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_compChainRootFrom1 i S g h

theorem compChainRootFrom1_depth_eq_of_shape_eq {dh₁ ikm ck₁ ck₂ : DY.Bytes} {m₁ m₂ : Nat}
    (h₁ : CompChainRootFrom1 dh₁ ikm m₁ ck₁)
    (h₂ : CompChainRootFrom1 dh₁ ikm m₂ ck₂)
    (hsh : (gamma' i S g ck₁).shape = (gamma' i S g ck₂).shape) :
    m₁ = m₂ :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.compChainRootFrom1_depth_eq_of_shape_eq i S g h₁ h₂ hsh

theorem shape_kdfCk_fst_inj' {ck₁ ck₂ : DY.Bytes}
    (h : (gamma' i S g (kdfCk ck₁).1).shape = (gamma' i S g (kdfCk ck₂).1).shape) :
    (gamma' i S g ck₁).shape = (gamma' i S g ck₂).shape :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.shape_kdfCk_fst_inj' i S g h

theorem shape_kdfCk_snd_inj' {ck₁ ck₂ : DY.Bytes}
    (h : (gamma' i S g (kdfCk ck₁).2).shape = (gamma' i S g (kdfCk ck₂).2).shape) :
    (gamma' i S g ck₁).shape = (gamma' i S g ck₂).shape :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.shape_kdfCk_snd_inj' i S g h

theorem shape_chainKeyAt_inj' (n : Nat) : ∀ {ck₁ ck₂ : DY.Bytes},
    (gamma' i S g (chainKeyAt ck₁ n)).shape = (gamma' i S g (chainKeyAt ck₂ n)).shape →
    (gamma' i S g ck₁).shape = (gamma' i S g ck₂).shape :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.shape_chainKeyAt_inj' i S g n

theorem stored_dhs_eq_of_createChain_snd_shape_eq
    {tr : ExecTrace} (hInv : CompScheduleInv tr)
    {p₁ p₂ : Participant} {st₁ st₂ : TRState} {i₁ i₂ : Nat} {pk : DY.Bytes}
    (hst₁ : CompTrace.TRStateStoredAt p₁ st₁ i₁ tr)
    (hst₂ : CompTrace.TRStateStoredAt p₂ st₂ i₂ tr)
    (hsh : (gamma' i S g (createChain st₁.rk pk st₁.dhs).2).shape =
      (gamma' i S g (createChain st₂.rk pk st₂.dhs).2).shape) :
    st₁.dhs = st₂.dhs :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.stored_dhs_eq_of_createChain_snd_shape_eq i S g hInv hst₁ hst₂ hsh

end SaltDepthSchedule

/-! ## Receive-Root Pinning and Core Theorem -/

abbrev LocalRecvRoot (tr : ExecTrace) (pk R : DY.Bytes) : Prop :=
  (∃ (p : Participant) (st₀ : TRState) (i₀ : Nat), CompTrace.TRStateStoredAt p st₀ i₀ tr ∧
    R = (createChain st₀.rk pk st₀.dhs).2) ∨
  (∃ (keys : HandshakeKeys) (t : Nat) (b : Participant) (idx : Nat),
    (∃ b' a ikB ikA spk pqpk opk ek ct j,
      tr.EventLoggedAt (PQXDHEvent.BobDone b' a ikB ikA spk pqpk opk ek ct keys) j) ∧
    CompTrace.PQXDHStoredAt tr b { kind := .signedPrekey, sk := randTerm t 32 } idx ∧
    R = (createChain keys.rk pk (randTerm t 32)).2) ∨
  (∃ keys : HandshakeKeys,
    (∃ a b ikA ikB spk pqpk opk ek ct j,
      tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j) ∧
    R = keys.ck)

theorem recvRoot_isChainRoot {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {pk R : DY.Bytes} (hR : LocalRecvRoot tr pk R) :
    IsChainRoot R :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.recvRoot_isChainRoot hreach hR

theorem recvRoot_of_compChainRootFrom1_succ_succ {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {dh₁ ikm pk ck₀ : DY.Bytes} {k : Nat}
    (hroot : CompChainRootFrom1 dh₁ ikm (k + 2) ck₀)
    (hR : LocalRecvRoot tr pk ck₀) :
    ∃ p₁ st₁ i₁, CompTrace.TRStateStoredAt p₁ st₁ i₁ tr ∧ ck₀ = (createChain st₁.rk pk st₁.dhs).2 :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.recvRoot_of_compChainRootFrom1_succ_succ hreach hroot hR

theorem a2b_sameOrigin_seed_eq_core
    (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    (hlink : ∀ {p : Participant} {st : TRState} {i₀ : Nat}, CompTrace.TRStateStoredAt p st i₀ tr →
      ∀ c ∈ st.recv, ∃ R j, c.chainKey = chainKeyAt R j ∧ LocalRecvRoot tr c.ratchetKey R)
    (hrk_uniq : ∀ {p₁ p₂ : Participant} {st₁ st₂ : TRState} {i₁ i₂ : Nat},
      CompTrace.TRStateStoredAt p₁ st₁ i₁ tr → CompTrace.TRStateStoredAt p₂ st₂ i₂ tr →
      st₁.dhs = st₂.dhs → st₁.rk = st₂.rk)
    {p p₀ : Participant} {stIdx k₀ skIdx rIdx_s srcIdx : Nat}
    {st st₀ : TRState} {msg : TRSignalMsg} {c c' c₀ : RecvChain}
    {seed_c seed_s : DY.Bytes}
    (hst : ((PersistentLocalState.getLocalState p stIdx : Traceful TRState).run tr).1 = some st)
    (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed_c, c'))
    (hsk : (tr.at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩)
    (hshape : (gamma' interpretation S g seed_c).shape = (gamma' interpretation S g seed_s).shape)
    (hst₀ : ((PersistentLocalState.getLocalState p₀ k₀ : Traceful TRState).run tr).1 = some st₀)
    (hc₀_rk : c₀.ratchetKey = msg.ratchetKey)
    (hc₀_seed : (consumeMessageKey c₀ msg.counter).map Prod.fst = some seed_s)
    (hc₀_origin : c₀ ∈ st₀.recv ∨
      c₀ = { ratchetKey := msg.ratchetKey, chainKey := (createChain st₀.rk msg.ratchetKey st₀.dhs).2,
             index := 0, rIdx := st₀.rIdx + 2 } ∨
      (rIdx_s = 2 ∧ c₀.index = 0)) :
    seed_s = seed_c ∧ rIdx_s = c.rIdx :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_sameOrigin_seed_eq_core interpretation S g hreach hlink hrk_uniq hst hfind hcons hsk hshape hst₀ hc₀_rk hc₀_seed hc₀_origin

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
