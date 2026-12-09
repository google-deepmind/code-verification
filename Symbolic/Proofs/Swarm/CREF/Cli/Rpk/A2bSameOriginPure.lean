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
public import Symbolic.Proofs.Swarm.CREF.RecvWire.A2bSameOriginPure -- proof-setup: allow-public-import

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

abbrev compSessionAt_same_sinfo_eq := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.compSessionAt_same_sinfo_eq

/-! ## Salt Depth under `gamma'` Shape -/

section SaltDepthSchedule

local notation "sd" => Symbolic.Swarm.COMPOSED.CompRatchet.saltDepth

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

abbrev a2b_saltDepth_shape_kdfRk_fst := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_kdfRk_fst

abbrev a2b_saltDepth_shape_kdfRk_snd := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_kdfRk_snd

abbrev a2b_saltDepth_shape_createChain_fst := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_createChain_fst

abbrev a2b_saltDepth_shape_pqxdhKdf_ck_eq_rk := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_pqxdhKdf_ck_eq_rk

abbrev a2b_saltDepth_shape_compRkSteps := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_compRkSteps

abbrev a2b_saltDepth_shape_compChainRootFrom1 := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_saltDepth_shape_compChainRootFrom1

abbrev compChainRootFrom1_depth_eq_of_shape_eq := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.compChainRootFrom1_depth_eq_of_shape_eq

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

abbrev stored_dhs_eq_of_createChain_snd_shape_eq := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.stored_dhs_eq_of_createChain_snd_shape_eq

end SaltDepthSchedule

/-! ## Receive-Root Pinning and Core Theorem -/

abbrev LocalRecvRoot (tr : ExecTrace) (pk R : DY.Bytes) : Prop :=
  (∃ (p : Participant) (st₀ : TRState) (i₀ : Nat), CompTrace.TRStateStoredAt p st₀ i₀ tr ∧
    R = (createChain st₀.rk pk st₀.dhs).2) ∨
  (∃ (keys : HandshakeKeys) (t : Nat) (b : Participant) (idx : Nat), (∃ b' a ikB ikA spk pqpk opk ek ct j,
      tr.EventLoggedAt (PQXDHEvent.BobDone b' a ikB ikA spk pqpk opk ek ct keys) j) ∧
    CompTrace.PQXDHStoredAt tr b { kind := .signedPrekey, sk := randTerm t 32 } idx ∧
    R = (createChain keys.rk pk (randTerm t 32)).2) ∨
  (∃ keys : HandshakeKeys, (∃ a b ikA ikB spk pqpk opk ek ct j,
      tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j) ∧
    R = keys.ck)

abbrev recvRoot_isChainRoot := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.recvRoot_isChainRoot

abbrev recvRoot_of_compChainRootFrom1_succ_succ := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.recvRoot_of_compChainRootFrom1_succ_succ

abbrev a2b_sameOrigin_seed_eq_core := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_sameOrigin_seed_eq_core

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
