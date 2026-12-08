/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkPeel -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrDHS -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPureA -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPureA -- shake: keep
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SupplyVck -- shake: keep
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.ProvBAux -- shake: keep
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.SkippedNotJunkFixPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvCol -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.G1.SkippedPkLineage -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
public import LibsignalBinary.Proofs.TripleRatchetReprGhostDefs
public import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPureA -- proof-setup: allow-public-import

/-!
# Skipped-Key Provenance and `spb_ProvRIdx2Inv` Preservation Helpers

Defines `spb_RecvKeysUnique` and `spb_ProvRIdx2Inv`, and proves `SpineRkK` closure lemmas and
per-step preservation helpers for skipped message keys.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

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
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain findRecvChain setRecvChain
  recvChainFor consumeMessageKey chainKeyAt kdfCk litByte)
open DY.Libsignal.TripleRatchet (TRState TREvent)
open Symbolic.Swarm.CREF.TR hiding StEntry
open Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry logSkippedKeysTr decTailTr run_bind_fst run_bind_snd at?_trEntry_logSkippedKeysTr_lt at?_trEntry_logSkippedKeysTr_add logSkippedKeysTr_length at?_eq_none_of_le
open Symbolic.Swarm.CREF.TR.G1

abbrev good_of_skippedKeyStored := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.good_of_skippedKeyStored

abbrev exists_kdfCk_of_skippedKeyStored := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.exists_kdfCk_of_skippedKeyStored

abbrev pk_attackerKnows_of_skippedKeyStored := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.pk_attackerKnows_of_skippedKeyStored

/-- `SeedSepAK` for `Good T` holds on any reachable trace `T` satisfying `AliceKemLen32`. -/
abbrev seedSepAK_good_of_reachable := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.seedSepAK_good_of_reachable

abbrev spineRkK_chainKeyAt := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_chainKeyAt

abbrev spineRkK_of_kdfCk_fst := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_of_kdfCk_fst

abbrev spineRkK_of_chainKeyAt := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spineRkK_of_chainKeyAt

abbrev spb_compSessionAt_resp_ikm_dh_eq := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_compSessionAt_resp_ikm_dh_eq

@[expose] def spb_RecvKeysUnique (l : List RecvChain) : Prop :=
  ∀ c₁ ∈ l, ∀ c₂ ∈ l, c₁.ratchetKey = c₂.ratchetKey → c₁ = c₂

abbrev spb_recvKeysUnique_drop := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_recvKeysUnique_drop

abbrev spb_recvKeysUnique_append_singleton := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_recvKeysUnique_append_singleton

abbrev spb_recvKeysUnique_singleton := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_recvKeysUnique_singleton

section ProvRIdx2Proof
open Symbolic.Swarm.COMPOSED.CompTrace hiding run_bind_fst run_bind_snd NetE
open Symbolic.Swarm.COMPOSED.CompRatchet.TrDHS (InertOnNonTR)
open DY.Libsignal.TripleRatchet (logSkippedKeys logMessageKeyAndStore)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry)

@[expose] def SkippedEventRIdx2At (tr : ExecTrace) (pk : DY.Bytes) (n : UInt32) (rIdx src : Nat) : Prop :=
  (∃ (p₀ : Participant) (st₀ : TRState) (c₀ : RecvChain) (fresh : Bool) (seed' : DY.Bytes) (c₀' : RecvChain),
    TR.G1.TRStateStoredAt p₀ st₀ src tr ∧
    recvChainFor st₀.toDRState pk = some (c₀, fresh) ∧
    consumeMessageKey c₀ n = some (seed', c₀')) ∨ rIdx = 2

@[expose] def spb_ProvRIdx2Inv (tr : ExecTrace) : Prop :=
  (∀ p st i, TR.G1.TRStateStoredAt p st i tr → spb_RecvKeysUnique st.recv) ∧
  (∀ s pk n seed rIdx src skIdx, tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) skIdx →
    SkippedEventRIdx2At tr pk n rIdx src)

abbrev spb_provRIdx2Inv_nil := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_nil

abbrev spb_provRIdx2Inv_append_other := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_append_other

abbrev spb_provRIdx2Inv_append_tr := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_append_tr

abbrev spb_provRIdx2Inv_inertOnNonTR := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_inertOnNonTR

abbrev spb_decTailTr_run_rIdx2 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_decTailTr_run_rIdx2

abbrev spb_provRIdx2Inv_decTailTr := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_decTailTr

abbrev spb_provRIdx2Inv_decTailTr_bob := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_decTailTr_bob

abbrev spb_provRIdx2Inv_logMessageKeyAndStore := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_logMessageKeyAndStore

abbrev spb_provRIdx2Inv_aliceStart := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_provRIdx2Inv_aliceStart

abbrev spb_run_sendMessage_bind_snd_rIdx2 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_run_sendMessage_bind_snd_rIdx2

abbrev spb_receiveMessage_trace_rIdx2 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_receiveMessage_trace_rIdx2

abbrev spb_receiveSignalMsg_trace_rIdx2 := @Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.spb_receiveSignalMsg_trace_rIdx2

end ProvRIdx2Proof

end Symbolic.Swarm.CREF.CliPure
