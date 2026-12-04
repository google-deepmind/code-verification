/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.PkDispatchAtPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.B3DefsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.GhostTransferRkPure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.SlotsZ6Pure -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk -- shake: keep
import Mathlib.MeasureTheory.Integral.Bochner.Basic -- shake: keep
import VCVio.Prelude.Core -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.NoTrWireU -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.RecvCol -- shake: keep
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1AtPureA

/-!
# Cached Skipped-Key Decrypt Witness Lemmas at a Fixed Explanation

Constructs symbolic wire, SPQR receive, MAC, and decryption witnesses at `(g, ms₁)` for the cached
skipped-key branch from either attacker knowledge of `seed` or an authentic decrypt representation
`AuthenticDecryptRepB3_g1`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr SpqrSem at?_append_of_lt compromisesCurrentFrom_append forall₂_append gamma_concat getLocalState_fst getLocalState_snd leValue_leBytes length_leBytes newRandoms_append_rnd ownSaltsFrom_append p25519_lt p25519_pos runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd uOf_leBytes uOf_lt

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (computeMac messageVersion)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol ExternCryptoLawsHold)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf saltToBytes)
open Symbolic.Swarm.CREF.TR.RecvRep hiding gamma_litOf
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (gamma_symEnc_tr gamma_kdfExtract_tr
  gamma_trunc8_tr)

abbrev SpqrSem := OpaqueSymbolSemantics
abbrev spqrSemOf := compSemOf

theorem gamma_trMsgKeys_congr (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (s₁ s₂ seed : DY.Bytes) (hs : gamma interpretation S g s₁ = gamma interpretation S g s₂) :
    gamma interpretation S g (trMsgKeys s₁ seed).cipherKey = gamma interpretation S g (trMsgKeys s₂ seed).cipherKey ∧
    gamma interpretation S g (trMsgKeys s₁ seed).macKey = gamma interpretation S g (trMsgKeys s₂ seed).macKey ∧
    gamma interpretation S g (trMsgKeys s₁ seed).iv = gamma interpretation S g (trMsgKeys s₂ seed).iv :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.gamma_trMsgKeys_congr interpretation S g s₁ s₂ seed hs

theorem gamma_computeMac_congr_key (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (mk₁ mk₂ peerIk myIk wire : DY.Bytes) (hmk : gamma interpretation S g mk₁ = gamma interpretation S g mk₂) :
    gamma interpretation S g (computeMac mk₁ peerIk myIk wire) = gamma interpretation S g (computeMac mk₂ peerIk myIk wire) :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.gamma_computeMac_congr_key interpretation S g mk₁ mk₂ peerIk myIk wire hmk

abbrev AuthenticDecryptRepB3_g1 := AuthenticDecryptRepB3AtSt

theorem honestSend_pqRatchet_witness_of_pqFromHonest_tr (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : SpqrSem)
    (g : Ghost) (ms₁ : List Move) (evs : List MachineEvent) (sent : List HwBytes) (body : HwBytes) (m : SignalMessage)
    {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ evs) (hfit : SrHonestVer.SendsFit evs)
    (hsent : sent = sentBodies evs) (hpq : PqFromHonest sent body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) :
    ∃ (st_s : TRState) (t_c coinsLen : Nat), st_s ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
      (DY.Spqr.spqrSend st_s.spqr (randTerm t_c coinsLen)).2.2.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      gamma interpretation S g (DY.Spqr.spqrSend st_s.spqr (randTerm t_c coinsLen)).2.2 = m.pqRatchet ∧
      DY.Spqr.spqrEmptyMsg (DY.Spqr.spqrSend st_s.spqr (randTerm t_c coinsLen)).2.2 = false :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.honestSend_pqRatchet_witness_of_pqFromHonest_tr interpretation r₀ S g ms₁ evs sent body m hmp hfit hsent hpq htry

theorem authentic_decrypt_witness_of_not_empty_nw
    (interpretation : ExternInterpretation) (hCrypto : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (hS : S = spqrSemOf interpretation r₀) (g : Ghost) (p : Participant)
    (stateIdx : Nat) (ms₁ : List Move)
    (recBytes body pt : HwBytes) (rec : RecordRec) (st st_in st_prov : TRState) (g_rw : RecvWireGhost)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (m : SignalMessage)
    (rk seed salt : DY.Bytes) (newPqrState : HwBytes) (pqrKey : HKDF.Salt) (st_s : TRState) (t_c coinsLen : Nat)
    (hrecBytes : recBytes = recordBytes rec) (hrel : StateRel interpretation S g st rec)
    (hspqr_eq : st_in.spqr = st.spqr) (hpeer_eq : st_prov.peerIk = st_in.peerIk) (hmy_eq : st_prov.myIk = st_in.myIk)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms₁)).1 = some st)
    (hcanon_q : Pure.slots_RecordCanonical_Q Pure.slots_NonEmptyV1Q recBytes g_rw.sess) (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hver₀ : msg₀.version = messageVersion) (hrk₀ : msg₀.ratchetKey = rk)
    (hPeerK : st_prov.peerIk.AttackerKnows (runTraceMoves r₀ ms₁)) (hMyK : st_prov.myIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hrecv_spqr : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hAuth : AuthenticDecryptRepB3_g1 interpretation r₀ S g ms₁ body pt t₀ msg₀ st_prov salt seed)
    (hMacBytes_salt : body.drop (body.length - 8) = gamma interpretation S g (computeMac (trMsgKeys salt seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire))
    (hDecOk_salt : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys salt seed).cipherKey,
       (gamma interpretation S g (trMsgKeys salt seed).iv).take 16] = some pt)
    (hempty : DY.Spqr.spqrEmptyMsg msg₀.pqRatchet = false) (hst_s : st_s ∈ availableStates r₀ (runTraceMoves r₀ ms₁))
    (hpq_eq : msg₀.pqRatchet = (DY.Spqr.spqrSend st_s.spqr (randTerm t_c coinsLen)).2.2) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (pqSalt ptTerm spqr' key : DY.Bytes) (spqrMsgIdx : UInt32),
      t' ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧ pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧ t'.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t' = some msg' ∧ msg'.version = messageVersion ∧ msg'.ratchetKey = rk ∧ msg'.counter = msg₀.counter ∧
      Spqr.spqrRecv st_in.spqr msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧ gamma interpretation S g spqr' = newPqrState ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed).macKey st_in.peerIk st_in.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g t' = body ∧ gamma interpretation S g ptTerm = pt ∧
      msg'.pqRatchet = (DY.Spqr.spqrSend st_s.spqr (randTerm t_c coinsLen)).2.2 :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.authentic_decrypt_witness_of_not_empty_nw interpretation hCrypto r₀ S hS g p stateIdx ms₁ recBytes body pt rec st st_in st_prov g_rw t₀ msg₀ m rk seed salt newPqrState pqrKey st_s t_c coinsLen hrecBytes hrel hspqr_eq hpeer_eq hmy_eq hst hcanon_q htry ht₀ hparse₀ hver₀ hrk₀ hPeerK hMyK hrecv_spqr hAuth hMacBytes_salt hDecOk_salt hempty hst_s hpq_eq

theorem skipped_decryptWitness_of_seedKnown_at
    (interpretation : ExternInterpretation) (hCrypto : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (hS : S = spqrSemOf interpretation r₀)
    (g : Ghost) (p : Participant) (stateIdx : Nat) (ms₁ : List Move) (evs : List MachineEvent) (sent : List HwBytes)
    (recBytes body pt : HwBytes) (rec : RecordRec) (st st_in st_prov : TRState) (g_rw : RecvWireGhost)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (m : SignalMessage) (rk seed k_own : DY.Bytes) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ evs) (hfit : SrHonestVer.SendsFit evs) (hsent : sent = sentBodies evs)
    (hrecBytes : recBytes = recordBytes rec) (hrel : StateRel interpretation S g st rec) (hspqr_eq : st_in.spqr = st.spqr)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms₁)).1 = some st)
    (hcanon_q : Pure.slots_RecordCanonical_Q Pure.slots_NonEmptyV1Q recBytes g_rw.sess) (hpq : PqFromHonest sent body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion) (hrk₀ : msg₀.ratchetKey = rk)
    (hIkEq : st_prov.peerIk = st_in.peerIk ∧ st_prov.myIk = st_in.myIk)
    (hk_own_gam : gamma interpretation S g k_own = spqrKeyBytes (saltToBytes pqrKey))
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire))
    (hPeerK : st_prov.peerIk.AttackerKnows (runTraceMoves r₀ ms₁)) (hMyK : st_prov.myIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some pt)
    (hrecv_spqr : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hseed_kn : seed.AttackerKnows (runTraceMoves r₀ ms₁)) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (pqSalt ptTerm spqr' key : DY.Bytes) (spqrMsgIdx : UInt32),
      t' ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧ pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧ t'.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t' = some msg' ∧ msg'.version = messageVersion ∧ msg'.ratchetKey = rk ∧ msg'.counter = msg₀.counter ∧
      Spqr.spqrRecv st_in.spqr msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧ gamma interpretation S g spqr' = newPqrState ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed).macKey st_in.peerIk st_in.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g t' = body ∧ gamma interpretation S g ptTerm = pt :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.skipped_decryptWitness_of_seedKnown_at interpretation hCrypto r₀ S hS g p stateIdx ms₁ evs sent recBytes body pt rec st st_in st_prov g_rw t₀ msg₀ m rk seed k_own newPqrState pqrKey hmp hfit hsent hrecBytes hrel hspqr_eq hst hcanon_q hpq htry ht₀ hparse₀ hver₀ hrk₀ hIkEq hk_own_gam hMacBytes hPeerK hMyK hDecOk hrecv_spqr hseed_kn

theorem skipped_decryptWitness_of_authentic_at
    (interpretation : ExternInterpretation) (hCrypto : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (hS : S = spqrSemOf interpretation r₀)
    (g : Ghost) (p : Participant) (stateIdx : Nat) (ms₁ : List Move)
    (recBytes body pt : HwBytes) (rec : RecordRec) (st st_in st_prov : TRState) (g_rw : RecvWireGhost)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (m : SignalMessage) (rk seed salt : DY.Bytes) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hrecBytes : recBytes = recordBytes rec) (hrel : StateRel interpretation S g st rec) (hspqr_eq : st_in.spqr = st.spqr)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms₁)).1 = some st)
    (hcanon_q : Pure.slots_RecordCanonical_Q Pure.slots_NonEmptyV1Q recBytes g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion) (hrk₀ : msg₀.ratchetKey = rk)
    (hIkEq : st_prov.peerIk = st_in.peerIk ∧ st_prov.myIk = st_in.myIk)
    (hPeerK : st_prov.peerIk.AttackerKnows (runTraceMoves r₀ ms₁)) (hMyK : st_prov.myIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hrecv_spqr : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hAuth : AuthenticDecryptRepB3_g1 interpretation r₀ S g ms₁ body pt t₀ msg₀ st_prov salt seed)
    (hMacBytes_salt : body.drop (body.length - 8) = gamma interpretation S g (computeMac (trMsgKeys salt seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire))
    (hDecOk_salt : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys salt seed).cipherKey,
       (gamma interpretation S g (trMsgKeys salt seed).iv).take 16] = some pt) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (pqSalt ptTerm spqr' key : DY.Bytes) (spqrMsgIdx : UInt32),
      t' ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧ pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧ t'.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t' = some msg' ∧ msg'.version = messageVersion ∧ msg'.ratchetKey = rk ∧ msg'.counter = msg₀.counter ∧
      Spqr.spqrRecv st_in.spqr msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧ gamma interpretation S g spqr' = newPqrState ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed).macKey st_in.peerIk st_in.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g t' = body ∧ gamma interpretation S g ptTerm = pt :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.skipped_decryptWitness_of_authentic_at interpretation hCrypto r₀ S hS g p stateIdx ms₁ recBytes body pt rec st st_in st_prov g_rw t₀ msg₀ m rk seed salt newPqrState pqrKey hrecBytes hrel hspqr_eq hst hcanon_q htry ht₀ hparse₀ hver₀ hrk₀ hIkEq hPeerK hMyK hrecv_spqr hAuth hMacBytes_salt hDecOk_salt

theorem decryptWitness_of_g1_disj_at
    (interpretation : ExternInterpretation) (hCrypto : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (hS : S = spqrSemOf interpretation r₀)
    (g : Ghost) (p : Participant) (stateIdx : Nat) (ms₁ : List Move) (evs : List MachineEvent) (sent : List HwBytes)
    (recBytes body pt : HwBytes) (rec : RecordRec) (st st_in st_prov : TRState) (g_rw : RecvWireGhost)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg) (m : SignalMessage) (rk seed k_own : DY.Bytes) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ evs) (hfit : SrHonestVer.SendsFit evs) (hsent : sent = sentBodies evs)
    (hrecBytes : recBytes = recordBytes rec) (hrel : StateRel interpretation S g st rec) (hspqr_eq : st_in.spqr = st.spqr)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms₁)).1 = some st)
    (hcanon_q : Pure.slots_RecordCanonical_Q Pure.slots_NonEmptyV1Q recBytes g_rw.sess) (hpq : PqFromHonest sent body)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hver₀ : msg₀.version = messageVersion) (hrk₀ : msg₀.ratchetKey = rk)
    (hIkEq : st_prov.peerIk = st_in.peerIk ∧ st_prov.myIk = st_in.myIk)
    (hk_own_gam : gamma interpretation S g k_own = spqrKeyBytes (saltToBytes pqrKey))
    (hMacBytes : body.drop (body.length - 8) = gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire))
    (hPeerK : st_prov.peerIk.AttackerKnows (runTraceMoves r₀ ms₁)) (hMyK : st_prov.myIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own seed).iv).take 16] = some pt)
    (hrecv_spqr : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hDisj : seed.AttackerKnows (runTraceMoves r₀ ms₁) ∨ ∃ salt ∈ honestSalts r₀ ms₁,
      AuthenticDecryptRepB3_g1 interpretation r₀ S g ms₁ body pt t₀ msg₀ st_prov salt seed ∧
      gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire) =
        gamma interpretation S g (computeMac (trMsgKeys salt seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire) ∧
      interpretation aesCbcDecryptSymbol
        [m.ciphertext, gamma interpretation S g (trMsgKeys salt seed).cipherKey,
         (gamma interpretation S g (trMsgKeys salt seed).iv).take 16] = some pt) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (pqSalt ptTerm spqr' key : DY.Bytes) (spqrMsgIdx : UInt32),
      t' ∈ recvRepresentations interpretation r₀ S g ms₁ body ∧ pqSalt.AttackerKnows (runTraceMoves r₀ ms₁) ∧ t'.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      parseTrSignalMsg t' = some msg' ∧ msg'.version = messageVersion ∧ msg'.ratchetKey = rk ∧ msg'.counter = msg₀.counter ∧
      Spqr.spqrRecv st_in.spqr msg'.pqRatchet spqrMsgIdx = some (spqr', key) ∧ gamma interpretation S g spqr' = newPqrState ∧
      msg'.mac = computeMac (trMsgKeys pqSalt seed).macKey st_in.peerIk st_in.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g t' = body ∧ gamma interpretation S g ptTerm = pt :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure.decryptWitness_of_g1_disj_at interpretation hCrypto r₀ S hS g p stateIdx ms₁ evs sent recBytes body pt rec st st_in st_prov g_rw t₀ msg₀ m rk seed k_own newPqrState pqrKey hmp hfit hsent hrecBytes hrel hspqr_eq hst hcanon_q hpq htry ht₀ hparse₀ hver₀ hrk₀ hIkEq hk_own_gam hMacBytes hPeerK hMyK hDecOk hrecv_spqr hDisj

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
