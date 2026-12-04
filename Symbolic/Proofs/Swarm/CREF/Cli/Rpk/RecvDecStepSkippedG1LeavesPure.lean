/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import Batteries.Data.UInt
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.Cli.PureCRel -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import Symbolic.Proofs.Swarm.TRREF.B3DefsPure -- shake: keep
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure

/-!
# Cached Skipped-Key Accept Helpers

State-relation preservation, skipped-key trace extraction, and forged-decrypt
representation lemmas for the cached skipped-key accept branch.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr SpqrSem at?_append_of_lt compromisesCurrentFrom_append forall₂_append getLocalState_fst getLocalState_snd newRandoms_append_rnd ownSaltsFrom_append runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd

cref_open

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (SessionInfo computeMac)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoVerification.SessionModel.AdvanceAndFrame (mem_set_or mem_of_mem_eraseIdx)
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3

open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec
  receiverChainToChainRec)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvRep hiding gamma_trWireMsg gamma_litOf
open Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry
  at?_append_of_lt at?_eq_none_of_le trace_snoc_at_length trace_append_at_length
  at?_append_non_entry isCurrentSnapshot_append_non_st logSkippedKeysTr logSkippedKeysTr_length
  at?_trEntry_logSkippedKeysTr_lt decTailTr decTailTr_length at?_trEntry_decTailTr_lt
  run_bind_fst run_bind_snd getLocalState_fst

/-! ## State relation and skipped-key extraction -/

theorem stateRel_of_takeSkippedKey_tr_g1 (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    {st : TRState} {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    {their : PublicKey} {counter : BitVec 32}
    {mkGen : MessageKeyGenerator} {r2 : RatchetState} {spqr' : DY.Bytes} {newPqrState : HwBytes}
    (hrel : StateRel interpretation S g st (sessionToRecordRec s))
    (hTake : Mut.exec (RatchetState.takeSkippedKey their counter) (ratchetStateOf s.state) = (.ok (some mkGen), r2))
    (hspqr' : gamma interpretation S g spqr' = newPqrState) :
    r2 = { ratchetStateOf s.state with receiverChains := r2.receiverChains } ∧
    StateRel interpretation S g { st with spqr := spqr' }
      (sessionToRecordRec { s with
        state := { s.state with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
          receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
        pendingPreKey := none, pendingKyberPreKey := none }) :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.stateRel_of_takeSkippedKey_tr_g1 interpretation S g hrel hTake hspqr'

theorem extract_skippedKeyStored_of_takeSkippedKey_g1
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms₁ : List Move)
    {p : Participant} {rec : RecordRec} {st : TRState}
    {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    {their : PublicKey} {counter : BitVec 32} {mkGen : MessageKeyGenerator} {r2 : RatchetState}
    (hrec_eq : rec = sessionToRecordRec s)
    (hsk_inv : ∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys,
      ∃ pk rIdx srcIdx skIdx seed,
        (runTraceMoves r₀ ms₁).EventLoggedAt (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec k.1) seed rIdx srcIdx) skIdx ∧
        (!skippedKeyUsedB (runTraceMoves r₀ ms₁) skIdx) = true ∧
        (!receiverKeyUsedB (runTraceMoves r₀ ms₁) (st.sessionInfo p) seed (UInt32.ofBitVec k.1) rIdx) = true ∧
        gamma interpretation S g seed = k.2 ∧
        c.senderRatchetKey = Symbolic.Swarm.CREF.TR.serializedKey (gamma interpretation S g pk) ∧
        (findRecvChain st.toDRState.recv pk).isSome = true)
    (hTake : Mut.exec (RatchetState.takeSkippedKey their counter) (ratchetStateOf s.state) = (.ok (some mkGen), r2)) :
    ∃ (pk : DY.Bytes) (rIdx srcIdx skIdx : Nat) (seed : DY.Bytes),
      (runTraceMoves r₀ ms₁).EventLoggedAt (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec counter) seed rIdx srcIdx) skIdx ∧
      ((runTraceMoves r₀ ms₁).at? skIdx : Option TREntry) = some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec counter) seed rIdx srcIdx⟩ ∧
      skippedKeyUsedB (runTraceMoves r₀ ms₁) skIdx = false ∧
      receiverKeyUsedB (runTraceMoves r₀ ms₁) (st.sessionInfo p) seed (UInt32.ofBitVec counter) rIdx = false ∧
      gamma interpretation S g seed = mkGen.seed ∧
      Symbolic.Swarm.CREF.TR.serializedKey (gamma interpretation S g pk) = their.serialize ∧
      (findRecvChain st.toDRState.recv pk).isSome = true :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.extract_skippedKeyStored_of_takeSkippedKey_g1 interpretation r₀ S g ms₁ hrec_eq hsk_inv hTake

theorem attackerKnows_append_g1 {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E} {t : DY.Bytes}
    (h : t.AttackerKnows tr) : t.AttackerKnows (tr.append e) :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.attackerKnows_append_g1 h

/-! ## Trace preservation across `decSkippedTr` -/

theorem getLocalState_decSkippedTr_last_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    ((PersistentLocalState.getLocalState me (tr.length + 4) : Traceful TRState).run
      (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n)).1 =
      some { st with spqr := spqr' } :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.getLocalState_decSkippedTr_last_g1 tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n

theorem isCurrentSnapshot_decSkippedTr_last_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    isCurrentSnapshot (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) (tr.length + 4) = true :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.isCurrentSnapshot_decSkippedTr_last_g1 tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n

theorem eventLoggedAt_append_of_lt_g1 {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) (ev : TREvent) {i : Nat} (hlog : tr.EventLoggedAt ev i) : (tr.append e).EventLoggedAt ev i :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.eventLoggedAt_append_of_lt_g1 tr e ev hlog

theorem eventLoggedAt_decSkippedTr_of_old_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32)
    (ev : TREvent) {i : Nat} (hlog : tr.EventLoggedAt ev i) :
    (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n).EventLoggedAt ev i :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.eventLoggedAt_decSkippedTr_of_old_g1 tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n ev hlog

theorem skippedKeyUsedB_decSkippedTr_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) (idx : Nat) :
    skippedKeyUsedB (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) idx =
      (skippedKeyUsedB tr idx || (skIdx == idx)) :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.skippedKeyUsedB_decSkippedTr_g1 tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n idx

theorem receiverKeyUsedB_decSkippedTr_g1 (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32)
    (s : SessionInfo) (seed' : DY.Bytes) (cnt' : UInt32) (rIdx' : Nat) :
    receiverKeyUsedB (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) s seed' cnt' rIdx' =
      (receiverKeyUsedB tr s seed' cnt' rIdx' || decide (st.sessionInfo me = s ∧ seed = seed' ∧ n = cnt' ∧ rIdx = rIdx')) :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.receiverKeyUsedB_decSkippedTr_g1 tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n s seed' cnt' rIdx'

theorem nodup_map_eraseIdx_g1 {α β : Type} (f : α → β) (l : List α) (idx : Nat)
    (h : (l.map f).Nodup) : ((l.eraseIdx idx).map f).Nodup :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.nodup_map_eraseIdx_g1 f l idx h

theorem nodup_and_lt_of_takeSkippedKey_tr_g1
    {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    {their : PublicKey} {counter : BitVec 32} {mkGen : MessageKeyGenerator} {r2 : RatchetState} {newPqrState : HwBytes}
    (hTake : Mut.exec (RatchetState.takeSkippedKey their counter) (ratchetStateOf s.state) = (.ok (some mkGen), r2))
    (hnd : ((sessionToRecordRec s).current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
      (∀ c ∈ (sessionToRecordRec s).current.receiverChains, (c.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c ∈ (sessionToRecordRec s).current.receiverChains, ∀ k ∈ c.messageKeys, ∃ ck, c.chainKey = some ck ∧ k.1 < ck.1) :
    let rec' := sessionToRecordRec
      { s with
        state := { s.state with
          rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
          receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false }
        pendingPreKey := none, pendingKyberPreKey := none }
    (rec'.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
    (∀ c_k ∈ rec'.current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
    (∀ c_k ∈ rec'.current.receiverChains, ∀ k ∈ c_k.messageKeys, ∃ ck, c_k.chainKey = some ck ∧ k.1 < ck.1) :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.nodup_and_lt_of_takeSkippedKey_tr_g1 hTake hnd

theorem trKeyShape_with_spqr_g1 (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (st : TRState) (spqr' : DY.Bytes) :
    TRKeyShape interpretation S g { st with spqr := spqr' } ↔ TRKeyShape interpretation S g st :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.trKeyShape_with_spqr_g1 interpretation S g st spqr'

/-! ## Forged decrypt representation and own-key bounds -/

theorem forged_decrypt_rep_of_keysKnown_with_sendMsg_tr
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (b ptext : HwBytes) (parsed : SignalMessage)
    {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms acc)
    (hfit : SrHonestVer.SendsFit acc)
    (hHon : PqFromHonest (sentBodies acc) b)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (st₀ : TRState) (mkSeed k_own pqSalt : DY.Bytes)
    (hpqSalt_kn : pqSalt.AttackerKnows (runTraceMoves r₀ ms))
    (hpqSalt_gam : gamma interpretation S g pqSalt = gamma interpretation S g k_own)
    (hck_kn : (trMsgKeys pqSalt mkSeed).cipherKey.AttackerKnows (runTraceMoves r₀ ms))
    (hmk_kn : (trMsgKeys pqSalt mkSeed).macKey.AttackerKnows (runTraceMoves r₀ ms))
    (hiv_kn : (trMsgKeys pqSalt mkSeed).iv.AttackerKnows (runTraceMoves r₀ ms))
    (hMacBytes : b.drop (b.length - 8) =
      gamma interpretation S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hPeerK : st₀.peerIk.AttackerKnows (runTraceMoves r₀ ms)) (hMyK : st₀.myIk.AttackerKnows (runTraceMoves r₀ ms))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [parsed.ciphertext, gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (ptTerm : DY.Bytes),
      t' ∈ recvRepresentations interpretation r₀ S g ms b ∧ t'.AttackerKnows (runTraceMoves r₀ ms) ∧
      gamma interpretation S g t' = b ∧ parseTrSignalMsg t' = some msg' ∧
      msg'.version = msg₀.version ∧ msg'.ratchetKey = msg₀.ratchetKey ∧ msg'.counter = msg₀.counter ∧
      gamma interpretation S g msg'.pqRatchet = gamma interpretation S g msg₀.pqRatchet ∧
      DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false ∧
      msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g ptTerm = ptext :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.forged_decrypt_rep_of_keysKnown_with_sendMsg_tr interpretation hEq r₀ S g ms acc b ptext parsed hmp hfit hHon hTryFrom t₀ msg₀ ht₀ hparse₀ st₀ mkSeed k_own pqSalt hpqSalt_kn hpqSalt_gam hck_kn hmk_kn hiv_kn hMacBytes hPeerK hMyK hDecOk

theorem forged_decrypt_rep_of_seedKnown_with_sendMsg_tr
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (b ptext : HwBytes) (parsed : SignalMessage)
    {who : List Participant}
    (hmp : MatchedPrefix interpretation r₀ S who g ms acc)
    (hfit : SrHonestVer.SendsFit acc)
    (hHon : PqFromHonest (sentBodies acc) b)
    (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b) (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (st₀ : TRState) (mkSeed k_own : DY.Bytes)
    (hMacBytes : b.drop (b.length - 8) =
      gamma interpretation S g (computeMac (trMsgKeys k_own mkSeed).macKey st₀.peerIk st₀.myIk msg₀.wire))
    (hPeerK : st₀.peerIk.AttackerKnows (runTraceMoves r₀ ms)) (hMyK : st₀.myIk.AttackerKnows (runTraceMoves r₀ ms))
    (hDecOk : interpretation aesCbcDecryptSymbol
      [parsed.ciphertext, gamma interpretation S g (trMsgKeys k_own mkSeed).cipherKey,
       (gamma interpretation S g (trMsgKeys k_own mkSeed).iv).take 16] = some ptext)
    (hSeedK : mkSeed.AttackerKnows (runTraceMoves r₀ ms)) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg) (ptTerm pqSalt : DY.Bytes),
      t' ∈ recvRepresentations interpretation r₀ S g ms b ∧ t'.AttackerKnows (runTraceMoves r₀ ms) ∧
      pqSalt.AttackerKnows (runTraceMoves r₀ ms) ∧
      gamma interpretation S g pqSalt = gamma interpretation S g k_own ∧
      gamma interpretation S g t' = b ∧ parseTrSignalMsg t' = some msg' ∧
      msg'.version = msg₀.version ∧ msg'.ratchetKey = msg₀.ratchetKey ∧ msg'.counter = msg₀.counter ∧
      gamma interpretation S g msg'.pqRatchet = gamma interpretation S g msg₀.pqRatchet ∧
      DY.Spqr.spqrEmptyMsg msg'.pqRatchet = false ∧
      msg'.mac = computeMac (trMsgKeys pqSalt mkSeed).macKey st₀.peerIk st₀.myIk msg'.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt mkSeed).cipherKey (trMsgKeys pqSalt mkSeed).iv msg'.ciphertext = some ptTerm ∧
      gamma interpretation S g ptTerm = ptext :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.forged_decrypt_rep_of_seedKnown_with_sendMsg_tr interpretation hEq r₀ S g ms acc b ptext parsed hmp hfit hHon hTryFrom t₀ msg₀ ht₀ hparse₀ st₀ mkSeed k_own hMacBytes hPeerK hMyK hDecOk hSeedK

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
