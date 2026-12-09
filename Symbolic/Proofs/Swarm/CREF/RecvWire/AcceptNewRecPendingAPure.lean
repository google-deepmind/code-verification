/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecBasePure -- proof-setup: allow-public-import
import Batteries.Data.UInt
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvAtFactsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureA
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepNoRatchetWAtHelpersPure
import Symbolic.Proofs.Swarm.CREF.TR.TrStateRkCkIk
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Xpl.NoRatchet
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.CBad
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieACorePure

/-!
# Pending Pre-Key Branch: Existing-Chain Receive and Cached-Skip Exclusion

Proves that `PureAliceInitPending` implies `PureTRRecordStateInv` for `pureTrSlotsPend`, rules out
the cached-skipped-key branch of `session_recv_wire` (`a2b_not_skipped_branch_of_pending`), and
establishes `PureTRRecordStateInv` and `TRNsBound` after an existing-chain receive that clears
Alice's pending pre-key (`a2b_tieA_pending_core`, `a2b_tieA_pending_of_block`).
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
open Symbolic.Swarm.CREF.TR hiding at?_append_of_lt gamma_concat gamma_dhPk getLocalState_fst leValue_leBytes length_leBytes newRandoms_append_rnd p25519_lt p25519_pos runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd uOf_leBytes uOf_lt
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.CliPureRcv.TRPure
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure

open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureEvalRecvWireWithCoinsW)
open Symbolic.Swarm.CREF.TR.Pure (slots_NonEmptyV1Q slots_RecordCanonical_Q)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.DiffieHellman DY.Libsignal
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain setRecvChain consumeMessageKey chainKeyAt
  kdfCk computeMac messageVersion)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec
  receiverChainToChainRec)
open CryptoVerification.SessionModel.AdvanceAndFrame (mem_set_or)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (recordBytes_sessionToRecordRecPending_eq_encodeRecord_64 encSession_length_le_encodeRecord pqRatchetState_length_le_encSession)

/-- `PureTRSlots` variant with trivial `.canon`, satisfied by `PureAliceInitPending` before
`session_recv_wire` clears the pending pre-key. -/
def pureTrSlotsPend (r₀ : ProtocolSetup) : PureTRSlots :=
  { pureTrSlots r₀ with canon := fun _ _ => True }

theorem trRecordStateInv_pend_of_aliceInitPending
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {p : Participant} {recBytes : HwBytes} (hp : p = r₀.alice)
    (hpend : PureAliceInitPending interpretation r₀ S g ms recBytes) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlotsPend r₀) g ms
      (fun q => if q = p then some recBytes else none) := by
  subst hp
  obtain ⟨_sess, _sc, _remote, _items, _kpk, st, stateIdx, _ekIdx, _ctIdx, _ek, _ct,
    _hcanon_q, _hscopeP, _hscopeQ, hst, hcur, _hinit, _hpeer, _hek, _hct,
    _hreg, _hver, _hpn, _hmyIk, _hrem, _hpeerIk, _hsc, _hrk, _hck, _hidx,
    _hppk, _hts, _hbase, _hkpk, _hkyber, _hpq,
    recR, hrecR, hrel, hks, hmks_nil, hnd⟩ := hpend
  intro q b hqb
  by_cases hqa : q = r₀.alice
  · subst hqa
    simp only [↓reduceIte, Option.some.injEq] at hqb
    subst hqb
    refine ⟨Or.inl rfl, recR, st, stateIdx, hrecR, hst, hcur, hrel, ?_, fun _ => trivial, hks, ⟨hnd, ?_, ?_⟩⟩
    · intro c hc k hk
      rw [hmks_nil c hc] at hk
      cases hk
    · intro c hc
      rw [hmks_nil c hc]
      exact List.nodup_nil
    · intro c hc k hk
      rw [hmks_nil c hc] at hk
      cases hk
  · simp only [hqa, ↓reduceIte] at hqb
    cases hqb

theorem sess_messageKeys_eq_nil_of_aliceInitPending
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {recBytes : HwBytes} {g_rw : RecvWireGhost}
    (hpend : PureAliceInitPending interpretation r₀ S g ms recBytes) (hcanon_q : slots_RecordCanonical_Q
      slots_NonEmptyV1Q recBytes g_rw.sess) :
    ∀ ch ∈ g_rw.sess.state.receiverChains, ch.messageKeys = [] := by
  obtain ⟨_sess, _sc, _remote, _items, _kpk, _st, _stateIdx, _ekIdx, _ctIdx, _ek, _ct,
    _hcanon_q0, _hscopeP, _hscopeQ, _hst, _hcur, _hinit, _hpeer, _hek, _hct,
    _hreg, _hver, _hpn, _hmyIk, _hrem, _hpeerIk, _hsc, _hrk, _hck, _hidx,
    _hppk, _hts, _hbase, _hkpk, _hkyber, _hpq,
    recR, hrecR, _hrel, _hks, hmks_nil, _hnd⟩ := hpend
  have hnorm_eq : normPending recR = normPending (sessionToRecordRecPending g_rw.sess) :=
    Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q hrecR hcanon_q
  have hrc_eq : recR.current.receiverChains = (sessionToRecordRec g_rw.sess).current.receiverChains :=
    congrArg (fun r => r.current.receiverChains) hnorm_eq
  intro ch hch
  have hmem_map : receiverChainToChainRec ch ∈ recR.current.receiverChains := by
    rw [hrc_eq]
    dsimp only [sessionToRecordRec, sessionToSessionRec]
    exact List.mem_map_of_mem hch
  have hnil := hmks_nil (receiverChainToChainRec ch) hmem_map
  dsimp only [receiverChainToChainRec] at hnil
  exact List.map_eq_nil_iff.mp hnil

/-- Under `PureAliceInitPending`, the cached-skipped-key branch (`m.counter < ck.index`) of
`pureEvalRecvWireWithCoinsW` is impossible because every receiver chain has empty `messageKeys`. -/
theorem a2b_not_skipped_branch_of_pending
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (recBytes body : HwBytes) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hpend : PureAliceInitPending interpretation r₀ S g ms recBytes) (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (hcanon_q : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey) (hck : rc.chainKey = some ck)
    (hskip_idx : m.counter < ck.index) (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : pureEvalRecvWireWithCoinsW (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation)
        (spqrModelOf interpretation) g_rw 0#256 =
        some (r.state, r.message)) :
    False := by
  have hnil_all := sess_messageKeys_eq_nil_of_aliceInitPending hpend hcanon_q
  obtain ⟨_sess, _sc, _remote, _items, _kpk, _st, _stateIdx, _ekIdx, _ctIdx, _ek, _ct,
    _hcanon_q0, _hscopeP, _hscopeQ, _hst, _hcur, _hinit, _hpeer, _hek, _hct,
    _hreg, _hver, _hpn, _hmyIk, _hrem, _hpeerIk, _hsc, _hrk, _hck0, _hidx,
    _hppk, _hts, _hbase, _hkpk, _hkyber, _hpq,
    recR, hrecR, _hrel, _hks, _hmks_nil, hnd⟩ := hpend
  have hnorm_eq : normPending recR = normPending (sessionToRecordRecPending g_rw.sess) :=
    Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q hrecR hcanon_q
  have hrc_eq : recR.current.receiverChains = (sessionToRecordRec g_rw.sess).current.receiverChains :=
    congrArg (fun r => r.current.receiverChains) hnorm_eq
  have hnodup_rc : (g_rw.sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup := by
    have hmap : (sessionToRecordRec g_rw.sess).current.receiverChains.map ChainRec.senderRatchetKey =
        (g_rw.sess.state.receiverChains.map ReceiverChain.senderRatchetKey).map PublicKey.serialize := by
      dsimp only [sessionToRecordRec, sessionToSessionRec]; rw [List.map_map, List.map_map]; rfl
    exact List.Nodup.of_map PublicKey.serialize (hmap ▸ (hrc_eq ▸ hnd))
  obtain ⟨_role, _remIk, r2, mkGen, _st', _hrole, _hVer, _hRem, hTake, _hMac, _hDec, _hSt', _hr_enc⟩ :=
    evalRecvWireWithCoinsW_skipped_inv_g1 interpretation body r g_rw m ci rc ck newPqrState pqrKey
      hwire htry hrc hrc_key hck hskip_idx hnodup_rc hrecv_spqr heval
  obtain ⟨ci_t, ch_t, _idx_t, _hci_t, hch_t, _hsrk_t, _hfind_t, _hmk_at_t, _hmk_ctr_t, hmk_mem_t,
    _hr2_t, _⟩ := takeSkippedKey_ok_some_inv hTake
  have hch_mem : ch_t ∈ g_rw.sess.state.receiverChains := List.mem_of_getElem? hch_t
  have hnil := hnil_all ch_t hch_mem
  rw [hnil] at hmk_mem_t
  cases hmk_mem_t

/-- A no-ratchet `decrypt` of `p = r₀.alice` from `PureAliceInitPending`, reading a representation
of `body` accepted on the existing-chain branch, establishes `PureTRRecordStateInv` (clearing the
pending pre-key) and preserves `TRNsBound`. -/
theorem a2b_tieA_pending_core (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (hwf : ProtocolSetupWF r₀) (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    (g : Ghost) (ms : List Move) (sent : List HwBytes)
    (hcompat : GhostAndSemMatchSetup interpretation r₀ S g) (hrun : ModelRun r₀ ms)
    (hns : TRNsBound r₀ ms sent) (hrole : RoleSnapshots r₀ (runTraceMoves r₀ ms))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g ms)
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c c' : RecvChain) (seed spqr' key pqSalt ptTerm : DY.Bytes)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 = some st)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true)
    (hmsg : (runTraceMoves r₀ ms).getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : (((runTraceMoves r₀ ms).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx :
      Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (recBytes body : HwBytes) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hp : p = r₀.alice) (hpend : PureAliceInitPending interpretation r₀ S g ms recBytes)
    (hrep : t ∈ recvRepresentations interpretation r₀ S g ms body) (hstate_lt : r.state.length < 2 ^ 64)
    (hcanon' : r.state.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p r.state)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body) (hcanon_q : slots_RecordCanonical_Q
      slots_NonEmptyV1Q recBytes g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey) (hck : rc.chainKey = some ck)
    (hstep_idx : ck.index ≤ m.counter) (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : pureEvalRecvWireWithCoinsW (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation)
        (spqrModelOf interpretation) g_rw
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.purePinCoins none) =
        some (r.state, r.message)) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some r.state else none) ∧
      TRNsBound r₀ (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) sent :=
  a2b_tieA_core_gen interpretation hceh r₀ hwf S hS g ms
    (fun q => if q = p then some recBytes else none) sent hcompat hrun
    (trRecordStateInv_pend_of_aliceInitPending hp hpend) hns hrole hat
    p stateIdx msgIdx pqIdx spqrMsgIdx wrapped st t msg c c' seed spqr' key pqSalt ptTerm
    hst hcur hmsg hparse hver hfind hcons hspqr hpqSalt hmac_eq hdec
    recBytes body r g_rw m ci rc ck newPqrState pqrKey
    (by simp) hrep hstate_lt hcanon' hwire hcanon_q htry hrc hrc_key hck hstep_idx hrecv_spqr heval

theorem a2b_tieA_pending_of_block (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (hwf : ProtocolSetupWF r₀) (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    {who : List Participant}
    (g : Ghost) (ms₀ pre post : List Move) (acc blk : List MachineEvent) (sent : List HwBytes)
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) (rec body : HwBytes)
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre) (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hno_rng : ∀ e ∈ blk, eventKind e ≠ .rng) (hacc : ∃ e ∈ blk, eventKind e = .accept)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body
      (.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    (hp : p = r₀.alice) (hpend : PureAliceInitPending interpretation r₀ S g (ms₀ ++ pre) rec)
    (hns : TRNsBound r₀ (ms₀ ++ pre) sent) (hrole : RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g (ms₀ ++ pre)) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hstate_lt : r.state.length < 2 ^ 64)
    (hcanon' : r.state.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p r.state)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body) (hcanon_q : slots_RecordCanonical_Q
      slots_NonEmptyV1Q rec g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey) (hck : rc.chainKey = some ck)
    (hstep_idx : ck.index ≤ m.counter) (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : pureEvalRecvWireWithCoinsW (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation)
        (spqrModelOf interpretation) g_rw
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.purePinCoins none) =
        some (r.state, r.message)) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some r.state else none) ∧
      TRNsBound r₀ (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) sent := by
  have hmatch := a2b_block_vis hB hpre hpost
  obtain ⟨st, t, msg, c, c', seed, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse, hver, _hrcf,
      hfind, _hidx, hcons, hspqr, hpqSalt, hmac_eq, hdec, _hpt⟩ :=
    noRatchet_of_matched hmatch hno_rng hacc
  have hreach : (runTraceMoves r₀ (ms₀ ++ pre)).Reachable reachability := by
    have h := hB.run.2.2.1.2.2 (ms₀ ++ pre).length
    rwa [← List.append_assoc, List.take_left] at h
  have hrun : ModelRun r₀ (ms₀ ++ pre) := by
    have h := hB.run
    rw [← List.append_assoc] at h
    exact modelRun_prefix_of_reachable h hreach
  have hrep : t ∈ recvRepresentations interpretation r₀ S g (ms₀ ++ pre) body := hcurR.2 t hmsg
  exact a2b_tieA_pending_core interpretation hceh r₀ hwf S hS g (ms₀ ++ pre) sent hB.pre.1 hrun hns hrole hat
    p stateIdx msgIdx pqIdx spqrMsgIdx wrapped st t msg c c' seed spqr' key pqSalt ptTerm
    hst hcurR.1 hmsg hparse hver hfind hcons hspqr hpqSalt hmac_eq hdec
    rec body r g_rw m ci rc ck newPqrState pqrKey hp hpend hrep hstate_lt hcanon' hwire hcanon_q
    htry hrc hrc_key hck hstep_idx hrecv_spqr heval

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
