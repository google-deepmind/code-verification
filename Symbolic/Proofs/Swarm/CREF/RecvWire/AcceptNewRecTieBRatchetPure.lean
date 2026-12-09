/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Batteries.Data.UInt
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvAtFactsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecBasePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptSplitPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHProvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureA
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieBRatchetPureA
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
import Symbolic.Proofs.Swarm.CREF.TR.TrStateRkCkIk
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Xpl.RatchetHit
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBRatchetPureA

/-!
# Block-Level DH-Ratchet Whisper Decrypt Tie

Proves `PureTRRecordStateInv` and `TRNsBound` preservation across an accepting DH-ratchet
`Move.decrypt` block (`rcvAccBlk body [.rng rngBytes] r`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
open Symbolic.Swarm.CREF.TR hiding at?_append_of_lt gamma_concat gamma_dhPk getLocalState_fst leValue_leBytes length_leBytes newRandoms_append_rnd p25519_lt p25519_pos runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc run_bind_fst run_bind_snd uOf_leBytes uOf_lt
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt

open CryptoVerification.E2E.Record (encSession)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure (purePinCoins)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.DiffieHellman DY.Libsignal
open DY.Libsignal.TripleRatchet (RecvChain setRecvChain chainKeyAt kdfCk maxForwardJumps)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record CryptoVerification.E2E.RecordX
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG Proofs.libsignal.Hooks2 Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec
  receiverChainToChainRec)
open CryptoVerification.SessionModel.AdvanceAndFrame (mem_set_or)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState decRatchetPreTr)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (recordBytes_sessionToRecordRecPending_eq_encodeRecord_64)

open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep (receiverKeyUsedB_false_of_gt_rIdx_tr not_consumed_of_skippedKeyStored_gt_rIdx_tr)

/-- Shared DH-ratchet decrypt tie core given unpacked model-step and binary-step hypotheses. -/
theorem a2b_tieB_ratchet_tail_of_steps {Z : PureTRSlots}
    (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (hwf : ProtocolSetupWF r₀) (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    (g : Ghost) (ms : List Move) (sent : List HwBytes)
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    (rec body rngBytes newState : HwBytes) (sess sess' : Session (List (BitVec 8)))
    (m : SignalMessage) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c' : RecvChain) (seed spqr' key pqSalt ptTerm : DY.Bytes)
    (ck ck_adv ck_next : ChainKey) (r1 r_adv r2 : RatchetState) (st' : SessionState HwBytes)
    (hRng : g.σ (runTraceMoves r₀ ms).length 32 = rngBytes)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 = some st)
    (hmsg : (runTraceMoves r₀ ms).getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hfind : findRecvChain st.recv msg.ratchetKey = none) (hlow : x25519LowOrder msg.ratchetKey = false)
    (hcons : consumeMessageKey (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).2 msg.counter = some (seed, c'))
    (hspqr : Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((((runTraceMoves r₀ ms).append ({ length := 32 } : Random.ExecEntryT)).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1.peerIk
      (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability) (hrun : ModelRun r₀ ms)
    (hcompat : GhostAndSemMatchSetup interpretation r₀ S g)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true)
    (hrep : t ∈ recvRepresentations interpretation r₀ S g ms body)
    (hrr : PureTRRecordStateInv interpretation r₀ S Z g ms (fun q => if q = p then some rec else none))
    (hns : TRNsBound r₀ ms sent) (hrole : RoleSnapshots r₀ (runTraceMoves r₀ ms))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g ms)
    (hcanon_q : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q rec sess)
    (hrng_len : rngBytes.length = 32) (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hFind : (Proofs.libsignal.RngG.R3.ratchetStateOf sess.state).findReceiverChainKey m.senderRatchetKey = .ok none)
    (hDh : Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interpretation) m.senderRatchetKey
        (purePinCoins (some rngBytes)))
        (Proofs.libsignal.RngG.R3.ratchetStateOf sess.state) = (.ok ck, r1))
    (hNotLt : ¬ m.counter < ck.index)
    (hJump : (m.counter - ck.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps)
    (hAdv : Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F m.senderRatchetKey m.counter
        (m.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck_next) r_adv = (.ok (), r2))
    (hrecv_spqr : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hSt' : st' = { sess.state with
      rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
      receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false })
    (hsess'_st : sess'.state = st') (hnew : newState = recordBytes (sessionToRecordRecPending sess'))
    (hcanon' : newState.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p newState) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) (fun q => if q = p then some newState else none) ∧
      TRNsBound r₀ (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) sent := by
  obtain ⟨hp_mem, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, hsk_pre₀, _hcanon₀, hks₀, hnd₀⟩ :=
    hrr p rec (by simp)
  have hidx : stateIdx = stateIdx₀ := a2b_currentSnapshot_unique_of_role hrole hst hst₀ hcur hcur₀
  cases hidx
  have hst_eq : st = st₀ := Option.some.inj (hst.symm.trans hst₀)
  cases hst_eq
  let g_rw : RecvWireGhost :=
    { who := if p = r₀.alice then 0 else 1, aPtr := 0, meBytes := [], stateBytes := rec, sess := sess,
      wirePtr := 0, wireBytes := wireWhisperTag :: body, cur := 0, rest := [], tlsInit := none }
  have hnorm_eq : normPending rec₀ = normPending (sessionToRecordRecPending g_rw.sess) :=
    Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q hrecBytes₀ hcanon_q
  have hrc_rec₀ : rec₀.current.receiverChains = (sessionToRecordRec g_rw.sess).current.receiverChains :=
    congrArg (fun r => r.current.receiverChains) hnorm_eq
  have hrel_sess : StateRel interpretation S g st (sessionToRecordRec g_rw.sess) := by
    rw [← stateRel_sessionToRecordRecPending_iff, ← stateRel_normPending_iff]
    change StateRel interpretation S g st (normPending (sessionToRecordRecPending g_rw.sess))
    rw [← hnorm_eq, stateRel_normPending_iff]; exact hrel₀
  have hsk_pre_sess : ∀ c ∈ (sessionToRecordRec g_rw.sess).current.receiverChains, ∀ k ∈ c.messageKeys,
      ∃ pk rIdx srcIdx skIdx seed, (runTraceMoves r₀ ms).EventLoggedAt
          (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec k.1) seed rIdx srcIdx) skIdx ∧
        !skippedKeyUsedB (runTraceMoves r₀ ms) skIdx ∧
        !receiverKeyUsedB (runTraceMoves r₀ ms) (st.sessionInfo p) seed (UInt32.ofBitVec k.1) rIdx ∧
        gamma interpretation S g seed = k.2 ∧
        c.senderRatchetKey = serializedKey (gamma interpretation S g pk) ∧
        (findRecvChain st.toDRState.recv pk).isSome = true :=
    hrc_rec₀ ▸ hsk_pre₀
  have hnd_sess : RecordChainsWF3 (sessionToRecordRec g_rw.sess) :=
    ⟨hrc_rec₀ ▸ hnd₀.1, hrc_rec₀ ▸ hnd₀.2.1, hrc_rec₀ ▸ hnd₀.2.2⟩
  let s' : Session (List (BitVec 8)) :=
    { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }
  obtain ⟨_, _, hpq_sess, _, _, _hver_sess, _⟩ :=
    Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pqRatchetState_eq_gamma_pending_pure
      interpretation S g rec rec₀ st st g_rw hrecBytes₀ hrel₀ hcanon_q rfl
  have hspqr'_eq : spqr' = ({ st := st.spqr, msg := msg.pqRatchet } : DY.Spqr.RecvState.SubF DY.Bytes).pack :=
    DY.Spqr.spqrRecv_state _ _ _ _ hspqr
  have hspqr'_gam : gamma interpretation S g spqr' = newPqrState := by
    rw [hspqr'_eq]
    exact (spqrRecv_step_gamma_state_and_key interpretation hceh r₀ S hS g ms body st g_rw t msg m
      newPqrState pqrKey hpq_sess hrep hparse htry hrecv_spqr).1
  obtain ⟨_hwire_t, _hmac_t, _hhd_t, hfld⟩ := hrep.2.2.2 msg hparse
  obtain ⟨_hct_m, hrk_m, _hpq_m, hctr_m, _hver_m⟩ := hfld m htry
  have hTheir' : m.senderRatchetKey.bytes.toList = gamma interpretation S g msg.ratchetKey := hrk_m.symm
  have hPkLen : (gamma interpretation S g msg.ratchetKey).length = 32 := hTheir' ▸ m.senderRatchetKey.bytes.2
  have hTheir : m.senderRatchetKey = ⟨vec32 (gamma interpretation S g msg.ratchetKey)⟩ :=
    (Proofs.libsignal.RngG.CliPure.R3.publicKey_eq_vec32_of_toList_eq hTheir').1
  have hctr_eq : UInt32.ofBitVec m.counter = msg.counter := UInt32.ext hctr_m.symm
  have hst_rci : TrStateRkCkIk r₀ st := trStateRkCkIk_of_getLocalState hrun hst₀
  have hRkLen : (gamma interpretation S g st.rk).length = 32 := hst_rci.rk_len interpretation S g hwf hcompat
  have hCkLens : ∀ c ∈ st.recv, (gamma interpretation S g c.chainKey).length = 32 :=
    hst_rci.recv_ck_len interpretation S g hwf hcompat
  obtain ⟨_hfind₀, mks', seed₀, c₀', hcons₀_bv, _hSeedEq, _hCntEq,
      _hc'_rk, _hc'_rIdx, _hc_idx0, _hc_rIdx, hR2Eq', hRel_c, _hRcMem, hMks'⟩ :=
    stateRel_and_consumeMessageKey_of_dhRatchetStep_tr interpretation S g hceh (hrel := hrel_sess)
      (hRkLen := hRkLen) (hDhsLen := hks₀.1) (hCkLens := hCkLens) (hTheir := hTheir) (hPkLen := hPkLen)
      (hRng := hRng) (hRngLen := hrng_len) (hspqr' := hspqr'_gam)
      (hFindNone := hFind) (hStep := hDh)
      (hNotLt := hNotLt) (hJump := hJump) (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
  have hcons_eq : some (seed₀, c₀') = some (seed, c') := hcons₀_bv.symm.trans (hctr_eq ▸ hcons)
  injection hcons_eq with hpair_eq; injection hpair_eq with hseed_eq hc'_eq
  cases hseed_eq; cases hc'_eq
  have hrel_s' : StateRel interpretation S g
      { (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1 with
        recv := setRecvChain (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1.recv c',
        spqr := spqr' } (sessionToRecordRec s') := by dsimp only [s']; rw [hSt']; exact hRel_c
  have hrel_sess' : StateRel interpretation S g
      { (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1 with
        recv := setRecvChain (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1.recv c',
        spqr := spqr' } (sessionToRecordRec sess') := by
    dsimp only [StateRel, sessionToRecordRec, sessionToSessionRec, s'] at hrel_s' ⊢; rwa [hsess'_st]
  have hrel' : StateRel interpretation S g
      { (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1 with
        recv := setRecvChain (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1.recv c',
        spqr := spqr' } (sessionToRecordRecPending sess') :=
    (Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.stateRel_sessionToRecordRecPending_iff interpretation S g _ sess').mpr hrel_sess'
  have hR1Rc : r1.receiverChains =
      RatchetState.evictReceiverChains (g_rw.sess.state.receiverChains ++ [⟨m.senderRatchetKey, some ck, []⟩]) :=
    (dhRatchetStep_ok_eq_gamma_trDhRatchetState interpretation S g hceh (hrel := hrel_sess)
      (hRkLen := hRkLen) (hDhsLen := hks₀.1) (hCkLens := hCkLens) (hTheir := hTheir) (hPkLen := hPkLen)
      (hRng := hRng) (hRngLen := hrng_len) (hStep := hDh)).2.2.2.2.2.2.2.2.2.1
  have hMks'_c : ∀ k ∈ mks', ∃ j < msg.counter.toNat,
        k.counter = BitVec.ofNat 32 j ∧ UInt32.ofBitVec k.counter = UInt32.ofNat j ∧
        UInt32.ofBitVec k.counter ≠ msg.counter ∧
        k.seed = gamma interpretation S g
          (kdfCk (chainKeyAt (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).2.chainKey j)).2 ∧
        k.seed.length = 32 := by
    intro k hk; obtain ⟨j, hj, hk1, hk2, hk3, hk4, hk5⟩ := hMks' k hk
    have hj' : j < msg.counter.toNat := by
      change j < (UInt32.ofBitVec m.counter).toNat - 0 at hj; rw [Nat.sub_zero, hctr_eq] at hj; exact hj
    exact ⟨j, hj', hk1.trans (BitVec.zero_add _), hk2.trans (UInt32.zero_add _), hctr_eq ▸ hk3, hk4, hk5⟩
  have hFresh : TRRecvCountersFresh (runTraceMoves r₀ ms) p st := (hat.fresh p stateIdx st hp_mem hst₀ hcur₀).1
  have htr := a2b_runTrace_decrypt_ratchet (wrapped := wrapped)
    hst₀ hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
  have hs'_rc : sess'.state.receiverChains = r2.receiverChains := by rw [hsess'_st, hSt']
  have hsk' := _root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_skippedOk_ratchet_decTail hreach hFresh htr
    hrel_sess hnd_sess.1 hsk_pre_sess hTheir' hR1Rc (congrArg RatchetState.receiverChains hR2Eq') hMks'_c hs'_rc
  have hnd' : RecordChainsWF3 (sessionToRecordRecPending sess') :=
    nodup_and_lt_of_dhRatchetStep_tr hFind hDh hNotLt hAdv hNext hSet hs'_rc hnd_sess
  exact ⟨a2b_trRecordStateInv_decRatchet_single hp_mem htr hnew hrel' hsk' hcanon' hks₀ (hRng.symm ▸ hrng_len) hnd',
    a2b_trNsBound_decRatchet hns htr⟩

/-- Parametric version of `a2b_tieB_ratchet_of_block` over arbitrary pre-step `PureTRSlots` `Z`. -/
theorem a2b_tieB_ratchet_of_block_gen {Z : PureTRSlots}
    (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (hwf : ProtocolSetupWF r₀) (hik : IkShape interpretation r₀)
    (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    {who : List Participant} (g : Ghost) (ms₀ pre post : List Move) (acc : List MachineEvent) (sent : List HwBytes)
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    (rec body rngBytes : HwBytes) (r : StateAndMessage) (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc
      (rcvAccBlk body [.rng rngBytes] r))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre) (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hnocol : ∀ t, rcvMoveTerm (runTraceMoves r₀ (ms₀ ++ pre))
        (.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped) = some t →
      ¬ RecvCollision interpretation r₀ S g (ms₀ ++ pre) t)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body
      (.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    (hrr : PureTRRecordStateInv interpretation r₀ S Z g (ms₀ ++ pre) (fun q => if q = p then some rec else none))
    (hns : TRNsBound r₀ (ms₀ ++ pre) sent) (hrole : RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g (ms₀ ++ pre))
    (hABS' : Symbolic.Swarm.CREF.TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g (ms₀ ++ pre))
    (g_rw : RecvWireGhost) (m : SignalMessage) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hstate_lt : r.state.length < 2 ^ 64)
    (hcanon' : r.state.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p r.state)
    (hwho : g_rw.who = if p = r₀.alice then 0 else 1) (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (hcanon_q : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q rec g_rw.sess)
    (hrng_len : rngBytes.length = 32) (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc_none : ∀ rc ∈ g_rw.sess.state.receiverChains, rc.senderRatchetKey ≠ m.senderRatchetKey)
    (hcoins_ok : Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.PureDecryptCoinsOk
      (cryptoOf' interpretation) g_rw.sess.state m.senderRatchetKey
      (purePinCoins (some rngBytes)))
    (hrecv_spqr : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureEvalRecvWireWithCoinsW
        (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
        (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation) g_rw
        (purePinCoins (some rngBytes)) = some (r.state, r.message)) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some r.state else none) ∧
      TRNsBound r₀ (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) sent := by
  let ms := ms₀ ++ pre
  have hmatch := a2b_block_vis hB hpre hpost
  have hrng_blk : .rng rngBytes ∈ rcvAccBlk body [.rng rngBytes] r := by simp [rcvAccBlk]
  have hacc_blk : ∃ e ∈ rcvAccBlk body [.rng rngBytes] r, eventKind e = .accept := ⟨.accept r.message, by simp [rcvAccBlk], rfl⟩
  obtain ⟨hRng, st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
      hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, _hpt⟩ :=
    ratchet_of_matched hmatch hrng_blk hacc_blk
  have hreach : (runTraceMoves r₀ ms).Reachable reachability := by
    have h := hB.run.2.2.1.2.2 ms.length; rwa [← List.append_assoc, List.take_left] at h
  have hrun : ModelRun r₀ ms := by
    have h := hB.run; rw [← List.append_assoc] at h; exact modelRun_prefix_of_reachable h hreach
  obtain ⟨_, _, ck, ck_adv, ck_next, r1, r_adv, r2, _, st',
      _, _, _, hFind, hDh, hNotLt, hJump, hAdv, hNext, hSet, _, _, _, hSt', hr_enc⟩ :=
    a2b_evalRecvWireWithCoinsW_ratchetDH_inv interpretation body rngBytes r g_rw m
      newPqrState pqrKey hwire htry hrc_none hrecv_spqr heval
  have hJump' : (m.counter - ck.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps := by
    obtain ⟨_, _, _, _, _, _, _, hr1⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh; rw [hr1] at hJump; exact hJump
  let s' : Session (List (BitVec 8)) := { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }
  have hnew : r.state = recordBytes (sessionToRecordRecPending s') := by
    have hst_lt : (CryptoVerification.E2E.Record.encodeRecord ⟨some s'⟩).length < 2 ^ 64 := hr_enc ▸ hstate_lt
    have hsess'_len : (encSession s').length < 2 ^ 64 := by
      have hle : (encSession s').length ≤ (CryptoVerification.E2E.Record.encodeRecord ⟨some s'⟩).length := by
        unfold CryptoVerification.E2E.Record.encodeRecord; dsimp only [Option.map_some, CryptoVerification.E2E.Record.msgField, CryptoVerification.E2E.Record.lenField]
        simp only [List.length_append]; omega
      omega
    have hpq'_len : s'.state.pqRatchetState.length < 2 ^ 64 := by
      have h15 : s'.state.pqRatchetState.length ≤ (CryptoVerification.E2E.Record.bytesField 15 s'.state.pqRatchetState).length := by
        unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField
        by_cases h : s'.state.pqRatchetState = []
        · rw [h]; simp
        · simp only [h, ↓reduceIte, List.length_append]; omega
      have hle : (CryptoVerification.E2E.Record.bytesField 15 s'.state.pqRatchetState).length ≤
          (encSession s').length := by unfold encSession; simp only [List.length_append]; omega
      omega
    have hchains_sc := hcanon_q.2.2.2.2.1
    have halice_lt := hcanon_q.2.2.2.2.2.1
    obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, _, _, hks₀, _⟩ := hrr p rec (by simp)
    have hidx : stateIdx = stateIdx₀ := a2b_currentSnapshot_unique_of_role hrole hst hst₀ hcurR.1 hcur₀
    cases hidx; cases Option.some.inj (hst.symm.trans hst₀)
    have hnorm_eq : normPending rec₀ = normPending (sessionToRecordRecPending g_rw.sess) :=
      Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q hrecBytes₀ hcanon_q
    have hrel_sess : StateRel interpretation S g st (sessionToRecordRec g_rw.sess) := by
      rw [← stateRel_sessionToRecordRecPending_iff, ← stateRel_normPending_iff]
      change StateRel interpretation S g st (normPending (sessionToRecordRecPending g_rw.sess))
      rw [← hnorm_eq, stateRel_normPending_iff]; exact hrel₀
    obtain ⟨_, _, hpq_sess, _, _, _, _⟩ :=
      Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pqRatchetState_eq_gamma_pending_pure
        interpretation S g rec rec₀ st st g_rw hrecBytes₀ hrel₀ hcanon_q rfl
    have hspqr'_eq : spqr' = ({ st := st.spqr, msg := msg.pqRatchet } : DY.Spqr.RecvState.SubF DY.Bytes).pack :=
      DY.Spqr.spqrRecv_state _ _ _ _ hspqr
    have hspqr'_gam : gamma interpretation S g spqr' = newPqrState := by
      rw [hspqr'_eq]
      exact (spqrRecv_step_gamma_state_and_key interpretation hceh r₀ S hS g ms body st g_rw t msg m
        newPqrState pqrKey hpq_sess (hcurR.2 t hmsg) hparse htry hrecv_spqr).1
    obtain ⟨_, _, _, hfld⟩ := (hcurR.2 t hmsg).2.2.2 msg hparse
    obtain ⟨_, hrk_m, _, _, _⟩ := hfld m htry
    have hTheir : m.senderRatchetKey = ⟨vec32 (gamma interpretation S g msg.ratchetKey)⟩ :=
      (Proofs.libsignal.RngG.CliPure.R3.publicKey_eq_vec32_of_toList_eq hrk_m.symm).1
    have hst_rci := trStateRkCkIk_of_getLocalState hrun hst₀
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hRcMem, hMks'⟩ :=
      stateRel_and_consumeMessageKey_of_dhRatchetStep_tr interpretation S g hceh (hrel := hrel_sess)
        (hRkLen := hst_rci.rk_len interpretation S g hwf hB.pre.1) (hDhsLen := hks₀.1)
        (hCkLens := hst_rci.recv_ck_len interpretation S g hwf hB.pre.1) (hTheir := hTheir)
        (hPkLen := hrk_m.symm ▸ m.senderRatchetKey.bytes.2) (hRng := hRng) (hRngLen := hrng_len)
        (hspqr' := hspqr'_gam) (hFindNone := hFind) (hStep := hDh)
        (hNotLt := hNotLt) (hJump := hJump') (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
    have hseeds' : ∀ rc' ∈ s'.state.receiverChains, ∀ mk ∈ rc'.messageKeys, mk.seed.length < 2 ^ 63 := by
      intro rc' hrc' mk hmk
      rcases hRcMem rc' (by simpa [s', hSt'] using hrc') with hrc_old | rfl
      · have h32 := (hchains_sc rc' hrc_old).2 mk hmk; omega
      · obtain ⟨_, _, _, _, _, _, hlen32⟩ := hMks' mk hmk; omega
    have heq_rec : sessionToRecordRecPending s' = SendRetCoins.sessionToRecordRecPending s' := rfl
    rw [hr_enc, heq_rec, recordBytes_sessionToRecordRecPending_eq_encodeRecord_64 s' (by dsimp only [s']; omega) hpq'_len hseeds' hsess'_len]
  exact a2b_tieB_ratchet_tail_of_steps interpretation hceh r₀ hwf S hS g ms sent p stateIdx msgIdx pqIdx spqrMsgIdx
    wrapped rec body rngBytes r.state g_rw.sess s' m newPqrState pqrKey st t msg c' seed spqr' key pqSalt ptTerm
    ck ck_adv ck_next r1 r_adv r2 st' hRng hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
    hreach hrun hB.pre.1 hcurR.1 (hcurR.2 t hmsg) hrr hns hrole hat hcanon_q hrng_len htry
    hFind hDh hNotLt hJump' hAdv hNext hSet hrecv_spqr hSt' rfl hnew hcanon'

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
