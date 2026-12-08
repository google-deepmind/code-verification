/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Batteries.Data.UInt
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvAtFactsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecBasePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptSplitPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureA
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecPendingAPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecPendingPureA
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieBExclPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieBRatchetPure
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
import Symbolic.Proofs.Swarm.CREF.TR.TrStateRkCkIk
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.Xpl.NoRatchet
import Symbolic.Proofs.Swarm.CREF.Xpl.RatchetHit
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import

/-!
# Pending Pre-Key Branch: DH-Ratchet Receive and Counter-Comparison Exclusion

Establishes `PureTRRecordStateInv` and `TRNsBound` for `session_recv_wire` on `PureAliceInitPending`
in the DH-ratchet (`a2b_tieB_ratchet_pending_of_block`) and skipped-key
(`a2b_tieB_skip_pending_of_block`) cases, and rules out a model `decrypt` when `m.counter < ck.index`
(`a2b_not_decrypt_of_binSkip_pending`).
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
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt

open Symbolic.Swarm.CREF.TR.Pure (slots_NonEmptyV1Q slots_RecordCanonical_Q)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.DiffieHellman DY.Libsignal
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain setRecvChain chainKeyAt kdfCk
  maxForwardJumps)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem CryptoVerification.E2E.Record
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins (recordBytes_sessionToRecordRecPending_eq_encodeRecord_64 encSession_length_le_encodeRecord pqRatchetState_length_le_encSession)

/-- A DH-ratchet `decrypt` block of `p = r₀.alice` from `PureAliceInitPending` establishes
`PureTRRecordStateInv` (clearing the pending pre-key) and preserves `TRNsBound`. -/
theorem a2b_tieB_ratchet_pending_of_block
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
    (hp : p = r₀.alice) (hpend : PureAliceInitPending interpretation r₀ S g (ms₀ ++ pre) rec)
    (hns : TRNsBound r₀ (ms₀ ++ pre) sent) (hrole : RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g (ms₀ ++ pre))
    (hABS' : Symbolic.Swarm.CREF.TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g (ms₀ ++ pre))
    (g_rw : RecvWireGhost) (m : SignalMessage) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hstate_lt : r.state.length < 2 ^ 64)
    (hcanon' : r.state.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p r.state)
    (hwho : g_rw.who = if p = r₀.alice then 0 else 1) (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (hcanon_q : slots_RecordCanonical_Q slots_NonEmptyV1Q rec g_rw.sess) (hrng_len : rngBytes.length = 32)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc_none : ∀ rc ∈ g_rw.sess.state.receiverChains, rc.senderRatchetKey ≠ m.senderRatchetKey)
    (hcoins_ok : Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.PureDecryptCoinsOk
      (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
      g_rw.sess.state m.senderRatchetKey
      (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.purePinCoins (some rngBytes)))
    (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureEvalRecvWireWithCoinsW
        (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation)
        (spqrModelOf interpretation) g_rw
        (Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.purePinCoins (some rngBytes)) =
        some (r.state, r.message)) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some r.state else none) ∧
      TRNsBound r₀ (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) sent :=
  a2b_tieB_ratchet_of_block_gen interpretation hceh r₀ hwf hik S hS g ms₀ pre post acc sent
    p stateIdx msgIdx pqIdx spqrMsgIdx wrapped rec body rngBytes r
    hB hpre hpost hnocol hcurR (trRecordStateInv_pend_of_aliceInitPending hp hpend)
    hns hrole hat hABS' g_rw m newPqrState pqrKey
    hstate_lt hcanon' hwho hwire hcanon_q hrng_len htry hrc_none hcoins_ok hrecv_spqr heval

theorem a2b_tieB_skip_pending_of_block (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms₀ pre : List Move) (sent : List HwBytes)
    (p : Participant) (stateIdx msgIdx skIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) (rec body : HwBytes)
    (hpend : PureAliceInitPending interpretation r₀ S g (ms₀ ++ pre) rec) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body) (hcanon_q : slots_RecordCanonical_Q
      slots_NonEmptyV1Q rec g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey) (hck : rc.chainKey = some ck)
    (hskip_idx : m.counter < ck.index) (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureEvalRecvWireWithCoinsW
        (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation)
        (spqrModelOf interpretation) g_rw 0#256 =
        some (r.state, r.message)) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms₀ ++ pre ++ [.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some r.state else none) ∧
      TRNsBound r₀ (ms₀ ++ pre ++ [.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped])
        sent :=
  False.elim (a2b_not_skipped_branch_of_pending interpretation r₀ S g (ms₀ ++ pre) rec body r g_rw
    m ci rc ck newPqrState pqrKey hpend hwire hcanon_q htry hrc hrc_key hck hskip_idx hrecv_spqr heval)

theorem a2b_pend_modelChain_of_binChain
    {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {s : Session (List (BitVec 8))} {ci : Nat} {rc : ReceiverChain} {ck : ChainKey}
    (hrel : StateRel interpretation S g st (sessionToRecordRec s))
    (hrc : s.state.receiverChains[ci]? = some rc) (hck : rc.chainKey = some ck) :
    ∃ c₀ : RecvChain, st.recv[ci]? = some c₀ ∧ c₀.index.toBitVec = ck.index ∧
      gamma interpretation S g c₀.ratchetKey = rc.senderRatchetKey.bytes.toList :=
  a2b_modelChain_of_binChain hrel hrc hck

/-- Rules out a no-ratchet model `decrypt` on `PureAliceInitPending` when the binary receiver chain
has `m.counter < ck.index`. -/
theorem a2b_not_decrypt_of_binSkip_pending (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) {who : List Participant}
    (g : Ghost) (ms₀ pre post : List Move) (acc blk : List MachineEvent)
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) (rec body : HwBytes)
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre) (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hno_rng : ∀ e ∈ blk, eventKind e ≠ .rng) (hacc : ∃ e ∈ blk, eventKind e = .accept)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body
      (.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    (hp : p = r₀.alice) (hpend : PureAliceInitPending interpretation r₀ S g (ms₀ ++ pre) rec)
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)))
    (g_rw : RecvWireGhost) (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey)
    (hcanon_q : slots_RecordCanonical_Q slots_NonEmptyV1Q rec g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey) (hck : rc.chainKey = some ck)
    (hskip_idx : m.counter < ck.index) : False :=
  a2b_not_decrypt_of_binSkip_gen interpretation r₀ S g ms₀ pre post acc blk p stateIdx msgIdx pqIdx
    spqrMsgIdx wrapped rec body hB hpre hpost hno_rng hacc hcurR
    (trRecordStateInv_pend_of_aliceInitPending hp hpend)
    hrole g_rw m ci rc ck hcanon_q htry hrc hrc_key hck hskip_idx

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
