/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecBasePure -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBRatchetPureA -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TROpen
import Symbolic.Proofs.Swarm.CREF.TR.Leaks -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- shake: keep
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- shake: keep
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
public import Symbolic.Proofs.Swarm.CREF.TR.SpqrSemDef -- proof-setup: allow-public-import

/-!
# DH-Ratchet Whisper Decrypt Tie Helpers

Trace equations, pure branch inversion, and `TRNsBound` / `PureTRRecordStateInv` step helpers for
DH-ratchet `Move.decrypt` steps.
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
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure

open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureSerializeRole)
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure (purePinCoins)
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.DiffieHellman DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain setRecvChain consumeMessageKey
  maxForwardJumps computeMac messageVersion x25519LowOrder)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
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
open Proofs.libsignal.SR (messageDecryptSignalW)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState decRatchetPreTr decrypt_next_ratchet_eq
  trNsBound_of_append_stEntry)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

abbrev a2b_skippedKeyUsedB_decRatchetPreTr :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_skippedKeyUsedB_decRatchetPreTr
abbrev a2b_receiverKeyUsedB_decRatchetPreTr :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_receiverKeyUsedB_decRatchetPreTr
abbrev a2b_eventLoggedAt_decRatchetPreTr_lt :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_eventLoggedAt_decRatchetPreTr_lt
abbrev a2b_hsk'_decTailTr_of_pre_tr := @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_hsk'_decTailTr_of_pre_tr

theorem a2b_evalRecvWireWithCoinsW_ratchetDH_inv (interpretation : ExternInterpretation) (body rngBytes : HwBytes)
    (r : StateAndMessage) (g_rw : RecvWireGhost) (m : SignalMessage) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body) (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc_none : ∀ rc ∈ g_rw.sess.state.receiverChains, rc.senderRatchetKey ≠ m.senderRatchetKey)
    (hrecv_spqr : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureEvalRecvWireWithCoinsW
      (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation) g_rw
      (purePinCoins (some rngBytes)) = some (r.state, r.message)) :
    ∃ (role : Role) (remIk : IdentityKey) (ck ck_adv ck_next : ChainKey)
      (r1 r_adv r2 : RatchetState) (mkGen : MessageKeyGenerator)
      (st' : SessionState (List (BitVec 8))),
      Role.ofWho g_rw.who = some role ∧ g_rw.sess.state.version.toNat = m.messageVersion.toNat ∧
      g_rw.sess.state.remoteIdentity = some remIk ∧
      (Proofs.libsignal.RngG.R3.ratchetStateOf g_rw.sess.state).findReceiverChainKey m.senderRatchetKey = .ok none ∧
      Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interpretation) m.senderRatchetKey (purePinCoins (some rngBytes)))
        (Proofs.libsignal.RngG.R3.ratchetStateOf g_rw.sess.state) = (.ok ck, r1) ∧
      ¬ (m.counter < ck.index) ∧ (m.counter - ck.index).toNat ≤ r1.maxForwardJumps ∧
      Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F m.senderRatchetKey m.counter
        (m.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv) ∧
      ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next ∧
      Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck_next) r_adv = (.ok (), r2) ∧
      mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F ∧
      m.verifyMacWithAddresses (cryptoOf' interpretation).F
        (pureSerializeRole role.peer role) remIk g_rw.sess.state.localIdentity
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true ∧
      (Proofs.libsignal.SR.interpW interpretation).dec
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).cipherKey
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).iv m.ciphertext = some r.message ∧
      st' = { g_rw.sess.state with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter, senderChain := r2.senderChain,
        receiverChains := r2.receiverChains, pqRatchetState := newPqrState, pendingPreKey := false } ∧
      r.state = CryptoVerification.E2E.Record.encodeRecord
        ⟨some { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }⟩ := by
  unfold Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pureEvalRecvWireWithCoinsW at heval
  rw [hwire] at heval; simp only [wireWhisperTag] at heval; rw [htry] at heval; dsimp only at heval
  rcases hrole : Role.ofWho g_rw.who with _ | role
  · simp [evalOpen, hrole] at heval
  have hopen : evalOpen g_rw.who g_rw.sess = some (role, g_rw.sess) := by
    simp [evalOpen, hrole]
  rw [hopen] at heval; dsimp only at heval
  rcases hres : (messageDecryptSignalW (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (pureSpqr (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation))
      pureSerializeRole
      (inMemAnswers g_rw.sess) m role.peer role
      (purePinCoins (some rngBytes))) with ⟨res, calls⟩
  rw [hres] at heval; dsimp only at heval
  rcases res with e | ptB
  · simp at heval
  simp only [Option.some.injEq, Prod.mk.injEq] at heval; obtain ⟨hst_enc, hpt⟩ := heval; subst hpt
  have h1 : (messageDecryptSignalW (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (pureSpqr (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation))
      pureSerializeRole
      (inMemAnswers g_rw.sess) m role.peer role
      (purePinCoins (some rngBytes))).1 = .ok r.message := by rw [hres]
  obtain ⟨st', hdec, _hrid, hstore⟩ :=
    Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.storedSession_of_decryptOk (cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation)
      (pureSpqr (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation))
      pureSerializeRole m
      role.peer role (purePinCoins (some rngBytes)) g_rw.sess r.message h1
  have hcalls2 : (messageDecryptSignalW (cryptoOf' interpretation) (Proofs.libsignal.SR.interpW interpretation)
      (pureSpqr (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation))
      pureSerializeRole
      (inMemAnswers g_rw.sess) m role.peer role
      (purePinCoins (some rngBytes))).2 = calls := by rw [hres]
  rw [hcalls2] at hstore
  obtain ⟨remIk, r2, mkGen, newPqrState', pqrKey', hVer, hRem, hSpqr', hDec, hSt', hBr⟩ :=
    Proofs.libsignal.RngG.R3.decryptW_ok_branch hdec
  have hspqr_eq : (pureSpqr (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation)).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet =
      (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet := rfl
  rw [hspqr_eq, hrecv_spqr] at hSpqr'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hSpqr'; obtain ⟨rfl, rfl⟩ := hSpqr'
  cases hBr with
  | skipped ck' hFind _hLt _hTake _hMac =>
    obtain ⟨ci', rc', _hci', hrc', hsrk', _hck'⟩ :=
      Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind
    exact absurd hsrk' (hrc_none rc' (List.mem_of_getElem? hrc'))
  | existing ck' _ck_adv _ck_next _r_adv hFind _hNotLt _hJump _hAdv _hNext _hSet _hMkGen _hMac =>
    obtain ⟨ci', rc', _hci', hrc', hsrk', _hck'⟩ :=
      Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind
    exact absurd hsrk' (hrc_none rc' (List.mem_of_getElem? hrc'))
  | ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    exact ⟨role, remIk, ck, ck_adv, ck_next, r1, r_adv, r2, mkGen, st',
      rfl, hVer, hRem, hFind, hDh, hNotLt, hJump, hAdv, hNext, hSet, hMkGen, hMac, hDec, hSt',
      by rw [← hst_enc, hstore]⟩

abbrev a2b_runTrace_decrypt_ratchet := @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_runTrace_decrypt_ratchet
abbrev a2b_at?_stEntry_decRatchetPreTr :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_at?_stEntry_decRatchetPreTr
abbrev a2b_trNsBound_decRatchet := @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_trNsBound_decRatchet
abbrev a2b_trRecordStateInv_decRatchet_single :=
  @_root_.Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.a2b_trRecordStateInv_decRatchet_single

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
