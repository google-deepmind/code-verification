/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
import Batteries.Data.UInt
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.A2bSameOriginPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptCollisionPickPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.CBadG2Pure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoBPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendCoinsBridge
import Symbolic.Proofs.Swarm.CREF.Cli.World.RelCliPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.PromDecTiePureA
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecPendingAPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieDispatchPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2BranchesPure
import Symbolic.Proofs.Swarm.CREF.Stage1Wire
import Symbolic.Proofs.Swarm.CREF.TR.MessageKeyCurrentInv
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
import Symbolic.Proofs.Swarm.CREF.TR.TrStateRkCkIk
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.NoRatchet
import Symbolic.Proofs.Swarm.CREF.Xpl.SkippedHit
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
import Symbolic.Proofs.Swarm.Coinsplit.Lift.L05BridgeCCaseA

/-!
# Ratchet Decrypt Collision Bridge

Proves `BridgeCCaseBSpec`: when the binary session decrypts `inner_wire` with a DH ratchet
(`pureDrawsCoins = true`), any `ModelAcceptsTermAfterCoinSplit` explanation on `(g, ms)` whose cut
draws zero `.rng` events before `.accept out` yields `RecvCollision interp' r S g ms t_rep`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.Coinsplit.Lift.L06

open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)

cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.E2E.RecordX
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)
open Symbolic.Swarm.CREF
open Symbolic.Swarm.CREF.CliPure hiding pureDrawsCoins
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureDrawsCoins)
open Symbolic.Swarm.CREF.Cli
open Symbolic.Swarm.Coinsplit.Lift

private theorem pinCoins_keyToBytes32 (rc : BitVec 256) :
    Symbolic.Swarm.CREF.CliPure.RpkCli.pinCoins (some (HMAC.keyToBytes32 rc)) = rc := by
  have hlen : (HMAC.keyToBytes32 rc).length = 32 := by simp [HMAC.keyToBytes32]
  unfold Symbolic.Swarm.CREF.CliPure.RpkCli.pinCoins Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf
  dsimp only
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact Proofs.libsignal.RngG.CliPure.DecCrypto.bytesToKey32_keyToBytes32 rc

private theorem ratchet_mac_of_tryDecryptW
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {slots : Symbolic.Swarm.CREF.TR.PureTRSlots}
    {rec_fn : Participant → Option HwBytes} {me : Participant}
    {x : RecordExtras} {g_st : GhostState HwBytes}
    {inner_wire out : HwBytes} {inner : SignalMessage}
    {expected : Option HwBytes} {msgType : MessageType} {rc : BitVec 256}
    {s' : SessionState HwBytes} {g₁ : Ghost} {ms₁ : List Move} {τ_pre : List MachineEvent}
    {t : _root_.DY.Bytes} {msg : _root_.DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hext' : ExternContractsHoldCli interp') (hwf : ProtocolSetupWF r) (hS : S = compSemOf interp' r)
    (hmp : MatchedPrefix interp' r S who g₁ ms₁ τ_pre)
    (hrsi : Symbolic.Swarm.CREF.TR.PureTRRecordStateInv interp' r S slots g₁ ms₁ rec_fn)
    (hrec : rec_fn me = some (encodeRecordUnderExtras (fun _ => x) g_st))
    (hcan_q : Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g_st) (pqSession x g_st))
    (htry : SignalMessage.tryFrom protoSignalCodec inner_wire = .ok inner)
    (hdraws : pureDrawsCoins (cryptoOf' interp') (pqSession x g_st).state inner.senderRatchetKey = true)
    (hdecW : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW
      (cryptoOf' interp') (interpW interp') (pureSpqr (spqrModelOf interp'))
      expected inner msgType rc (pqSession x g_st).state = (.ok out, s'))
    (ht : t ∈ recvRepresentations interp' r S g₁ ms₁ inner_wire)
    (hparse : _root_.DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some msg) :
    ∃ (stateIdx₀ : Nat) (st₀ : _root_.DY.Libsignal.TripleRatchet.TRState) (seed_ratch k_own : _root_.DY.Bytes)
      (c_ratch' : _root_.DY.Libsignal.TripleRatchet.RecvChain),
      ((_root_.DY.PersistentLocalState.getLocalState me stateIdx₀ :
          _root_.DY.Traceful _root_.DY.Libsignal.TripleRatchet.TRState).run (runTraceMoves r ms₁)).1 =
        some st₀ ∧
      _root_.DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceMoves r ms₁) stateIdx₀ = true ∧
      Symbolic.Swarm.CREF.TR.StateRel interp' S g₁ st₀
        (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec (pqSession x g_st)) ∧
      (Proofs.libsignal.RngG.R3.ratchetStateOf (pqSession x g_st).state).findReceiverChainKey
        inner.senderRatchetKey = .ok none ∧
      msg.version = _root_.DY.Libsignal.TripleRatchet.messageVersion ∧
      _root_.DY.Libsignal.TripleRatchet.findRecvChain st₀.recv msg.ratchetKey = none ∧
      _root_.DY.X25519.x25519LowOrder msg.ratchetKey = false ∧
      _root_.DY.Libsignal.TripleRatchet.consumeMessageKey (trDhRatchetState st₀ msg.ratchetKey
          ((runTraceMoves r ms₁).length + 2)).2 msg.counter = some (seed_ratch, c_ratch') ∧
      recvSeed st₀ msg = some seed_ratch ∧
      k_own ∈ ownKeys r (runTraceMoves r ms₁) st₀ msg ∧
      gamma interp' S g₁ (_root_.DY.Libsignal.TripleRatchet.computeMac
        (_root_.DY.Libsignal.TripleRatchet.trMsgKeys k_own seed_ratch).macKey
        st₀.peerIk st₀.myIk msg.wire) = gamma interp' S g₁ msg.mac := by
  let recBytes := encodeRecordUnderExtras (fun _ => x) g_st
  let sess := pqSession x g_st
  let g_rw := promGhost recBytes sess
  have hceh := hext'.1
  obtain ⟨_hp_mem, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, _hsk_pre₀, _hcanon₀,
      hks₀, _hnd₀⟩ := hrsi me recBytes hrec
  obtain ⟨_hnp_eq, hrel₀_sess, _, _, _, _, _⟩ :=
    TR.PureRecvEval.pqRatchetState_eq_gamma_pending_pure interp' S g₁ recBytes rec₀ st₀ st₀
      g_rw hrecBytes₀ hrel₀ hcan_q rfl
  obtain ⟨hFindNone, _⟩ :=
    TR.PureRecvEval.pureDrawsCoins_cases (cryptoOf' interp') sess.state inner.senderRatchetKey hdraws
  have hFindNone' : (Proofs.libsignal.RngG.R3.ratchetStateOf (pqSession x g_st).state).findReceiverChainKey
        inner.senderRatchetKey = .ok none := hFindNone
  obtain ⟨remIk, r2, mkGen, newPqrState, pqrKey, hVer, hRem, hSpqr', _hDec, _hSt', hBr⟩ :=
    Proofs.libsignal.RngG.R3.decryptW_ok_branch hdecW
  have hrecv_spqr : (spqrModelOf interp').recv sess.state.pqRatchetState inner.pqRatchet =
      .ok (newPqrState, pqrKey) := hSpqr'
  cases hBr with
  | skipped ck' hFind _ _ _ =>
    rw [hFindNone'] at hFind; cases hFind
  | existing ck' _ _ _ hFind _ _ _ _ _ _ _ =>
    rw [hFindNone'] at hFind; cases hFind
  | ratchet ck ck_adv ck_next r1 r_adv _hFind hDh hNotLt hJump hAdv hNext hSet hMkGen hMac =>
    let rngBytes := HMAC.keyToBytes32 rc
    have hrng_len : rngBytes.length = 32 := by simp [rngBytes, HMAC.keyToBytes32]
    have hDh' : Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interp') inner.senderRatchetKey
            (RpkCli.pinCoins (some rngBytes)))
          (Proofs.libsignal.RngG.R3.ratchetStateOf g_rw.sess.state) = (.ok ck, r1) := by
      dsimp [g_rw, promGhost]
      rwa [pinCoins_keyToBytes32 rc]
    have hctr₀ : msg.counter = UInt32.ofBitVec inner.counter :=
      UInt32.ext (((ht.2.2.2 msg hparse).2.2.2 inner htry).2.2.2.1)
    let ts := (runTraceMoves r ms₁).length + 2
    let g' : Ghost := { g₁ with σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g₁.σ ts 32 rngBytes }
    have hmp_nil : MatchedPrefix interp' r S who g₁ ms₁ (τ_pre ++ []) := by
      simpa only [List.append_nil] using hmp
    obtain ⟨hRng, hmp', _hrsi', hrel₀', hks₀', _hst_lt, _hmsg_lt, _ht_gam, _hwire_gam, _hmac_gam,
        _hrk_gam, _hct_gam, _hpq_gam, _hspqr_gam, _hrecv_gam⟩ :=
      TR.PureRecvEval.pureRatchetDH_sigma_bridge interp' r hwf S slots g₁ ms₁ (τ_pre ++ [])
        rec_fn me stateIdx₀ st₀ (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec g_rw.sess)
        t msg ts rngBytes (by omega) hmp_nil hrsi hst₀ hrel₀_sess hks₀ ht.1 hparse
    obtain ⟨_hrk_sess, _hcks_sess, _hdhs_sess, hloc_ser, ⟨rem0, hrem0, hrem_ser⟩, _hrc_sess⟩ :=
      TR.SendRetCoins.stateRel_sessionToRecordRec_extract_TR interp' S g' st₀ g_rw.sess hrel₀'
    have hst₀_rci : Symbolic.Swarm.CREF.TR.RecvDecStep.TrStateRkCkIk r st₀ :=
      Symbolic.Swarm.CREF.TR.RecvDecStep.trStateRkCkIk_of_getLocalState hmp'.2.1 hst₀
    have hRkLen : (gamma interp' S g' st₀.rk).length = 32 := hst₀_rci.rk_len interp' S g' hwf hmp'.1
    have hCkLens : ∀ c ∈ st₀.recv, (gamma interp' S g' c.chainKey).length = 32 :=
      hst₀_rci.recv_ck_len interp' S g' hwf hmp'.1
    have hTheir' : inner.senderRatchetKey.bytes.toList = gamma interp' S g' msg.ratchetKey :=
      ((ht.2.2.2 msg hparse).2.2.2 inner htry).2.1.symm.trans _hrk_gam.symm
    have hPkLen : (gamma interp' S g' msg.ratchetKey).length = 32 := hTheir' ▸ inner.senderRatchetKey.bytes.2
    have hTheir : inner.senderRatchetKey = ⟨vec32 (gamma interp' S g' msg.ratchetKey)⟩ := by
      cases hmk : inner.senderRatchetKey with | mk b =>
      have hb : b.toList = (vec32 (gamma interp' S g' msg.ratchetKey)).toList := by
        rw [hmk] at hTheir'
        exact hTheir'.trans (TR.RecvDecStep.vec32_toList_of_length_eq_tr hPkLen).symm
      exact congrArg PublicKey.mk (Subtype.ext hb)
    have ht₀' : t ∈ recvRepresentations interp' r S g' ms₁ inner_wire := by
      refine ⟨ht.1, _ht_gam.trans ht.2.1, ht.2.2.1, fun m0 hm0 => ?_⟩
      rcases Option.some.inj (hparse.symm.trans hm0) with rfl
      have h₀ := ht.2.2.2 msg hparse
      refine ⟨_hwire_gam.trans h₀.1, _hmac_gam.trans h₀.2.1, h₀.2.2.1, fun parsed hparsed => ?_⟩
      have hp := h₀.2.2.2 parsed hparsed
      exact ⟨_hct_gam.trans hp.1, _hrk_gam.trans hp.2.1, _hpq_gam.trans hp.2.2.1, hp.2.2.2⟩
    have hJump' : (inner.counter - ck.index).toNat ≤ maxForwardJumps := by
      obtain ⟨_, _, _, _, _, _, _, hr1⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh'
      rw [hr1] at hJump; exact hJump
    obtain ⟨hfind₀, _mks', seed, c', hcons₀_bv, hSeedEq, hCntEq,
        _hc'_rk, _hc'_rIdx, _hc_idx0, _hc_rIdx, _hR2Eq', _hRel_lit, _hRcMem, _hMks'⟩ :=
      TR.RecvDecStep.stateRel_and_consumeMessageKey_of_dhRatchetStep_tr interp' S g' hceh
        (hrel := hrel₀') (hRkLen := hRkLen) (hDhsLen := hks₀'.dhs_len) (hCkLens := hCkLens)
        (hTheir := hTheir) (hPkLen := hPkLen) (hRng := hRng) (hRngLen := hrng_len)
        (hspqr' := TR.SendRetCoins.gamma_litOf interp' S g' newPqrState)
        (hFindNone := hFindNone') (hStep := hDh')
        (hNotLt := hNotLt) (hJump := hJump') (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
    have hcons₀ : _root_.DY.Libsignal.TripleRatchet.consumeMessageKey
          (trDhRatchetState st₀ msg.ratchetKey ts).2 msg.counter =
          some (seed, c') := by
      rw [hctr₀]; exact hcons₀_bv
    have hlow₀ : _root_.DY.X25519.x25519LowOrder msg.ratchetKey = false :=
      TR.RecvDecStep.x25519LowOrder_false_of_dhRatchetStep_ok_tr interp' S g' hceh (hTheir := hTheir') (hDh := hDh')
    have hst_avail : st₀ ∈ availableStates r (runTraceMoves r ms₁) :=
      Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r ms₁
        (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst₀)
    let k_own : _root_.DY.Bytes :=
      ({ st := st₀.spqr, msg := msg.pqRatchet } : _root_.DY.Spqr.RecvKey.SubF _root_.DY.Bytes).pack
    have hk_own : k_own ∈ ownKeys r (runTraceMoves r ms₁) st₀ msg := by
      unfold ownKeys
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hst_avail, beq_self_eq_true _⟩)
    have hpq_sess : g_rw.sess.state.pqRatchetState = gamma interp' S g' st₀.spqr :=
      congrArg _root_.DY.Libsignal.Rust.SessionRec.pqRatchetState hrel₀'.2
    have hver_sess : g_rw.sess.state.sessionVersion = 4#32 :=
      congrArg _root_.DY.Libsignal.Rust.SessionRec.sessionVersion hrel₀'.2
    have hk_own_gam :=
      (TR.RecvDecStep.spqrRecv_step_gamma_state_and_key interp' hceh r S hS g' ms₁ inner_wire st₀ g_rw t msg inner
        newPqrState pqrKey hpq_sess ht₀' hparse htry hrecv_spqr).2
    have hver₀_nat : msg.version.toNat = inner.messageVersion.toNat :=
      ((ht₀'.2.2.2 msg hparse).2.2.2 inner htry).2.2.2.2
    have hver_g : g_rw.sess.state.version.toNat = 4 := by
      unfold SessionState.version; rw [hver_sess]; rfl
    have hver₀ : msg.version = _root_.DY.Libsignal.TripleRatchet.messageVersion :=
      UInt8.ext (hver₀_nat.trans (hVer.symm.trans hver_g))
    have hseed : recvSeed st₀ msg = some seed := by
      unfold recvSeed
      simp only [hver₀, ↓reduceIte, _root_.DY.Libsignal.TripleRatchet.recvChainFor, hfind₀, hlow₀, Bool.false_eq_true]
      change Option.map Prod.fst (_root_.DY.Libsignal.TripleRatchet.consumeMessageKey
          (trDhRatchetState st₀ msg.ratchetKey ts).2 msg.counter) =
        some seed
      rw [hcons₀]; rfl
    have hmkGen_eq : mkGen = ⟨gamma interp' S g' seed, inner.counter⟩ := by
      rw [hMkGen]
      change ck_adv.messageKeys (_root_.DY.Libsignal.Refinement.sha256CompressFunction interp') = _
      rcases h : ck_adv.messageKeys (_root_.DY.Libsignal.Refinement.sha256CompressFunction interp') with ⟨sd, ct⟩
      rw [h] at hSeedEq hCntEq; dsimp only at hSeedEq hCntEq; subst hSeedEq hCntEq; rfl
    obtain ⟨_hck_mk, hmk_mk, _hiv_mk, _⟩ :=
      TR.SendRetCoins.gamma_trMsgKeys_eq_generateKeys interp' S g' k_own seed inner.counter pqrKey hk_own_gam
    dsimp [g_rw, promGhost, sess] at hrem0
    have hRem' : g_st.session.remoteIdentity = some remIk := hRem
    rw [hRem'] at hrem0; injection hrem0 with hrem_eq; subst hrem_eq
    have hpeer_ser : remIk.serialize = gamma interp' S g' st₀.peerIk := hrem_ser.trans hks₀'.peerIk_ser
    have hmy_ser : g_rw.sess.state.localIdentity.serialize = gamma interp' S g' st₀.myIk :=
      hloc_ser.trans hks₀'.myIk_ser
    have hwire₀_take : gamma interp' S g' msg.wire = inner_wire.take (inner_wire.length - 8) :=
      (ht₀'.2.2.2 msg hparse).1
    have hm_ser : inner.serialized = inner_wire :=
      Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure.tryFrom_serialized_eq_slotG2 htry
    have hMacBytes : inner_wire.drop (inner_wire.length - 8) =
          gamma interp' S g' (_root_.DY.Libsignal.TripleRatchet.computeMac
            (_root_.DY.Libsignal.TripleRatchet.trMsgKeys k_own seed).macKey
            st₀.peerIk st₀.myIk msg.wire) := by
      have hmac_ver : inner.verifyMac (cryptoOf' interp').F remIk g_rw.sess.state.localIdentity
          (mkGen.generateKeys (cryptoOf' interp').F pqrKey).macKey = true :=
        ((Proofs.libsignal.RngG.CliPure.DecCrypto.verifyMacWithAddresses_eq_true_iff _ _ _ _ _ _).mp hMac).1
      unfold SignalMessage.verifyMac macLength at hmac_ver
      dsimp only at hmac_ver
      have hmac_eq := (beq_iff_eq.mp hmac_ver).symm
      rw [hm_ser] at hmac_eq; rw [hmac_eq]
      have hkey_mk : HMAC.keyToBytes32 ((mkGen.generateKeys (cryptoOf' interp').F pqrKey).macKey) =
          gamma interp' S g' (_root_.DY.Libsignal.TripleRatchet.trMsgKeys k_own seed).macKey := by
        rw [hmkGen_eq]; exact hmk_mk
      exact TR.SendRetCoins.gamma_computeMac_tr interp' S g'
        (_root_.DY.Libsignal.TripleRatchet.trMsgKeys k_own seed).macKey
        st₀.peerIk st₀.myIk msg.wire remIk g_rw.sess.state.localIdentity
        ((mkGen.generateKeys (cryptoOf' interp').F pqrKey).macKey)
        hkey_mk hpeer_ser hmy_ser (inner_wire.take (inner_wire.length - 8)) hwire₀_take.symm
    have hc_lt : Symbolic.Swarm.CREF.TR.FreshSigma.ChainStampsLt interp' S g₁ ts
        (trDhRatchetState st₀ msg.ratchetKey ts).2 :=
      ⟨_hmsg_lt.2.2.1, (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_createChain
          _hst_lt.2.2.1 _hmsg_lt.2.2.1 _hst_lt.2.2.2.1).2⟩
    have hseed_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp' S g₁ ts seed :=
      (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_consumeMessageKey hc_lt hcons₀).1
    have hk_own_lt : Symbolic.Swarm.CREF.TR.FreshSigma.StampsLt interp' S g₁ ts k_own :=
      (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_spqrRecvKey_pack interp' S g₁ ts
        ⟨st₀.spqr, msg.pqRatchet⟩).mpr ⟨_hst_lt.2.2.2.2.2.1, _hmsg_lt.2.2.2.2⟩
    have hkeys_lt := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_trMsgKeys hk_own_lt hseed_lt
    have hmac_term_lt := Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_computeMac
      hkeys_lt.2.1 _hst_lt.2.1 _hst_lt.1 _hmsg_lt.1
    have hMacBytes₁ : gamma interp' S g₁ (_root_.DY.Libsignal.TripleRatchet.computeMac
          (_root_.DY.Libsignal.TripleRatchet.trMsgKeys k_own seed).macKey
          st₀.peerIk st₀.myIk msg.wire) = gamma interp' S g₁ msg.mac := by
      rw [← Symbolic.Swarm.CREF.TR.FreshSigma.gamma_updateFreshAt_of_stampsLt
            interp' S g₁ ts 32 rngBytes _ hmac_term_lt,
          ← hMacBytes, (ht.2.2.2 msg hparse).2.1]
    exact ⟨stateIdx₀, st₀, seed, k_own, c', hst₀, hcur₀, hrel₀_sess, hFindNone,
      hver₀, hfind₀, hlow₀, hcons₀, hseed, hk_own, hMacBytes₁⟩

private theorem recvCollision_of_skipped_and_ratchet
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g₁ : Ghost} {ms₁ : List Move} {me : Participant}
    {stateIdx₀ skIdx rIdx_s srcIdx : Nat}
    {st₀ : _root_.DY.Libsignal.TripleRatchet.TRState}
    {t seed_ratch k_own seed_s pqSalt : _root_.DY.Bytes}
    {msg : _root_.DY.Libsignal.TripleRatchet.TRSignalMsg}
    {c_ratch' : _root_.DY.Libsignal.TripleRatchet.RecvChain}
    (hreach : (runTraceMoves r ms₁).Reachable _root_.DY.Libsignal.Composed.reachability)
    (hfresh : Symbolic.Swarm.CREF.TR.TRRecvFreshAll r ms₁) (hme : me = r.alice ∨ me = r.bob)
    (hst₀ : ((_root_.DY.PersistentLocalState.getLocalState me stateIdx₀ :
        _root_.DY.Traceful _root_.DY.Libsignal.TripleRatchet.TRState).run (runTraceMoves r ms₁)).1 =
      some st₀)
    (hcur₀ : _root_.DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceMoves r ms₁) stateIdx₀ = true)
    (hparse : _root_.DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some msg)
    (hver : msg.version = _root_.DY.Libsignal.TripleRatchet.messageVersion)
    (hfind₀ : _root_.DY.Libsignal.TripleRatchet.findRecvChain st₀.recv msg.ratchetKey = none)
    (hlow₀ : _root_.DY.X25519.x25519LowOrder msg.ratchetKey = false)
    (hcons₀ : _root_.DY.Libsignal.TripleRatchet.consumeMessageKey (trDhRatchetState st₀ msg.ratchetKey
        ((runTraceMoves r ms₁).length + 2)).2 msg.counter = some (seed_ratch, c_ratch'))
    (hseed : recvSeed st₀ msg = some seed_ratch) (hk_own : k_own ∈ ownKeys r (runTraceMoves r ms₁) st₀ msg)
    (hMacBytes : gamma interp' S g₁ (_root_.DY.Libsignal.TripleRatchet.computeMac
      (_root_.DY.Libsignal.TripleRatchet.trMsgKeys k_own seed_ratch).macKey
      st₀.peerIk st₀.myIk msg.wire) = gamma interp' S g₁ msg.mac)
    (hsk : ((runTraceMoves r ms₁).at? skIdx : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) =
      some ⟨_root_.DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored
        (st₀.sessionInfo me) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩)
    (hmac_eq : msg.mac = _root_.DY.Libsignal.TripleRatchet.computeMac
      (_root_.DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed_s).macKey
      st₀.peerIk st₀.myIk msg.wire)
    (hfind_sk : (_root_.DY.Libsignal.TripleRatchet.findRecvChain st₀.toDRState.recv msg.ratchetKey).isSome = true) :
    RecvCollision interp' r S g₁ ms₁ t := by
  have hst_av : st₀ ∈ availableStates r (runTraceMoves r ms₁) :=
    Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r ms₁
      (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst₀)
  by_cases hγ : gamma interp' S g₁ seed_ratch = gamma interp' S g₁ seed_s
  · by_cases hsh : (gamma' interp' S g₁ seed_ratch).shape = (gamma' interp' S g₁ seed_s).shape
    · exact False.elim (L05.skipped_seed_shape_eq_false hreach hfresh hme hst₀ hcur₀ hsk hcons₀ hsh.symm)
    · obtain ⟨ks, ms_, hs_form⟩ := TR.RecvDecStep.a2b_skippedSeed_hmac hreach hsk
      obtain ⟨kc, mc, hc_form⟩ := TR.RecvDecStep.a2b_consume_seed_hmac hcons₀
      exact TR.RecvDecStep.a2b_recvCollision_of_seed_shape_ne interp' r S g₁ ms₁ [] t msg st₀
        hst_av seed_s seed_ratch pqSalt st₀.peerIk st₀.myIk ks ms_ kc mc hparse hmac_eq hseed
        hs_form hc_form hγ hsh
  · let c_fresh := (trDhRatchetState st₀ msg.ratchetKey ((runTraceMoves r ms₁).length + 2)).2
    have hrc : _root_.DY.Libsignal.TripleRatchet.recvChainFor st₀.toDRState msg.ratchetKey =
        some (c_fresh, true) := by
      simp [_root_.DY.Libsignal.TripleRatchet.recvChainFor, hfind₀, hlow₀, c_fresh, trDhRatchetState]
    have hctx := Stage1Wire.mem_whisperTrials_of_recvChainFor_fresh
      (interpretation := interp') (S := S) (g := g₁) hver hst_av hrc
    have hseed_ctx : (Stage1Wire.chainTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg)
        c_fresh msg.counter).seed? = some seed_ratch := by
      unfold Stage1Wire.chainTrialCtx
      rw [hcons₀]
    have hMacCtx : gamma interp' S g₁ (_root_.DY.Libsignal.TripleRatchet.computeMac
        (_root_.DY.Libsignal.TripleRatchet.trMsgKeys k_own seed_ratch).macKey
        (Stage1Wire.chainTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg) c_fresh msg.counter).peerIk
        (Stage1Wire.chainTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg) c_fresh msg.counter).myIk
        msg.wire) = gamma interp' S g₁ msg.mac := by
      have hp : (Stage1Wire.chainTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg) c_fresh msg.counter).peerIk =
          st₀.peerIk := by unfold Stage1Wire.chainTrialCtx; rw [hcons₀]
      have hm : (Stage1Wire.chainTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg) c_fresh msg.counter).myIk =
          st₀.myIk := by unfold Stage1Wire.chainTrialCtx; rw [hcons₀]
      rw [hp, hm]; exact hMacBytes
    have hsalts_ctx : k_own ∈ (Stage1Wire.chainTrialCtx st₀ (ownKeys r (runTraceMoves r ms₁) st₀ msg)
        c_fresh msg.counter).ownSalts := by
      unfold Stage1Wire.chainTrialCtx; rw [hcons₀]; exact hk_own
    have hsk_lt : skIdx < (runTraceMoves r ms₁).length := by
      by_contra hge
      rw [RpkCli.XplQuiet.at?_none_of_ge (by omega)] at hsk
      cases hsk
    have hget_sk : (runTraceMoves r ms₁).getEventAt _root_.DY.Libsignal.TripleRatchet.TREvent skIdx =
        some (.SkippedKeyStored (st₀.sessionInfo me) msg.ratchetKey msg.counter seed_s rIdx_s srcIdx) := by
      simp only [DY.Trace.getEventAt_eq_1]
      rw [hsk]
    have hctx₀ := Stage1Wire.mem_whisperTrials_of_skippedKeyStored
      (interpretation := interp') (S := S) (g := g₁) hver hst_av hfind_sk hsk_lt hget_sk rfl rfl
    exact Stage1Wire.recvCollision_of_ownSaltMacCollision hparse (Stage1Wire.ownSaltMacCollision_of_cross_seed_term
        hctx hseed_ctx hsalts_ctx hMacCtx hctx₀ rfl hγ hmac_eq rfl)

theorem bridgeC_caseB : BridgeCCaseBSpec := by
  intro interp P r who ok records sent accepted τ_pre τ₂ σ_rest me st st' d_me x g_st
    w inner_wire out inner rc g ms t_rep τ₂_tl
    interp' S hext hagree hwf hwho hcrel hclean hbin hdraws ht_rep _hcs hτ₂ hacc
  by_contra hnocol
  have hext' : ExternContractsHoldCli interp' := externContractsHoldCli_interpOfParams P hext
  obtain ⟨_tag, _w_tl, _msgType, s', _hw_eq, _hrb, hcan_q, hdecW⟩ :=
    L05.binarySessionDecryptOk_tryDecryptW hagree hbin
  have ⟨hme, _hinvP, _hwf_st, _hsess, _hrec_me, _hlen_rec, _hfrom, htry, _hbranch⟩ := hbin
  obtain ⟨ext, m, msgIdx, k, pt, g₁, hext_kn, hm_idx, haddr, hσ, hget, hk, hrng_take, hExpl⟩ := hacc
  subst hτ₂
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ k' => simp [eventKind] at hrng_take
  subst hk0
  simp only [List.getElem?_cons_zero, Option.some.injEq, MachineEvent.accept.injEq] at hk
  subst hk
  simp only [Nat.zero_add, List.take_succ_cons, List.take_zero] at hExpl
  let ms₁ := ms ++ ext.map Move.attackerSend
  let blk : List MachineEvent := [.recv w, .accept out]
  obtain ⟨hnc₁, ht_rep₁, hmp₁, hrole₁, hfresh₁, hreach₁, ⟨slots, hrsi⟩, hmatch_m, hB₁, hparty_eq⟩ :=
    L05.bridgeC_setup hwho hcrel hclean hbin ht_rep hnocol hext_kn haddr hσ hExpl
  obtain ⟨msg₀, hparse₀⟩ := Option.isSome_iff_exists.mp ht_rep₁.2.2.1
  obtain ⟨stateIdx₀, st₀, seed_ratch, k_own, c_ratch', hst₀, hcur₀, _hrel₀_sess, _hFindNone,
      hver₀, hfind₀, hlow₀, hcons₀, hseed, hk_own, hMacBytes⟩ :=
    ratchet_mac_of_tryDecryptW (me := me) hext' hwf rfl hmp₁ hrsi (by simp only [↓reduceIte]) hcan_q htry hdraws hdecW
      ht_rep₁ hparse₀
  have hacc_blk : ∃ e ∈ blk, eventKind e = .accept := ⟨.accept out, by simp [blk], rfl⟩
  have hcur_m := Symbolic.Swarm.CREF.TR.rcvCurrentSnapshot_of_xplBlock hB₁ trivial trivial hacc_blk
  cases m with
  | decrypt p stateIdx msgIdx' pqIdx spqrMsgIdx wrapped =>
    have hp : p = me := hparty_eq p rfl
    subst hp
    simp only [Move.decryptMsgIdx?, Option.some.injEq] at hm_idx
    subst hm_idx
    have hcur_idx : _root_.DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceMoves r ms₁) stateIdx = true := by
      simpa using hcur_m
    have hno_rng : ∀ e ∈ blk, eventKind e ≠ .rng := by
      intro e he
      simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> intro h <;> cases h
    obtain ⟨st_m, t_m, msg_m, c_m, _c_m', _seed_m, _spqr_m, _key_m, _pqSalt_m, _ptTerm_m,
        hst_m, hmsg_m, hparse_m, _hver_m, _hrcf_m, hfind_m, _hidx_m, _hcons_m, _hspqr_m,
        _hpqSalt_m, _hmac_m, _hdec_m, _hpt_m⟩ :=
      noRatchet_of_matched hmatch_m hno_rng hacc_blk
    have hidx_eq : stateIdx = stateIdx₀ :=
      TR.RecvDecStep.a2b_currentSnapshot_unique_of_role hrole₁ hst_m hst₀ hcur_idx hcur₀
    subst hidx_eq
    have hst_eq : st_m = st₀ := Option.some.inj (hst_m.symm.trans hst₀)
    subst hst_eq
    have ht_eq : t_m = t_rep := Option.some.inj (hmsg_m.symm.trans hget)
    subst ht_eq
    have hmsg_eq : msg_m = msg₀ := Option.some.inj (hparse_m.symm.trans hparse₀)
    subst hmsg_eq
    rw [hfind₀] at hfind_m
    cases hfind_m
  | decryptSkipped p stateIdx msgIdx' skIdx pqIdx spqrMsgIdx wrapped =>
    have hp : p = me := hparty_eq p rfl
    subst hp
    simp only [Move.decryptMsgIdx?, Option.some.injEq] at hm_idx
    subst hm_idx
    have hcur_idx : _root_.DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceMoves r ms₁) stateIdx = true := by
      simpa using hcur_m
    have hacc_vis : ∃ v ∈ (Move.decryptSkipped p stateIdx msgIdx' skIdx pqIdx spqrMsgIdx wrapped).vis
        (runTraceMoves r ms₁), v.kind = .accept := by
      obtain ⟨v, hv, hev⟩ := xpl_forall₂_mem_left hmatch_m (.accept out) (by simp)
      exact ⟨v, hv, hev.1.symm⟩
    obtain ⟨st_m, t_m, msg_m, seed_s, rIdx_s, srcIdx, _spqr_m, _key_m, pqSalt, _ptTerm_m,
        hst_m, hmsg_m, hparse_m, _hver_m, hsk, _hunused, _hspqr_m, _hpqSalt_m, hmac_eq,
        _hdec_m, _hpt_m, hfind_m⟩ :=
      skippedHit_of_decryptSkipped hacc_vis
    have hidx_eq : stateIdx = stateIdx₀ :=
      TR.RecvDecStep.a2b_currentSnapshot_unique_of_role hrole₁ hst_m hst₀ hcur_idx hcur₀
    subst hidx_eq
    have hst_eq : st_m = st₀ := Option.some.inj (hst_m.symm.trans hst₀)
    subst hst_eq
    have ht_eq : t_m = t_rep := Option.some.inj (hmsg_m.symm.trans hget)
    subst ht_eq
    have hmsg_eq : msg_m = msg₀ := Option.some.inj (hparse_m.symm.trans hparse₀)
    subst hmsg_eq
    exact hnc₁ (recvCollision_of_skipped_and_ratchet hreach₁ hfresh₁ hme hst₀ hcur₀ hparse₀
      hver₀ hfind₀ hlow₀ hcons₀ hseed hk_own hMacBytes hsk hmac_eq hfind_m)
  | _ => cases hm_idx

end Symbolic.Swarm.Coinsplit.Lift.L06
