/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.E2E.V1.SpqrV1FactsPure
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure

/-! # CLI `try_decrypt_with_state` & Ratchet Bridges (`Cli.MainBridge5b`)
Re-exports `MainBridge5a` (`evalTryDecrypt_eq_tryDecryptFromRecord{,_for}`,
`sessDeserBounded_pqInputs{,For}`) and proves `ratchetEnc_bridge`, `ratchetDecSignal_bridge`,
`reachPqFor_senderChainClamped`, `ratchetEnc_bridge_for`, and `ratchetDecSignal_bridge_for` in
[LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge5b

open Arm64
open Arm64.Process (bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames (Party)
open CryptoGames.RFC7748 (x25519PubFromSecretRef x25519Ref)
open CryptoGames.AES256 (aes256Dec aes256Enc)
open CryptoGames.CBC (AesKey Block blockToBytesLE bytesToBlock bytesToBlock_blockToBytesLE cbcPkcs7EncryptOnly nBlocks)
open CryptoGames.HMAC (hmacSha256Trunc8 hmacWith keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed createChain)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageKeyGenerator MessageType Mut
  OutgoingTripleRatchet Params PublicKey RatchetState SessionState ShaCompress SignalMessage
  SignalMessageProtoCodec SignalProtocolError Spqr TripleRatchet
  aesCbcDecrypt aesCbcEncrypt computeMac initializeInitiatorSession initializeRecipientSession
  liftE macIds rootCreateChain serializeContent zoom
)
open CryptoGames.LibsignalSessionApi (KyberPayload PendingKyberPreKey PreKeySignalMessage ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (bytesField uint32Field)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (encode encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (addrBytes serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (recv recvKeyToSalt? recvPanicsB recv_key_valid sendPanicsB sendPanicsPureB sha256Compress spqrDeps spqrHkdfWith spqrV1 toSpqrModel)
open CryptoVerification.E2E (LocalIdentity PEParams RecordExtras encodeRecordUnderExtras firstMessageBody initiateState keyPairOf partyAddressName pqxdhSessionParams pqxdhSpqrSession serializedPartyAddresses wirePrekey wireWhisper)
open CryptoVerification.E2E.V1 (spqrV1Send_msg_len_le)
open CryptoVerification.SignalSession (Address PqParty PqxdhPartyInSpecDomain bundleDir cliProcessInputs partyAddress pqRecvInputs pqRecvWhisperModel pqSendInputs pqSendModel pqxdhSessionDecryptModel realCrypto realPEParams realPqxdhPrims stdinCapBytes)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv (reachPq_invCli)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (reachPq_topStateTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (topStateTight_length_le topStateTight_send)
open LibsignalBinary.Proofs.Protocol.BundlePure (privateKeyClamped_keyPairGenerate privateKeyClamped_keyPairOf reachPq_senderChainClamped)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (SenderChainClamped)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair addrOfParty isAciUuid_length
  pqInputsFor pqRecvInputsFor pqRecvWhisperModelFor pqSendInputsFor pqSendModelFor
  pqxdhSessionDecryptModelFor pqxdhSessionParamsFor recvPrekeyStateFor
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CiphertextMessageVal addressTextBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded isSameAccountBool optKyberLen)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrChain applyOtrProto applyTrProto evalMkgGenerateKeys)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (dirGetOpt dirUpsert sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad otrEncryptPure)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (otrEncryptPure_eq_model)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetIsSelfSend ratchetDecSignalDom ratchetDecSignalEval ratchetEncDom ratchetEncEval ratchetEncFinish)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cmSerializedLen encodeSendWire)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw pqSessionOf)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_party_other isSameAccountBool_validPair reachPqFor_invCli reachPqFor_topStateTight
  serviceIdParse_partyAddressName serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge2b (dirGetOpt_pqInputs dirValidRead_pqInputs dirValidRead_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  reachPq_encodeRecord_le_1209331_of_eq reachPq_session_clone_bounds
  reachPqFor_encodeRecord_le_1209331_of_eq reachPqFor_session_clone_bounds
)
open LibsignalBinary.Proofs.Cli.MainBridge3b (ext_dirGetOpt_nil ext_dirValidRead_nil storesEval_pqInputs storesEval_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge3c (RcsSeedInv chainsOk_of_ratEvalDhRatchetStep chainsOk_of_rcsSeedInv
  sessionDataBounded_of_parts sessionDataParts_applyOtrProto sessionDataParts_ratTryDecrypt
  sessionDataParts_reachPq sessionDataParts_reachPqFor)
open LibsignalBinary.Proofs.Cli.MainBridge4 (
  prostVarint_eq_encodeVarint reachPq_of_messageEncrypt reachPq_of_tryDecrypt
  reachPqFor_of_messageEncrypt reachPqFor_of_tryDecrypt
  sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64 varintAux_len_le
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  CliProtocolFullLaws CliProtocolFullLawsFor bytesToKey_keyToBytes32 decodeIdentityKey_serialize
  evalDhRatchetStep_eq evalLoadSession_pqInputs evalLoadSession_pqInputsFor mut_exec_bind
  mut_exec_liftE mut_exec_onRatchet prostKey_len_one prostVarint_len_one
  reachPq_spqr_send_some_or_panic reachPqFor_spqr_send_some_or_panic
  serializeAddrs_expected_party serializeAddrs_send_for serializeAddrs_send_party
  signalMessage_tryFrom_bounds
)

open LibsignalBinary.Proofs.Cli.MainBridge5a (
  eq_self_ex evalTryDecrypt_eq_tryDecryptFromRecord evalTryDecrypt_eq_tryDecryptFromRecord_for
  exec_trFromSessionState sessDeserBounded_pqInputs sessDeserBounded_pqInputsFor
)

export MainBridge5a (
  evalTryDecrypt_eq_tryDecryptFromRecord evalTryDecrypt_eq_tryDecryptFromRecord_for
  sessDeserBounded_pqInputs sessDeserBounded_pqInputsFor
)

/-! ## 2. Subsystem Bridges (`ratchetEnc` & `ratchetDecSignal`) -/

private theorem flatMap_blockToBytesLE_len :
    ∀ l : List Block, (l.flatMap blockToBytesLE).length = 16 * l.length
  | [] => rfl
  | b :: tl => by simp only [List.flatMap_cons, List.length_append, List.length_cons,
      flatMap_blockToBytesLE_len tl, show (blockToBytesLE b).length = 16 by simp [blockToBytesLE]]; omega

private theorem signalMessage_new_len_le {F : ShaCompress} {ver : BitVec 8} {macK : BitVec 256}
    {addrs : Option (List (BitVec 8))} {rk : PublicKey} {ctr pctr : BitVec 32} {ptext pqMsg : List (BitVec 8)}
    {sIk rIk : IdentityKey} {k : AesKey} {iv : Block} (hpq : pqMsg.length ≤ 64) (haddr : ∀ a, addrs = some a → a.length ≤ 64) :
    (SignalMessage.new F protoSignalCodec ver macK addrs rk ctr pctr (aesCbcEncrypt aes256Enc k iv ptext) sIk rIk pqMsg).serialized.length ≤
      ptext.length + 512 := by
  have hct_len : (aesCbcEncrypt aes256Enc k iv ptext).length ≤ ptext.length + 16 := by
    unfold aesCbcEncrypt; rw [flatMap_blockToBytesLE_len, List.Vector.toList_length]; unfold nBlocks; omega
  have hbf (t : Nat) (o : Option (List (BitVec 8))) (m : Nat) (hkt : (encodeKey t .lengthDelimited).length = 1)
      (ho : ∀ v, o = some v → v.length ≤ m) : (encodeBytesField t o).length ≤ m + 11 := by
    cases o with | none => simp [encodeBytesField] | some v =>
      unfold encodeBytesField encodeVarint; rw [List.length_append, List.length_append, hkt]
      have := varintAux_len_le 10 (BitVec.ofNat 64 v.length); have := ho v rfl; omega
  have huf (t : Nat) (o : Option (BitVec 32)) (hkt : (encodeKey t .varint).length = 1) : (encodeUint32Field t o).length ≤ 11 := by
    cases o with | none => simp [encodeUint32Field] | some v =>
      unfold encodeUint32Field encodeVarint; rw [List.length_append, hkt]; have := varintAux_len_le 10 (v.zeroExtend 64); omega
  unfold SignalMessage.new
  have hmac_len := List.length_take_le 8 (hmacWith F (keyToBytes32 macK)
    ((macIds sIk rIk).toList ++ serializeContent protoSignalCodec ver rk ctr pctr (aesCbcEncrypt aes256Enc k iv ptext) pqMsg addrs))
  dsimp only [computeMac, hmacSha256Trunc8]; rw [List.length_append]
  have hsc : (serializeContent protoSignalCodec ver rk ctr pctr (aesCbcEncrypt aes256Enc k iv ptext) pqMsg addrs).length ≤ ptext.length + 300 := by
    unfold serializeContent protoSignalCodec; dsimp only; rw [List.length_cons]; simp only [encode, List.length_append]
    have := hbf 1 (some rk.serialize) 33 (by decide) (by rintro _ ⟨rfl⟩; simp [PublicKey.serialize])
    have := huf 2 (some ctr) (by decide); have := huf 3 (some pctr) (by decide)
    have := hbf 4 (some (aesCbcEncrypt aes256Enc k iv ptext)) (ptext.length + 16) (by decide) (by rintro _ ⟨rfl⟩; exact hct_len)
    have := hbf 5 (if pqMsg.isEmpty then none else some pqMsg) 64 (by decide) (by intro v hv; cases pqMsg.isEmpty <;> simp_all)
    have := hbf 6 addrs 64 (by decide) haddr; omega
  omega

private theorem exec_otrFromSessionState (s : SessionState (List (BitVec 8))) :
    Mut.exec OutgoingTripleRatchet.fromSessionState s = match s.senderChain with
      | none => (.error (.invalidSessionStructure .missingSenderChain), s)
      | some sc =>
        if 256 ≤ s.version.toNat then (.error (.invalidSessionStructure .versionTooLarge), { s with pqRatchetState := [] })
        else match s.remoteIdentity with
          | none => (.error (.invalidSessionStructure .missingRemoteIdentity), { s with pqRatchetState := [] })
          | some rem => (.ok ⟨sc.ratchetKey, sc.chainKey, s.previousCounter, s.pqRatchetState,
              BitVec.ofNat 8 s.version.toNat, s.localIdentity, rem⟩, { s with pqRatchetState := [] }) := by
  rcases s with ⟨sv, lid, rid, rk, pc, _ | sc, rcs, ppk, pqs⟩; · rfl
  unfold OutgoingTripleRatchet.fromSessionState
  simp only [mut_exec_bind, show (get : Mut (SessionState (List (BitVec 8))) _).exec _ = (.ok _, _) from rfl,
    show SessionState.takePqRatchetState.exec ⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, pqs⟩ = (.ok pqs, ⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, []⟩) from rfl]
  rw [show (⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, ([] : List (BitVec 8))⟩ : SessionState _).version =
      (⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, pqs⟩ : SessionState _).version from rfl]
  by_cases hv : 256 ≤ (⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, pqs⟩ : SessionState _).version.toNat <;> simp only [hv, ↓reduceIte]
  · rfl
  · rcases rid with _ | rem <;> rfl

private theorem applyOtrProto_pqSessionOf (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (hsc : g.session.senderChain.isSome) :
    applyOtrProto otr (.ofSession (pqSessionOf x g)) =
      .ofSession (pqSessionOf x { g with session := otr.applyToSessionState { g.session with pqRatchetState := [] } }) := by
  cases h : g.session.senderChain with
  | none => simp [h] at hsc
  | some _ => cases g.session.pendingPreKey <;> simp [applyOtrProto, applyOtrChain, ProtoSessionData.ofSession, pqSessionOf, OutgoingTripleRatchet.applyToSessionState, ProtoChainData.ofSenderChain, h]

theorem ratchetEnc_bridge {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (ptext : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (hpt : ptext.length ≤ stdinCapBytes) :
    let inp := pqSendInputs realPEParams st ptext r
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (partyAddressName st.party.other)
    let lName := bytesOfString (partyAddressName st.party)
    let evalRes := ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops entries ptext rName 1#8 lName 1#8 [] [] [] r.toList
    ratchetEncDom realCrypto.F realPqxdhPrims.K pops sops entries ptext rName 1#8 lName 1#8 [] [] [] r.toList ∧
    (∀ cm c1 c2 c3, evalRes = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
    (match pqSendModel realPEParams st ptext r.toList with
     | none => evalRes = .panic | some none => evalRes = .err
     | some (some (st', wire)) =>
       ∃ cm remIk x g',
         evalRes = .ok (cm, [], [(rName, remIk.publicKey.serialize)],
           [(addressTextBytes rName 1#8, encodeRecordUnderExtras (fun _ => x) g')]) ∧
         encodeSendWire cm = wire ∧ st' = { st with peerId := some remIk, session := some (x, g') } ∧
         (encodeRecordUnderExtras (fun _ => x) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
  intro inp entries rName lName evalRes
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hextra_d : ∀ d ∈ ([] : List String), d = bundleDir := fun _ h => nomatch h
  have hextra_f : BundleFilesFlatRaw [] := fun _ h => nomatch h
  have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := .send (partyAddress st.party.other)) (coins := r.toList) (stdin := ptext) hextra_d hextra_f
  have hload := evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom (cmd := .send (partyAddress st.party.other)) (coins := r.toList) (stdin := ptext) hextra_d hextra_f
  have hpeer := (storesEval_pqInputs hdom (cmd := .send (partyAddress st.party.other)) (coins := r.toList) (stdin := ptext) hextra_d hextra_f).2.2.2.1
  have hp_len (Q : Party) : (bytesOfString (partyAddressName Q)).length ≤ 8180 := by cases Q <;> decide
  have hdom_enc : ratchetEncDom realCrypto.F realPqxdhPrims.K pops sops entries ptext rName 1#8 lName 1#8 [] [] [] r.toList := by
    refine ⟨hp_len _, hp_len _, serviceIdParse_partyAddressName _, serviceIdParse_partyAddressName _,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 st.party.other [] (fun _ h => nomatch h),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 st.party.other [] (fun _ h => nomatch h),
      by decide, by decide, fun bs hg hne => by
        dsimp only [entries, inp, rName, pqSendInputs] at hg
        exact sessDeserBounded_pqInputs (cmd := .send (partyAddress st.party.other))
          (coins := r.toList) (stdin := ptext) hlaws hdom hextra_d hextra_f hg hne, ?_⟩
    intro prev curr hls; dsimp only [entries, inp, rName, pqSendInputs] at hls; rw [hload] at hls
    cases hs : st.session with
    | none => simp [hs] at hls
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls
      rcases hls with ⟨rfl, rfl⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      have hb := reachPq_session_clone_bounds hR hsess; have hparts := sessionDataParts_reachPq hR hsess
      refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
      refine ⟨by omega, fun p hp0 => ?_, fun otr hotr => ⟨hb.2.2.2.2.2.2.1, ?_, ?_⟩, ?_⟩
      · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hp0; split_ifs at hp0
        · injection hp0 with hp0'; subst hp0'; dsimp only [ LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]; rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
        · cases hp0
      · rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPq_senderChainClamped hR), exec_otrFromSessionState] at hotr
        obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain; cases scOpt <;> simp only [hsc] at hotr; · cases hotr
        by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr; · cases hotr
        obtain ⟨riOpt, hri⟩ := eq_self_ex g.session.remoteIdentity; cases riOpt <;> simp only [hri] at hotr; · cases hotr
        injection hotr with hotr'; rw [← hotr']; dsimp only; have : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; omega
      · intro serAddrs sm otr' henc
        have hotr_pqr : otr.pqrState = g₀.session.pqRatchetState := by
          rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPq_senderChainClamped hR), exec_otrFromSessionState] at hotr
          obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain; cases scOpt <;> simp only [hsc] at hotr; · cases hotr
          by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr; · cases hotr
          obtain ⟨riOpt, hri⟩ := eq_self_ex g.session.remoteIdentity; cases riOpt <;> simp only [hri] at hotr; · cases hotr
          injection hotr with hotr'; rw [← hotr', hsess]
        unfold otrEncryptPure at henc
        rcases hsp : (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) with _ | ⟨newPqr, pqKey, pqMsg⟩
        · rw [hsp] at henc; cases henc
        · rw [hsp] at henc; dsimp only at henc; injection henc with hp'; rcases Prod.mk.inj hp' with ⟨hsm_eq, hotr'_eq⟩
          have hnew_le : otr'.pqrState.length ≤ 286196 := by
            rw [← hotr'_eq]; exact topStateTight_length_le _ _ (topStateTight_send _ _ (hotr_pqr ▸ reachPq_topStateTight hR) hsp)
          have hser_sd := hlaws.sessSerBounded_of_bounded [] _ (by simp) (fun _ h => nomatch h)
            (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hnew_le))
          refine ⟨by rw [hlaws.otrSessionAfter_apply]; exact hser_sd, hser_sd, fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun haddr_le => ?_⟩
          have hsm_le : sm.serialized.length ≤ ptext.length + 512 := by
            rw [← hsm_eq]
            exact signalMessage_new_len_le (spqrV1Send_msg_len_le realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp) haddr_le
          unfold PksmNewBounded optKyberLen
          rw [hlaws.unackEval_ofSession hR hsess] at hun
          cases hpp : g.session.pendingPreKey <;> simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hun; · cases hun
          simp only [Option.some.injEq, Prod.mk.injEq] at hun; rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
          have hopt_le : (match kpkId, kyberCtOpt with | some id, some bs => 16 + bs.length | _, _ => 0) ≤ 1600 := by
            rw [← hkpk, ← hkyb]; cases hxk : x.kyber with
            | none => simp
            | some ky => dsimp only [Option.map]; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide
          cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
      · intro opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
        rw [hlaws.unackEval_ofSession hR hsess] at hun
        cases hpp : g.session.pendingPreKey <;> simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hun; · cases hun
        simp only [Option.some.injEq, Prod.mk.injEq] at hun
        rcases hun with ⟨_, _, htv, hnsec, _, hkyb, _⟩
        rw [← htv, hb.2.2.2.2.2.2.2.2.2.1, ← hnsec]; refine ⟨by decide, by decide, by decide, fun bs hbs => ?_⟩
        rw [← hkyb] at hbs; cases hxk : x.kyber <;> simp only [hxk, Option.map, Option.some.injEq] at hbs; · cases hbs
        subst hbs; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hxk]; decide
  refine ⟨hdom_enc, ?_⟩
  dsimp only [evalRes, entries, inp, rName, lName, pqSendInputs]; unfold ratchetEncEval; rw [hload]
  cases hs : st.session with
  | none => exact ⟨nofun, by simp [pqSendModel, hs]⟩
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only [Option.map]
    obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
    have hb := reachPq_session_clone_bounds hR hsess; have inv := reachPq_invCli hR
    obtain ⟨remIk0, hrem0⟩ := inv.remoteIdentity_some; rw [hsess] at hrem0
    have hrem_ne : (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic.isEmpty = false := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]; rfl
    have hrem_dec : decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic = .ok remIk0 := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]; exact decodeIdentityKey_serialize remIk0
    rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPq_senderChainClamped hR)]
    rcases hotr : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨e_otr | otr, taken⟩
    · unfold pqSendModel; rw [hs]; dsimp only; unfold SessionState.messageEncrypt; rw [show realPEParams.C = realCrypto from rfl, hotr]; dsimp only
      have he_np : e_otr ≠ .panic := by
        rw [exec_otrFromSessionState] at hotr
        obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain; cases scOpt <;> simp only [hsc] at hotr; · simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide
        by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr; · simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide
        obtain ⟨riOpt, hri⟩ := eq_self_ex g.session.remoteIdentity; cases riOpt <;> simp only [hri] at hotr <;> [ (simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide); cases hotr]
      exact ⟨nofun, by cases e_otr <;> first | rfl | exact absurd rfl he_np⟩
    · dsimp only; simp only [hrem_ne, hrem_dec, Bool.false_eq_true, ↓reduceIte, Except.map, hlaws.unackEval_ofSession hR hsess]
      have hotr_facts : ∃ sc, g.session.senderChain = some sc ∧ otr.senderRatchetKey = sc.ratchetKey ∧
          otr.previousCounter = g.session.previousCounter ∧ otr.pqrState = g.session.pqRatchetState ∧
          otr.remoteIdentityKey = remIk0 ∧ otr.localIdentityKey = g.session.localIdentity ∧
          otr.sessionVersion = BitVec.ofNat 8 g.session.version.toNat ∧ taken = { g.session with pqRatchetState := [] } := by
        rw [exec_otrFromSessionState] at hotr
        obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain
        cases scOpt <;> simp only [hsc] at hotr; · cases hotr
        rename_i sc; by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr; · cases hotr
        rw [hrem0] at hotr; injection hotr with h1 h2; injection h1 with h1'; subst h1' h2
        exact ⟨sc, hsc, rfl, rfl, rfl, rfl, rfl, rfl, by rcases g with ⟨_, ⟨_, _, _, _, _, _, _, _, _⟩, _, _⟩; simp_all⟩
      rcases hotr_facts with ⟨sc0, hsc0, _hrk_otr, _hpc_otr, hpqr_eq, _hrem_otr, hloc_otr, hver_otr, htaken⟩
      have h64 : 64 ≤ r.toList.length := by simp [List.Vector.toList_length]
      have hpad_pan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
          otr.pqrState (coinsTapePad r.toList) = (pqxdhSpqrSession realPEParams).sendPanics otr.pqrState r.toList := by
        rw [sendPanicsB_eq_sendPanicsPureB]; change sendPanicsPureB _ _ _ _ = sendPanicsPureB _ _ _ _
        unfold sendPanicsPureB; rw [send_fst_coinsTapePad_64 _ _ _ _ h64]; rfl
      have hpad_send : (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) =
          (pqxdhSpqrSession realPEParams).send otr.pqrState r.toList := by
        change (toSpqrModel _ _).send _ _ = (toSpqrModel _ _).send _ _; unfold toSpqrModel; dsimp only; rw [send_fst_coinsTapePad_64 _ _ _ _ h64]; rfl
      have haddr_len : ∀ a, (pqxdhSessionParams realPEParams).sendAddrs g.party = some a → a.length ≤ 64 := by
        intro a ha; rw [← serializeAddrs_send_party realPEParams g.party] at ha; unfold serializeProtocolAddresses at ha
        rcases h1 : serviceIdParse uuidTryParse (bytesOfString (partyAddressName g.party)) with _ | s <;>
          rcases h2 : serviceIdParse uuidTryParse (bytesOfString (partyAddressName g.party.other)) with _ | r <;>
          simp [h1, h2, Option.bind] at ha
        subst ha; simp [addrBytes]
      have hcore (addrs : Option (List (BitVec 8)))
          (haddrs : addrs = g.session.encryptAddresses ((pqxdhSessionParams realPEParams).sendAddrs g.party))
          (haddrs_le : ∀ a, addrs = some a → a.length ≤ 64) (mkCm : SignalMessage → CiphertextMessageVal)
          (hcm_len : ∀ sm, sm.serialized.length ≤ ptext.length + 512 → cmSerializedLen (mkCm sm) ≤ ptext.length + 65536)
          (hwire : ∀ sm, encodeSendWire (mkCm sm) =
            if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session sm else wireWhisper :: sm.serialized) :
          let brRes :=
            if (otr.senderChainKey.index == BitVec.allOnes 32 ||
                sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList)) = true
            then HrmEval.panic
            else match otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs (coinsTapePad r.toList) with
              | .error _ => .err
              | .ok (sm, otr') => ratchetEncFinish sops entries rName 1#8 [] [] [] [] (.ofSession (pqSessionOf x g)) (mkCm sm) remIk0 otr'
          let encExec := Mut.exec (OutgoingTripleRatchet.encrypt realCrypto protoSignalCodec
            (pqxdhSpqrSession realPEParams) ptext
            (g.session.encryptAddresses ((pqxdhSessionParams realPEParams).sendAddrs g.party)) r.toList) otr
          (∀ cm c1 c2 c3, brRes = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
          (match encExec.1 with
           | .error e => (e = .panic → brRes = .panic) ∧ (e ≠ .panic → brRes = .err)
           | .ok msg =>
             if !st.trusts remIk0 then brRes = .err
             else ∃ cm, brRes = .ok (cm, [], [(rName, remIk0.publicKey.serialize)],
                 [(addressTextBytes rName 1#8, encodeRecordUnderExtras (fun _ => x) { g with session := encExec.2.applyToSessionState taken })]) ∧
               encodeSendWire cm = (if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session msg else wireWhisper :: msg.serialized) ∧
               (encodeRecordUnderExtras (fun _ => x) { g with session := encExec.2.applyToSessionState taken }).length ≤ FS_SAFE_MAX_FILESIZE) := by
        intro brRes encExec; dsimp only [brRes, encExec]; rw [hpad_pan]
        cases hsp_pan : (pqxdhSpqrSession realPEParams).sendPanics otr.pqrState r.toList with
        | true =>
          simp only [Bool.or_true, ↓reduceIte]; unfold OutgoingTripleRatchet.encrypt; rw [mut_exec_bind]
          have hg_o : Mut.exec (get : Mut (OutgoingTripleRatchet _) _) otr = (.ok otr, otr) := rfl
          rw [hg_o]; dsimp only; rw [hsp_pan]; simp only [↓reduceIte]
          change _ ∧ _
          exact ⟨(fun _ _ _ _ h => by cases h), ⟨fun _ => by trivial, fun h => absurd rfl h⟩⟩
        | false =>
          have hsome : ((pqxdhSpqrSession realPEParams).send otr.pqrState r.toList).isSome = true := by
            rw [hpqr_eq, ← hsess]; exact reachPq_spqr_send_some_or_panic hR h64 (by rw [hsess, ← hpqr_eq]; exact hsp_pan)
          obtain ⟨⟨newPqr, pqrKey, pqrMsg⟩, hsp_ok⟩ := Option.isSome_iff_exists.mp hsome
          cases hidx : (otr.senderChainKey.index == BitVec.allOnes 32) with
          | true =>
            simp only [Bool.true_or, ↓reduceIte]; unfold OutgoingTripleRatchet.encrypt ChainKey.nextChainKey; rw [mut_exec_bind]
            have hg_o : Mut.exec (get : Mut (OutgoingTripleRatchet _) _) otr = (.ok otr, otr) := rfl
            rw [hg_o]; dsimp only; rw [hsp_pan]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hsp_ok]; dsimp only; simp only [eq_of_beq hidx, ↓reduceIte, mut_exec_bind, mut_exec_liftE]
            exact ⟨(fun _ _ _ _ h => by cases h), ⟨fun _ => by trivial, fun h => absurd rfl h⟩⟩
          | false =>
            simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            have hpure_eq : otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs (coinsTapePad r.toList) =
                otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs r.toList := by unfold otrEncryptPure; rw [hpad_send]; rfl
            rw [hpure_eq]
            have hmod_eq := otrEncryptPure_eq_model (C := realCrypto) (K := realPqxdhPrims.K)
              (spqr := pqxdhSpqrSession realPEParams) (otr := otr) (ptext := ptext)
              (serializedAddrs := addrs) (paddedTape := r.toList) rfl rfl rfl
              (by rw [sendPanicsB_eq_sendPanicsPureB]; exact hsp_pan) (ne_of_beq_false hidx)
            rw [← haddrs, hmod_eq]; unfold otrEncryptPure SpqrSendExtDeps.otrEncryptPure
            have hsp_v1 : (spqrV1 realCrypto.F realPqxdhPrims.K).send = (pqxdhSpqrSession realPEParams).send := rfl
            rw [hsp_v1, hsp_ok]; dsimp only
            have hsm_len := signalMessage_new_len_le (F := realCrypto.F)
              (ver := otr.sessionVersion) (macK := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).macKey)
              (addrs := addrs) (rk := otr.senderRatchetKey.publicKey) (ctr := otr.senderChainKey.index)
              (pctr := otr.previousCounter) (ptext := ptext) (pqMsg := pqrMsg) (sIk := otr.localIdentityKey) (rIk := otr.remoteIdentityKey)
              (k := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).cipherKey)
              (iv := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).iv)
              (spqrV1Send_msg_len_le realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp_ok) haddrs_le
            unfold ratchetEncFinish; dsimp only [entries, inp, rName, pqSendInputs]; rw [hpeer]; dsimp only
            set otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
              { otr with senderChainKey := ⟨bytesToKey32 (chainHmac realCrypto.F otr.senderChainKey.key chainKeySeed), otr.senderChainKey.index + 1⟩, pqrState := newPqr }
            set s' := otr'.applyToSessionState taken
            have hme_ex : ∃ sm0, SessionState.messageEncrypt realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams) ((pqxdhSessionParams realPEParams).sendAddrs g.party) ptext r.toList g.session = (.ok sm0, s') := by
              unfold SessionState.messageEncrypt; rw [hotr]; dsimp only; rw [← haddrs, hmod_eq]; unfold SpqrSendExtDeps.otrEncryptPure; rw [hsp_v1, hsp_ok]; exact ⟨_, rfl⟩
            rcases hme_ex with ⟨_, hme_ok⟩; obtain ⟨g₀', hR', hsess'⟩ := reachPq_of_messageEncrypt hR hp_party hsess hme_ok
            have happly : applyOtrProto otr' (.ofSession (pqSessionOf x g)) = .ofSession (pqSessionOf x { g with session := s' }) := by
              dsimp only [s']; rw [htaken]; exact applyOtrProto_pqSessionOf otr' x g (by simp [hsc0])
            have hrec_le := reachPq_encodeRecord_le_1209331_of_eq (g := { g with session := s' }) hR' hsess'
            rcases hpid : st.peerId with _ | known
            · have htr_t : st.trusts remIk0 = true := by unfold PqParty.trusts; rw [hpid]
              rw [htr_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [happly, hlaws.sessEnc_curr hR' hsess']; dsimp only [dirUpsert]
              exact ⟨fun cm _ _ _ h => by injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcm_len _ hsm_len,
                ⟨_, rfl, hwire _, by unfold FS_SAFE_MAX_FILESIZE; omega⟩⟩
            · have htr_k : st.trusts remIk0 = (known == remIk0) := by unfold PqParty.trusts; rw [hpid]; rcases known with ⟨⟨_⟩⟩; rcases remIk0 with ⟨⟨_⟩⟩; simp [BEq.beq]
              rw [htr_k]; obtain ⟨kn, hkn⟩ := eq_self_ex (known == remIk0); cases kn <;> simp only [hkn]
              · simp only [Bool.not_false, ↓reduceIte]; exact ⟨(fun _ _ _ _ h => by cases h), by trivial⟩
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [happly, hlaws.sessEnc_curr hR' hsess']; dsimp only [dirUpsert]
                exact ⟨fun cm _ _ _ h => by injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcm_len _ hsm_len,
                  ⟨_, rfl, hwire _, by unfold FS_SAFE_MAX_FILESIZE; omega⟩⟩
      let encExec := Mut.exec (OutgoingTripleRatchet.encrypt realCrypto protoSignalCodec
        (pqxdhSpqrSession realPEParams) ptext (g.session.encryptAddresses ((pqxdhSessionParams realPEParams).sendAddrs g.party)) r.toList) otr
      have hclose (brGoal brRes : HrmEval (CiphertextMessageVal × HrmSpecs.DirChanges × HrmSpecs.DirChanges × HrmSpecs.DirChanges))
          (heq_br : brGoal = brRes)
          (h : (∀ cm c1 c2 c3, brRes = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
            (match encExec.1 with
             | .error e => (e = .panic → brRes = .panic) ∧ (e ≠ .panic → brRes = .err)
             | .ok msg => if !st.trusts remIk0 then brRes = .err
               else ∃ cm, brRes = .ok (cm, [], [(bytesOfString (partyAddressName st.party.other), remIk0.publicKey.serialize)],
                   [(addressTextBytes (bytesOfString (partyAddressName st.party.other)) 1#8,
                     encodeRecordUnderExtras (fun _ => x) { g with session := encExec.2.applyToSessionState taken })]) ∧
                 encodeSendWire cm = (if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session msg else wireWhisper :: msg.serialized) ∧
                 (encodeRecordUnderExtras (fun _ => x) { g with session := encExec.2.applyToSessionState taken }).length ≤ FS_SAFE_MAX_FILESIZE)) :
          (∀ cm c1 c2 c3, brGoal = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
          (match pqSendModel realPEParams st ptext r.toList with
           | none => brGoal = .panic | some none => brGoal = .err
           | some (some (st', wire)) =>
             ∃ cm remIk x1 g', brGoal = .ok (cm, [], [(bytesOfString (partyAddressName st.party.other), remIk.publicKey.serialize)],
                 [(addressTextBytes (bytesOfString (partyAddressName st.party.other)) 1#8, encodeRecordUnderExtras (fun _ => x1) g')]) ∧
               encodeSendWire cm = wire ∧ st' = { st with peerId := some remIk, session := some (x1, g') } ∧
               (encodeRecordUnderExtras (fun _ => x1) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
        subst heq_br; rcases h with ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        unfold pqSendModel; rw [hs]; dsimp only; unfold SessionState.messageEncrypt; rw [show realPEParams.C = realCrypto from rfl, hotr]; dsimp only [encExec] at h2 ⊢
        rcases henc : Mut.exec (OutgoingTripleRatchet.encrypt realCrypto protoSignalCodec
          (pqxdhSpqrSession realPEParams) ptext (g.session.encryptAddresses ((pqxdhSessionParams realPEParams).sendAddrs g.party)) r.toList) otr with ⟨e | msg, otr1⟩
        · rw [henc] at h2; dsimp only at h2 ⊢; cases e <;> first | exact h2.1 rfl | exact h2.2 nofun
        · rw [henc] at h2; dsimp only at h2 ⊢; rw [hrem0]; dsimp only
          cases htr_b : st.trusts remIk0 <;> simp only [htr_b, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          · exact h2
          · obtain ⟨cm, hok, hw, hle⟩ := h2; exact ⟨cm, remIk0, x, _, hok, hw, rfl, hle⟩
      by_cases hpend : g.session.pendingPreKey = true
      · simp only [hpend, ↓reduceIte, hb.2.2.2.2.2.2.2.2.2.1, show ((0#64 + 2592000#64 : BitVec 64).slt 0#64) = false by decide, Bool.false_eq_true]
        let kybPay : Option KyberPayload := x.kyber.map fun (k : PendingKyberPreKey) => ⟨k.preKeyId, k.ciphertext⟩
        have hpksm_new (sm : SignalMessage) : pops.pksmBuild otr.sessionVersion (ProtoSessionData.ofSession (pqSessionOf x g)).localRegistrationId
            x.pending.preKeyId x.pending.signedPreKeyId kybPay x.pending.baseKey otr.localIdentityKey sm =
          .ok (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
            kybPay x.pending.baseKey g.session.localIdentity sm) := by rw [hlaws.pksmBuild_eq, hver_otr, hloc_otr]; rfl
        have hpksm_len (sm : SignalMessage) (hsm_le : sm.serialized.length ≤ ptext.length + 512) :
            (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
              kybPay x.pending.baseKey g.session.localIdentity sm).serialized.length ≤ ptext.length + 65536 := by
          unfold PreKeySignalMessage.new ProtoPreKeySignalMessage.encode IdentityKey.serialize; dsimp only; simp only [List.length_cons, List.length_append]
          have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) : (uint32Field t o).length ≤ 11 := by
            cases o with | none => simp [uint32Field] | some v =>
              unfold uint32Field; rw [List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
              have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat); unfold encodeVarint; omega
          have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (pk : PublicKey) : (bytesField t (some pk.serialize)).length ≤ 45 := by
            unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one ht, show pk.serialize.length = 33 by simp [PublicKey.serialize], prostVarint_len_one (by omega)]; omega
          have hf4 : (bytesField 4 (some sm.serialized)).length ≤ sm.serialized.length + 11 := by
            unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by omega)]
            have := varintAux_len_le 10 (BitVec.ofNat 64 sm.serialized.length); unfold encodeVarint; omega
          have hf78 : (uint32Field 7 (kybPay.map (·.preKeyId))).length + (bytesField 8 (kybPay.map (·.ciphertext))).length ≤ 1600 := by
            dsimp only [kybPay]; cases hxk : x.kyber with | none => simp [uint32Field, bytesField] | some ky =>
              dsimp only [Option.map]; have := hu 7 (by omega) (some ky.preKeyId); unfold bytesField
              rw [List.length_append, List.length_append, prostKey_len_one (by omega), hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk, prostVarint_eq_encodeVarint (by decide), show (encodeVarint (BitVec.ofNat 64 1569)).length = 2 from rfl]; omega
          have hu1 := hu 1 (by omega) x.pending.preKeyId; have hb2 := hb33 2 (by omega) x.pending.baseKey; have hb3 := hb33 3 (by omega) g.session.localIdentity.publicKey
          have hu5 := hu 5 (by omega) (some x.localRegistrationId); have hu6 := hu 6 (by omega) (some x.pending.signedPreKeyId); omega
        have hstep := hcore ((pqxdhSessionParams realPEParams).sendAddrs g.party) (by unfold SessionState.encryptAddresses; simp [hpend]) haddr_len
          (fun sm => .preKey (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId kybPay x.pending.baseKey g.session.localIdentity sm) ((pqxdhSessionParams realPEParams).sendAddrs g.party))
          hpksm_len (fun sm => by simp [hpend]; rfl)
        dsimp only [entries, inp, rName, pqSendInputs] at hstep
        rw [serializeAddrs_send_party realPEParams st.party, show (pqxdhSessionParams realPEParams).sendAddrs st.party = (pqxdhSessionParams realPEParams).sendAddrs g.party by rw [hg_party]]
        refine hclose _ _ ?_ hstep
        cases (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList)) with
        | true => rfl | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; unfold otrEncryptPure
          cases (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) with
          | none => rfl | some res => rcases res with ⟨_, _, _⟩; dsimp only [kybPay] at hpksm_new ⊢
                                      cases hxk : x.kyber <;> (dsimp only [Option.map]; simp only [hxk, Option.map] at hpksm_new; rw [hpksm_new])
      · simp only [Bool.eq_false_iff.mpr hpend, Bool.false_eq_true, ↓reduceIte]
        have hstep := hcore none (by unfold SessionState.encryptAddresses; simp [hpend]) (fun _ h => nomatch h) (fun sm => .signal sm none)
          (fun sm hle => by dsimp only [cmSerializedLen]; omega) (fun sm => by simp [hpend]; rfl)
        dsimp only [entries, inp, rName, pqSendInputs] at hstep
        refine hclose _ _ ?_ hstep
        cases (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList)) with
        | true => rfl | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext none (coinsTapePad r.toList) with | error _ => rfl | ok res => rcases res with ⟨_, _⟩; rfl

theorem ratchetDecSignal_bridge {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {sm : SignalMessage} (rc : BitVec 256)
    (hbody : body.length ≤ stdinCapBytes) (htf : SignalMessage.tryFrom protoSignalCodec body = .ok sm) :
    let inp := pqRecvInputs realPEParams st (wireWhisper :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (partyAddressName st.party.other)
    let lName := bytesOfString (partyAddressName st.party)
    let evalRes := ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops entries sm rName 1#8 lName 1#8 [] [] [] (keyToBytes32 rc)
    ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops entries sm rName 1#8 lName 1#8 [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvWhisperModel realPEParams st body rc with
     | none => evalRes = .panic | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ remIk x g', evalRes = .ok (pt, [], [(rName, remIk.publicKey.serialize)],
           [(addressTextBytes rName 1#8, encodeRecordUnderExtras (fun _ => x) g')]) ∧
         st' = { st with peerId := some remIk, session := some (x, g') } ∧
         (encodeRecordUnderExtras (fun _ => x) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
  intro inp entries rName lName evalRes
  have hextra_d : ∀ d ∈ ([] : List String), d = bundleDir := fun _ h => nomatch h
  have hextra_f : BundleFilesFlatRaw [] := fun _ h => nomatch h
  obtain ⟨hser, hser9, hct_le, hpq_le⟩ := signalMessage_tryFrom_bounds htf; have hcap_val : stdinCapBytes = 1048576 := rfl
  have hdvr := dirValidRead_pqInputs (W := realPEParams) (st := st) (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hextra_d hextra_f
  have hload := evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hextra_d hextra_f
  have hpeer := (storesEval_pqInputs hdom (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hextra_d hextra_f).2.2.2.1
  have hp_len (Q : Party) : (bytesOfString (partyAddressName Q)).length ≤ 8180 := by cases Q <;> decide
  have hdom_dec : ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops entries sm rName 1#8 lName 1#8 [] [] [] (keyToBytes32 rc) := by
    refine ⟨hp_len _, hp_len _, serviceIdParse_partyAddressName _, serviceIdParse_partyAddressName _,
      by omega, by rw [hser]; omega, by omega, by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 st.party.other [] (fun _ h => nomatch h),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 st.party.other [] (fun _ h => nomatch h),
      by decide, by decide, fun bs hg hne => by
        dsimp only [entries, inp, rName, pqRecvInputs] at hg
        exact sessDeserBounded_pqInputs (cmd := .recv (partyAddress st.party.other))
          (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hlaws hdom hextra_d hextra_f hg hne, ?_⟩
    intro prev curr hls; dsimp only [entries, inp, rName, pqRecvInputs] at hls; rw [hload] at hls
    cases hs : st.session with
    | none => simp [hs] at hls
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls
      rcases hls with ⟨rfl, rfl⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      have hb := reachPq_session_clone_bounds hR hsess; have inv := reachPq_invCli hR
      have htr_seed : ∀ selfS tr, pops.trExtract (.ofSession (pqSessionOf x g)) selfS = .ok tr →
          RcsSeedInv tr.ratchet.receiverChains ∧ LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
        obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hlaws.trExtract_ok x g selfS tr htr
        exact ⟨⟨hrcs_tr ▸ hsess ▸ inv.receiverChains_len, fun rc_c hrc_c => by
          rw [hrcs_tr, ← hsess] at hrc_c; exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
          hpqr_tr ▸ hsess ▸ reachPq_topStateTight hR⟩
      refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
      refine ⟨hb.1, hb.2.1, hb.2.2.1, fun pt sd'' rik hev => hlaws.sessSerBounded_of_bounded [] sd'' (by simp)
        (fun _ h => nomatch h) (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt (sessionDataParts_reachPq hR hsess) htr_seed hev)),
        fun selfS tr htr => ?_⟩
      obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr htr
      have _ : tr.ratchet.receiverChains.length ≤ 5 := hrcs_tr ▸ hsess ▸ inv.receiverChains_len
      have hok_tr : CryptoVerification.SessionModel.ChainsOk tr.ratchet := chainsOk_of_rcsSeedInv (htr_seed selfS tr htr).1
      refine ⟨hb.2.2.2.2.2.2.1, by dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem_tr]; exact decodeIdentityKey_serialize _,
        ⟨g.session.receiverChains, rfl⟩, hok_tr,
        fun hself => hmfj (by
          rw [hself]; unfold ratchetIsSelfSend
          cases decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).localIdentityPublic
          · rfl
          · split_ifs
            · rfl
            · cases decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic
              · rfl
              · exact isSameAccountBool_party_other st.party _ _),
        fun rs1 ck hst => (chainsOk_of_ratEvalDhRatchetStep hok_tr hst).2,
        by have h286 : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hpqr_tr]; omega,
        hlaws.trPqrValid_topStateTight _ (htr_seed selfS tr htr).2,
        by omega,
        fun rc_ch hrc_ch mkg hmkg => by rw [hrcs_tr, ← hsess] at hrc_ch; have := (inv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
        fun _ => by simp [keyToBytes32]⟩
  refine ⟨hdom_dec, ?_⟩
  dsimp only [evalRes, entries, inp, rName, lName, pqRecvInputs]; unfold ratchetDecSignalEval pqRecvWhisperModel; rw [hload, htf]
  cases hs : st.session with
  | none => rfl
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only [Option.map]
    obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
    have inv := reachPq_invCli hR; obtain ⟨remIk0, hrem0⟩ := inv.remoteIdentity_some; rw [hsess] at hrem0
    unfold pqxdhSessionDecryptModel
    have hsv_eq : g.session.sessionVersion = 4#32 := hsess ▸ inv.sessionVersion_eq
    have hsd_sv : (ProtoSessionData.ofSession (pqSessionOf x g)).sessionVersion = g.session.sessionVersion := rfl; rw [hsd_sv]
    by_cases hver : (if g.session.sessionVersion == 0#32 then 2#32 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32
    · have hbne_f : ((if (g.session.sessionVersion == 0#32) = true then 2#32 else g.session.sessionVersion) != sm.messageVersion.zeroExtend 32) = false := by rw [bne_eq_false_iff_eq]; exact hver
      simp only [hbne_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨htd1, htd2⟩ := evalTryDecrypt_eq_tryDecryptFromRecord hlaws x g (hsess ▸ reachPq_senderChainClamped hR) hrem0 sm .whisper rc hver
      have htd_w := htd2 rfl; rw [hg_party] at htd_w; rw [htd_w, show realPEParams.C = realCrypto from rfl]
      obtain ⟨modPair, hmod⟩ := eq_self_ex (SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams) ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm .whisper rc g.session)
      rcases modPair with ⟨e_td | pt, s'⟩
      · rw [hmod] at htd1 ⊢; cases e_td <;> (dsimp only at htd1 ⊢; rw [hg_party] at htd1; rw [htd1])
      · rw [hmod] at htd1 ⊢; dsimp only at htd1 ⊢; rw [hg_party] at htd1; rw [htd1]; dsimp only
        have hs'_rem : s'.remoteIdentity = some remIk0 := by
          unfold SessionState.tryDecryptFromRecord SessionState.tryDecryptWithState at hmod
          split_ifs at hmod; · cases hmod
          rcases htr0 : Mut.exec TripleRatchet.fromSessionState g.session with ⟨_ | tr, s_tk⟩
          · simp [mut_exec_bind, htr0] at hmod
          · simp only [mut_exec_bind, htr0] at hmod
            obtain ⟨decPair, hdecP⟩ := eq_self_ex (Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm .whisper rc) tr)
            rcases decPair with ⟨_ | _, _⟩ <;> rw [hdecP] at hmod
            · simp [mut_exec_liftE] at hmod
            · simp only [mut_exec_liftE] at hmod; injection hmod with _ hs_eq
              rw [exec_trFromSessionState, hrem0] at htr0; injection htr0 with _ hst; rw [← hs_eq, ← hst]; rfl
        rw [hs'_rem]; dsimp only [entries, inp, rName, pqRecvInputs]; rw [hpeer]; dsimp only
        obtain ⟨g₀', hR', hsess'⟩ := reachPq_of_tryDecrypt hR hp_party hsess htf hmod
        have hrec_le := reachPq_encodeRecord_le_1209331_of_eq (g := { g with session := s' }) hR' hsess'
        rcases hpid : st.peerId with _ | known
        · have htr_t : st.trusts remIk0 = true := by unfold PqParty.trusts; rw [hpid]
          rw [htr_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hlaws.sessEnc_curr (g := { party := st.party, session := s', epoch := g.epoch, chainEpochs := g.chainEpochs }) hR' hsess']; dsimp only [dirUpsert]
          exact ⟨remIk0, x, _, rfl, by simp [hg_party], by dsimp only [encodeRecordUnderExtras] at hrec_le ⊢; unfold FS_SAFE_MAX_FILESIZE; omega⟩
        · have htr_k : st.trusts remIk0 = (known == remIk0) := by unfold PqParty.trusts; rw [hpid]; rcases known with ⟨⟨_⟩⟩; rcases remIk0 with ⟨⟨_⟩⟩; simp [BEq.beq]
          rw [htr_k]; obtain ⟨kn, hkn⟩ := eq_self_ex (known == remIk0); cases kn <;> simp only [hkn]
          · rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hlaws.sessEnc_curr (g := { party := st.party, session := s', epoch := g.epoch, chainEpochs := g.chainEpochs }) hR' hsess']; dsimp only [dirUpsert]
            exact ⟨remIk0, x, _, rfl, by simp [hg_party], by dsimp only [encodeRecordUnderExtras] at hrec_le ⊢; unfold FS_SAFE_MAX_FILESIZE; omega⟩
    · have hbne_t : ((if (g.session.sessionVersion == 0#32) = true then 2#32 else g.session.sessionVersion) != sm.messageVersion.zeroExtend 32) = true := by rw [bne_iff_ne]; exact hver
      simp only [hbne_t, ↓reduceIte]
      have hver_ne : g.session.version.toNat ≠ sm.messageVersion.toNat := by
        intro heq; apply hver; unfold SessionState.version at heq; rw [hsv_eq] at heq ⊢
        simp only [↓reduceIte, show ¬ ((4#32 : BitVec 32) = 0) by decide] at heq ⊢
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := sm.messageVersion.isLt; omega)]; exact heq)
      unfold SessionState.tryDecryptFromRecord; simp [hver_ne]

/-! ## 3. Address-Parametric `SenderChainClamped` Preservation (`reachPqFor_senderChainClamped`) -/

private theorem mut_exec_pure_cl {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
private theorem mut_exec_throw_cl {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
private theorem mut_exec_get_cl {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
private theorem mut_exec_set_cl {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl
private theorem mut_exec_modify_cl {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ Unit) s = (.ok (), f s) := rfl
private theorem mut_exec_modifyGet_cl {σ α : Type} (f : σ → α × σ) (s : σ) :
    Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl

private theorem mut_bind_preserves {σ α β : Type} (P : σ → Prop)
    (m : Mut σ α) (f : α → Mut σ β) (s : σ)
    (hm : P (Mut.exec m s).2) (hf : ∀ a s1, P s1 → P (Mut.exec (f a) s1).2) :
    P (Mut.exec (m >>= f) s).2 := by
  rw [mut_exec_bind]; cases h : Mut.exec m s with
  | mk r s' => rw [h] at hm; cases r with | error _ => exact hm | ok a => exact hf a s' hm

private theorem dhRatchetStep_clamped (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (hr : SenderChainClamped r.senderChain) :
    SenderChainClamped (Mut.exec (RatchetState.dhRatchetStep C their coins) r).2.senderChain := by
  unfold RatchetState.dhRatchetStep RatchetState.takeRootKey; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
  cases r.senderChain with
  | none => rw [mut_exec_throw_cl]; exact hr
  | some sc =>
    dsimp only; rw [mut_exec_bind, mut_exec_modifyGet_cl]; dsimp only; rw [mut_exec_bind, mut_exec_liftE]
    cases rootCreateChain C r.rootKey their sc.ratchetKey.privateKey with
    | error _ => exact hr
    | ok p1 =>
      dsimp only; rw [mut_exec_bind, mut_exec_liftE]
      cases rootCreateChain C p1.1 their (KeyPair.generate C coins).privateKey with
      | error _ => exact hr
      | ok _ =>
        dsimp only; rw [mut_exec_bind, mut_exec_modify_cl]; dsimp only; rw [mut_exec_pure_cl]
        intro sc' hsc'; injection hsc' with h_eq; subst h_eq; exact privateKeyClamped_keyPairGenerate C coins

private theorem ensureReceiverChain_clamped (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (hr : SenderChainClamped r.senderChain) :
    SenderChainClamped (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2.senderChain := by
  unfold RatchetState.ensureReceiverChain; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
  rw [mut_exec_bind, mut_exec_liftE]; cases r.findReceiverChainKey their with
  | error _ => exact hr
  | ok opt => cases opt with
    | some _ => exact hr
    | none => exact dhRatchetStep_clamped C their coins r hr

private theorem takeSkippedKey_sc (their : PublicKey) (counter : BitVec 32) (r : RatchetState) :
    (Mut.exec (RatchetState.takeSkippedKey their counter) r).2.senderChain = r.senderChain := by
  unfold RatchetState.takeSkippedKey; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
  cases r.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only; cases r.receiverChains[idx]? with
    | none => rfl
    | some c =>
      dsimp only; cases c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
      | none => rfl
      | some pos =>
        dsimp only; cases c.messageKeys[pos]? with
        | none => rfl
        | some _ => dsimp only; rw [mut_exec_bind, mut_exec_set_cl]; rfl

private theorem storeSkippedKey_sc (their : PublicKey) (key : MessageKeyGenerator) (r : RatchetState) :
    (Mut.exec (RatchetState.storeSkippedKey their key) r).2.senderChain = r.senderChain := by
  unfold RatchetState.storeSkippedKey; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
  cases r.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only; cases r.receiverChains[idx]? with | none => rfl | some _ => dsimp only; rw [mut_exec_set_cl]

private theorem advanceChain_sc (F : ShaCompress) (their : PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck : ChainKey) (r : RatchetState),
      (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.senderChain = r.senderChain
  | 0, _, _ => rfl
  | fuel + 1, ck, r => by
    unfold RatchetState.advanceChain; split_ifs
    · refine mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r
        (storeSkippedKey_sc their _ r) (fun _ s1 hs1 => ?_)
      rw [mut_exec_bind, mut_exec_liftE]
      cases ck.nextChainKey F with
      | error _ => exact hs1
      | ok ck' => exact (advanceChain_sc F their counter fuel ck' s1).trans hs1
    · rfl

private theorem setReceiverChainKey_sc (their : PublicKey) (ck : ChainKey) (r : RatchetState) :
    (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2.senderChain = r.senderChain := by
  unfold RatchetState.setReceiverChainKey; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
  cases r.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only; cases r.receiverChains[idx]? with | none => rfl | some _ => dsimp only; rw [mut_exec_set_cl]

private theorem consumeMessageKey_sc (F : ShaCompress) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType) (r : RatchetState) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2.senderChain =
      r.senderChain := by
  unfold RatchetState.consumeMessageKey; dsimp only; split_ifs
  · refine mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r
      (takeSkippedKey_sc their counter r) (fun opt s1 hs1 => ?_)
    cases opt <;> exact hs1
  · rw [mut_exec_bind, mut_exec_get_cl]; dsimp only; split_ifs
    · rfl
    · refine mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r
        (advanceChain_sc F their counter _ ck r) (fun ck1 s1 hs1 => ?_)
      rw [mut_exec_bind, mut_exec_liftE]
      cases ck1.nextChainKey F with
      | error _ => exact hs1
      | ok ck2 =>
        dsimp only; rw [mut_exec_bind]
        cases hset : Mut.exec (RatchetState.setReceiverChainKey their ck2) s1 with
        | mk res s2 =>
          have hs2 : s2.senderChain = s1.senderChain := by
            have := setReceiverChainKey_sc their ck2 s1; rw [hset] at this; exact this
          cases res <;> exact hs2.trans hs1

private theorem onRatchet_snd_sc {PQ α : Type} (m : Mut RatchetState α) (t : TripleRatchet PQ) :
    (Mut.exec (TripleRatchet.onRatchet m) t).2.ratchet.senderChain =
      (Mut.exec m t.ratchet).2.senderChain := by
  unfold TripleRatchet.onRatchet zoom; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
  rw [mut_exec_bind, mut_exec_set_cl]; dsimp only; rw [mut_exec_liftE]

private theorem decrypt_clamped {PQ PQC : Type} (C : Crypto) (spqr : Spqr PQ PQC)
    (expected : Option (List (BitVec 8))) (m : SignalMessage) (msgType : MessageType) (coins : BitVec 256)
    (t : TripleRatchet PQ) (ht : SenderChainClamped t.ratchet.senderChain) :
    SenderChainClamped
      (Mut.exec (TripleRatchet.decrypt C spqr expected m msgType coins) t).2.ratchet.senderChain := by
  unfold TripleRatchet.decrypt; dsimp only
  refine mut_bind_preserves (fun s => SenderChainClamped s.ratchet.senderChain) _ _ t
    (by rw [onRatchet_snd_sc]; exact ensureReceiverChain_clamped C m.senderRatchetKey coins t.ratchet ht)
    (fun ck t1 ht1 => ?_)
  refine mut_bind_preserves (fun s => SenderChainClamped s.ratchet.senderChain) _ _ t1
    (by rw [onRatchet_snd_sc, consumeMessageKey_sc C.F m.senderRatchetKey ck m.counter msgType t1.ratchet]; exact ht1)
    (fun mkg t2 ht2 => ?_)
  rw [mut_exec_bind, mut_exec_get_cl]; dsimp only; split_ifs
  · rw [mut_exec_bind, mut_exec_throw_cl]; exact ht2
  · cases spqr.recv t2.pqrState m.pqRatchet with
    | error b => cases b <;> (dsimp only; rw [mut_exec_bind, mut_exec_throw_cl]; exact ht2)
    | ok pair =>
      dsimp only; rw [mut_exec_bind, mut_exec_pure_cl]; dsimp only; split_ifs
      · rw [mut_exec_bind, mut_exec_throw_cl]; exact ht2
      · cases aesCbcDecrypt C.D
            (mkg.generateKeys C.F pair.2).cipherKey (mkg.generateKeys C.F pair.2).iv m.ciphertext with
        | none => rw [mut_exec_throw_cl]; exact ht2
        | some _ => dsimp only; rw [mut_exec_bind, mut_exec_modify_cl]; exact ht2

private theorem tryDecryptFromRecord_clamped {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option (List (BitVec 8))) (m : SignalMessage)
    (msgType : MessageType) (coins : BitVec 256) (record : SessionState PQ)
    (hr : SenderChainClamped record.senderChain) :
    SenderChainClamped
      (SessionState.tryDecryptFromRecord C spqr expected m msgType coins record).2.senderChain := by
  unfold SessionState.tryDecryptFromRecord; split_ifs
  · exact hr
  · unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
      SessionState.takeRatchetState SessionState.takePqRatchetState
    rw [mut_exec_bind, mut_exec_bind, mut_exec_modifyGet_cl]; dsimp only
    rw [mut_exec_bind, mut_exec_modifyGet_cl]; dsimp only; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
    cases record.remoteIdentity with
    | none => rw [mut_exec_throw_cl]; exact hr
    | some rem =>
      rw [mut_exec_pure_cl]; dsimp only
      set t0 : TripleRatchet PQ := ⟨⟨record.rootKey, record.senderChain, record.receiverChains,
        record.previousCounter, CryptoGames.LibsignalSession.maxForwardJumps⟩,
        record.pqRatchetState, record.localIdentity, rem⟩
      have hcl := decrypt_clamped C spqr expected m msgType coins t0 hr
      cases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected m msgType coins) t0 with
      | mk rDec tFin =>
        rw [hdec] at hcl; cases rDec with
        | error _ => rw [mut_exec_bind, mut_exec_liftE]; exact hr
        | ok _ => rw [mut_exec_bind, mut_exec_liftE]; dsimp only; rw [mut_exec_bind, mut_exec_modify_cl]; exact hcl

private theorem messageEncrypt_clamped {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (codec : SignalMessageProtoCodec) (spqr : Spqr PQ PQC)
    (addrs : Option (List (BitVec 8))) (ptext : List (BitVec 8)) (coins : PQC) (record : SessionState PQ)
    (hr : SenderChainClamped record.senderChain) :
    SenderChainClamped
      (SessionState.messageEncrypt C codec spqr addrs ptext coins record).2.senderChain := by
  unfold SessionState.messageEncrypt OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
  rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
  cases hsc : record.senderChain with
  | none => rw [mut_exec_throw_cl]; exact hr
  | some sc =>
    dsimp only; rw [mut_exec_bind, mut_exec_modifyGet_cl]; dsimp only
    rw [mut_exec_bind, mut_exec_get_cl]; dsimp only; split_ifs
    · rw [mut_exec_bind, mut_exec_throw_cl]; exact hr
    · cases record.remoteIdentity with
      | none => rw [mut_exec_throw_cl]; exact hr
      | some rem =>
        rw [mut_exec_pure_cl]; dsimp only
        cases henc : Mut.exec (OutgoingTripleRatchet.encrypt C codec spqr ptext
            (record.encryptAddresses addrs) coins) _ with
        | mk rEnc oFin => cases rEnc with
          | error _ => exact hr
          | ok _ =>
            intro sc' hsc'
            simp only [OutgoingTripleRatchet.applyToSessionState, hsc, Option.map] at hsc'
            injection hsc' with h_eq; subst h_eq; exact hr sc hsc

/-- Every address-parametric reachable PQXDH session (`ReachablePqxdhSessionFor W aA aB me x g`)
has a clamped Curve25519 sender-chain private key (`SenderChainClamped g.session.senderChain`). -/
theorem reachPqFor_senderChainClamped
    {W : PEParams} {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    SenderChainClamped g.session.senderChain := by
  induction hR with
  | initiate X P me0 b t x0 g0 hinit =>
    unfold initiateState at hinit
    cases hik : SignalPqxdh.Model.initiateKeys (CryptoVerification.E2E.modelPrims X W)
          (CryptoVerification.E2E.initiateInput W me0 b t) with
    | none => simp [hik] at hinit
    | some pair =>
      rcases pair with ⟨dk, hdr⟩; simp only [hik] at hinit
      cases his : initializeInitiatorSession W.C (pqxdhSpqrSession W)
            ⟨(keyPairOf W.C me0.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
            (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
            (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
            (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
            (bytesToKey32 ((t.toList.drop 160).take 32)) with
      | error _ => simp [his] at hinit
      | ok st =>
        simp only [his, Option.some.injEq, Prod.mk.injEq] at hinit; rcases hinit with ⟨_, rfl⟩
        unfold initializeInitiatorSession at his; simp only [Bind.bind, Except.bind] at his
        cases hrc : rootCreateChain W.C
              (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey)) ⟨b.spkPub⟩
              (KeyPair.generate W.C
                (bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
        | error _ => simp [hrc] at his
        | ok _ =>
          simp only [hrc, Pure.pure, Except.pure, Except.ok.injEq] at his; subst his; intro sc hsc
          simp only [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
            Option.some.injEq] at hsc; subst hsc; exact privateKeyClamped_keyPairGenerate W.C _
  | recvPrekey X P me0 k m rc x0 g0 pt hrecv =>
    unfold recvPrekeyStateFor at hrecv
    cases hsm : SignalMessage.tryFrom protoSignalCodec m.inner with
    | error _ => simp [hsm] at hrecv
    | ok inner =>
      simp only [hsm] at hrecv; split_ifs at hrecv
      · simp at hrecv
      · cases hak : SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X W)
              (CryptoVerification.E2E.acceptInput W me0 k m) with
        | none => simp [hak] at hrecv
        | some dk =>
          simp only [hak] at hrecv
          set st0 := initializeRecipientSession (pqxdhSpqrSession W)
            ⟨(keyPairOf W.C me0.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩ (keyPairOf W.C k.spkPriv)
            (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
            (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
            (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
          have hcl0 : SenderChainClamped st0.senderChain := fun sc hsc => by
            simp only [st0, initializeRecipientSession, SessionState.setSenderChain,
              Option.some.injEq] at hsc; subst hsc; exact privateKeyClamped_keyPairOf W.C k.spkPriv
          have hcl1 := tryDecryptFromRecord_clamped W.C (pqxdhSpqrSession W)
            ((pqxdhSessionParamsFor W aA aB).expectedAddrs P) inner .preKey rc st0 hcl0
          cases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
                ((pqxdhSessionParamsFor W aA aB).expectedAddrs P) inner .preKey rc st0 with
          | mk res _ =>
            rw [hdec] at hcl1; cases res with
            | error e => cases e <;> simp [hdec] at hrecv
            | ok _ =>
              simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hrecv
              rcases hrecv with ⟨_, rfl, _⟩; exact hcl1
  | @send me0 x0 g0 m r _ _ ih =>
    unfold Params.send
    have hcl := messageEncrypt_clamped (pqxdhSessionParamsFor W aA aB).C
      (pqxdhSessionParamsFor W aA aB).codec (pqxdhSessionParamsFor W aA aB).spqr
      ((pqxdhSessionParamsFor W aA aB).sendAddrs g0.party) m r g0.session ih
    cases h : SessionState.messageEncrypt (pqxdhSessionParamsFor W aA aB).C
          (pqxdhSessionParamsFor W aA aB).codec (pqxdhSessionParamsFor W aA aB).spqr
          ((pqxdhSessionParamsFor W aA aB).sendAddrs g0.party) m r g0.session with
    | mk res _ => rw [h] at hcl; cases res <;> [exact ih; exact hcl]
  | @recv me0 x0 g0 g' c rc r _ _ hrcv ih =>
    unfold Params.receive at hrcv
    cases hsm : SignalMessage.tryFrom (pqxdhSessionParamsFor W aA aB).codec c with
    | error _ => simp [hsm] at hrcv
    | ok msg =>
      simp only [hsm] at hrcv
      have hcl := tryDecryptFromRecord_clamped (pqxdhSessionParamsFor W aA aB).C
        (pqxdhSessionParamsFor W aA aB).spqr ((pqxdhSessionParamsFor W aA aB).expectedAddrs g0.party)
        msg .whisper rc g0.session ih
      cases hdec : SessionState.tryDecryptFromRecord (pqxdhSessionParamsFor W aA aB).C
            (pqxdhSessionParamsFor W aA aB).spqr ((pqxdhSessionParamsFor W aA aB).expectedAddrs g0.party)
            msg .whisper rc g0.session with
      | mk res _ =>
        rw [hdec] at hcl; cases res with
        | error _ => simp [hdec] at hrcv
        | ok _ =>
          simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hrcv; rcases hrcv with ⟨rfl, _⟩
          exact hcl

/-! ## 4. Address-Parametric Subsystem Bridges (`ratchetEnc_bridge_for`, `ratchetDecSignal_bridge_for`) -/

theorem ratchetEnc_bridge_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (ptext : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (hpt : ptext.length ≤ stdinCapBytes) :
    let inp := pqSendInputsFor realPEParams aA aB st ptext r
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (addrOfParty aA aB st.party.other).name
    let rDev := BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device
    let lName := bytesOfString (addrOfParty aA aB st.party).name
    let lDev := BitVec.ofNat 8 (addrOfParty aA aB st.party).device
    let evalRes := ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops entries ptext rName rDev lName lDev [] [] [] r.toList
    ratchetEncDom realCrypto.F realPqxdhPrims.K pops sops entries ptext rName rDev lName lDev [] [] [] r.toList ∧
    (∀ cm c1 c2 c3, evalRes = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
    (match pqSendModelFor realPEParams aA aB st ptext r.toList with
     | none => evalRes = .panic | some none => evalRes = .err
     | some (some (st', wire)) =>
       ∃ cm remIk x g',
         evalRes = .ok (cm, [], [(rName, remIk.publicKey.serialize)],
           [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x) g')]) ∧
         encodeSendWire cm = wire ∧ st' = { st with peerId := some remIk, session := some (x, g') } ∧
         (encodeRecordUnderExtras (fun _ => x) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
  intro inp entries rName rDev lName lDev evalRes
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hextra_d : ∀ d ∈ ([] : List String), d = bundleDir := fun _ h => nomatch h
  have hextra_f : BundleFilesFlatRaw [] := fun _ h => nomatch h
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := ptext) hpair hextra_d hextra_f
  have hload := evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
    (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := ptext) hextra_d hextra_f
  have hpeer := (storesEval_pqInputsFor hpair hdom
    (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := ptext) hextra_d hextra_f).2.2.2.1
  have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
    rw [bytesOfString, List.length_map, isAciUuid_length (validCliAddress_of_pair hpair Q).1]; decide
  have hdom_enc : ratchetEncDom realCrypto.F realPqxdhPrims.K pops sops entries ptext rName rDev lName lDev [] [] [] r.toList := by
    refine ⟨hp_len _, hp_len _,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair _),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair _),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (addrOfParty aA aB st.party.other) (validCliAddress_of_pair hpair st.party.other) [] (fun _ h => nomatch h),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (addrOfParty aA aB st.party.other) (validCliAddress_of_pair hpair st.party.other) [] (fun _ h => nomatch h),
      by decide, by decide, fun bs hg hne => by
        dsimp only [entries, inp, rName, rDev, pqSendInputsFor] at hg
        exact sessDeserBounded_pqInputsFor (cmd := .send (addrOfParty aA aB st.party.other))
          (coins := r.toList) (stdin := ptext) hlaws hpair hdom hextra_d hextra_f hg hne, ?_⟩
    intro prev curr hls; dsimp only [entries, inp, rName, rDev, pqSendInputsFor] at hls; rw [hload] at hls
    cases hs : st.session with
    | none => simp [hs] at hls
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls
      rcases hls with ⟨rfl, rfl⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      have hb := reachPqFor_session_clone_bounds hR hsess; have hparts := sessionDataParts_reachPqFor hR hsess
      refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
      refine ⟨by omega, fun p hp0 => ?_, fun otr hotr => ⟨hb.2.2.2.2.2.2.1, ?_, ?_⟩, ?_⟩
      · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hp0; split_ifs at hp0
        · injection hp0 with hp0'; subst hp0'; dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]; rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
        · cases hp0
      · rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPqFor_senderChainClamped hR), exec_otrFromSessionState] at hotr
        obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain; cases scOpt <;> simp only [hsc] at hotr; · cases hotr
        by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr; · cases hotr
        obtain ⟨riOpt, hri⟩ := eq_self_ex g.session.remoteIdentity; cases riOpt <;> simp only [hri] at hotr; · cases hotr
        injection hotr with hotr'; rw [← hotr']; dsimp only; have : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; omega
      · intro serAddrs sm otr' henc
        have hotr_pqr : otr.pqrState = g₀.session.pqRatchetState := by
          rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPqFor_senderChainClamped hR), exec_otrFromSessionState] at hotr
          obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain; cases scOpt <;> simp only [hsc] at hotr; · cases hotr
          by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr; · cases hotr
          obtain ⟨riOpt, hri⟩ := eq_self_ex g.session.remoteIdentity; cases riOpt <;> simp only [hri] at hotr; · cases hotr
          injection hotr with hotr'; rw [← hotr', hsess]
        unfold otrEncryptPure at henc
        rcases hsp : (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) with _ | ⟨newPqr, pqKey, pqMsg⟩
        · rw [hsp] at henc; cases henc
        · rw [hsp] at henc; dsimp only at henc; injection henc with hp'; rcases Prod.mk.inj hp' with ⟨hsm_eq, hotr'_eq⟩
          have hnew_le : otr'.pqrState.length ≤ 286196 := by
            rw [← hotr'_eq]; exact topStateTight_length_le _ _ (topStateTight_send _ _ (hotr_pqr ▸ reachPqFor_topStateTight hR) hsp)
          have hser_sd := hlaws.sessSerBounded_of_bounded [] _ (by simp) (fun _ h => nomatch h)
            (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hnew_le))
          refine ⟨by rw [hlaws.otrSessionAfter_apply]; exact hser_sd, hser_sd, fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun haddr_le => ?_⟩
          have hsm_le : sm.serialized.length ≤ ptext.length + 512 := by
            rw [← hsm_eq]
            exact signalMessage_new_len_le (spqrV1Send_msg_len_le realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp) haddr_le
          unfold PksmNewBounded optKyberLen
          rw [hlaws.unackEval_ofSession hR hsess] at hun
          cases hpp : g.session.pendingPreKey <;> simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hun; · cases hun
          simp only [Option.some.injEq, Prod.mk.injEq] at hun; rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
          have hopt_le : (match kpkId, kyberCtOpt with | some id, some bs => 16 + bs.length | _, _ => 0) ≤ 1600 := by
            rw [← hkpk, ← hkyb]; cases hxk : x.kyber with
            | none => simp
            | some ky => dsimp only [Option.map]; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide
          cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
      · intro opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
        rw [hlaws.unackEval_ofSession hR hsess] at hun
        cases hpp : g.session.pendingPreKey <;> simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hun; · cases hun
        simp only [Option.some.injEq, Prod.mk.injEq] at hun
        rcases hun with ⟨_, _, htv, hnsec, _, hkyb, _⟩
        rw [← htv, hb.2.2.2.2.2.2.2.2.2.1, ← hnsec]; refine ⟨by decide, by decide, by decide, fun bs hbs => ?_⟩
        rw [← hkyb] at hbs; cases hxk : x.kyber <;> simp only [hxk, Option.map, Option.some.injEq] at hbs; · cases hbs
        subst hbs; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hxk]; decide
  refine ⟨hdom_enc, ?_⟩
  dsimp only [evalRes, entries, inp, rName, rDev, lName, lDev, pqSendInputsFor]; unfold ratchetEncEval; rw [hload]
  cases hs : st.session with
  | none => exact ⟨nofun, by simp [pqSendModelFor, hs]⟩
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only [Option.map]
    obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
    have hb := reachPqFor_session_clone_bounds hR hsess; have inv := reachPqFor_invCli hR
    obtain ⟨remIk0, hrem0⟩ := inv.remoteIdentity_some; rw [hsess] at hrem0
    have hrem_ne : (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic.isEmpty = false := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]; rfl
    have hrem_dec : decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic = .ok remIk0 := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]; exact decodeIdentityKey_serialize remIk0
    rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPqFor_senderChainClamped hR)]
    rcases hotr : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨e_otr | otr, taken⟩
    · unfold pqSendModelFor; rw [hs]; dsimp only; unfold SessionState.messageEncrypt; rw [show realPEParams.C = realCrypto from rfl, hotr]; dsimp only
      have he_np : e_otr ≠ .panic := by
        rw [exec_otrFromSessionState] at hotr
        obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain; cases scOpt <;> simp only [hsc] at hotr; · simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide
        by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr; · simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide
        obtain ⟨riOpt, hri⟩ := eq_self_ex g.session.remoteIdentity; cases riOpt <;> simp only [hri] at hotr <;> [ (simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide); cases hotr]
      exact ⟨nofun, by cases e_otr <;> first | rfl | exact absurd rfl he_np⟩
    · dsimp only; simp only [hrem_ne, hrem_dec, Bool.false_eq_true, ↓reduceIte, Except.map, hlaws.unackEval_ofSession hR hsess]
      have hotr_facts : ∃ sc, g.session.senderChain = some sc ∧ otr.senderRatchetKey = sc.ratchetKey ∧
          otr.previousCounter = g.session.previousCounter ∧ otr.pqrState = g.session.pqRatchetState ∧
          otr.remoteIdentityKey = remIk0 ∧ otr.localIdentityKey = g.session.localIdentity ∧
          otr.sessionVersion = BitVec.ofNat 8 g.session.version.toNat ∧ taken = { g.session with pqRatchetState := [] } := by
        rw [exec_otrFromSessionState] at hotr
        obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain
        cases scOpt <;> simp only [hsc] at hotr; · cases hotr
        rename_i sc; by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr; · cases hotr
        rw [hrem0] at hotr; injection hotr with h1 h2; injection h1 with h1'; subst h1' h2
        exact ⟨sc, hsc, rfl, rfl, rfl, rfl, rfl, rfl, by rcases g with ⟨_, ⟨_, _, _, _, _, _, _, _, _⟩, _, _⟩; simp_all⟩
      rcases hotr_facts with ⟨sc0, hsc0, _hrk_otr, _hpc_otr, hpqr_eq, _hrem_otr, hloc_otr, hver_otr, htaken⟩
      have h64 : 64 ≤ r.toList.length := by simp [List.Vector.toList_length]
      have hpad_pan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
          otr.pqrState (coinsTapePad r.toList) = (pqxdhSpqrSession realPEParams).sendPanics otr.pqrState r.toList := by
        rw [sendPanicsB_eq_sendPanicsPureB]; change sendPanicsPureB _ _ _ _ = sendPanicsPureB _ _ _ _
        unfold sendPanicsPureB; rw [send_fst_coinsTapePad_64 _ _ _ _ h64]; rfl
      have hpad_send : (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) =
          (pqxdhSpqrSession realPEParams).send otr.pqrState r.toList := by
        change (toSpqrModel _ _).send _ _ = (toSpqrModel _ _).send _ _; unfold toSpqrModel; dsimp only; rw [send_fst_coinsTapePad_64 _ _ _ _ h64]; rfl
      have haddr_len : ∀ a, (pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party = some a → a.length ≤ 64 := by
        intro a ha; rw [← serializeAddrs_send_for realPEParams aA aB hpair g.party] at ha; unfold serializeProtocolAddresses at ha
        rcases h1 : serviceIdParse uuidTryParse (bytesOfString (addrOfParty aA aB g.party).name) with _ | s <;>
          rcases h2 : serviceIdParse uuidTryParse (bytesOfString (addrOfParty aA aB g.party.other).name) with _ | r <;>
          simp [h1, h2, Option.bind] at ha
        subst ha; simp [addrBytes]
      have hcore (addrs : Option (List (BitVec 8)))
          (haddrs : addrs = g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party))
          (haddrs_le : ∀ a, addrs = some a → a.length ≤ 64) (mkCm : SignalMessage → CiphertextMessageVal)
          (hcm_len : ∀ sm, sm.serialized.length ≤ ptext.length + 512 → cmSerializedLen (mkCm sm) ≤ ptext.length + 65536)
          (hwire : ∀ sm, encodeSendWire (mkCm sm) =
            if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session sm else wireWhisper :: sm.serialized) :
          let brRes :=
            if (otr.senderChainKey.index == BitVec.allOnes 32 ||
                sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList)) = true
            then HrmEval.panic
            else match otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs (coinsTapePad r.toList) with
              | .error _ => .err
              | .ok (sm, otr') => ratchetEncFinish sops entries rName rDev [] [] [] [] (.ofSession (pqSessionOf x g)) (mkCm sm) remIk0 otr'
          let encExec := Mut.exec (OutgoingTripleRatchet.encrypt realCrypto protoSignalCodec
            (pqxdhSpqrSession realPEParams) ptext
            (g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party)) r.toList) otr
          (∀ cm c1 c2 c3, brRes = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
          (match encExec.1 with
           | .error e => (e = .panic → brRes = .panic) ∧ (e ≠ .panic → brRes = .err)
           | .ok msg =>
             if !st.trusts remIk0 then brRes = .err
             else ∃ cm, brRes = .ok (cm, [], [(rName, remIk0.publicKey.serialize)],
                 [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x) { g with session := encExec.2.applyToSessionState taken })]) ∧
               encodeSendWire cm = (if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session msg else wireWhisper :: msg.serialized) ∧
               (encodeRecordUnderExtras (fun _ => x) { g with session := encExec.2.applyToSessionState taken }).length ≤ FS_SAFE_MAX_FILESIZE) := by
        intro brRes encExec; dsimp only [brRes, encExec]; rw [hpad_pan]
        cases hsp_pan : (pqxdhSpqrSession realPEParams).sendPanics otr.pqrState r.toList with
        | true =>
          simp only [Bool.or_true, ↓reduceIte]; unfold OutgoingTripleRatchet.encrypt; rw [mut_exec_bind]
          have hg_o : Mut.exec (get : Mut (OutgoingTripleRatchet _) _) otr = (.ok otr, otr) := rfl
          rw [hg_o]; dsimp only; rw [hsp_pan]; simp only [↓reduceIte]
          change _ ∧ _
          exact ⟨(fun _ _ _ _ h => by cases h), ⟨fun _ => by trivial, fun h => absurd rfl h⟩⟩
        | false =>
          have hsome : ((pqxdhSpqrSession realPEParams).send otr.pqrState r.toList).isSome = true := by
            rw [hpqr_eq, ← hsess]; exact reachPqFor_spqr_send_some_or_panic hR h64 (by rw [hsess, ← hpqr_eq]; exact hsp_pan)
          obtain ⟨⟨newPqr, pqrKey, pqrMsg⟩, hsp_ok⟩ := Option.isSome_iff_exists.mp hsome
          cases hidx : (otr.senderChainKey.index == BitVec.allOnes 32) with
          | true =>
            simp only [Bool.true_or, ↓reduceIte]; unfold OutgoingTripleRatchet.encrypt ChainKey.nextChainKey; rw [mut_exec_bind]
            have hg_o : Mut.exec (get : Mut (OutgoingTripleRatchet _) _) otr = (.ok otr, otr) := rfl
            rw [hg_o]; dsimp only; rw [hsp_pan]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hsp_ok]; dsimp only; simp only [eq_of_beq hidx, ↓reduceIte, mut_exec_bind, mut_exec_liftE]
            exact ⟨(fun _ _ _ _ h => by cases h), ⟨fun _ => by trivial, fun h => absurd rfl h⟩⟩
          | false =>
            simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            have hpure_eq : otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs (coinsTapePad r.toList) =
                otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs r.toList := by unfold otrEncryptPure; rw [hpad_send]; rfl
            rw [hpure_eq]
            have hmod_eq := otrEncryptPure_eq_model (C := realCrypto) (K := realPqxdhPrims.K)
              (spqr := pqxdhSpqrSession realPEParams) (otr := otr) (ptext := ptext)
              (serializedAddrs := addrs) (paddedTape := r.toList) rfl rfl rfl
              (by rw [sendPanicsB_eq_sendPanicsPureB]; exact hsp_pan) (ne_of_beq_false hidx)
            rw [← haddrs, hmod_eq]; unfold otrEncryptPure SpqrSendExtDeps.otrEncryptPure
            have hsp_v1 : (spqrV1 realCrypto.F realPqxdhPrims.K).send = (pqxdhSpqrSession realPEParams).send := rfl
            rw [hsp_v1, hsp_ok]; dsimp only
            have hsm_len := signalMessage_new_len_le (F := realCrypto.F)
              (ver := otr.sessionVersion) (macK := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).macKey)
              (addrs := addrs) (rk := otr.senderRatchetKey.publicKey) (ctr := otr.senderChainKey.index)
              (pctr := otr.previousCounter) (ptext := ptext) (pqMsg := pqrMsg) (sIk := otr.localIdentityKey) (rIk := otr.remoteIdentityKey)
              (k := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).cipherKey)
              (iv := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).iv)
              (spqrV1Send_msg_len_le realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp_ok) haddrs_le
            unfold ratchetEncFinish; dsimp only [entries, inp, rName, rDev, pqSendInputsFor]; rw [hpeer]; dsimp only
            set otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
              { otr with senderChainKey := ⟨bytesToKey32 (chainHmac realCrypto.F otr.senderChainKey.key chainKeySeed), otr.senderChainKey.index + 1⟩, pqrState := newPqr }
            set s' := otr'.applyToSessionState taken
            have hme_ex : ∃ sm0, SessionState.messageEncrypt realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams) ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party) ptext r.toList g.session = (.ok sm0, s') := by
              unfold SessionState.messageEncrypt; rw [hotr]; dsimp only; rw [← haddrs, hmod_eq]; unfold SpqrSendExtDeps.otrEncryptPure; rw [hsp_v1, hsp_ok]; exact ⟨_, rfl⟩
            rcases hme_ex with ⟨_, hme_ok⟩; obtain ⟨g₀', hR', hsess'⟩ := reachPqFor_of_messageEncrypt hR hp_party hsess hme_ok
            have happly : applyOtrProto otr' (.ofSession (pqSessionOf x g)) = .ofSession (pqSessionOf x { g with session := s' }) := by
              dsimp only [s']; rw [htaken]; exact applyOtrProto_pqSessionOf otr' x g (by simp [hsc0])
            have hrec_le := reachPqFor_encodeRecord_le_1209331_of_eq (g := { g with session := s' }) hR' hsess'
            rcases hpid : st.peerId with _ | known
            · have htr_t : st.trusts remIk0 = true := by unfold PqParty.trusts; rw [hpid]
              rw [htr_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [happly, hlaws.sessEnc_curr hR' hsess']; dsimp only [dirUpsert]
              exact ⟨fun cm _ _ _ h => by injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcm_len _ hsm_len,
                ⟨_, rfl, hwire _, by unfold FS_SAFE_MAX_FILESIZE; omega⟩⟩
            · have htr_k : st.trusts remIk0 = (known == remIk0) := by unfold PqParty.trusts; rw [hpid]; rcases known with ⟨⟨_⟩⟩; rcases remIk0 with ⟨⟨_⟩⟩; simp [BEq.beq]
              rw [htr_k]; obtain ⟨kn, hkn⟩ := eq_self_ex (known == remIk0); cases kn <;> simp only [hkn]
              · simp only [Bool.not_false, ↓reduceIte]; exact ⟨(fun _ _ _ _ h => by cases h), by trivial⟩
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [happly, hlaws.sessEnc_curr hR' hsess']; dsimp only [dirUpsert]
                exact ⟨fun cm _ _ _ h => by injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcm_len _ hsm_len,
                  ⟨_, rfl, hwire _, by unfold FS_SAFE_MAX_FILESIZE; omega⟩⟩
      let encExec := Mut.exec (OutgoingTripleRatchet.encrypt realCrypto protoSignalCodec
        (pqxdhSpqrSession realPEParams) ptext (g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party)) r.toList) otr
      have hclose (brGoal brRes : HrmEval (CiphertextMessageVal × HrmSpecs.DirChanges × HrmSpecs.DirChanges × HrmSpecs.DirChanges))
          (heq_br : brGoal = brRes)
          (h : (∀ cm c1 c2 c3, brRes = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
            (match encExec.1 with
             | .error e => (e = .panic → brRes = .panic) ∧ (e ≠ .panic → brRes = .err)
             | .ok msg => if !st.trusts remIk0 then brRes = .err
               else ∃ cm, brRes = .ok (cm, [], [(rName, remIk0.publicKey.serialize)],
                   [(addressTextBytes rName rDev,
                     encodeRecordUnderExtras (fun _ => x) { g with session := encExec.2.applyToSessionState taken })]) ∧
                 encodeSendWire cm = (if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session msg else wireWhisper :: msg.serialized) ∧
                 (encodeRecordUnderExtras (fun _ => x) { g with session := encExec.2.applyToSessionState taken }).length ≤ FS_SAFE_MAX_FILESIZE)) :
          (∀ cm c1 c2 c3, brGoal = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
          (match pqSendModelFor realPEParams aA aB st ptext r.toList with
           | none => brGoal = .panic | some none => brGoal = .err
           | some (some (st', wire)) =>
             ∃ cm remIk x1 g', brGoal = .ok (cm, [], [(rName, remIk.publicKey.serialize)],
                 [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x1) g')]) ∧
               encodeSendWire cm = wire ∧ st' = { st with peerId := some remIk, session := some (x1, g') } ∧
               (encodeRecordUnderExtras (fun _ => x1) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
        subst heq_br; rcases h with ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        unfold pqSendModelFor; rw [hs]; dsimp only; unfold SessionState.messageEncrypt; rw [show realPEParams.C = realCrypto from rfl, hotr]; dsimp only [encExec] at h2 ⊢
        rcases henc : Mut.exec (OutgoingTripleRatchet.encrypt realCrypto protoSignalCodec
          (pqxdhSpqrSession realPEParams) ptext (g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party)) r.toList) otr with ⟨e | msg, otr1⟩
        · rw [henc] at h2; dsimp only at h2 ⊢; cases e <;> first | exact h2.1 rfl | exact h2.2 nofun
        · rw [henc] at h2; dsimp only at h2 ⊢; rw [hrem0]; dsimp only
          cases htr_b : st.trusts remIk0 <;> simp only [htr_b, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          · exact h2
          · obtain ⟨cm, hok, hw, hle⟩ := h2; exact ⟨cm, remIk0, x, _, hok, hw, rfl, hle⟩
      by_cases hpend : g.session.pendingPreKey = true
      · simp only [hpend, ↓reduceIte, hb.2.2.2.2.2.2.2.2.2.1, show ((0#64 + 2592000#64 : BitVec 64).slt 0#64) = false by decide, Bool.false_eq_true]
        let kybPay : Option KyberPayload := x.kyber.map fun (k : PendingKyberPreKey) => ⟨k.preKeyId, k.ciphertext⟩
        have hpksm_new (sm : SignalMessage) : pops.pksmBuild otr.sessionVersion (ProtoSessionData.ofSession (pqSessionOf x g)).localRegistrationId
            x.pending.preKeyId x.pending.signedPreKeyId kybPay x.pending.baseKey otr.localIdentityKey sm =
          .ok (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
            kybPay x.pending.baseKey g.session.localIdentity sm) := by rw [hlaws.pksmBuild_eq, hver_otr, hloc_otr]; rfl
        have hpksm_len (sm : SignalMessage) (hsm_le : sm.serialized.length ≤ ptext.length + 512) :
            (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
              kybPay x.pending.baseKey g.session.localIdentity sm).serialized.length ≤ ptext.length + 65536 := by
          unfold PreKeySignalMessage.new ProtoPreKeySignalMessage.encode IdentityKey.serialize; dsimp only; simp only [List.length_cons, List.length_append]
          have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) : (uint32Field t o).length ≤ 11 := by
            cases o with | none => simp [uint32Field] | some v =>
              unfold uint32Field; rw [List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
              have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat); unfold encodeVarint; omega
          have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (pk : PublicKey) : (bytesField t (some pk.serialize)).length ≤ 45 := by
            unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one ht, show pk.serialize.length = 33 by simp [PublicKey.serialize], prostVarint_len_one (by omega)]; omega
          have hf4 : (bytesField 4 (some sm.serialized)).length ≤ sm.serialized.length + 11 := by
            unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by omega)]
            have := varintAux_len_le 10 (BitVec.ofNat 64 sm.serialized.length); unfold encodeVarint; omega
          have hf78 : (uint32Field 7 (kybPay.map (·.preKeyId))).length + (bytesField 8 (kybPay.map (·.ciphertext))).length ≤ 1600 := by
            dsimp only [kybPay]; cases hxk : x.kyber with | none => simp [uint32Field, bytesField] | some ky =>
              dsimp only [Option.map]; have := hu 7 (by omega) (some ky.preKeyId); unfold bytesField
              rw [List.length_append, List.length_append, prostKey_len_one (by omega), hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk, prostVarint_eq_encodeVarint (by decide), show (encodeVarint (BitVec.ofNat 64 1569)).length = 2 from rfl]; omega
          have hu1 := hu 1 (by omega) x.pending.preKeyId; have hb2 := hb33 2 (by omega) x.pending.baseKey; have hb3 := hb33 3 (by omega) g.session.localIdentity.publicKey
          have hu5 := hu 5 (by omega) (some x.localRegistrationId); have hu6 := hu 6 (by omega) (some x.pending.signedPreKeyId); omega
        have hstep := hcore ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party) (by unfold SessionState.encryptAddresses; simp [hpend]) haddr_len
          (fun sm => .preKey (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId kybPay x.pending.baseKey g.session.localIdentity sm) ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party))
          hpksm_len (fun sm => by simp [hpend]; rfl)
        dsimp only [entries, inp, rName, rDev, lName, lDev, pqSendInputsFor] at hstep
        rw [serializeAddrs_send_for realPEParams aA aB hpair st.party, show (pqxdhSessionParamsFor realPEParams aA aB).sendAddrs st.party = (pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party by rw [hg_party]]
        refine hclose _ _ ?_ hstep
        cases (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList)) with
        | true => rfl | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; unfold otrEncryptPure
          cases (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) with
          | none => rfl | some res => rcases res with ⟨_, _, _⟩; dsimp only [kybPay] at hpksm_new ⊢
                                      cases hxk : x.kyber <;> (dsimp only [Option.map]; simp only [hxk, Option.map] at hpksm_new; rw [hpksm_new])
      · simp only [Bool.eq_false_iff.mpr hpend, Bool.false_eq_true, ↓reduceIte]
        have hstep := hcore none (by unfold SessionState.encryptAddresses; simp [hpend]) (fun _ h => nomatch h) (fun sm => .signal sm none)
          (fun sm hle => by dsimp only [cmSerializedLen]; omega) (fun sm => by simp [hpend]; rfl)
        dsimp only [entries, inp, rName, rDev, lName, lDev, pqSendInputsFor] at hstep
        refine hclose _ _ ?_ hstep
        cases (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList)) with
        | true => rfl | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext none (coinsTapePad r.toList) with | error _ => rfl | ok res => rcases res with ⟨_, _⟩; rfl

theorem ratchetDecSignal_bridge_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {sm : SignalMessage} (rc : BitVec 256)
    (hbody : body.length ≤ stdinCapBytes) (htf : SignalMessage.tryFrom protoSignalCodec body = .ok sm) :
    let inp := pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (addrOfParty aA aB st.party.other).name
    let rDev := BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device
    let lName := bytesOfString (addrOfParty aA aB st.party).name
    let lDev := BitVec.ofNat 8 (addrOfParty aA aB st.party).device
    let evalRes := ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops entries sm rName rDev lName lDev [] [] [] (keyToBytes32 rc)
    ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops entries sm rName rDev lName lDev [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvWhisperModelFor realPEParams aA aB st body rc with
     | none => evalRes = .panic | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ remIk x g', evalRes = .ok (pt, [], [(rName, remIk.publicKey.serialize)],
           [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x) g')]) ∧
         st' = { st with peerId := some remIk, session := some (x, g') } ∧
         (encodeRecordUnderExtras (fun _ => x) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
  intro inp entries rName rDev lName lDev evalRes
  have hextra_d : ∀ d ∈ ([] : List String), d = bundleDir := fun _ h => nomatch h
  have hextra_f : BundleFilesFlatRaw [] := fun _ h => nomatch h
  obtain ⟨hser, hser9, hct_le, hpq_le⟩ := signalMessage_tryFrom_bounds htf; have hcap_val : stdinCapBytes = 1048576 := rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hpair hextra_d hextra_f
  have hload := evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
    (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hextra_d hextra_f
  have hpeer := (storesEval_pqInputsFor hpair hdom
    (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hextra_d hextra_f).2.2.2.1
  have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
    rw [bytesOfString, List.length_map, isAciUuid_length (validCliAddress_of_pair hpair Q).1]; decide
  have hdom_dec : ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops entries sm rName rDev lName lDev [] [] [] (keyToBytes32 rc) := by
    refine ⟨hp_len _, hp_len _,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair _),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair _),
      by omega, by rw [hser]; omega, by omega, by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (addrOfParty aA aB st.party.other) (validCliAddress_of_pair hpair st.party.other) [] (fun _ h => nomatch h),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (addrOfParty aA aB st.party.other) (validCliAddress_of_pair hpair st.party.other) [] (fun _ h => nomatch h),
      by decide, by decide, fun bs hg hne => by
        dsimp only [entries, inp, rName, rDev, pqRecvInputsFor] at hg
        exact sessDeserBounded_pqInputsFor (cmd := .recv (addrOfParty aA aB st.party.other))
          (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hlaws hpair hdom hextra_d hextra_f hg hne, ?_⟩
    intro prev curr hls; dsimp only [entries, inp, rName, rDev, pqRecvInputsFor] at hls; rw [hload] at hls
    cases hs : st.session with
    | none => simp [hs] at hls
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls
      rcases hls with ⟨rfl, rfl⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      have hb := reachPqFor_session_clone_bounds hR hsess; have inv := reachPqFor_invCli hR
      have htr_seed : ∀ selfS tr, pops.trExtract (.ofSession (pqSessionOf x g)) selfS = .ok tr →
          RcsSeedInv tr.ratchet.receiverChains ∧ LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight.TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
        obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hlaws.trExtract_ok x g selfS tr htr
        exact ⟨⟨hrcs_tr ▸ hsess ▸ inv.receiverChains_len, fun rc_c hrc_c => by
          rw [hrcs_tr, ← hsess] at hrc_c; exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
          hpqr_tr ▸ hsess ▸ reachPqFor_topStateTight hR⟩
      refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
      refine ⟨hb.1, hb.2.1, hb.2.2.1, fun pt sd'' rik hev => hlaws.sessSerBounded_of_bounded [] sd'' (by simp)
        (fun _ h => nomatch h) (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt (sessionDataParts_reachPqFor hR hsess) htr_seed hev)),
        fun selfS tr htr => ?_⟩
      obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr htr
      have _ : tr.ratchet.receiverChains.length ≤ 5 := hrcs_tr ▸ hsess ▸ inv.receiverChains_len
      have hok_tr : CryptoVerification.SessionModel.ChainsOk tr.ratchet := chainsOk_of_rcsSeedInv (htr_seed selfS tr htr).1
      refine ⟨hb.2.2.2.2.2.2.1, by dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem_tr]; exact decodeIdentityKey_serialize _,
        ⟨g.session.receiverChains, rfl⟩, hok_tr,
        fun hself => hmfj (by
          rw [hself]; unfold ratchetIsSelfSend
          cases decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).localIdentityPublic
          · rfl
          · split_ifs
            · rfl
            · cases decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic
              · rfl
              · exact isSameAccountBool_validPair hpair st.party _ _),
        fun rs1 ck hst => (chainsOk_of_ratEvalDhRatchetStep hok_tr hst).2,
        by have h286 : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hpqr_tr]; omega,
        hlaws.trPqrValid_topStateTight _ (htr_seed selfS tr htr).2,
        by omega,
        fun rc_ch hrc_ch mkg hmkg => by rw [hrcs_tr, ← hsess] at hrc_ch; have := (inv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
        fun _ => by simp [keyToBytes32]⟩
  refine ⟨hdom_dec, ?_⟩
  dsimp only [evalRes, entries, inp, rName, rDev, lName, lDev, pqRecvInputsFor]; unfold ratchetDecSignalEval pqRecvWhisperModelFor; rw [hload, htf]
  cases hs : st.session with
  | none => rfl
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only [Option.map]
    obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
    have inv := reachPqFor_invCli hR; obtain ⟨remIk0, hrem0⟩ := inv.remoteIdentity_some; rw [hsess] at hrem0
    unfold pqxdhSessionDecryptModelFor
    have hsv_eq : g.session.sessionVersion = 4#32 := hsess ▸ inv.sessionVersion_eq
    have hsd_sv : (ProtoSessionData.ofSession (pqSessionOf x g)).sessionVersion = g.session.sessionVersion := rfl; rw [hsd_sv]
    by_cases hver : (if g.session.sessionVersion == 0#32 then 2#32 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32
    · have hbne_f : ((if (g.session.sessionVersion == 0#32) = true then 2#32 else g.session.sessionVersion) != sm.messageVersion.zeroExtend 32) = false := by rw [bne_eq_false_iff_eq]; exact hver
      simp only [hbne_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨htd1, htd2⟩ := evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair x g (hsess ▸ reachPqFor_senderChainClamped hR) hrem0 sm .whisper rc hver
      have htd_w := htd2 rfl; rw [hg_party] at htd_w; rw [htd_w, show realPEParams.C = realCrypto from rfl]
      obtain ⟨modPair, hmod⟩ := eq_self_ex (SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams) ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm .whisper rc g.session)
      rcases modPair with ⟨e_td | pt, s'⟩
      · rw [hmod] at htd1 ⊢; cases e_td <;> (dsimp only at htd1 ⊢; rw [hg_party] at htd1; rw [htd1])
      · rw [hmod] at htd1 ⊢; dsimp only at htd1 ⊢; rw [hg_party] at htd1; rw [htd1]; dsimp only
        have hs'_rem : s'.remoteIdentity = some remIk0 := by
          unfold SessionState.tryDecryptFromRecord SessionState.tryDecryptWithState at hmod
          split_ifs at hmod; · cases hmod
          rcases htr0 : Mut.exec TripleRatchet.fromSessionState g.session with ⟨_ | tr, s_tk⟩
          · simp [mut_exec_bind, htr0] at hmod
          · simp only [mut_exec_bind, htr0] at hmod
            obtain ⟨decPair, hdecP⟩ := eq_self_ex (Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm .whisper rc) tr)
            rcases decPair with ⟨_ | _, _⟩ <;> rw [hdecP] at hmod
            · simp [mut_exec_liftE] at hmod
            · simp only [mut_exec_liftE] at hmod; injection hmod with _ hs_eq
              rw [exec_trFromSessionState, hrem0] at htr0; injection htr0 with _ hst; rw [← hs_eq, ← hst]; rfl
        rw [hs'_rem]; dsimp only [entries, inp, rName, rDev, pqRecvInputsFor]; rw [hpeer]; dsimp only
        obtain ⟨g₀', hR', hsess'⟩ := reachPqFor_of_tryDecrypt hR hp_party hsess htf hmod
        have hrec_le := reachPqFor_encodeRecord_le_1209331_of_eq (g := { g with session := s' }) hR' hsess'
        rcases hpid : st.peerId with _ | known
        · have htr_t : st.trusts remIk0 = true := by unfold PqParty.trusts; rw [hpid]
          rw [htr_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hlaws.sessEnc_curr (g := { party := st.party, session := s', epoch := g.epoch, chainEpochs := g.chainEpochs }) hR' hsess']; dsimp only [dirUpsert]
          exact ⟨remIk0, x, _, rfl, by simp [hg_party], by dsimp only [encodeRecordUnderExtras] at hrec_le ⊢; unfold FS_SAFE_MAX_FILESIZE; omega⟩
        · have htr_k : st.trusts remIk0 = (known == remIk0) := by unfold PqParty.trusts; rw [hpid]; rcases known with ⟨⟨_⟩⟩; rcases remIk0 with ⟨⟨_⟩⟩; simp [BEq.beq]
          rw [htr_k]; obtain ⟨kn, hkn⟩ := eq_self_ex (known == remIk0); cases kn <;> simp only [hkn]
          · rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hlaws.sessEnc_curr (g := { party := st.party, session := s', epoch := g.epoch, chainEpochs := g.chainEpochs }) hR' hsess']; dsimp only [dirUpsert]
            exact ⟨remIk0, x, _, rfl, by simp [hg_party], by dsimp only [encodeRecordUnderExtras] at hrec_le ⊢; unfold FS_SAFE_MAX_FILESIZE; omega⟩
    · have hbne_t : ((if (g.session.sessionVersion == 0#32) = true then 2#32 else g.session.sessionVersion) != sm.messageVersion.zeroExtend 32) = true := by rw [bne_iff_ne]; exact hver
      simp only [hbne_t, ↓reduceIte]
      have hver_ne : g.session.version.toNat ≠ sm.messageVersion.toNat := by
        intro heq; apply hver; unfold SessionState.version at heq; rw [hsv_eq] at heq ⊢
        simp only [↓reduceIte, show ¬ ((4#32 : BitVec 32) = 0) by decide] at heq ⊢
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := sm.messageVersion.isLt; omega)]; exact heq)
      unfold SessionState.tryDecryptFromRecord; simp [hver_ne]

end LibsignalBinary.Proofs.Cli.MainBridge5b
