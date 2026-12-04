/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge5 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.E2E.V1.SpqrV1FactsPure
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure

/-! # CLI `try_decrypt_with_state` & Ratchet Bridges (`Cli.MainBridge5a`)
Proves `sessDeserBounded_pqInputs`, `evalTryDecrypt_eq_tryDecryptFromRecord`, and their
address-parametric generalizations (`sessDeserBounded_pqInputsFor`,
`evalTryDecrypt_eq_tryDecryptFromRecord_for`) in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge5a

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
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator MessageType Mut OutgoingTripleRatchet Params PublicKey
  RatchetState SessionState ShaCompress SignalMessage SignalProtocolError TripleRatchet
  aesCbcDecrypt aesCbcEncrypt computeMac liftE macIds rootCreateChain serializeContent
)
open CryptoGames.LibsignalSessionApi (KyberPayload PendingKyberPreKey PreKeySignalMessage ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (bytesField uint32Field)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (encode encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (addrBytes serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (recv recvKeyToSalt? recvPanicsB recv_key_valid sendPanicsB sendPanicsPureB sha256Compress spqrDeps spqrHkdfWith spqrV1 toSpqrModel)
open CryptoVerification.E2E (RecordExtras encodeRecordUnderExtras firstMessageBody partyAddressName pqxdhSessionParams pqxdhSpqrSession serializedPartyAddresses wirePrekey wireWhisper)
open CryptoVerification.E2E.V1 (spqrV1Send_msg_len_le)
open CryptoVerification.SignalSession (Address PqParty PqxdhPartyInSpecDomain bundleDir cliProcessInputs partyAddress pqRecvInputs pqRecvWhisperModel pqSendInputs pqSendModel pqxdhSessionDecryptModel realCrypto realPEParams realPqxdhPrims stdinCapBytes)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv (reachPq_invCli)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (SenderChainClamped)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ValidAddressPair addrOfParty pqInputsFor pqxdhSessionParamsFor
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
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetDecSignalDom ratchetDecSignalEval ratchetEncDom ratchetEncEval ratchetEncFinish)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cmSerializedLen encodeSendWire)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw pqSessionOf)
open LibsignalBinary.Proofs.Cli.MainBridge2 (isSameAccountBool_party_other isSameAccountBool_validPair serviceIdParse_partyAddressName)
open LibsignalBinary.Proofs.Cli.MainBridge2b (dirGetOpt_pqInputs dirGetOpt_pqInputsFor dirValidRead_pqInputs)
open LibsignalBinary.Proofs.Cli.MainBridge3 (reachPq_encodeRecord_le_1209331_of_eq reachPq_session_clone_bounds)
open LibsignalBinary.Proofs.Cli.MainBridge3b (ext_dirGetOpt_nil ext_dirValidRead_nil storesEval_pqInputs)
open LibsignalBinary.Proofs.Cli.MainBridge3c (RcsSeedInv chainsOk_of_ratEvalDhRatchetStep chainsOk_of_rcsSeedInv
  sessionDataBounded_of_parts sessionDataParts_applyOtrProto sessionDataParts_ratTryDecrypt sessionDataParts_reachPq)
open LibsignalBinary.Proofs.Cli.MainBridge4 (prostVarint_eq_encodeVarint reachPq_of_messageEncrypt reachPq_of_tryDecrypt sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64 varintAux_len_le)
open LibsignalBinary.Proofs.Cli.MainBridge5 (CliProtocolFullLaws CliProtocolFullLawsFor bytesToKey_keyToBytes32 decodeIdentityKey_serialize evalDhRatchetStep_eq evalLoadSession_pqInputs mut_exec_bind mut_exec_liftE mut_exec_onRatchet prostKey_len_one prostVarint_len_one reachPq_spqr_send_some_or_panic serializeAddrs_expected_for serializeAddrs_expected_party serializeAddrs_send_party signalMessage_tryFrom_bounds)

theorem sessDeserBounded_pqInputs {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {cmd : CryptoVerification.SignalSession.Cmd} {extra : List (String × List (BitVec 8))}
    {coins stdin bs : List (BitVec 8)}
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra)
    (hget0 : dirGetOpt (initFsState (cliProcessInputs
        (CryptoVerification.SignalSession.pqInputs realPEParams st cmd extra coins stdin))).entries
      sessionsDirBytes [] (addressTextBytes (bytesOfString (partyAddressName st.party.other)) 1#8) = some bs)
    (hne : bs ≠ []) :
    sops.sessDeserBounded bs := by
  have hget := (dirGetOpt_pqInputs (coins := coins) (stdin := stdin) hdom hextra_d hextra_f).2.2.2.2.1
  rw [ext_dirGetOpt_nil] at hget0; change StoresDefs.dirGetOpt _ StoresDefs.sessionsDirBytes [] _ = some bs at hget0
  rw [hget] at hget0
  cases hs : st.session with
  | none => rw [hs] at hget0; injection hget0 with h; exact absurd h.symm hne
  | some xg =>
    rcases xg with ⟨x, g⟩; rw [hs] at hget0; injection hget0 with h; subst h
    obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
    exact hlaws.sessDeserBounded_record hR hsess

/-! ## 1. Unified `try_decrypt_with_state` Core Evaluator Equivalence -/

private noncomputable def hsTryDecryptTail (pops : CliProtocolModelOps) (sd : ProtoSessionData)
    (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage) (msgType : MessageType)
    (P : Party) (rs1 : RatchetState) (ck : ChainKey) : HrmEval (List (BitVec 8) × ProtoSessionData) :=
  let (mkRes, rs2) := RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType rs1
  match mkRes with
  | .error .panic => .panic | .error _ => .err
  | .ok mkg =>
    match recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | .error (.panic _) => .panic | .error (.err _) => .err
    | .ok spqrOut =>
      match recvKeyToSalt? spqrOut.key with
      | none => .panic | some salt =>
        let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
        let serAddrs := serializeProtocolAddresses uuidTryParse (bytesOfString (partyAddressName P.other))
          ((1#8 : BitVec 8).zeroExtend 32) (bytesOfString (partyAddressName P)) ((1#8 : BitVec 8).zeroExtend 32)
        if !sm.verifyMacWithAddresses realCrypto.F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
        else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
          | none => .err | some pt => .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state }
              (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none })

private noncomputable def ratTryDecryptTail (sd : ProtoSessionData) (tr : TripleRatchet (List (BitVec 8)))
    (sm : SignalMessage) (P : Party) (rs1 : RatchetState) (ck : ChainKey) : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
  let (mkRes, rs2) := RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter .whisper rs1
  match mkRes with
  | .error .panic => .panic | .error _ => .err
  | .ok mkg =>
    match recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | .error (.panic _) => .panic | .error (.err _) => .err
    | .ok spqrOut =>
      match recvKeyToSalt? spqrOut.key with
      | none => .panic | some salt =>
        let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
        let serAddrs := serializeProtocolAddresses uuidTryParse (bytesOfString (partyAddressName P.other))
          ((1#8 : BitVec 8).zeroExtend 32) (bytesOfString (partyAddressName P)) ((1#8 : BitVec 8).zeroExtend 32)
        if !sm.verifyMacWithAddresses realCrypto.F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
        else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
          | none => .err | some pt => .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state }
              sd with pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey)

private theorem recordError_ne_panic {ty : MessageType} {e : SignalProtocolError} (h : e ≠ .panic) :
    SessionState.recordError ty e ≠ .panic := by
  intro hp; unfold SessionState.recordError at hp
  cases e <;> [cases hp; cases hp; cases hp; cases hp; cases hp; cases hp; cases hp; cases hp; cases hp; cases hp; cases hp; cases hp; exact h rfl]

private theorem modAfter_err {x : RecordExtras} {g : GhostState (List (BitVec 8))} {e : SignalProtocolError}
    {s : SessionState (List (BitVec 8))} {hsAfter : HrmEval (List (BitVec 8) × ProtoSessionData)} (hnp : e ≠ .panic) (herr : hsAfter = .err) :
    match ((Except.error e : Except SignalProtocolError (List (BitVec 8))), s) with
    | (.ok pt, s') => hsAfter = .ok (pt, .ofSession (pqSessionOf x { g with session := s' }))
    | (.error .panic, _) => hsAfter = .panic | (.error _, _) => hsAfter = .err := by
  cases e <;> first | exact herr | exact absurd rfl hnp

private theorem liftE_err_exec (e : SignalProtocolError) (f : List (BitVec 8) → Mut (SessionState (List (BitVec 8))) (List (BitVec 8)))
    (s : SessionState (List (BitVec 8))) : Mut.exec (liftE (.error e) >>= f) s = (.error e, s) := rfl
private theorem liftE_ok_exec (pt : List (BitVec 8)) (f : List (BitVec 8) → Mut (SessionState (List (BitVec 8))) (List (BitVec 8)))
    (s : SessionState (List (BitVec 8))) : Mut.exec (liftE (.ok pt) >>= f) s = Mut.exec (f pt) s := rfl
theorem eq_self_ex {α : Type} (x : α) : ∃ y, x = y := ⟨x, rfl⟩
private theorem mut_exec_throw_bind {σ α β : Type} (e : SignalProtocolError) (f : α → Mut σ β) (s : σ) : Mut.exec (throw e >>= f) s = (.error e, s) := rfl

theorem exec_trFromSessionState (s : SessionState (List (BitVec 8))) :
    Mut.exec TripleRatchet.fromSessionState s = match s.remoteIdentity with
      | none => (.error (.invalidSessionStructure .missingRemoteIdentity), { s with receiverChains := [], pqRatchetState := [] })
      | some rem => (.ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, 25000⟩,
          s.pqRatchetState, s.localIdentity, rem⟩, { s with receiverChains := [], pqRatchetState := [] }) := by
  rcases s with ⟨_, _, _ | _, _, _, _, _, _, _⟩ <;> rfl

private theorem tryDecrypt_tail_eq {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    {remIk : IdentityKey} {tr : TripleRatchet (List (BitVec 8))} {s_taken : SessionState (List (BitVec 8))}
    (_htr0 : Mut.exec TripleRatchet.fromSessionState g.session = (.ok tr, s_taken))
    (htr_rem : tr.remoteIdentityKey = remIk)
    (hs_id : s_taken.localIdentity = g.session.localIdentity ∧
      s_taken.remoteIdentity = g.session.remoteIdentity ∧ s_taken.sessionVersion = g.session.sessionVersion)
    (sm : SignalMessage) (msgType : MessageType) (rc : BitVec 256)
    (rs1 : RatchetState) (ck : ChainKey)
    (hens_ok : Mut.exec (TripleRatchet.onRatchet
      (RatchetState.ensureReceiverChain realCrypto sm.senderRatchetKey rc)) tr = (.ok ck, { tr with ratchet := rs1 })) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    let hsAfter := hsTryDecryptTail pops sd tr sm msgType g.party rs1 ck
    let ratAfter := ratTryDecryptTail sd tr sm g.party rs1 ck
    let dec := Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm msgType rc) tr
    (match dec.1 with
     | .ok pt => hsAfter = .ok (pt, .ofSession (pqSessionOf x
         { g with session := (dec.2.applyToSessionState s_taken).clearUnacknowledgedPreKeyMessage }))
     | .error e => (SessionState.recordError msgType e = .panic → hsAfter = .panic) ∧
                   (SessionState.recordError msgType e ≠ .panic → hsAfter = .err)) ∧
    (msgType = .whisper → ratAfter = match hsAfter with
      | .panic => .panic | .err => .err | .ok (pt, sd'') => .ok (pt, sd'', remIk)) := by
  intro sd hsAfter ratAfter p
  dsimp only [hsAfter, ratAfter, p, hsTryDecryptTail, ratTryDecryptTail]
  set dec := Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
    ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm msgType rc) tr with hdec_def
  clear_value dec; unfold TripleRatchet.decrypt at hdec_def; dsimp only at hdec_def
  rw [mut_exec_bind, hens_ok] at hdec_def; dsimp only at hdec_def; rw [mut_exec_bind, mut_exec_onRatchet] at hdec_def
  rcases hmk : RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType rs1 with ⟨e_mk | mkg, rs2⟩
  · have hmk' : Mut.exec (RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType) rs1 = (.error e_mk, rs2) := hmk
    rw [hmk'] at hdec_def; dsimp only at hdec_def; rw [hdec_def]; dsimp only
    cases e_mk <;> refine ⟨⟨?_, ?_⟩, fun hmt => by subst hmt; rw [hmk]⟩ <;>
      first | (intro _; rfl) | (intro hp; exact absurd hp (recordError_ne_panic nofun)) |
        (intro hnp; exact False.elim (hnp (by cases msgType <;> rfl)))
  · have hmk' : Mut.exec (RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType) rs1 = (.ok mkg, rs2) := hmk
    rw [hmk'] at hdec_def; dsimp only at hdec_def ⊢; rw [mut_exec_bind] at hdec_def
    have hg_tr : Mut.exec (get : Mut (TripleRatchet _) _) { tr with ratchet := rs2 } = (.ok { tr with ratchet := rs2 }, { tr with ratchet := rs2 }) := rfl
    rw [hg_tr] at hdec_def; dsimp only at hdec_def
    rw [show (pqxdhSpqrSession realPEParams).recvPanics = recvPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) from rfl,
        show (pqxdhSpqrSession realPEParams).recv = (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)).recv from rfl] at hdec_def
    unfold recvPanicsB toSpqrModel at hdec_def; dsimp only at hdec_def
    cases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | error spqrErr =>
      rw [hrv] at hdec_def
      cases spqrErr with
      | panic _ =>
        simp only [↓reduceIte, mut_exec_throw_bind] at hdec_def
        rw [hdec_def]; dsimp only [SessionState.recordError]
        exact ⟨⟨fun _ => rfl, fun h => absurd rfl h⟩, fun hmt => by subst hmt; rw [hmk]⟩
      | err er =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hdec_def
        obtain ⟨isd, hisd⟩ := eq_self_ex er.isStateDecode
        cases isd <;> {
          rw [hisd] at hdec_def; dsimp only at hdec_def; simp only [mut_exec_throw_bind] at hdec_def
          rw [hdec_def]; dsimp only
          exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩, fun hmt => by subst hmt; rw [hmk]⟩ }
    | ok spqrOut =>
      rw [hrv] at hdec_def; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hdec_def
      obtain ⟨salt, hsalt⟩ := Option.isSome_iff_exists.mp (recv_key_valid (spqrDeps realCrypto.F realPqxdhPrims.K) realCrypto.F tr.pqrState sm.pqRatchet hrv)
      rw [hsalt] at hdec_def ⊢; dsimp only at hdec_def ⊢
      rw [show evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt from rfl]
      rw [serializeAddrs_expected_party realPEParams g.party]
      obtain ⟨macOk, hmac⟩ := eq_self_ex (sm.verifyMacWithAddresses realCrypto.F
        ((pqxdhSessionParams realPEParams).expectedAddrs g.party)
        tr.remoteIdentityKey tr.localIdentityKey (mkg.generateKeys realCrypto.F salt).macKey)
      cases macOk with
      | false =>
        rw [hmac] at hdec_def ⊢; simp only [Bool.not_false, ↓reduceIte, mut_exec_throw_bind] at hdec_def
        rw [hdec_def]; dsimp only [Bool.not_false, ↓reduceIte]
        exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩, fun hmt => by
          subst hmt; rw [hmk]; dsimp only; rw [show evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt from rfl, hmac]; rfl⟩
      | true =>
        rw [hmac] at hdec_def ⊢; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec_def ⊢
        rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE]; rw [show realCrypto.D = aes256Dec from rfl] at hdec_def
        obtain ⟨decOpt, hdec⟩ := eq_self_ex (aesCbcDecrypt aes256Dec (mkg.generateKeys realCrypto.F salt).cipherKey
          (mkg.generateKeys realCrypto.F salt).iv sm.ciphertext)
        cases decOpt with
        | none =>
          rw [hdec] at hdec_def ⊢; dsimp only at hdec_def ⊢; rw [hdec_def]
          exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩, fun hmt => by
            subst hmt; rw [hmk]; dsimp only; rw [show evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt from rfl, hmac]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE, hdec]⟩
        | some pt =>
          rw [hdec] at hdec_def ⊢; dsimp only at hdec_def ⊢; simp only [mut_exec_bind] at hdec_def
          have hok_dec : dec = (.ok pt, { tr with ratchet := rs2, pqrState := spqrOut.state }) := hdec_def
          rw [hok_dec, hlaws.trSessionAfter_apply]; dsimp only
          have happly : ({ applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
              pendingPreKey := none, pendingKyberPreKey := none } : ProtoSessionData) =
            .ofSession (pqSessionOf x { g with session :=
              (({ tr with ratchet := rs2, pqrState := spqrOut.state }.applyToSessionState s_taken).clearUnacknowledgedPreKeyMessage) }) := by
            dsimp only [sd, applyTrProto, ProtoSessionData.ofSession, pqSessionOf, TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage]
            simp only [hs_id.1, hs_id.2.1, hs_id.2.2, Bool.false_eq_true, ↓reduceIte, Option.map_none]
          rw [happly]; refine ⟨rfl, fun hmt => ?_⟩
          subst hmt; rw [hmk]; dsimp only; rw [show evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt from rfl, hmac]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE, hdec]; dsimp only; rw [happly, htr_rem]

theorem evalTryDecrypt_eq_tryDecryptFromRecord {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    (hcl : SenderChainClamped g.session.senderChain)
    {remIk : IdentityKey} (hrem : g.session.remoteIdentity = some remIk)
    (sm : SignalMessage) (msgType : MessageType) (rc : BitVec 256)
    (hver : (if g.session.sessionVersion == 0#32 then 2#32 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    let rName := bytesOfString (partyAddressName g.party.other)
    let lName := bytesOfString (partyAddressName g.party)
    let hsRes := HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops
      sd sm msgType rName ((1#8 : BitVec 8).zeroExtend 32) lName ((1#8 : BitVec 8).zeroExtend 32) (keyToBytes32 rc)
    let modRes := SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm msgType rc g.session
    (match modRes with
     | (.ok pt, s') => hsRes = .ok (pt, .ofSession (pqSessionOf x { g with session := s' }))
     | (.error .panic, _) => hsRes = .panic
     | (.error _, _) => hsRes = .err) ∧
    (msgType = .whisper →
      RatchetDefs.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd sm rName 1#8 lName 1#8 (keyToBytes32 rc) =
      match hsRes with | .panic => .panic | .err => .err | .ok (pt, sd'') => .ok (pt, sd'', remIk)) := by
  intro sd rName lName hsRes modRes
  have hloc_dec : decodeIdentityKey sd.localIdentityPublic = .ok g.session.localIdentity := decodeIdentityKey_serialize _
  have hrem_ne : sd.remoteIdentityPublic.isEmpty = false := by dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; rfl
  have hrem_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok remIk := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; exact decodeIdentityKey_serialize remIk
  have hself_hs : HandshakeTryDecrypt0.evalIsSelfSend sd lName rName = false := by
    unfold HandshakeTryDecrypt0.evalIsSelfSend; rw [hloc_dec, hrem_ne, hrem_dec]; dsimp only
    exact isSameAccountBool_party_other g.party g.session.localIdentity remIk
  have hver_nat : ¬ (g.session.version.toNat ≠ sm.messageVersion.toNat) := by
    intro hne; apply hne; unfold SessionState.version
    have hv' : (if g.session.sessionVersion = 0 then 2 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32 := by
      by_cases h0 : g.session.sessionVersion = 0 <;> simp_all
    rw [hv', BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := sm.messageVersion.isLt; omega)]
  dsimp only [hsRes, modRes]
  unfold HandshakeTryDecrypt0.evalTryDecryptWithState RatchetDefs.evalTryDecryptWithState SessionState.tryDecryptFromRecord
  dsimp only; simp only [hver_nat, ↓reduceIte, hself_hs, hloc_dec, hrem_ne, hrem_dec, Bool.false_eq_true, Except.map]
  dsimp only [sd, rName, lName]
  simp only [isSameAccountBool_party_other g.party g.session.localIdentity remIk, hlaws.trExtract_false x g hcl]
  unfold SessionState.tryDecryptWithState; rw [mut_exec_bind]
  rcases htr0 : Mut.exec TripleRatchet.fromSessionState g.session with ⟨e0 | tr, s_taken⟩
  · dsimp only
    have he0_np : e0 ≠ .panic := by rw [exec_trFromSessionState, hrem] at htr0; cases htr0
    exact ⟨modAfter_err (recordError_ne_panic he0_np) rfl, fun _ => rfl⟩
  · dsimp only
    have htr_eq := htr0; rw [exec_trFromSessionState, hrem] at htr_eq
    injection htr_eq with h1 hs1; injection h1 with h1'
    have htr_rem : tr.remoteIdentityKey = remIk := by rw [← h1']
    have hs_id : s_taken.localIdentity = g.session.localIdentity ∧
        s_taken.remoteIdentity = g.session.remoteIdentity ∧ s_taken.sessionVersion = g.session.sessionVersion := by
      rw [← hs1]; exact ⟨rfl, hrem.symm, rfl⟩
    have hg_rs : Mut.exec (get : Mut RatchetState _) tr.ratchet = (.ok tr.ratchet, tr.ratchet) := rfl
    cases hfnd : tr.ratchet.findReceiverChainKey sm.senderRatchetKey with
    | error e =>
      have he_np : e ≠ .panic := by
        unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex at hfnd
        cases hfi : List.findIdx? (fun c => c.senderRatchetKey == sm.senderRatchetKey) tr.ratchet.receiverChains with
        | none => simp [hfi] at hfnd
        | some idx =>
          have hlt := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfi).1
          rw [hfi] at hfnd; dsimp only at hfnd; rw [List.getElem?_eq_getElem hlt] at hfnd
          obtain ⟨ckOpt, hck⟩ := eq_self_ex tr.ratchet.receiverChains[idx].chainKey
          cases ckOpt <;> simp only [hck] at hfnd
          · simp only [Except.error.injEq] at hfnd; rw [← hfnd]; decide
          · cases hfnd
      dsimp only [Except.toOption]
      have hdec_err : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm msgType rc) tr = (.error e, tr) := by
        unfold TripleRatchet.decrypt RatchetState.ensureReceiverChain; dsimp only
        rw [mut_exec_bind, mut_exec_onRatchet, mut_exec_bind, hg_rs]; dsimp only
        rw [mut_exec_bind, mut_exec_liftE, hfnd]
      rw [hdec_err, liftE_err_exec]; dsimp only
      exact ⟨modAfter_err (recordError_ne_panic he_np) rfl, fun _ => rfl⟩
    | ok optCk =>
      cases optCk with
      | some ck =>
        dsimp only [Except.toOption]
        obtain ⟨ht1, ht2⟩ := tryDecrypt_tail_eq hlaws x g htr0 htr_rem hs_id sm msgType rc tr.ratchet ck (by
          rw [mut_exec_onRatchet]; unfold RatchetState.ensureReceiverChain; rw [mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; rfl)
        dsimp only [hsTryDecryptTail, ratTryDecryptTail] at ht1 ht2; refine ⟨?_, ht2⟩
        rcases hdec : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams) ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm msgType rc) tr with ⟨e | pt, tr'⟩
        · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_err_exec]; dsimp only
          by_cases hp : SessionState.recordError msgType e = .panic <;> [ (rw [hp]; exact ht1.1 hp); exact modAfter_err hp (ht1.2 hp)]
        · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_ok_exec]; exact ht1
      | none =>
        dsimp only [Except.toOption]
        obtain ⟨hdh1, hdh2⟩ := evalDhRatchetStep_eq hlaws.toCliProtocolPureLaws tr.ratchet sm.senderRatchetKey rc
        rw [hdh2, hdh1]
        rcases hstep : Mut.exec (RatchetState.dhRatchetStep realCrypto sm.senderRatchetKey rc) tr.ratchet with ⟨e_dh | ck, rs1⟩
        · dsimp only [Except.toOption, Option.map]
          have hdec_err : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm msgType rc) tr = (.error e_dh, { tr with ratchet := rs1 }) := by
            unfold TripleRatchet.decrypt RatchetState.ensureReceiverChain; dsimp only
            rw [mut_exec_bind, mut_exec_onRatchet, mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; dsimp only; rw [hstep]
          rw [hdec_err, liftE_err_exec]; dsimp only
          have hnp_dh : e_dh ≠ .panic := by
            unfold RatchetState.dhRatchetStep rootCreateChain at hstep; rw [mut_exec_bind, hg_rs] at hstep; dsimp only at hstep
            obtain ⟨scOpt, hsc⟩ := eq_self_ex tr.ratchet.senderChain
            cases scOpt <;> simp only [hsc] at hstep; · injection hstep with he _; injection he with he'; rw [← he']; decide
            rename_i sc; rw [mut_exec_bind, show RatchetState.takeRootKey.exec tr.ratchet = (.ok tr.ratchet.rootKey, { tr.ratchet with rootKey := 0 }) from rfl] at hstep; dsimp only at hstep
            obtain ⟨c1, hc1⟩ := eq_self_ex (createChain realCrypto.F realCrypto.X tr.ratchet.rootKey sm.senderRatchetKey.bytes sc.ratchetKey.privateKey.bytes)
            cases c1 <;> rw [hc1, mut_exec_bind, mut_exec_liftE] at hstep; · simp only [Prod.mk.injEq, Except.error.injEq] at hstep; rw [← hstep.1]; decide
            rename_i p1; dsimp only at hstep
            obtain ⟨c2, hc2⟩ := eq_self_ex (createChain realCrypto.F realCrypto.X p1.1 sm.senderRatchetKey.bytes (KeyPair.generate realCrypto rc).privateKey.bytes)
            cases c2 <;> rw [hc2, mut_exec_bind, mut_exec_liftE] at hstep <;> [ (simp only [Prod.mk.injEq, Except.error.injEq] at hstep; rw [← hstep.1]; decide); cases hstep]
          exact ⟨modAfter_err (recordError_ne_panic hnp_dh) rfl, fun _ => rfl⟩
        · dsimp only [Except.toOption, Option.map]
          obtain ⟨ht1, ht2⟩ := tryDecrypt_tail_eq hlaws x g htr0 htr_rem hs_id sm msgType rc rs1 ck (by
            rw [mut_exec_onRatchet]; unfold RatchetState.ensureReceiverChain; rw [mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; dsimp only; rw [hstep])
          dsimp only [hsTryDecryptTail, ratTryDecryptTail] at ht1 ht2; refine ⟨?_, ht2⟩
          rcases hdec : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams) ((pqxdhSessionParams realPEParams).expectedAddrs g.party) sm msgType rc) tr with ⟨e | pt, tr'⟩
          · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_err_exec]; dsimp only
            by_cases hp : SessionState.recordError msgType e = .panic <;> [ (rw [hp]; exact ht1.1 hp); exact modAfter_err hp (ht1.2 hp)]
          · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_ok_exec]; exact ht1

/-! ## 2. Address-Parametric Generalizations (`sessDeserBounded_pqInputsFor`, `evalTryDecrypt_eq_tryDecryptFromRecord_for`) -/

theorem sessDeserBounded_pqInputsFor {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {cmd : CryptoVerification.SignalSession.Cmd} {extra : List (String × List (BitVec 8))}
    {coins stdin bs : List (BitVec 8)}
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra)
    (hget0 : dirGetOpt (initFsState (cliProcessInputs
        (pqInputsFor realPEParams aA aB st cmd extra coins stdin))).entries
      sessionsDirBytes [] (addressTextBytes (bytesOfString (addrOfParty aA aB st.party.other).name)
        (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)) = some bs)
    (hne : bs ≠ []) :
    sops.sessDeserBounded bs := by
  have hget := (dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f).2.2.2.2.1
  rw [ext_dirGetOpt_nil] at hget0; change StoresDefs.dirGetOpt _ StoresDefs.sessionsDirBytes [] _ = some bs at hget0
  rw [hget] at hget0
  cases hs : st.session with
  | none => rw [hs] at hget0; injection hget0 with h; exact absurd h.symm hne
  | some xg =>
    rcases xg with ⟨x, g⟩; rw [hs] at hget0; injection hget0 with h; subst h
    obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
    exact hlaws.sessDeserBounded_record hR hsess

private noncomputable def hsTryDecryptTailFor (pops : CliProtocolModelOps) (aA aB : Address)
    (sd : ProtoSessionData) (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (msgType : MessageType) (P : Party) (rs1 : RatchetState) (ck : ChainKey) :
    HrmEval (List (BitVec 8) × ProtoSessionData) :=
  let (mkRes, rs2) := RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType rs1
  match mkRes with
  | .error .panic => .panic | .error _ => .err
  | .ok mkg =>
    match recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | .error (.panic _) => .panic | .error (.err _) => .err
    | .ok spqrOut =>
      match recvKeyToSalt? spqrOut.key with
      | none => .panic | some salt =>
        let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
        let serAddrs := serializeProtocolAddresses uuidTryParse
          (bytesOfString (addrOfParty aA aB P.other).name)
          ((BitVec.ofNat 8 (addrOfParty aA aB P.other).device).zeroExtend 32)
          (bytesOfString (addrOfParty aA aB P).name)
          ((BitVec.ofNat 8 (addrOfParty aA aB P).device).zeroExtend 32)
        if !sm.verifyMacWithAddresses realCrypto.F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
        else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
          | none => .err | some pt => .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state }
              (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none })

private noncomputable def ratTryDecryptTailFor (aA aB : Address) (sd : ProtoSessionData)
    (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage) (P : Party) (rs1 : RatchetState)
    (ck : ChainKey) : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
  let (mkRes, rs2) := RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter .whisper rs1
  match mkRes with
  | .error .panic => .panic | .error _ => .err
  | .ok mkg =>
    match recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | .error (.panic _) => .panic | .error (.err _) => .err
    | .ok spqrOut =>
      match recvKeyToSalt? spqrOut.key with
      | none => .panic | some salt =>
        let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
        let serAddrs := serializeProtocolAddresses uuidTryParse
          (bytesOfString (addrOfParty aA aB P.other).name)
          ((BitVec.ofNat 8 (addrOfParty aA aB P.other).device).zeroExtend 32)
          (bytesOfString (addrOfParty aA aB P).name)
          ((BitVec.ofNat 8 (addrOfParty aA aB P).device).zeroExtend 32)
        if !sm.verifyMacWithAddresses realCrypto.F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
        else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
          | none => .err | some pt => .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state }
              sd with pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey)

private theorem tryDecrypt_tail_eq_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    {remIk : IdentityKey} {tr : TripleRatchet (List (BitVec 8))} {s_taken : SessionState (List (BitVec 8))}
    (_htr0 : Mut.exec TripleRatchet.fromSessionState g.session = (.ok tr, s_taken))
    (htr_rem : tr.remoteIdentityKey = remIk)
    (hs_id : s_taken.localIdentity = g.session.localIdentity ∧
      s_taken.remoteIdentity = g.session.remoteIdentity ∧ s_taken.sessionVersion = g.session.sessionVersion)
    (sm : SignalMessage) (msgType : MessageType) (rc : BitVec 256)
    (rs1 : RatchetState) (ck : ChainKey)
    (hens_ok : Mut.exec (TripleRatchet.onRatchet
      (RatchetState.ensureReceiverChain realCrypto sm.senderRatchetKey rc)) tr = (.ok ck, { tr with ratchet := rs1 })) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    let hsAfter := hsTryDecryptTailFor pops aA aB sd tr sm msgType g.party rs1 ck
    let ratAfter := ratTryDecryptTailFor aA aB sd tr sm g.party rs1 ck
    let dec := Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr
    (match dec.1 with
     | .ok pt => hsAfter = .ok (pt, .ofSession (pqSessionOf x
         { g with session := (dec.2.applyToSessionState s_taken).clearUnacknowledgedPreKeyMessage }))
     | .error e => (SessionState.recordError msgType e = .panic → hsAfter = .panic) ∧
                   (SessionState.recordError msgType e ≠ .panic → hsAfter = .err)) ∧
    (msgType = .whisper → ratAfter = match hsAfter with
      | .panic => .panic | .err => .err | .ok (pt, sd'') => .ok (pt, sd'', remIk)) := by
  intro sd hsAfter ratAfter p
  dsimp only [hsAfter, ratAfter, p, hsTryDecryptTailFor, ratTryDecryptTailFor]
  set dec := Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
    ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr with hdec_def
  clear_value dec; unfold TripleRatchet.decrypt at hdec_def; dsimp only at hdec_def
  rw [mut_exec_bind, hens_ok] at hdec_def; dsimp only at hdec_def; rw [mut_exec_bind, mut_exec_onRatchet] at hdec_def
  rcases hmk : RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType rs1 with ⟨e_mk | mkg, rs2⟩
  · have hmk' : Mut.exec (RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType) rs1 = (.error e_mk, rs2) := hmk
    rw [hmk'] at hdec_def; dsimp only at hdec_def; rw [hdec_def]; dsimp only
    cases e_mk <;> refine ⟨⟨?_, ?_⟩, fun hmt => by subst hmt; rw [hmk]⟩ <;>
      first | (intro _; rfl) | (intro hp; exact absurd hp (recordError_ne_panic nofun)) |
        (intro hnp; exact False.elim (hnp (by cases msgType <;> rfl)))
  · have hmk' : Mut.exec (RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType) rs1 = (.ok mkg, rs2) := hmk
    rw [hmk'] at hdec_def; dsimp only at hdec_def ⊢; rw [mut_exec_bind] at hdec_def
    have hg_tr : Mut.exec (get : Mut (TripleRatchet _) _) { tr with ratchet := rs2 } = (.ok { tr with ratchet := rs2 }, { tr with ratchet := rs2 }) := rfl
    rw [hg_tr] at hdec_def; dsimp only at hdec_def
    rw [show (pqxdhSpqrSession realPEParams).recvPanics = recvPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) from rfl,
        show (pqxdhSpqrSession realPEParams).recv = (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)).recv from rfl] at hdec_def
    unfold recvPanicsB toSpqrModel at hdec_def; dsimp only at hdec_def
    cases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | error spqrErr =>
      rw [hrv] at hdec_def
      cases spqrErr with
      | panic _ =>
        simp only [↓reduceIte, mut_exec_throw_bind] at hdec_def
        rw [hdec_def]; dsimp only [SessionState.recordError]
        exact ⟨⟨fun _ => rfl, fun h => absurd rfl h⟩, fun hmt => by subst hmt; rw [hmk]⟩
      | err er =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hdec_def
        obtain ⟨isd, hisd⟩ := eq_self_ex er.isStateDecode
        cases isd <;> {
          rw [hisd] at hdec_def; dsimp only at hdec_def; simp only [mut_exec_throw_bind] at hdec_def
          rw [hdec_def]; dsimp only
          exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩, fun hmt => by subst hmt; rw [hmk]⟩ }
    | ok spqrOut =>
      rw [hrv] at hdec_def; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hdec_def
      obtain ⟨salt, hsalt⟩ := Option.isSome_iff_exists.mp (recv_key_valid (spqrDeps realCrypto.F realPqxdhPrims.K) realCrypto.F tr.pqrState sm.pqRatchet hrv)
      rw [hsalt] at hdec_def ⊢; dsimp only at hdec_def ⊢
      rw [show evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt from rfl]
      rw [serializeAddrs_expected_for realPEParams aA aB hpair g.party]
      obtain ⟨macOk, hmac⟩ := eq_self_ex (sm.verifyMacWithAddresses realCrypto.F
        ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party)
        tr.remoteIdentityKey tr.localIdentityKey (mkg.generateKeys realCrypto.F salt).macKey)
      cases macOk with
      | false =>
        rw [hmac] at hdec_def ⊢; simp only [Bool.not_false, ↓reduceIte, mut_exec_throw_bind] at hdec_def
        rw [hdec_def]; dsimp only [Bool.not_false, ↓reduceIte]
        exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩, fun hmt => by
          subst hmt; rw [hmk]; dsimp only; rw [show evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt from rfl, hmac]; rfl⟩
      | true =>
        rw [hmac] at hdec_def ⊢; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec_def ⊢
        rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE]; rw [show realCrypto.D = aes256Dec from rfl] at hdec_def
        obtain ⟨decOpt, hdec⟩ := eq_self_ex (aesCbcDecrypt aes256Dec (mkg.generateKeys realCrypto.F salt).cipherKey
          (mkg.generateKeys realCrypto.F salt).iv sm.ciphertext)
        cases decOpt with
        | none =>
          rw [hdec] at hdec_def ⊢; dsimp only at hdec_def ⊢; rw [hdec_def]
          exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩, fun hmt => by
            subst hmt; rw [hmk]; dsimp only; rw [show evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt from rfl, hmac]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE, hdec]⟩
        | some pt =>
          rw [hdec] at hdec_def ⊢; dsimp only at hdec_def ⊢; simp only [mut_exec_bind] at hdec_def
          have hok_dec : dec = (.ok pt, { tr with ratchet := rs2, pqrState := spqrOut.state }) := hdec_def
          rw [hok_dec, hlaws.trSessionAfter_apply]; dsimp only
          have happly : ({ applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
              pendingPreKey := none, pendingKyberPreKey := none } : ProtoSessionData) =
            .ofSession (pqSessionOf x { g with session :=
              (({ tr with ratchet := rs2, pqrState := spqrOut.state }.applyToSessionState s_taken).clearUnacknowledgedPreKeyMessage) }) := by
            dsimp only [sd, applyTrProto, ProtoSessionData.ofSession, pqSessionOf, TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage]
            simp only [hs_id.1, hs_id.2.1, hs_id.2.2, Bool.false_eq_true, ↓reduceIte, Option.map_none]
          rw [happly]; refine ⟨rfl, fun hmt => ?_⟩
          subst hmt; rw [hmk]; dsimp only; rw [show evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt from rfl, hmac]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE, hdec]; dsimp only; rw [happly, htr_rem]

theorem evalTryDecrypt_eq_tryDecryptFromRecord_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    (hcl : SenderChainClamped g.session.senderChain)
    {remIk : IdentityKey} (hrem : g.session.remoteIdentity = some remIk)
    (sm : SignalMessage) (msgType : MessageType) (rc : BitVec 256)
    (hver : (if g.session.sessionVersion == 0#32 then 2#32 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    let rName := bytesOfString (addrOfParty aA aB g.party.other).name
    let rDev := BitVec.ofNat 8 (addrOfParty aA aB g.party.other).device
    let lName := bytesOfString (addrOfParty aA aB g.party).name
    let lDev := BitVec.ofNat 8 (addrOfParty aA aB g.party).device
    let hsRes := HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops
      sd sm msgType rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 rc)
    let modRes := SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc g.session
    (match modRes with
     | (.ok pt, s') => hsRes = .ok (pt, .ofSession (pqSessionOf x { g with session := s' }))
     | (.error .panic, _) => hsRes = .panic
     | (.error _, _) => hsRes = .err) ∧
    (msgType = .whisper →
      RatchetDefs.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd sm rName rDev lName lDev (keyToBytes32 rc) =
      match hsRes with | .panic => .panic | .err => .err | .ok (pt, sd'') => .ok (pt, sd'', remIk)) := by
  intro sd rName rDev lName lDev hsRes modRes
  have hloc_dec : decodeIdentityKey sd.localIdentityPublic = .ok g.session.localIdentity := decodeIdentityKey_serialize _
  have hrem_ne : sd.remoteIdentityPublic.isEmpty = false := by dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; rfl
  have hrem_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok remIk := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; exact decodeIdentityKey_serialize remIk
  have hself_hs : HandshakeTryDecrypt0.evalIsSelfSend sd lName rName = false := by
    unfold HandshakeTryDecrypt0.evalIsSelfSend; rw [hloc_dec, hrem_ne, hrem_dec]; dsimp only
    exact isSameAccountBool_validPair hpair g.party g.session.localIdentity remIk
  have hver_nat : ¬ (g.session.version.toNat ≠ sm.messageVersion.toNat) := by
    intro hne; apply hne; unfold SessionState.version
    have hv' : (if g.session.sessionVersion = 0 then 2 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32 := by
      by_cases h0 : g.session.sessionVersion = 0 <;> simp_all
    rw [hv', BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := sm.messageVersion.isLt; omega)]
  dsimp only [hsRes, modRes]
  unfold HandshakeTryDecrypt0.evalTryDecryptWithState RatchetDefs.evalTryDecryptWithState SessionState.tryDecryptFromRecord
  dsimp only; simp only [hver_nat, ↓reduceIte, hself_hs, hloc_dec, hrem_ne, hrem_dec, Bool.false_eq_true, Except.map]
  dsimp only [sd, rName, rDev, lName, lDev]
  simp only [isSameAccountBool_validPair hpair g.party g.session.localIdentity remIk, hlaws.trExtract_false x g hcl]
  unfold SessionState.tryDecryptWithState; rw [mut_exec_bind]
  rcases htr0 : Mut.exec TripleRatchet.fromSessionState g.session with ⟨e0 | tr, s_taken⟩
  · dsimp only
    have he0_np : e0 ≠ .panic := by rw [exec_trFromSessionState, hrem] at htr0; cases htr0
    exact ⟨modAfter_err (recordError_ne_panic he0_np) rfl, fun _ => rfl⟩
  · dsimp only
    have htr_eq := htr0; rw [exec_trFromSessionState, hrem] at htr_eq
    injection htr_eq with h1 hs1; injection h1 with h1'
    have htr_rem : tr.remoteIdentityKey = remIk := by rw [← h1']
    have hs_id : s_taken.localIdentity = g.session.localIdentity ∧
        s_taken.remoteIdentity = g.session.remoteIdentity ∧ s_taken.sessionVersion = g.session.sessionVersion := by
      rw [← hs1]; exact ⟨rfl, hrem.symm, rfl⟩
    have hg_rs : Mut.exec (get : Mut RatchetState _) tr.ratchet = (.ok tr.ratchet, tr.ratchet) := rfl
    cases hfnd : tr.ratchet.findReceiverChainKey sm.senderRatchetKey with
    | error e =>
      have he_np : e ≠ .panic := by
        unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex at hfnd
        cases hfi : List.findIdx? (fun c => c.senderRatchetKey == sm.senderRatchetKey) tr.ratchet.receiverChains with
        | none => simp [hfi] at hfnd
        | some idx =>
          have hlt := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfi).1
          rw [hfi] at hfnd; dsimp only at hfnd; rw [List.getElem?_eq_getElem hlt] at hfnd
          obtain ⟨ckOpt, hck⟩ := eq_self_ex tr.ratchet.receiverChains[idx].chainKey
          cases ckOpt <;> simp only [hck] at hfnd
          · simp only [Except.error.injEq] at hfnd; rw [← hfnd]; decide
          · cases hfnd
      dsimp only [Except.toOption]
      have hdec_err : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr = (.error e, tr) := by
        unfold TripleRatchet.decrypt RatchetState.ensureReceiverChain; dsimp only
        rw [mut_exec_bind, mut_exec_onRatchet, mut_exec_bind, hg_rs]; dsimp only
        rw [mut_exec_bind, mut_exec_liftE, hfnd]
      rw [hdec_err, liftE_err_exec]; dsimp only
      exact ⟨modAfter_err (recordError_ne_panic he_np) rfl, fun _ => rfl⟩
    | ok optCk =>
      cases optCk with
      | some ck =>
        dsimp only [Except.toOption]
        obtain ⟨ht1, ht2⟩ := tryDecrypt_tail_eq_for hlaws hpair x g htr0 htr_rem hs_id sm msgType rc tr.ratchet ck (by
          rw [mut_exec_onRatchet]; unfold RatchetState.ensureReceiverChain; rw [mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; rfl)
        dsimp only [hsTryDecryptTailFor, ratTryDecryptTailFor] at ht1 ht2; refine ⟨?_, ht2⟩
        rcases hdec : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams) ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr with ⟨e | pt, tr'⟩
        · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_err_exec]; dsimp only
          by_cases hp : SessionState.recordError msgType e = .panic <;> [ (rw [hp]; exact ht1.1 hp); exact modAfter_err hp (ht1.2 hp)]
        · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_ok_exec]; exact ht1
      | none =>
        dsimp only [Except.toOption]
        obtain ⟨hdh1, hdh2⟩ := evalDhRatchetStep_eq hlaws.toLegacy.toCliProtocolPureLaws tr.ratchet sm.senderRatchetKey rc
        rw [hdh2, hdh1]
        rcases hstep : Mut.exec (RatchetState.dhRatchetStep realCrypto sm.senderRatchetKey rc) tr.ratchet with ⟨e_dh | ck, rs1⟩
        · dsimp only [Except.toOption, Option.map]
          have hdec_err : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr = (.error e_dh, { tr with ratchet := rs1 }) := by
            unfold TripleRatchet.decrypt RatchetState.ensureReceiverChain; dsimp only
            rw [mut_exec_bind, mut_exec_onRatchet, mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; dsimp only; rw [hstep]
          rw [hdec_err, liftE_err_exec]; dsimp only
          have hnp_dh : e_dh ≠ .panic := by
            unfold RatchetState.dhRatchetStep rootCreateChain at hstep; rw [mut_exec_bind, hg_rs] at hstep; dsimp only at hstep
            obtain ⟨scOpt, hsc⟩ := eq_self_ex tr.ratchet.senderChain
            cases scOpt <;> simp only [hsc] at hstep; · injection hstep with he _; injection he with he'; rw [← he']; decide
            rename_i sc; rw [mut_exec_bind, show RatchetState.takeRootKey.exec tr.ratchet = (.ok tr.ratchet.rootKey, { tr.ratchet with rootKey := 0 }) from rfl] at hstep; dsimp only at hstep
            obtain ⟨c1, hc1⟩ := eq_self_ex (createChain realCrypto.F realCrypto.X tr.ratchet.rootKey sm.senderRatchetKey.bytes sc.ratchetKey.privateKey.bytes)
            cases c1 <;> rw [hc1, mut_exec_bind, mut_exec_liftE] at hstep; · simp only [Prod.mk.injEq, Except.error.injEq] at hstep; rw [← hstep.1]; decide
            rename_i p1; dsimp only at hstep
            obtain ⟨c2, hc2⟩ := eq_self_ex (createChain realCrypto.F realCrypto.X p1.1 sm.senderRatchetKey.bytes (KeyPair.generate realCrypto rc).privateKey.bytes)
            cases c2 <;> rw [hc2, mut_exec_bind, mut_exec_liftE] at hstep <;> [ (simp only [Prod.mk.injEq, Except.error.injEq] at hstep; rw [← hstep.1]; decide); cases hstep]
          exact ⟨modAfter_err (recordError_ne_panic hnp_dh) rfl, fun _ => rfl⟩
        · dsimp only [Except.toOption, Option.map]
          obtain ⟨ht1, ht2⟩ := tryDecrypt_tail_eq_for hlaws hpair x g htr0 htr_rem hs_id sm msgType rc rs1 ck (by
            rw [mut_exec_onRatchet]; unfold RatchetState.ensureReceiverChain; rw [mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; dsimp only; rw [hstep])
          dsimp only [hsTryDecryptTailFor, ratTryDecryptTailFor] at ht1 ht2; refine ⟨?_, ht2⟩
          rcases hdec : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams) ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr with ⟨e | pt, tr'⟩
          · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_err_exec]; dsimp only
            by_cases hp : SessionState.recordError msgType e = .panic <;> [ (rw [hp]; exact ht1.1 hp); exact modAfter_err hp (ht1.2 hp)]
          · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_ok_exec]; exact ht1

end LibsignalBinary.Proofs.Cli.MainBridge5a
