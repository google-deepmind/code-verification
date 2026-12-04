/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge6 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0

/-!
# CLI Pre-Key `recv` Domain & Evaluator Bridges (`Cli.MainBridge7`)

Assembles `handshakeDecPrekeyDom` and `handshakeDecPrekeyEval` bridges (`{,_for}`) across all
pre-key `recv` clauses (`untypedReject`, `matchingPathB`, `validMatch`, and `validOver` /
`canonicalNoMatch`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge7

open Arm64
open Arm64.Process (bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (ChainKey GhostState IdentityKey MessageKeyGenerator MessageType PublicKey ReceiverChain SenderChain SessionState initializeRecipientSession)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (encodeKey protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.E2E (LocalIdentity PreKeyMessageFields ReachablePqxdhSession RecordExtras UnreachedPqxdhPrimitives acceptInput bytesField encChainKey encMessageKey encReceiverChain encSenderChain encStateUnderExtras encodeRecordUnderExtras keyPairOf lenField modelPrims msgField ofU8 partyAddressName pqxdhSessionParams pqxdhSpqrSession recvPrekeyState responderRecordExtras uint32Field wirePrekey)
open CryptoVerification.SignalSession (Address PqParty PqSessionMatches PqxdhPartyInSpecDomain baseKeysBytes bundleDir cliProcessInputs encodeDir fileCapBytes filesOf fsView markKyberUsed partyAddress pqInputs pqRecvInputs pqRecvPrekeyModel preKeysNamedBy realCrypto realPEParams realPqxdhPrims removeOpk sessionFile stdinCapBytes)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Protocol.BundlePure (privateKeyClamped_keyPairOf reachPq_senderChainClamped)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainKeyData ProtoMessageKeyData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (SenderChainClamped)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState addressTextBytes decimalBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (SpkFileBounded baseKeysSuffixBytes dirGetOpt dirUpsert evalLoadSession evalMarkKyberUsed evalPeerIdentity lastResortKyberDirBytes oneTimeKyberDirBytes sessionsDirBytes signedPreKeysDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.MainExecDefs (CommitStoresValid commitStoresEntries)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (SessionStructureArchiveBounded encodeSessionStructure)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeProcessPrekeyEval)
open LibsignalBinary.Proofs.Cli.Spec (SessMatchesPm noMatchRecordBytes pkToE? pqRecvMatchingPmModel pqSessionOf)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair ValidCliAddress addrOfParty addrOfParty_partyAddress encodeDirFor encodeDirFor_partyAddress isAciUuid_length pqInputsFor pqInputsFor_partyAddress pqRecvInputsFor pqRecvInputsFor_partyAddress pqRecvMatchingPmModelFor pqRecvPrekeyModelFor pqRecvPrekeyModelFor_partyAddress pqxdhSessionParamsFor pqxdhSessionParamsFor_partyAddress reachablePqxdhSessionFor_partyAddress_iff recvPrekeyStateFor validAddressPair_partyAddress)
open LibsignalBinary.Proofs.Cli.MainBridge2 (reachPqFor_invCli serviceIdParse_validCliName validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge2b (dirValidRead_pqInputsFor spkFileBounded_pqInputs spkFileBounded_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge3 (reachPqFor_encodeRecord_le_1209331_of_eq)
open LibsignalBinary.Proofs.Cli.MainBridge3b (commit_peer_session_fsView_for evalMarkKyberUsed_pqInputs evalMarkKyberUsed_pqInputsFor ext_dirValidRead_nil ext_spkFileBounded_nil storesEval_pqInputs storesEval_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge3c (sessionDataBounded_of_parts sessionDataParts_reachPqFor)
open LibsignalBinary.Proofs.Cli.MainBridge4 (commit_prekey_recv_fsView commit_prekey_recv_fsView_for noMatchRecordBytes_length_le_for reachPqFor_of_tryDecrypt)
open LibsignalBinary.Proofs.Cli.MainBridge5 (CliProtocolFullLaws CliProtocolFullLawsFor decodeIdentityKey_serialize evalLoadSession_pqInputs evalLoadSession_pqInputsFor pksmParse_bounds sessMatchesPm_iff_pqSessionMatches)
open LibsignalBinary.Proofs.Cli.MainBridge5b (evalTryDecrypt_eq_tryDecryptFromRecord evalTryDecrypt_eq_tryDecryptFromRecord_for reachPqFor_senderChainClamped sessDeserBounded_pqInputs sessDeserBounded_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge6 (bobPrekeyInitOpt bundleFlat_nil eq_self_ex identityKey_beq_eq_decide nil_dirs_bundle pkToE?_inv pksmParse_inner_tryFrom processPrekey_typed_eq processPrekey_typed_eq_for processPrekey_untyped_none processPrekey_untyped_none_for sessionTargetReady_of_bobInit sessionTargetReady_of_bobInit_for sessionTargetReady_of_reachPq sessionTargetReady_of_reachPqFor)

/-! ## 1. Canonical `encodeSessionStructure` Equivalence, Archive Bounds, & `handshakeDecPrekeyDom` -/

private theorem bytesOfString_validCliName_length {a : Address} (h : ValidCliAddress a) :
    (bytesOfString a.name).length = 36 := by
  simp [bytesOfString, isAciUuid_length h.1]

private theorem addrOfParty_partyAddress_name (P : Party) :
    (addrOfParty (partyAddress .A) (partyAddress .B) P).name = partyAddressName P := by
  cases P <;> rfl

private theorem addrOfParty_partyAddress_dev (P : Party) :
    BitVec.ofNat 8 (addrOfParty (partyAddress .A) (partyAddress .B) P).device = 1#8 := by
  cases P <;> rfl

private theorem partyAddress_name (P : Party) : (partyAddress P).name = partyAddressName P := rfl
private theorem partyAddress_dev (P : Party) : BitVec.ofNat 8 (partyAddress P).device = 1#8 := rfl

private theorem pqRecvInputsFor_partyAddress_eq (st : PqParty) (c : List (BitVec 8)) (rc : BitVec 256) :
    pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) st c rc =
      pqInputs realPEParams st (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc) c := by
  unfold pqRecvInputsFor; rw [addrOfParty_partyAddress, pqInputsFor_partyAddress]

private theorem pqRecvMatchingPmModelFor_partyAddress (st : PqParty)
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (pm : PreKeySignalMessage) (rc : BitVec 256) :
    pqRecvMatchingPmModelFor realPEParams (partyAddress .A) (partyAddress .B) st x g pm rc =
      pqRecvMatchingPmModel realPEParams st x g pm rc := rfl

private theorem encState_clr_le_1209331_for {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀) (hsess : g₀.session = g.session) :
    (encStateUnderExtras x { g.session with pendingPreKey := false }).length ≤ 1209331 := by
  have hrec := reachPqFor_encodeRecord_le_1209331_of_eq hR rfl
  set s_clr : SessionState (List (BitVec 8)) := { g.session with pendingPreKey := false }
  have hclr : (encStateUnderExtras x s_clr).length ≤ (encStateUnderExtras x g₀.session).length := by
    dsimp only [s_clr]; rw [← hsess]; unfold encStateUnderExtras
    by_cases hp : g₀.session.pendingPreKey
    · simp only [hp, ↓reduceIte, Bool.false_eq_true]; unfold msgField
      simp only [List.length_append, List.length_nil]; omega
    · simp [hp]
  have hfull : (encStateUnderExtras x g₀.session).length ≤
      (encodeRecordUnderExtras (fun _ => x) g₀).length := by
    unfold encodeRecordUnderExtras msgField lenField; dsimp only; simp only [List.length_append]; omega
  omega

private theorem encodeProto3U32_eq (tag : Nat) (tb : BitVec 8) (ht : encodeKey tag .varint = [tb]) (v : BitVec 32) :
    uint32Field tag v = HandshakeDecryptPrekeyPrev0.encodeProto3U32 tb v := by
  unfold uint32Field HandshakeDecryptPrekeyPrev0.encodeProto3U32; rw [ht]; rfl
private theorem encodeProto3Bytes_eq (tag : Nat) (tb : BitVec 8) (ht : encodeKey tag .lengthDelimited = [tb]) (bs : List (BitVec 8)) :
    bytesField tag bs = HandshakeDecryptPrekeyPrev0.encodeProto3Bytes tb bs := by
  cases bs <;> simp [bytesField, lenField, HandshakeDecryptPrekeyPrev0.encodeProto3Bytes, ht]
private theorem encodeDelimited_eq (tag : Nat) (tb : BitVec 8) (ht : encodeKey tag .lengthDelimited = [tb]) (bs : List (BitVec 8)) :
    lenField tag bs = HandshakeDecryptPrekeyPrev0.encodeDelimited tb bs := by
  simp [lenField, HandshakeDecryptPrekeyPrev0.encodeDelimited, ht]
private theorem encodeChainKey_eq (ck : ChainKey) : encChainKey ck = HandshakeDecryptPrekeyPrev0.encodeChainKey (.ofChainKey ck) := by
  unfold encChainKey HandshakeDecryptPrekeyPrev0.encodeChainKey ProtoChainKeyData.ofChainKey
  rw [encodeProto3U32_eq 1 0x08#8 rfl, encodeProto3Bytes_eq 2 0x12#8 rfl]
private theorem encodeMessageKey_eq (mk : MessageKeyGenerator) : encMessageKey mk = HandshakeDecryptPrekeyPrev0.encodeMessageKey (.ofGenerator mk) := by
  unfold encMessageKey HandshakeDecryptPrekeyPrev0.encodeMessageKey ProtoMessageKeyData.ofGenerator
  rw [encodeProto3U32_eq 1 0x08#8 rfl, encodeProto3Bytes_eq 5 0x2a#8 rfl]
  simp [HandshakeDecryptPrekeyPrev0.encodeProto3Bytes]

private theorem encodeMessageKeyList_eq (mks : List MessageKeyGenerator) :
    (mks.map fun mk => lenField 4 (encMessageKey mk)).flatten =
      HandshakeDecryptPrekeyPrev0.encodeMessageKeyList (mks.map .ofGenerator) := by
  induction mks with
  | nil => rfl
  | cons mk mks ih =>
    dsimp only [List.map, List.flatten, HandshakeDecryptPrekeyPrev0.encodeMessageKeyList]
    rw [encodeMessageKey_eq, encodeDelimited_eq 4 0x22#8 rfl, ih]; rfl

private theorem encodeSenderChain_eq (sc : Option SenderChain) :
    msgField 6 (sc.map encSenderChain) =
      HandshakeDecryptPrekeyPrev0.encodeOptChain (sc.map .ofSenderChain) := by
  cases sc with
  | none => rfl
  | some c =>
    dsimp only [Option.map, msgField, HandshakeDecryptPrekeyPrev0.encodeOptChain, encSenderChain,
      HandshakeDecryptPrekeyPrev0.encodeChainRaw, ProtoChainData.ofSenderChain,
      HandshakeDecryptPrekeyPrev0.encodeOptChainKey, HandshakeDecryptPrekeyPrev0.encodeMessageKeyList]
    rw [encodeDelimited_eq 6 0x32#8 rfl, encodeProto3Bytes_eq 1 0x0a#8 rfl,
      encodeProto3Bytes_eq 2 0x12#8 rfl, encodeDelimited_eq 3 0x1a#8 rfl, encodeChainKey_eq]
    simp

private theorem encodeReceiverChains_eq (rcs : List ReceiverChain) :
    (rcs.map fun c => lenField 7 (encReceiverChain c)).flatten =
      HandshakeDecryptPrekeyPrev0.encodeChainList (rcs.map .ofReceiverChain) := by
  induction rcs with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [List.map, List.flatten, HandshakeDecryptPrekeyPrev0.encodeChainList]
    rw [← ih, encodeDelimited_eq 7 0x3a#8 rfl]; congr 2
    unfold encReceiverChain HandshakeDecryptPrekeyPrev0.encodeChainRaw ProtoChainData.ofReceiverChain
    rw [encodeProto3Bytes_eq 1 0x0a#8 rfl,
      show HandshakeDecryptPrekeyPrev0.encodeProto3Bytes 0x12#8 [] = [] from rfl,
      List.append_nil, ← encodeMessageKeyList_eq]
    cases c.chainKey with
    | none => rfl
    | some ck =>
      dsimp only [Option.map, msgField, HandshakeDecryptPrekeyPrev0.encodeOptChainKey]
      rw [encodeDelimited_eq 3 0x1a#8 rfl, encodeChainKey_eq]

private theorem encodeSessionStructure_ofSession_clear (x : RecordExtras) (g : GhostState (List (BitVec 8))) :
    encodeSessionStructure
        { ProtoSessionData.ofSession (pqSessionOf x g) with
          pendingPreKey := none, pendingKyberPreKey := none } =
      encStateUnderExtras x { g.session with pendingPreKey := false } := by
  unfold encStateUnderExtras encodeSessionStructure ProtoSessionData.ofSession pqSessionOf
  simp only [Bool.false_eq_true, ↓reduceIte,
    HandshakeDecryptPrekeyPrev0.encodeOptPendingPreKey,
    HandshakeDecryptPrekeyPrev0.encodeOptPendingKyber]
  rw [show msgField 9 none = [] from rfl, show msgField 14 none = [] from rfl,
    encodeProto3U32_eq 1 0x08#8 rfl, encodeProto3Bytes_eq 2 0x12#8 rfl,
    encodeProto3Bytes_eq 3 0x1a#8 rfl, encodeProto3Bytes_eq 4 0x22#8 rfl,
    encodeProto3U32_eq 5 0x28#8 rfl, encodeSenderChain_eq, encodeReceiverChains_eq,
    encodeProto3U32_eq 10 0x50#8 rfl, encodeProto3U32_eq 11 0x58#8 rfl,
    encodeProto3Bytes_eq 13 0x6a#8 rfl, encodeProto3Bytes_eq 15 0x7a#8 rfl]

theorem sessionStructureArchiveBounded_of_reachPqFor {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀) (hsess : g₀.session = g.session) :
    let oldSd := { ProtoSessionData.ofSession (pqSessionOf x g) with
      pendingPreKey := none, pendingKyberPreKey := none }
    encodeSessionStructure oldSd =
      encStateUnderExtras x { g.session with pendingPreKey := false } ∧
    oldSd.sessionVersion = 4#32 ∧
    SessionStructureArchiveBounded oldSd := by
  intro oldSd
  have inv := reachPqFor_invCli hR
  have henc := encodeSessionStructure_ofSession_clear x g
  have hlen := encState_clr_le_1209331_for hR hsess
  obtain ⟨_, _, _, hpq, hl1, hl2, hl3, hl4, hrc5, hrcs, hsc, _, _⟩ :=
    sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess)
  refine ⟨henc, by dsimp only [oldSd, ProtoSessionData.ofSession, pqSessionOf]; exact hsess ▸ inv.sessionVersion_eq,
    rfl, rfl, hl1, hl2, hl3, hl4, by dsimp only [oldSd]; omega, hrc5, ?_, hrcs, by rw [henc]; omega⟩
  intro ch hch
  obtain ⟨hs1, hs2, hsck, hsmk⟩ := hsc ch hch
  exact ⟨⟨hs1, hs2, hsck, by simp [hsmk], fun _ h => by rw [hsmk] at h; cases h⟩, hsmk⟩

private theorem identityKey_pub_beq_iff (k1 k2 : IdentityKey) :
    (k1.publicKey == k2.publicKey) = decide (k1 = k2) := by
  rcases k1 with ⟨⟨_⟩⟩; rcases k2 with ⟨⟨_⟩⟩; simp [BEq.beq]

private theorem handshakeDecPrekeyDom_of_process_core {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hspk_bnd : SpkFileBounded
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      signedPreKeysDirBytes [] (decimalBytes pm.signedPreKeyId.toNat))
    (hkpk_ot_bnd : ∀ kp, pm.kyberPayload = some kp → SpkFileBounded
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      oneTimeKyberDirBytes [] (decimalBytes kp.preKeyId.toNat))
    (hkpk_lr_bnd : ∀ kp, pm.kyberPayload = some kp → SpkFileBounded
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      lastResortKyberDirBytes [] (decimalBytes kp.preKeyId.toNat))
    (hload : evalLoadSession sops.sessDec
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries []
      (bytesOfString (addrOfParty aA aB st.party.other).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) =
      some (st.session.map fun (x, g) => ([], some (.ofSession (pqSessionOf x g)))))
    (hdeser : ∀ {bs : List (BitVec 8)},
      dirGetOpt (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
        sessionsDirBytes []
        (addressTextBytes (bytesOfString (addrOfParty aA aB st.party.other).name)
          (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs)
    (hsess_reach : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₀ ∧ g₀.session = g.session)
    (hpm_sess : ∀ x g, st.session = some (x, g) →
      pops.promoteMatch [] (some (.ofSession (pqSessionOf x g))) pm.messageVersion.toNat pm.baseKey.serialize =
        some (decide (SessMatchesPm (pqSessionOf x g) pm), [], some (.ofSession (pqSessionOf x g))))
    (hproc_ready :
      let peerAddr := addrOfParty aA aB st.party.other
      let myAddr := addrOfParty aA aB st.party
      let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      let rName := bytesOfString peerAddr.name
      let rDev := BitVec.ofNat 8 peerAddr.device
      let lName := bytesOfString myAddr.name
      let lDev := BitVec.ofNat 8 myAddr.device
      let curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
      ∀ prevFinal sd kyberUsedOpt opkUsedOpt,
        handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] curr =
          some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
        SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm rName rDev lName lDev (keyToBytes32 rc) ∧
        (∀ pt sd'',
          HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
            rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 rc) =
            .ok (pt, sd'') →
          sops.sessSerBounded prevFinal (some sd'')) ∧
        (prevFinal = [] ∨
          ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
            sd.sessionVersion = 4#32 ∧
            oldSd.sessionVersion = 4#32 ∧
            SessionStructureArchiveBounded oldSd)) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) := by
  intro peerAddr myAddr entries rName rDev lName lDev
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
    rw [bytesOfString_validCliName_length (validCliAddress_of_pair hpair Q)]; decide
  obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := .recv peerAddr) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil
  simp only [List.length_cons] at hcap
  refine ⟨hp_len _, hp_len _,
    serviceIdParse_validCliName (validCliAddress_of_pair hpair st.party.other),
    serviceIdParse_validCliName (validCliAddress_of_pair hpair st.party),
    by omega, by omega, by rw [hser]; omega, by rw [hser]; unfold MAX_MALLOC_REQ; omega,
    by omega, by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
    fun kp hkp => ⟨by have := hkp_lt kp hkp; omega, by have := hkp_lt kp hkp; unfold MAX_MALLOC_REQ; omega⟩,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 peerAddr (validCliAddress_of_pair hpair st.party.other) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 peerAddr (validCliAddress_of_pair hpair st.party.other) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.1 pm.signedPreKeyId [] nofun,
    hspk_bnd,
    fun opkId _ => ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.1 opkId [] nofun,
    fun kp hkp => ⟨
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
      hkpk_ot_bnd kp hkp,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
      hkpk_lr_bnd kp hkp,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.2 kp.preKeyId [] nofun⟩,
    by decide, by decide, by decide, by decide, by decide,
    fun bs hg hne => hdeser hg hne, ?_, ?_⟩
  · intro prev curr hls; dsimp only [entries, rName, rDev, peerAddr] at hls; rw [hload] at hls
    cases hs : st.session with
    | none => simp [hs] at hls
    | some xg => rcases xg with ⟨_, _⟩; simp [hs] at hls; exact hls.1
  · intro curr hcurr
    have hcurr_eq : curr = st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g) := by
      dsimp only [entries, rName, rDev, peerAddr] at hcurr; rw [hload] at hcurr
      cases hs : st.session with
      | none => rcases hcurr with ⟨_, rfl⟩ | ⟨_, hls⟩ <;> [rfl; simp [hs] at hls]
      | some xg =>
        rcases xg with ⟨x, g⟩; rcases hcurr with ⟨hls, _⟩ | ⟨_, hls⟩
        · simp [hs] at hls
        · simp [hs] at hls; exact hls.2.symm
    subst hcurr_eq
    have harch : pops.archiveCurrBounded (st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)) := by
      cases hs : st.session with
      | none => exact hlaws.archiveCurrBounded_none
      | some xg =>
        rcases xg with ⟨x, g⟩; obtain ⟨g₀, hR, hsess⟩ := hsess_reach x g hs
        exact hlaws.archiveCurrBounded_of_bounded _ (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess))
    refine ⟨hlaws.promoteMatchingBounded_nil _ harch, ?_, hproc_ready⟩
    intro matched prev' curr' hpm
    cases hs : st.session with
    | none =>
      simp only [hs, Option.map, hlaws.promoteMatch_none, Option.some.injEq, Prod.mk.injEq] at hpm
      rcases hpm with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, nofun, fun _ => ⟨hlaws.archiveCurrBounded_none,
        by simp [hlaws.promotePrev_nil_none], by simp [hlaws.promotePrev_nil_none]⟩⟩
    | some xg =>
      rcases xg with ⟨x, g⟩; obtain ⟨g₀, hR, hsess⟩ := hsess_reach x g hs
      simp only [hs, Option.map, hpm_sess x g hs, Option.some.injEq, Prod.mk.injEq] at hpm
      rcases hpm with ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
      rw [hlaws.promotePrev_ofSession]
      exact ⟨hlaws.archiveCurrBounded_of_bounded _ (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess)),
        by simp, fun bs hbs => by
          rw [List.mem_singleton.mp hbs]
          have := encState_clr_le_1209331_for hR hsess; unfold MAX_MALLOC_REQ; omega⟩

theorem handshakeDecPrekeyDom_of_process_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hproc_ready :
      let peerAddr := addrOfParty aA aB st.party.other
      let myAddr := addrOfParty aA aB st.party
      let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      let rName := bytesOfString peerAddr.name
      let rDev := BitVec.ofNat 8 peerAddr.device
      let lName := bytesOfString myAddr.name
      let lDev := BitVec.ofNat 8 myAddr.device
      let curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
      ∀ prevFinal sd kyberUsedOpt opkUsedOpt,
        handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] curr =
          some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
        SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm rName rDev lName lDev (keyToBytes32 rc) ∧
        (∀ pt sd'',
          HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
            rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 rc) =
            .ok (pt, sd'') →
          sops.sessSerBounded prevFinal (some sd'')) ∧
        (prevFinal = [] ∨
          ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
            sd.sessionVersion = 4#32 ∧
            oldSd.sessionVersion = 4#32 ∧
            SessionStructureArchiveBounded oldSd)) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) := by
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom (cmd := .recv (addrOfParty aA aB st.party.other))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  exact handshakeDecPrekeyDom_of_process_core hlaws.toLegacy hpair rc hcap hparse
    ((ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 pm.signedPreKeyId))
    (fun kp _ => (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 kp.preKeyId [] nofun))
    (fun kp _ => (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 kp.preKeyId [] rfl))
    (evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
      (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc)
      (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil)
    (fun hg hne => sessDeserBounded_pqInputsFor hlaws hpair hdom
      (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc)
      (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil hg hne)
    (fun x g hs => by obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs; exact ⟨g₀, hR, hsess⟩)
    (fun x g hs => by obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs; exact hlaws.promoteMatch_ofSession pm hR hsess)
    hproc_ready

private theorem handshakeDecPrekeyDom_of_process {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hproc_ready :
      let entries := (initFsState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc))).entries
      let rName := bytesOfString (partyAddressName st.party.other)
      let lName := bytesOfString (partyAddressName st.party)
      let curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
      ∀ prevFinal sd kyberUsedOpt opkUsedOpt,
        handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] curr =
          some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
        SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm rName 1#8 lName 1#8 (keyToBytes32 rc) ∧
        (∀ pt sd'',
          HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
            rName ((1#8 : BitVec 8).zeroExtend 32) lName ((1#8 : BitVec 8).zeroExtend 32) (keyToBytes32 rc) =
            .ok (pt, sd'') →
          sops.sessSerBounded prevFinal (some sd'')) ∧
        (prevFinal = [] ∨
          ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
            sd.sessionVersion = 4#32 ∧
            oldSd.sessionVersion = 4#32 ∧
            SessionStructureArchiveBounded oldSd)) :
    let entries := (initFsState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc))).entries
    let rName := bytesOfString (partyAddressName st.party.other)
    let lName := bytesOfString (partyAddressName st.party)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8 lName 1#8
      [] [] [] [] [] [] [] (keyToBytes32 rc) := by
  have hspk_b := spkFileBounded_pqInputs hdom (cmd := .recv (partyAddress st.party.other))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have h := handshakeDecPrekeyDom_of_process_core hlaws validAddressPair_partyAddress rc hcap hparse
    (by rw [pqRecvInputsFor_partyAddress_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 pm.signedPreKeyId))
    (fun kp _ => by rw [pqRecvInputsFor_partyAddress_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 kp.preKeyId [] nofun))
    (fun kp _ => by rw [pqRecvInputsFor_partyAddress_eq]; exact (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 kp.preKeyId [] rfl))
    (by
      rw [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress_eq]
      exact evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom
        (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc)
        (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil)
    (fun hg hne => by
      simp only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] at hg
      exact sessDeserBounded_pqInputs (cmd := .recv (partyAddress st.party.other))
        (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hlaws hdom nil_dirs_bundle bundleFlat_nil hg hne)
    (fun x g hs => by
      obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      exact ⟨g₀, reachablePqxdhSessionFor_partyAddress_iff.mpr hR, hsess⟩)
    (fun x g hs => by obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs; exact hlaws.promoteMatch_ofSession pm hR hsess)
    (by simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using hproc_ready)
  simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using h

/-! ## 2. Pre-Key `recv` Evaluator Bridges (`untypedReject`, `matchingPathB`, `nonMatching`, `validMatch`) -/

theorem handshakeDecPrekey_untypedReject_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (huntyped : pkToE? pm = none)
    (hno_match : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) = .err := by
  intro peerAddr myAddr entries rName rDev lName lDev
  set curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
  have hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], curr) := by
    dsimp only [curr]; cases hs : st.session with
    | none => exact hlaws.promoteMatch_none _ _
    | some xg =>
      rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      dsimp only [Option.map]; rw [hlaws.promoteMatch_ofSession pm hR hsess, decide_eq_false (hno_match x g hs)]
  have hproc := processPrekey_untyped_none_for hlaws hpair hdom rc curr hparse huntyped hpm_false
  refine ⟨handshakeDecPrekeyDom_of_process_for hlaws hpair hdom rc hcap hparse (by dsimp only; rw [hproc]; nofun), ?_⟩
  have hload := evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
    (cmd := .recv peerAddr) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hload_c : evalLoadSession sops.sessDec entries [] rName rDev =
      some (curr.map fun sd => (([] : List (List (BitVec 8))), some sd)) := by
    dsimp only [entries, rName, rDev, peerAddr, pqRecvInputsFor, curr] at hload ⊢
    rw [hload]; cases st.session <;> rfl
  unfold handshakeDecPrekeyEval; rw [hload_c]
  rcases hc : curr with _ | sd_c <;> (rw [hc] at hproc; dsimp only [Option.map, entries, rName, lName, peerAddr, myAddr, pqRecvInputsFor] at hproc ⊢; rw [hproc])

theorem handshakeDecPrekey_untypedReject {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (huntyped : pkToE? pm = none)
    (hno_match : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm) :
    let entries := (initFsState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc))).entries
    let rName := bytesOfString (partyAddressName st.party.other)
    let lName := bytesOfString (partyAddressName st.party)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8 lName 1#8
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8 lName 1#8
      [] [] [] [] [] [] [] (keyToBytes32 rc) = .err := by
  intro entries rName lName
  set curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
  have hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], curr) := by
    dsimp only [curr]; cases hs : st.session with
    | none => exact hlaws.promoteMatch_none _ _
    | some xg =>
      rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      dsimp only [Option.map]; rw [hlaws.promoteMatch_ofSession pm hR hsess, decide_eq_false (hno_match x g hs)]
  have hproc := processPrekey_untyped_none hlaws hdom rc curr hparse huntyped hpm_false
  refine ⟨handshakeDecPrekeyDom_of_process hlaws hdom rc hcap hparse (by dsimp only; rw [hproc]; nofun), ?_⟩
  have hload := evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom
    (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc)
    (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hload_c : evalLoadSession sops.sessDec entries [] rName 1#8 =
      some (curr.map fun sd => (([] : List (List (BitVec 8))), some sd)) := by
    dsimp only [entries, rName, pqRecvInputs, curr] at hload ⊢
    rw [hload]; cases st.session <;> rfl
  unfold handshakeDecPrekeyEval; rw [hload_c]
  rcases hc : curr with _ | sd_c <;> (rw [hc] at hproc; dsimp only [Option.map, entries, rName, lName, pqRecvInputs] at hproc ⊢; rw [hproc])

private theorem version_ne_of_bv4_ne {v8 : BitVec 8} (h : ¬ ((4#32 : BitVec 32) = v8.zeroExtend 32)) :
    4 ≠ v8.toNat := fun heq => h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth_of_le (by decide)]; exact heq))

private theorem handshakeDecPrekey_matchingPathB_core {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hs : st.session = some (x, g))
    (hparse : pksmParse body = some pm)
    (hR_ex : ∃ g₀, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session)
    (hg_party : g.party = st.party)
    (hpeer : evalPeerIdentity
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries []
      (bytesOfString (addrOfParty aA aB st.party.other).name) = some st.peerId)
    (hload : evalLoadSession sops.sessDec
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries []
      (bytesOfString (addrOfParty aA aB st.party.other).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) =
      some (st.session.map fun (x, g) => ([], some (.ofSession (pqSessionOf x g)))))
    (hpm_true : pops.promoteMatch [] (some (.ofSession (pqSessionOf x g)))
      pm.messageVersion.toNat pm.baseKey.serialize =
      some (true, [], some (.ofSession (pqSessionOf x g))))
    (hdom_of_proc :
      (let peerAddr := addrOfParty aA aB st.party.other
       let myAddr := addrOfParty aA aB st.party
       let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
       let rName := bytesOfString peerAddr.name
       let rDev := BitVec.ofNat 8 peerAddr.device
       let lName := bytesOfString myAddr.name
       let lDev := BitVec.ofNat 8 myAddr.device
       let curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
       ∀ prevFinal sd kyberUsedOpt opkUsedOpt,
         handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] curr =
           some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
         SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm rName rDev lName lDev (keyToBytes32 rc) ∧
         (∀ pt sd'',
           HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
             rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 rc) =
             .ok (pt, sd'') →
           sops.sessSerBounded prevFinal (some sd'')) ∧
         (prevFinal = [] ∨
           ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
             sd.sessionVersion = 4#32 ∧ oldSd.sessionVersion = 4#32 ∧
             SessionStructureArchiveBounded oldSd)) →
      let peerAddr := addrOfParty aA aB st.party.other
      let myAddr := addrOfParty aA aB st.party
      let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm
        (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
        (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device)
        [] [] [] [] [] [] [] (keyToBytes32 rc))
    (hready_reach :
      let peerAddr := addrOfParty aA aB st.party.other
      let myAddr := addrOfParty aA aB st.party
      let sd := ProtoSessionData.ofSession (pqSessionOf x g)
      SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
        (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
        (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) (keyToBytes32 rc) ∧
      (∀ pt sd'',
        HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
          (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
          (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) =
          .ok (pt, sd'') →
        LibsignalBinary.Proofs.Cli.MainBridge3c.SessionDataBounded sd''))
    (htd_eq : ∀ (remIk0 : IdentityKey), g.session.remoteIdentity = some remIk0 →
      (if g.session.sessionVersion == 0#32 then 2#32 else g.session.sessionVersion) = pm.message.messageVersion.zeroExtend 32 →
      let peerAddr := addrOfParty aA aB g.party.other
      let myAddr := addrOfParty aA aB g.party
      let hsRes := HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops
        (.ofSession (pqSessionOf x g)) pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc)
      match SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) pm.message .preKey rc g.session with
      | (.ok pt, s') => hsRes = .ok (pt, .ofSession (pqSessionOf x { g with session := s' }))
      | (.error .panic, _) => hsRes = .panic
      | (.error _, _) => hsRes = .err)
    (hsenc_curr : ∀ {g₀' g' : GhostState (List (BitVec 8))},
      ReachablePqxdhSessionFor realPEParams aA aB st.me x g₀' → g₀'.session = g'.session →
      sops.sessEnc [] (some (.ofSession (pqSessionOf x g'))) = some (encodeRecordUnderExtras (fun _ => x) g')) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ stStores : StoresState,
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid entries stStores ∧
         fsView { initFsState (cliProcessInputs inp) with
           entries := commitStoresEntries entries stStores } =
           filesOf (inp.files ++ encodeDirFor realPEParams aA aB st')) := by
  intro peerAddr myAddr inp entries rName rDev lName lDev evalRes
  obtain ⟨g₀, hR, hp_party, hsess⟩ := hR_ex
  have inv := reachPqFor_invCli hR
  have hsv4 : g.session.sessionVersion = 4#32 := hsess ▸ inv.sessionVersion_eq
  obtain ⟨remIk0, hrem0⟩ := inv.remoteIdentity_some; rw [hsess] at hrem0
  have hrem_ne : (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic.isEmpty = false := by
    dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]; rfl
  have hrem_dec : ExtDepsProtocolLayout.decodeIdentityKey
      (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic = .ok remIk0 := by
    dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]; exact decodeIdentityKey_serialize remIk0
  have hproc_eq : handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] []
      (some (.ofSession (pqSessionOf x g))) =
      if st.trusts pm.identityKey && decide (pm.identityKey = remIk0) then
        some ([], .ofSession (pqSessionOf x g), none, none)
      else none := by
    dsimp only [entries, rName, lName, inp, peerAddr, myAddr]
    unfold handshakeProcessPrekeyEval; rw [hpeer]; dsimp only
    cases htr : st.trusts pm.identityKey with
    | false =>
      simp only [Bool.false_and]
      exact ite_eq_left_iff.mpr fun h => absurd (by
        rcases hp : st.peerId with _ | kn
        · simp [PqParty.trusts, hp] at htr
        · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr) h
    | true =>
      rw [ite_eq_right_iff.mpr fun h => absurd h (by
        rcases hp : st.peerId with _ | kn
        · simp
        · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr)]
      rw [hpm_true]; dsimp only
      rw [hrem_ne]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      rw [hrem_dec]; dsimp only [Functor.map, Except.map]
      rw [identityKey_pub_beq_iff]
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc) := by
    refine hdom_of_proc ?_
    dsimp only; rw [hs]; dsimp only [Option.map]
    dsimp only [entries, inp, rName, lName, peerAddr, myAddr] at hproc_eq; rw [hproc_eq]
    intro prevFinal sd kyberUsedOpt opkUsedOpt hsome
    split_ifs at hsome; injection hsome with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
    obtain ⟨hready, hpost⟩ := hready_reach
    exact ⟨hready, fun pt sd'' hev => hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun
      (hpost pt sd'' hev), Or.inl rfl⟩
  refine ⟨hdom_pk, ?_⟩
  dsimp only [evalRes]; unfold handshakeDecPrekeyEval pqRecvMatchingPmModelFor
  dsimp only [entries, inp, pqRecvInputsFor, rName, rDev, lName, lDev, peerAddr, myAddr] at hload hproc_eq ⊢
  rw [hload, hs]; dsimp only [Option.map]; rw [hproc_eq]
  cases htr : st.trusts pm.identityKey with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte, hrem0]
    by_cases hik : pm.identityKey = remIk0
    · subst hik; simp only [decide_true, ↓reduceIte, ne_eq, not_true_eq_false]
      have hsd_ver : (if ((ProtoSessionData.ofSession (pqSessionOf x g)).sessionVersion == 0#32) = true then
          2#32 else (ProtoSessionData.ofSession (pqSessionOf x g)).sessionVersion) = 4#32 := by
        simp only [ProtoSessionData.ofSession, pqSessionOf, hsv4]; rfl
      rw [hsd_ver]
      by_cases hver_in : (4#32 : BitVec 32) = pm.message.messageVersion.zeroExtend 32
      · have hver_g : (if (g.session.sessionVersion == 0#32) = true then 2#32 else g.session.sessionVersion) =
            pm.message.messageVersion.zeroExtend 32 := by rw [hsv4]; exact hver_in
        simp only [← hver_in, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have htd1 := htd_eq pm.identityKey hrem0 hver_g
        rw [show realPEParams.C = realCrypto from rfl]
        obtain ⟨⟨e_td | pt, s'⟩, hmod⟩ := eq_self_ex (SessionState.tryDecryptFromRecord realCrypto
          (pqxdhSpqrSession realPEParams) ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) pm.message .preKey rc g.session)
        · rw [hmod] at htd1 ⊢; rw [hg_party] at htd1; cases e_td <;> (dsimp only at htd1 ⊢; rw [htd1])
        · obtain ⟨_, hR', hsess'⟩ := reachPqFor_of_tryDecrypt hR hp_party hsess (pksmParse_inner_tryFrom hparse) hmod
          rw [hmod] at htd1 ⊢; rw [hg_party] at htd1; dsimp only at htd1 ⊢; rw [htd1]; dsimp only
          set g' : GhostState (List (BitVec 8)) := { g with session := s' }
          rw [hsenc_curr hR' hsess']; dsimp only [dirUpsert]
          have hrec_le : (encodeRecordUnderExtras (fun _ => x) g').length ≤ FS_SAFE_MAX_FILESIZE := by
            have := reachPqFor_encodeRecord_le_1209331_of_eq (x := x) (g := g') hR' hsess'
            unfold FS_SAFE_MAX_FILESIZE; omega
          have hcom := commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
            (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc)
            (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil pm.identityKey x g' hrec_le
          exact ⟨_, ⟨rfl, rfl⟩, rfl, hcom.1, hcom.2⟩
      · have hbne_t : ((4#32 : BitVec 32) != pm.message.messageVersion.zeroExtend 32) = true :=
          bne_iff_ne.mpr hver_in
        have hrec_v : g.session.version.toNat ≠ pm.message.messageVersion.toNat := by
          have hv4 : g.session.version.toNat = 4 := by unfold SessionState.version; rw [hsv4]; decide
          rw [hv4]; exact version_ne_of_bv4_ne hver_in
        simp only [hbne_t, ↓reduceIte]
        unfold SessionState.tryDecryptFromRecord
        simp only [ne_eq, hrec_v, not_false_eq_true, ↓reduceIte]
    · have hne : some remIk0 ≠ some pm.identityKey := fun h => hik (Option.some.inj h).symm
      simp [hik, hne]

theorem handshakeDecPrekey_matchingPathB_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (rc : BitVec 256) (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hs : st.session = some (x, g))
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hmatch : SessMatchesPm (pqSessionOf x g) pm) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ stStores : StoresState,
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid entries stStores ∧
         fsView { initFsState (cliProcessInputs inp) with
           entries := commitStoresEntries entries stStores } =
           filesOf (inp.files ++ encodeDirFor realPEParams aA aB st')) := by
  obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
  exact handshakeDecPrekey_matchingPathB_core hlaws.toLegacy hpair rc hs hparse
    ⟨g₀, hR, hp_party, hsess⟩ hg_party
    (storesEval_pqInputsFor hpair hdom (cmd := .recv (addrOfParty aA aB st.party.other))
      (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).2.2.2.1
    (evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
      (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc)
      (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil)
    (by rw [hlaws.promoteMatch_ofSession pm hR hsess, decide_eq_true hmatch])
    (handshakeDecPrekeyDom_of_process_for hlaws hpair hdom rc hcap hparse)
    (sessionTargetReady_of_reachPqFor hlaws hpair (rc := rc) hR hsess hcap hparse)
    (fun remIk0 hrem0 hver_g => (evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair x g
      (hsess ▸ reachPqFor_senderChainClamped hR) hrem0 pm.message .preKey rc hver_g).1)
    (fun hR' hsess' => hlaws.sessEnc_curr hR' hsess')

theorem handshakeDecPrekey_matchingPathB {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty} {x : RecordExtras}
    {g : GhostState (List (BitVec 8))} {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (rc : BitVec 256) (hdom : PqxdhPartyInSpecDomain realPEParams st) (hs : st.session = some (x, g))
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hmatch : SessMatchesPm (pqSessionOf x g) pm) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (partyAddressName st.party.other)
    let lName := bytesOfString (partyAddressName st.party)
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8
      lName 1#8 [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8 lName 1#8
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvMatchingPmModel realPEParams st x g pm rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ stStores : StoresState,
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid entries stStores ∧
         fsView { initFsState (cliProcessInputs inp) with
           entries := commitStoresEntries entries stStores } =
           filesOf (inp.files ++ encodeDir realPEParams st')) := by
  obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
  have h := handshakeDecPrekey_matchingPathB_core hlaws validAddressPair_partyAddress rc hs hparse
    ⟨g₀, reachablePqxdhSessionFor_partyAddress_iff.mpr hR, hp_party, hsess⟩ hg_party
    (by
      rw [addrOfParty_partyAddress_name, pqRecvInputsFor_partyAddress_eq]
      exact (storesEval_pqInputs hdom (cmd := .recv (partyAddress st.party.other))
        (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).2.2.2.1)
    (by
      rw [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress_eq]
      exact evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom
        (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc)
        (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil)
    (by rw [hlaws.promoteMatch_ofSession pm hR hsess, decide_eq_true hmatch])
    (fun hpr => by
      simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using
        handshakeDecPrekeyDom_of_process hlaws hdom rc hcap hparse (by
          simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using hpr))
    (by
      simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev] using
        sessionTargetReady_of_reachPq hlaws (rc := rc) hR hsess hcap hparse)
    (fun remIk0 hrem0 hver_g => by
      have ht := (evalTryDecrypt_eq_tryDecryptFromRecord hlaws x g
        (hsess ▸ reachPq_senderChainClamped hR) hrem0 pm.message .preKey rc hver_g).1
      dsimp only at ht ⊢
      simp only [pqxdhSessionParamsFor_partyAddress, addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev]
      rcases hmod : SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParams realPEParams).expectedAddrs g.party) pm.message .preKey rc g.session with ⟨e | pt, s'⟩
      · cases e <;> simpa only [hmod] using ht
      · simpa only [hmod] using ht)
    (fun hR' hsess' => hlaws.sessEnc_curr (reachablePqxdhSessionFor_partyAddress_iff.mp hR') hsess')
  refine ⟨by simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using h.1, ?_⟩
  have h2 := h.2
  dsimp only at h2 ⊢
  rw [pqRecvMatchingPmModelFor_partyAddress] at h2
  rcases hm : pqRecvMatchingPmModel realPEParams st x g pm rc with _ | (_ | ⟨st', pt⟩)
  · simpa only [hm, addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using h2
  · simpa only [hm, addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using h2
  · simpa only [hm, addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress,
      encodeDirFor_partyAddress] using h2

private theorem preKeysNamedBy_ids {st : PqParty} {m : PreKeyMessageFields}
    {k : CryptoVerification.E2E.ResponderPreKeySecrets}
    (h : preKeysNamedBy st m = some k) : ¬ (m.spkId ≠ k.spkId ∨ m.kpkId ≠ k.kpkId) := by
  unfold preKeysNamedBy at h
  rcases h1 : List.lookup m.spkId st.signed with _ | s; · simp [h1] at h
  rw [h1] at h; dsimp only at h
  rcases h2 : List.lookup m.kpkId st.kyberOneTime with _ | (_ | _)
  · rw [h2] at h; rcases h3 : List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩ <;> [simp [h3] at h; (rw [h3] at h; dsimp only [Option.map_some] at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; simp)]
  · rw [h2] at h; rcases h3 : List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩ <;> [simp [h3] at h; (rw [h3] at h; dsimp only [Option.map_some] at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; simp)]
  · rw [h2] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; simp

private theorem bobPrekeyInitOpt_unpack (X : UnreachedPqxdhPrimitives) (st : PqParty) (m : PreKeyMessageFields)
    {k : CryptoVerification.E2E.ResponderPreKeySecrets} {dk : SignalPqxdh.DRKey} {st0 : SessionState (List (BitVec 8))}
    (hb : bobPrekeyInitOpt X st m = some (k, dk, st0)) :
    st.trusts ⟨⟨m.idPub⟩⟩ = true ∧ preKeysNamedBy st m = some k ∧
    SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me k m) = some dk ∧
    st0 = initializeRecipientSession (pqxdhSpqrSession realPEParams)
      ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩ (keyPairOf realCrypto k.spkPriv)
      (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey)) := by
  unfold bobPrekeyInitOpt at hb
  cases htr : st.trusts ⟨⟨m.idPub⟩⟩ with
  | false => simp [htr] at hb
  | true =>
    simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
    rcases hpk_nm : preKeysNamedBy st m with _ | k' <;> rw [hpk_nm] at hb
    · cases hb
    · dsimp only at hb
      rcases ha : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me k' m) with _ | dk' <;>
        rw [ha] at hb
      · cases hb
      · dsimp only at hb; injection hb with h1; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, hst0⟩; exact ⟨rfl, rfl, ha, hst0.symm⟩

private theorem handshakeDecPrekeyEval_of_load {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (rc : BitVec 256) (curr : Option ProtoSessionData)
    (hload_c : evalLoadSession sops.sessDec entries [] rName rDev =
      some (curr.map fun sd => (([] : List (List (BitVec 8))), some sd))) :
    handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc) =
      (match handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] curr with
        | none => HrmEval.err
        | some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) =>
          let sessVer : BitVec 32 := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
          if sessVer != pm.message.messageVersion.zeroExtend 32 then .err
          else
            match HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd
              pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 rc) with
            | .panic => .panic | .err => .err
            | .ok (pt, sd'') =>
              let chPeers' := dirUpsert [] rName pm.identityKey.publicKey.serialize
              let kpkStep := match kyberUsedOpt with
                | none => some (([] : DirChanges), ([] : DirChanges))
                | some (kpkId, spkId) =>
                  let (ok, ot', lr') := evalMarkKyberUsed entries [] [] kpkId spkId pm.baseKey
                  if ok then some (ot', lr') else none
              match kpkStep with
              | none => .err
              | some (chKpkOt', chKpkLr') =>
                let chOpk' := match opkUsedOpt with | none => ([] : DirChanges) | some opkId => dirUpsert [] (decimalBytes opkId.toNat) []
                match sops.sessEnc prevFinal (some sd'') with
                | none => .err
                | some serBs => .ok (pt, ([] : DirChanges), chPeers', chKpkOt', chKpkLr', chOpk', dirUpsert [] (addressTextBytes rName rDev) serBs)) := by
  unfold handshakeDecPrekeyEval; rw [hload_c]; cases curr <;> rfl

private theorem markKyberUsed_session_none (st : PqParty) (m : PreKeyMessageFields) :
    markKyberUsed { st with session := none } m =
      (markKyberUsed st m).map fun s1 => { s1 with session := none } := by
  unfold markKyberUsed
  rcases List.lookup m.kpkId st.kyberOneTime with _ | (_ | _)
  · rcases List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩
    · rfl
    · dsimp only; split_ifs <;> rfl
  · rcases List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩
    · rfl
    · dsimp only; split_ifs <;> rfl
  · rfl

private theorem removeOpk_session_none (st1 : PqParty) (m : PreKeyMessageFields)
    (x0 : RecordExtras) (g' : GhostState (List (BitVec 8))) :
    ({ removeOpk { st1 with session := none } m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x0, g') } : PqParty) =
      { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x0, g') } := by
  unfold removeOpk; cases m.opkId <;> rfl

private theorem opk_dirUpsert_eq (opkId : Option (BitVec 32)) :
    (match opkId with
     | none => ([] : List (List (BitVec 8) × List (BitVec 8)))
     | some id => dirUpsert [] (decimalBytes id.toNat) []) =
      (match opkId with | some j => [(decimalBytes j.toNat, [])] | none => []) := by
  cases opkId <;> simp [dirUpsert]

private theorem handshakeDecPrekey_nonMatching_typed_core {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (X : UnreachedPqxdhPrimitives)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hparse : pksmParse body = some pm) (hpk : pkToE? pm = some m)
    (hsess_reach : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₀ ∧ g₀.session = g.session)
    (htyped :
      let curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
      let procRes := handshakeProcessPrekeyEval pops
        (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
        pm (bytesOfString (addrOfParty aA aB st.party.other).name)
        (bytesOfString (addrOfParty aA aB st.party).name) [] [] [] [] [] [] curr
      match bobPrekeyInitOpt X st m with
      | none => procRes = none
      | some (k, dk, st0) =>
        k.spkId = m.spkId ∧ k.kpkId = m.kpkId ∧
        SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me k m) = some dk ∧
        (match List.lookup m.kpkId st.kyberOneTime with
          | some (some ky) => some ky | _ => (List.lookup m.kpkId st.kyberLastResort).map Prod.fst).isSome = true ∧
        (∀ j, m.opkId = some j → ∃ sk, List.lookup j st.oneTime = some (some sk)) ∧
        procRes = some (pops.promotePrev [] curr,
          ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras st.me m) ⟨st.party, st0, 1, [1]⟩),
          some (m.kpkId, m.spkId), m.opkId))
    (hload : evalLoadSession sops.sessDec
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries []
      (bytesOfString (addrOfParty aA aB st.party.other).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) =
      some (st.session.map fun (x, g) => ([], some (.ofSession (pqSessionOf x g)))))
    (hdom_of_proc :
      (let peerAddr := addrOfParty aA aB st.party.other
       let myAddr := addrOfParty aA aB st.party
       let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
       let rName := bytesOfString peerAddr.name
       let rDev := BitVec.ofNat 8 peerAddr.device
       let lName := bytesOfString myAddr.name
       let lDev := BitVec.ofNat 8 myAddr.device
       let curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
       ∀ prevFinal sd kyberUsedOpt opkUsedOpt,
         handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] curr =
           some (prevFinal, sd, kyberUsedOpt, opkUsedOpt) →
         SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm rName rDev lName lDev (keyToBytes32 rc) ∧
         (∀ pt sd'',
           HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
             rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 rc) =
             .ok (pt, sd'') →
           sops.sessSerBounded prevFinal (some sd'')) ∧
         (prevFinal = [] ∨
           ∃ oldSd, prevFinal = [encodeSessionStructure oldSd] ∧
             sd.sessionVersion = 4#32 ∧ oldSd.sessionVersion = 4#32 ∧
             SessionStructureArchiveBounded oldSd)) →
      let peerAddr := addrOfParty aA aB st.party.other
      let myAddr := addrOfParty aA aB st.party
      let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm
        (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
        (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device)
        [] [] [] [] [] [] [] (keyToBytes32 rc))
    (hbob_ready : ∀ (k : CryptoVerification.E2E.ResponderPreKeySecrets) (dk : SignalPqxdh.DRKey),
      let peerAddr := addrOfParty aA aB st.party.other
      let myAddr := addrOfParty aA aB st.party
      let ourIk : IdentityKey := ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩
      let ourSpk := keyPairOf realCrypto k.spkPriv
      let st0 := initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
        (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
      let bobSd := ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras st.me m) ⟨st.party, st0, 1, [1]⟩)
      SessionTargetReady realCrypto.F realPqxdhPrims.K pops bobSd pm
        (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
        (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) (keyToBytes32 rc) ∧
      (∀ pt sd'',
        HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops bobSd pm.message .preKey
          (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
          (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) =
          .ok (pt, sd'') →
        LibsignalBinary.Proofs.Cli.MainBridge3c.SessionDataBounded sd''))
    (htd_bob : ∀ (x0 : RecordExtras) (g0 : GhostState (List (BitVec 8))),
      g0.party = st.party →
      SenderChainClamped g0.session.senderChain →
      g0.session.remoteIdentity = some ⟨⟨m.idPub⟩⟩ →
      (if g0.session.sessionVersion == 0#32 then 2#32 else g0.session.sessionVersion) = pm.message.messageVersion.zeroExtend 32 →
      let peerAddr := addrOfParty aA aB st.party.other
      let myAddr := addrOfParty aA aB st.party
      let hsRes := HandshakeTryDecrypt0.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops
        (.ofSession (pqSessionOf x0 g0)) pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc)
      match SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs st.party) pm.message .preKey rc g0.session with
      | (.ok pt, s') => hsRes = .ok (pt, .ofSession (pqSessionOf x0 { g0 with session := s' }))
      | (.error .panic, _) => hsRes = .panic
      | (.error _, _) => hsRes = .err)
    (hmky : (match List.lookup m.kpkId st.kyberOneTime with
        | some (some ky) => some ky | _ => (List.lookup m.kpkId st.kyberLastResort).map Prod.fst).isSome = true →
      let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      let (okB, cOt, cLr) := evalMarkKyberUsed entries [] [] m.kpkId m.spkId ⟨m.baseKey⟩
      match markKyberUsed st m with
      | none => okB = false
      | some _ => okB = true ∧
        ((∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧
            (cOt, cLr) = ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
         ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
          ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧
            37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
            (cOt, cLr) = ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes,
              baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))]))))
    (hsenc_none : ∀ {x0 : RecordExtras} {g' : GhostState (List (BitVec 8))},
      ReachablePqxdhSessionFor realPEParams aA aB st.me x0 g' →
      sops.sessEnc [] (some (.ofSession (pqSessionOf x0 g'))) = some (encodeRecordUnderExtras (fun _ => x0) g'))
    (hsenc_some : ∀ {x x0 : RecordExtras} {g₀ g g' : GhostState (List (BitVec 8))},
      ReachablePqxdhSessionFor realPEParams aA aB st.me x g₀ → g₀.session = g.session →
      ReachablePqxdhSessionFor realPEParams aA aB st.me x0 g' →
      sops.sessEnc [encStateUnderExtras x { g.session with pendingPreKey := false }]
        (some (.ofSession (pqSessionOf x0 g'))) = some (noMatchRecordBytes x g x0 g'))
    (hcom_prekey : ∀ {st1 : PqParty} {cOt cLr : List (List (BitVec 8) × List (BitVec 8))}
      {x' : RecordExtras} {g' : GhostState (List (BitVec 8))} {serBs : List (BitVec 8)},
      markKyberUsed st m = some st1 →
      ((∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧
          (cOt, cLr) = ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
       ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧
          37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
          (cOt, cLr) = ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes,
            baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))]))) →
      (∀ j, m.opkId = some j → ∃ sk, List.lookup j st.oneTime = some (some sk)) →
      serBs.length ≤ FS_SAFE_MAX_FILESIZE →
      let peerAddr := addrOfParty aA aB st.party.other
      let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
      let pi := cliProcessInputs inp
      let cOpk := match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => []
      let stStores : StoresState := {
        identityOwn := [], signed := [], pubDir := []
        identityPeers := [(bytesOfString peerAddr.name, (⟨⟨m.idPub⟩⟩ : IdentityKey).publicKey.serialize)]
        kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk
        sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
      let st_new : PqParty := { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') }
      CommitStoresValid (initFsState pi).entries stStores ∧
      fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
        (sessionFile peerAddr) = some serBs ∧
      (∀ q, normalizePath q ≠ normalizePath (sessionFile peerAddr) →
        fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } q =
          filesOf (inp.files ++ encodeDirFor realPEParams aA aB st_new) q) ∧
      (serBs = encodeRecordUnderExtras (fun _ => x') g' →
        fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores } =
          filesOf (inp.files ++ encodeDirFor realPEParams aA aB st_new))) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ (stStores : StoresState) (x' : RecordExtras) (g' : GhostState (List (BitVec 8))),
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         st'.session = some (x', g') ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid entries stStores ∧
         (st.session = none →
           fsView { initFsState (cliProcessInputs inp) with
             entries := commitStoresEntries entries stStores } =
             filesOf (inp.files ++ encodeDirFor realPEParams aA aB st')) ∧
         (∀ x g, st.session = some (x, g) →
           fsView { initFsState (cliProcessInputs inp) with
             entries := commitStoresEntries entries stStores }
             (sessionFile peerAddr) = some (noMatchRecordBytes x g x' g') ∧
           ∀ q, normalizePath q ≠ normalizePath (sessionFile peerAddr) →
             fsView { initFsState (cliProcessInputs inp) with
               entries := commitStoresEntries entries stStores } q =
               filesOf (inp.files ++ encodeDirFor realPEParams aA aB st') q)) := by
  intro peerAddr myAddr inp entries rName rDev lName lDev evalRes
  have _ := hpair
  obtain ⟨_, _, _, _, _, _, hik_eq, hinner_eq⟩ := pkToE?_inv hpk
  have htf_inner : CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec m.inner =
      .ok pm.message := hinner_eq ▸ pksmParse_inner_tryFrom hparse
  set curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc) := by
    refine hdom_of_proc ?_
    dsimp only; intro prevFinal sd kyberUsedOpt opkUsedOpt hsome
    cases hb : bobPrekeyInitOpt X st m with
    | none => rw [hb] at htyped; rw [htyped] at hsome; cases hsome
    | some kds =>
      rcases kds with ⟨k, dk, st0⟩; obtain ⟨_, _, _, rfl⟩ := bobPrekeyInitOpt_unpack X st m hb
      rw [hb] at htyped; obtain ⟨_, _, _, _, _, hp_eq⟩ := htyped
      rw [hp_eq] at hsome; injection hsome with h'
      rcases Prod.mk.inj h' with ⟨hpf, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      subst hpf
      obtain ⟨hready, hpost⟩ := hbob_ready k dk
      refine ⟨hready, ?_, ?_⟩
      · intro pt sd'' hev
        have hbd'' := hpost pt sd'' hev
        dsimp only [curr]
        cases hs_c : st.session with
        | none =>
          rw [Option.map_none, hlaws.promotePrev_nil_none]
          exact hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun hbd''
        | some xg =>
          rcases xg with ⟨x, g⟩; obtain ⟨g₀, hR, hsess⟩ := hsess_reach x g hs_c
          dsimp only [Option.map]; rw [hlaws.promotePrev_ofSession]
          exact hlaws.sessSerBounded_of_bounded _ sd'' (by simp) (fun v hv => by
            rw [List.mem_singleton.mp hv]
            have := encState_clr_le_1209331_for hR hsess; omega) hbd''
      · dsimp only [curr]
        cases hs_c : st.session with
        | none => exact Or.inl hlaws.promotePrev_nil_none
        | some xg =>
          rcases xg with ⟨x, g⟩; obtain ⟨g₀, hR, hsess⟩ := hsess_reach x g hs_c
          dsimp only [Option.map]; rw [hlaws.promotePrev_ofSession]
          obtain ⟨henc_old, hsv_old, harch_old⟩ := sessionStructureArchiveBounded_of_reachPqFor hR hsess
          exact Or.inr ⟨_, by rw [henc_old], rfl, hsv_old, harch_old⟩
  refine ⟨hdom_pk, ?_⟩
  have hload_c : evalLoadSession sops.sessDec entries [] rName rDev =
      some (curr.map fun sd => (([] : List (List (BitVec 8))), some sd)) := by
    dsimp only [entries, inp, pqRecvInputsFor, rName, rDev, peerAddr, curr] at hload ⊢
    rw [hload]; cases st.session <;> rfl
  dsimp only [evalRes]; rw [handshakeDecPrekeyEval_of_load entries pm rName rDev lName lDev rc curr hload_c]
  unfold pqRecvPrekeyModelFor; rw [htf_inner]; dsimp only
  dsimp only [entries, inp, pqRecvInputsFor, rName, rDev, lName, lDev, peerAddr, myAddr] at htyped hmky ⊢
  have htrust_eq : ({ st with session := none } : PqParty).trusts ⟨⟨m.idPub⟩⟩ = st.trusts ⟨⟨m.idPub⟩⟩ := rfl
  have hpkn_eq : preKeysNamedBy { st with session := none } m = preKeysNamedBy st m := rfl
  rw [htrust_eq, hpkn_eq]
  cases hb : bobPrekeyInitOpt X st m with
  | none =>
    rw [hb] at htyped; dsimp only at htyped; rw [htyped]
    unfold bobPrekeyInitOpt at hb
    cases htr : st.trusts ⟨⟨m.idPub⟩⟩ with
    | false => simp
    | true =>
      simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      cases hpk_nm : preKeysNamedBy st m with
      | none => dsimp only
      | some k =>
        rw [hpk_nm] at hb; dsimp only at hb ⊢
        unfold recvPrekeyStateFor; rw [htf_inner]; dsimp only
        simp only [preKeysNamedBy_ids hpk_nm, ↓reduceIte]
        rcases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me k m) with _ | dk
        · dsimp only
        · rw [hacc] at hb; cases hb
  | some kds =>
    rcases kds with ⟨k, dk, st0⟩; rw [hb] at htyped
    obtain ⟨hspk_id, hkpk_id, hacc, hhas_kpk, hopk_valid, hp_eq⟩ := htyped
    rw [hp_eq]; dsimp only
    obtain ⟨htr_t, hpk_t, _, hst0_eq⟩ := bobPrekeyInitOpt_unpack X st m hb
    rw [htr_t, hpk_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold recvPrekeyStateFor; rw [htf_inner]; dsimp only
    simp only [hspk_id.symm, hkpk_id.symm, ne_eq, not_true_eq_false, or_self, ↓reduceIte, hacc]
    rw [show realPEParams.C = realCrypto from rfl, ← hst0_eq]
    set x0 := responderRecordExtras st.me m
    set g0 : GhostState (List (BitVec 8)) := ⟨st.party, st0, 1, [1]⟩
    have hsd0_ver : (if ((ProtoSessionData.ofSession (pqSessionOf x0 g0)).sessionVersion == 0#32) = true then
        2#32 else (ProtoSessionData.ofSession (pqSessionOf x0 g0)).sessionVersion) = 4#32 := by
      simp only [ProtoSessionData.ofSession, pqSessionOf, g0, hst0_eq]; rfl
    rw [hsd0_ver]
    by_cases hver_in : (4#32 : BitVec 32) = pm.message.messageVersion.zeroExtend 32
    · have hver_g0 : (if (g0.session.sessionVersion == 0#32) = true then 2#32 else g0.session.sessionVersion) =
          pm.message.messageVersion.zeroExtend 32 := by
        simp only [g0, hst0_eq]; exact hver_in
      have hrem0 : g0.session.remoteIdentity = some ⟨⟨m.idPub⟩⟩ := by dsimp only [g0]; rw [hst0_eq]; rfl
      simp only [← hver_in, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have htd1 := htd_bob x0 g0 rfl
        (fun sc hsc => by dsimp only [g0] at hsc; rw [hst0_eq] at hsc; simp only [initializeRecipientSession, SessionState.setSenderChain, Option.some.injEq] at hsc; subst hsc; exact privateKeyClamped_keyPairOf realCrypto k.spkPriv)
        hrem0 hver_g0
      obtain ⟨⟨e_td | pt, s'⟩, hmod⟩ := eq_self_ex (SessionState.tryDecryptFromRecord realCrypto
        (pqxdhSpqrSession realPEParams) ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs st.party) pm.message .preKey rc st0)
      · rw [hmod] at htd1 ⊢; cases e_td <;> (dsimp only at htd1 ⊢; rw [htd1])
      · rw [hmod] at htd1 ⊢; dsimp only at htd1 ⊢; rw [htd1]; dsimp only
        set g' : GhostState (List (BitVec 8)) := ⟨st.party, s', 1, [1]⟩
        have hrecv_ok : recvPrekeyStateFor X realPEParams aA aB st.party st.me k m rc = some (some (x0, g', pt)) := by
          unfold recvPrekeyStateFor; rw [htf_inner]; dsimp only
          simp only [hspk_id.symm, hkpk_id.symm, ne_eq, not_true_eq_false, or_self, ↓reduceIte, hacc]
          rw [show realPEParams.C = realCrypto from rfl, ← hst0_eq, hmod]
        have hR' := ReachablePqxdhSessionFor.recvPrekey (aA := aA) (aB := aB) X st.party st.me k m rc x0 g' pt hrecv_ok
        have hmky' := hmky hhas_kpk
        rw [markKyberUsed_session_none]
        obtain ⟨hbk_eq, _⟩ := (pkToE?_inv hpk).2.2.2.2.2
        rw [hbk_eq, hik_eq, hspk_id, hkpk_id]
        cases hmk : markKyberUsed st m with
        | none =>
          rw [hmk] at hmky'; dsimp only [Option.map]
          rcases emk : evalMarkKyberUsed _ [] [] m.kpkId m.spkId ⟨m.baseKey⟩ with ⟨okB, ot', lr'⟩
          rw [emk] at hmky'; dsimp only at hmky'; subst hmky'; rfl
        | some st1 =>
          rw [hmk] at hmky'; dsimp only [Option.map]
          rcases emk : evalMarkKyberUsed _ [] [] m.kpkId m.spkId ⟨m.baseKey⟩ with ⟨okB, cOt, cLr⟩
          rw [emk] at hmky'; obtain ⟨hok_t, hkyb_ch⟩ := hmky'; dsimp only at hok_t hkyb_ch; subst hok_t
          simp only [↓reduceIte, removeOpk_session_none, opk_dirUpsert_eq]
          cases hs_curr : st.session with
          | none =>
            have hcurr_n : curr = none := by simp [curr, hs_curr]
            rw [hcurr_n, hlaws.promotePrev_nil_none, hsenc_none hR']
            dsimp only [dirUpsert]
            have hser_le : (encodeRecordUnderExtras (fun _ => x0) g').length ≤ FS_SAFE_MAX_FILESIZE := by
              have := reachPqFor_encodeRecord_le_1209331_of_eq (x := x0) (g := g') hR' rfl
              unfold FS_SAFE_MAX_FILESIZE; omega
            have hcom := hcom_prekey (x' := x0) (g' := g') hmk hkyb_ch hopk_valid hser_le
            refine ⟨_, x0, g', ⟨rfl, rfl⟩, rfl, rfl, hcom.1, fun _ => hcom.2.2.2 rfl, nofun⟩
          | some xg =>
            rcases xg with ⟨x, g⟩; obtain ⟨g₀, hR, hsess⟩ := hsess_reach x g hs_curr
            have hcurr_s : curr = some (.ofSession (pqSessionOf x g)) := by simp [curr, hs_curr]
            rw [hcurr_s, hlaws.promotePrev_ofSession, hsenc_some hR hsess hR']
            dsimp only [dirUpsert]
            have hser_le := (noMatchRecordBytes_length_le_for hR hsess hR' rfl).2.2
            have hcom := hcom_prekey (x' := x0) (g' := g') hmk hkyb_ch hopk_valid hser_le
            refine ⟨_, x0, g', ⟨rfl, rfl⟩, rfl, rfl, hcom.1, nofun, fun x1 g1 h1 => ?_⟩
            injection h1 with h1'; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
            exact ⟨hcom.2.1, hcom.2.2.1⟩
    · have hbne_t : ((4#32 : BitVec 32) != pm.message.messageVersion.zeroExtend 32) = true :=
        bne_iff_ne.mpr hver_in
      have hst0_v : st0.version.toNat ≠ pm.message.messageVersion.toNat := by
        have hv4 : st0.version.toNat = 4 := by rw [hst0_eq]; rfl
        rw [hv4]; exact version_ne_of_bv4_ne hver_in
      simp only [hbne_t, ↓reduceIte]
      unfold SessionState.tryDecryptFromRecord
      simp only [ne_eq, hst0_v, not_false_eq_true, ↓reduceIte]

theorem handshakeDecPrekey_nonMatching_typed_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (X : UnreachedPqxdhPrimitives)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m)
    (hno_match : ∀ x g, st.session = some (x, g) → ¬ PqSessionMatches x g m) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ (stStores : StoresState) (x' : RecordExtras) (g' : GhostState (List (BitVec 8))),
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         st'.session = some (x', g') ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid entries stStores ∧
         (st.session = none →
           fsView { initFsState (cliProcessInputs inp) with
             entries := commitStoresEntries entries stStores } =
             filesOf (inp.files ++ encodeDirFor realPEParams aA aB st')) ∧
         (∀ x g, st.session = some (x, g) →
           fsView { initFsState (cliProcessInputs inp) with
             entries := commitStoresEntries entries stStores }
             (sessionFile peerAddr) = some (noMatchRecordBytes x g x' g') ∧
           ∀ q, normalizePath q ≠ normalizePath (sessionFile peerAddr) →
             fsView { initFsState (cliProcessInputs inp) with
               entries := commitStoresEntries entries stStores } q =
               filesOf (inp.files ++ encodeDirFor realPEParams aA aB st') q)) := by
  set curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
  have hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], curr) := by
    dsimp only [curr]; cases hs : st.session with
    | none => exact hlaws.promoteMatch_none _ _
    | some xg =>
      rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      dsimp only [Option.map]; rw [hlaws.promoteMatch_ofSession pm hR hsess]
      exact congrArg (fun b => some (b, [], _))
        (decide_eq_false fun hm => hno_match x g hs ((sessMatchesPm_iff_pqSessionMatches x g hpk).mp hm))
  exact handshakeDecPrekey_nonMatching_typed_core hlaws.toLegacy X hpair rc hparse hpk
    (fun x g hs => by obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs; exact ⟨g₀, hR, hsess⟩)
    (processPrekey_typed_eq_for hlaws X hpair hdom (body := body) rc curr hpk hpm_false)
    (evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
      (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc)
      (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil)
    (handshakeDecPrekeyDom_of_process_for hlaws hpair hdom rc hcap hparse)
    (fun k dk => sessionTargetReady_of_bobInit_for hlaws hpair (st := st) (k := k) (m := m) (dk := dk) (rc := rc) hcap hparse)
    (fun x0 g0 hgp hcl hrem0 hver_g0 => by
      have h := (evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair x0 g0 hcl hrem0 pm.message .preKey rc hver_g0).1
      rw [hgp] at h; exact h)
    (fun hhas => evalMarkKyberUsed_pqInputsFor hpair hdom (cmd := .recv (addrOfParty aA aB st.party.other))
      (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil m hhas)
    (fun hR' => hlaws.sessEnc_curr hR' rfl)
    (fun hR hsess hR' => hlaws.sessEnc_noMatch hR hsess hR' rfl)
    (fun hmk hkyb hopk hser => commit_prekey_recv_fsView_for (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
      (idA := ⟨⟨m.idPub⟩⟩) hpair hdom hmk hkyb hopk hser)

theorem handshakeDecPrekey_nonMatching_typed {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (X : UnreachedPqxdhPrimitives) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m)
    (hno_match : ∀ x g, st.session = some (x, g) → ¬ PqSessionMatches x g m) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (partyAddressName st.party.other)
    let lName := bytesOfString (partyAddressName st.party)
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8
      lName 1#8 [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8 lName 1#8
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvPrekeyModel X realPEParams { st with session := none } m rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ (stStores : StoresState) (x' : RecordExtras) (g' : GhostState (List (BitVec 8))),
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         st'.session = some (x', g') ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid entries stStores ∧
         (st.session = none →
           fsView { initFsState (cliProcessInputs inp) with
             entries := commitStoresEntries entries stStores } =
             filesOf (inp.files ++ encodeDir realPEParams st')) ∧
         (∀ x g, st.session = some (x, g) →
           fsView { initFsState (cliProcessInputs inp) with
             entries := commitStoresEntries entries stStores }
             (sessionFile (partyAddress st.party.other)) = some (noMatchRecordBytes x g x' g') ∧
           ∀ q, normalizePath q ≠ normalizePath (sessionFile (partyAddress st.party.other)) →
             fsView { initFsState (cliProcessInputs inp) with
               entries := commitStoresEntries entries stStores } q =
               filesOf (inp.files ++ encodeDir realPEParams st') q)) := by
  set curr := st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g)
  have hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], curr) := by
    dsimp only [curr]; cases hs : st.session with
    | none => exact hlaws.promoteMatch_none _ _
    | some xg =>
      rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      dsimp only [Option.map]; rw [hlaws.promoteMatch_ofSession pm hR hsess]
      exact congrArg (fun b => some (b, [], _))
        (decide_eq_false fun hm => hno_match x g hs ((sessMatchesPm_iff_pqSessionMatches x g hpk).mp hm))
  have h := handshakeDecPrekey_nonMatching_typed_core hlaws X validAddressPair_partyAddress rc hparse hpk
    (fun x g hs => by
      obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      exact ⟨g₀, reachablePqxdhSessionFor_partyAddress_iff.mpr hR, hsess⟩)
    (by
      have hp := processPrekey_typed_eq hlaws X hdom (body := body) rc curr hpk hpm_false
      dsimp only [curr] at hp ⊢
      simp only [addrOfParty_partyAddress_name, pqRecvInputsFor_partyAddress]
      rcases hb : bobPrekeyInitOpt X st m with _ | ⟨k, dk, st0⟩
      · simpa only [hb] using hp
      · rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | (_ | ky) <;>
          simpa only [hb, hlk] using hp)
    (by
      rw [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress_eq]
      exact evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom
        (cmd := .recv (partyAddress st.party.other)) (coins := keyToBytes32 rc)
        (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil)
    (fun hpr => by
      simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using
        handshakeDecPrekeyDom_of_process hlaws hdom rc hcap hparse (by
          simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using hpr))
    (fun k dk => by
      simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev] using
        sessionTargetReady_of_bobInit hlaws (st := st) (k := k) (m := m) (dk := dk) (rc := rc) hcap hparse)
    (fun x0 g0 hgp hcl hrem0 hver_g0 => by
      have ht := (evalTryDecrypt_eq_tryDecryptFromRecord hlaws x0 g0 hcl hrem0 pm.message .preKey rc hver_g0).1
      rw [hgp] at ht
      dsimp only at ht ⊢
      simp only [pqxdhSessionParamsFor_partyAddress, addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev]
      rcases hmod : SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParams realPEParams).expectedAddrs st.party) pm.message .preKey rc g0.session with ⟨e | pt, s'⟩
      · cases e <;> simpa only [hmod] using ht
      · simpa only [hmod, hgp] using ht)
    (fun hhas => by
      have hm := evalMarkKyberUsed_pqInputs hdom (cmd := .recv (partyAddress st.party.other))
        (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil m hhas
      dsimp only at hm ⊢
      rw [pqRecvInputsFor_partyAddress_eq]
      rcases hmk : markKyberUsed st m with _ | st1 <;> simpa only [hmk] using hm)
    (fun hR' => hlaws.sessEnc_curr (reachablePqxdhSessionFor_partyAddress_iff.mp hR') rfl)
    (fun hR hsess hR' => hlaws.sessEnc_noMatch (reachablePqxdhSessionFor_partyAddress_iff.mp hR) hsess
      (reachablePqxdhSessionFor_partyAddress_iff.mp hR') rfl)
    (fun hmk hkyb hopk hser => by
      dsimp only
      simp only [pqRecvInputsFor_partyAddress_eq, addrOfParty_partyAddress, partyAddress_name, partyAddress_dev,
        encodeDirFor_partyAddress]
      exact commit_prekey_recv_fsView (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
        (idA := ⟨⟨m.idPub⟩⟩) hdom hmk hkyb hopk hser)
  refine ⟨by simpa only [addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using h.1, ?_⟩
  have h2 := h.2
  dsimp only at h2 ⊢
  rw [pqRecvPrekeyModelFor_partyAddress] at h2
  rcases hm : pqRecvPrekeyModel X realPEParams { st with session := none } m rc with _ | (_ | ⟨st', pt⟩)
  · simpa only [hm, addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using h2
  · simpa only [hm, addrOfParty_partyAddress_name, addrOfParty_partyAddress_dev, pqRecvInputsFor_partyAddress] using h2
  · simpa only [hm, addrOfParty_partyAddress, partyAddress_name, partyAddress_dev,
      pqRecvInputsFor_partyAddress, encodeDirFor_partyAddress] using h2

theorem handshakeDecPrekey_validMatch_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (X : UnreachedPqxdhPrimitives)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m)
    (hmatch_all : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvPrekeyModelFor X realPEParams aA aB st m rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ stStores : StoresState,
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid entries stStores ∧
         fsView { initFsState (cliProcessInputs inp) with
           entries := commitStoresEntries entries stStores } =
           filesOf (inp.files ++ encodeDirFor realPEParams aA aB st')) := by
  cases hs : st.session with
  | none =>
    have hnm := handshakeDecPrekey_nonMatching_typed_for hlaws X hpair hdom rc hcap hparse hpk (by rw [hs]; nofun)
    have hst_eq : ({ st with session := none } : PqParty) = st := by cases st; subst hs; rfl
    rw [hst_eq] at hnm
    refine ⟨hnm.1, ?_⟩
    rcases hpq : pqRecvPrekeyModelFor X realPEParams aA aB st m rc with _ | (_ | ⟨st', pt⟩) <;>
      rw [hpq] at hnm
    · exact hnm.2
    · exact hnm.2
    · obtain ⟨stStores, _, _, hs0, _, hev, hcv, hfs, _⟩ := hnm.2
      exact ⟨stStores, hs0, hev, hcv, hfs hs⟩
  | some xg =>
    rcases xg with ⟨x, g⟩
    have hm_pq := hmatch_all x g hs
    have hm_pm := (sessMatchesPm_iff_pqSessionMatches x g hpk).mpr hm_pq
    have hpb := handshakeDecPrekey_matchingPathB_for hlaws hpair rc hdom hs hcap hparse hm_pm
    obtain ⟨_, _, _, _, _, _, hik_eq, hinner_eq⟩ := pkToE?_inv hpk
    have htf : CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec m.inner =
        .ok pm.message := hinner_eq ▸ pksmParse_inner_tryFrom hparse
    have hmod_eq : pqRecvPrekeyModelFor X realPEParams aA aB st m rc =
        pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc := by
      unfold pqRecvPrekeyModelFor pqRecvMatchingPmModelFor
      rw [htf, hs, ← hik_eq]; dsimp only; simp only [hm_pq, ↓reduceIte]
    dsimp only at hpb ⊢; rw [hmod_eq]; exact hpb

theorem handshakeDecPrekey_validMatch {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (X : UnreachedPqxdhPrimitives) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m)
    (hmatch_all : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (partyAddressName st.party.other)
    let lName := bytesOfString (partyAddressName st.party)
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8
      lName 1#8 [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops entries pm rName 1#8 lName 1#8
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvPrekeyModel X realPEParams st m rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ stStores : StoresState,
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid entries stStores ∧
         fsView { initFsState (cliProcessInputs inp) with
           entries := commitStoresEntries entries stStores } =
           filesOf (inp.files ++ encodeDir realPEParams st')) := by
  cases hs : st.session with
  | none =>
    have hnm := handshakeDecPrekey_nonMatching_typed hlaws X hdom rc hcap hparse hpk (by rw [hs]; nofun)
    have hst_eq : ({ st with session := none } : PqParty) = st := by cases st; subst hs; rfl
    rw [hst_eq] at hnm
    refine ⟨hnm.1, ?_⟩
    rcases hpq : pqRecvPrekeyModel X realPEParams st m rc with _ | (_ | ⟨st', pt⟩) <;>
      rw [hpq] at hnm
    · exact hnm.2
    · exact hnm.2
    · obtain ⟨stStores, _, _, hs0, _, hev, hcv, hfs, _⟩ := hnm.2
      exact ⟨stStores, hs0, hev, hcv, hfs hs⟩
  | some xg =>
    rcases xg with ⟨x, g⟩
    have hm_pq := hmatch_all x g hs
    have hm_pm := (sessMatchesPm_iff_pqSessionMatches x g hpk).mpr hm_pq
    have hpb := handshakeDecPrekey_matchingPathB hlaws rc hdom hs hcap hparse hm_pm
    obtain ⟨_, _, _, _, _, _, hik_eq, hinner_eq⟩ := pkToE?_inv hpk
    have htf : CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec m.inner =
        .ok pm.message := hinner_eq ▸ pksmParse_inner_tryFrom hparse
    have hmod_eq : pqRecvPrekeyModel X realPEParams st m rc =
        pqRecvMatchingPmModel realPEParams st x g pm rc := by
      unfold pqRecvPrekeyModel pqRecvMatchingPmModel
      rw [htf, hs, ← hik_eq]; dsimp only; simp only [hm_pq, ↓reduceIte]
      split_ifs
      · rfl
      · rfl
      · rcases SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParams realPEParams).expectedAddrs g.party) pm.message .preKey rc g.session with ⟨e | pt, s'⟩
        · cases e <;> rfl
        · rfl
    dsimp only at hpb ⊢; rw [hmod_eq]; exact hpb

end LibsignalBinary.Proofs.Cli.MainBridge7
