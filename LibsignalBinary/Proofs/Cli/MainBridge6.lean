/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight

/-! # CLI Handshake Initiate & Pre-Key Decrypt Core Bridges (`Cli.MainBridge6`)
Proves `handshakeInitDom_of_readBundleData?{,_for}`, `handshakeInitiate_bridge{,_for}`,
`SessionTargetReady` bridges (`{,_for}`), `processPrekey_untyped_none{,_for}`, and
`processPrekey_typed_eq{,_for}` in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge6

open Arm64
open Arm64.Process (bytesOfString initFsState)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (GhostState IdentityKey KeyPair MessageType PublicKey SessionState SignalMessage TripleRatchet currentVersion initializeInitiatorSession initializeRecipientSession rootCreateChain)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (Direction libsignalChainParams libsignalSpqrParams spqrV1Init spqrV1Init_eq)
open CryptoVerification.E2E (LocalIdentity PreKeyBundleFields PreKeyMessageFields ReachablePqxdhSession RecordExtras ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput djbKey encodeRecordUnderExtras fitVec initiateInput initiateKemCoins initiateState initiateTapeLen initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 partyAddressName pqxdhSessionParams pqxdhSpqrSession recvPrekeyState responderRecordExtras toU8 u32 u8Vec vecU8 wirePrekey)
open CryptoVerification.SignalSession (Address PqKyberKey PqParty PqxdhPartyInSpecDomain bundleDir cliProcessInputs partyAddress pqInitModel pqInputs pqRecvInputs preKeysNamedBy realCrypto realPEParams realPqxdhPrims stdinCapBytes)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProto pksmParse)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (x25519Ref_clampScalar)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv (reachPq_invCli)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (reachPq_topStateTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight topStateTight_init topStateTight_length_le)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainKeyData ProtoMessageKeyData ProtoSessionData)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ParseDefs (splitId splitSigned)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData addressTextBytes kemPublicKeyDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (dirGetOpt dirUpsert evalGetIdentityKeyPair evalGetKyberPreKey evalGetLocalRegId evalGetPreKey evalGetSignedPreKey evalLoadSession evalPeerIdentity sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (TryDecryptWithStateBounded evalIsSelfSend evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitDom handshakeInitEval initBuildSecrets initBuildSessionState initKemCoins initKeyPairFromRaw32 initSpqrParams)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SessionTargetReady handshakeProcessPrekeyEval)
open LibsignalBinary.Proofs.Cli.MainRunDefs (readBundleData?)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw pkToE? pkVecTag? pqSessionOf)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair ValidCliAddress addrOfParty addrOfParty_partyAddress isAciUuid_length pqInitModelFor pqInitModelFor_eq pqInputsFor pqInputsFor_partyAddress pqRecvInputsFor validAddressPair_partyAddress)
open LibsignalBinary.Proofs.Cli.MainBridge2 (isSameAccountBool_party_other isSameAccountBool_validPair reachPqFor_invCli reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge2b (dirValidRead_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge3 (bundleDataOfFields reachPqFor_encodeRecord_le_1209331_of_eq reachPq_encodeRecord_le_1209331_of_eq)
open LibsignalBinary.Proofs.Cli.MainBridge3b (ext_dirValidRead_nil storesEval_pqInputs storesEval_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge3c (RcsSeedInv SessionDataBounded SessionDataParts
  chainsOk_of_hsEvalDhRatchetStep chainsOk_of_rcsSeedInv sessionDataBounded_initBuildSessionState
  sessionDataBounded_of_parts sessionDataParts_bobInit sessionDataParts_hsTryDecrypt sessionDataParts_reachPq
  sessionDataParts_reachPqFor)
open LibsignalBinary.Proofs.Cli.MainBridge5 (CliProtocolFullLaws CliProtocolFullLawsFor deserialize_djbKey evalLoadSession_pqInputs evalLoadSession_pqInputsFor keyToBytes32_bytesToKey32 pksmParse_bounds signalMessage_tryFrom_bounds)
open LibsignalBinary.Proofs.Cli.MainBridge5b (sessDeserBounded_pqInputs sessDeserBounded_pqInputsFor)

/-! ## 1. Pure Byte, Vector, Clamping, Coins, & SPQR Init Helpers -/

theorem eq_self_ex {α : Type} (x : α) : ∃ y, x = y := ⟨x, rfl⟩
theorem identityKey_beq_eq_decide (k1 k2 : IdentityKey) : (k1 == k2) = decide (k1 = k2) := by
  rcases k1 with ⟨⟨_⟩⟩; rcases k2 with ⟨⟨_⟩⟩; simp [BEq.beq]
theorem nil_dirs_bundle : ∀ d ∈ ([] : List String), d = bundleDir := nofun
theorem bundleFlat_nil : BundleFilesFlatRaw [] := nofun
private theorem ofU8_toU8 (bs : List (BitVec 8)) : ofU8 (toU8 bs) = bs := by
  simp [ofU8, toU8, List.map_map, Function.comp_def]
private theorem u8Vec_toU8 (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    u8Vec n (toU8 bs) = ⟨bs, h⟩ := Subtype.ext (by simp [u8Vec, fitVec, h])
private theorem u8Vec_vecU8 {n : Nat} (v : List.Vector (BitVec 8) n) : u8Vec n (vecU8 v) = v := by
  rcases v with ⟨bs, h⟩; exact u8Vec_toU8 bs n h
private theorem toU8_bne_zero32 (bs : List (BitVec 8)) :
    (toU8 bs != List.replicate 32 (0 : UInt8)) = !(bs == List.replicate 32 0#8) := by
  rw [show List.replicate 32 (0 : UInt8) = toU8 (List.replicate 32 0#8) from rfl]
  by_cases heq : bs = List.replicate 32 0#8; · subst heq; simp
  have hne : toU8 bs ≠ toU8 (List.replicate 32 0#8) := fun h => heq (by rw [← ofU8_toU8 bs, h, ofU8_toU8])
  rw [bne_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heq]; rfl
private theorem hkdfDerive96_lengths (X : UnreachedPqxdhPrimitives) (s : SignalPqxdh.Bytes) :
    let dk := (modelPrims X realPEParams).hkdfDerive96 s
    (ofU8 dk.rootKey).length = 32 ∧ (ofU8 dk.chainKey).length = 32 ∧ (ofU8 dk.pqrKey).length = 32 := by
  dsimp only [modelPrims, SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref, SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref]
  simp [SignalPqxdh.fitBytesRef_length]
private theorem clampScalarBytes_eq_ratchet (sk : List.Vector (BitVec 8) 32) :
    clampScalarBytes sk.toList = (clampScalar sk).toList := by
  rcases sk with ⟨s, hs⟩
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hs; done)
  rfl
private theorem curveKeyPairDecode_keyPairOf (sk : List.Vector (BitVec 8) 32) :
    curveKeyPairDecode (djbKey (keyPairOf realCrypto sk).publicKey.bytes) sk.toList = .ok (keyPairOf realCrypto sk) := by
  unfold curveKeyPairDecode; rw [deserialize_djbKey]
  simp only [sk.toList_length, ↓reduceDIte, Except.ok.injEq]; unfold keyPairOf; dsimp only
  congr 2; exact Subtype.ext (clampScalarBytes_eq_ratchet sk)
private theorem kemKeyPairOpt_kyberKey (pub : List.Vector (BitVec 8) 1568) (sec : List.Vector (BitVec 8) 3168) :
    kemKeyPairOpt (kyberKey pub) (0x08#8 :: sec.toList) = some (pub.toList, sec.toList) := by
  unfold kemKeyPairOpt kyberKey; simp [pub.toList_length, sec.toList_length]
private theorem initKeyPairFromRaw32_eq_keyPairOf (raw32 : List (BitVec 8)) (h32 : raw32.length = 32) :
    initKeyPairFromRaw32 raw32 h32 = keyPairOf realCrypto ⟨raw32, h32⟩ := rfl

private theorem coinsDraw_eq_take_of_le (tape : List (BitVec 8)) (len : Nat) (hle : len ≤ tape.length) :
    (coinsDraw tape len).1 = tape.take len := by
  unfold coinsDraw; dsimp only; rw [Nat.min_eq_right hle, Nat.sub_self, List.replicate_zero, List.append_nil]

private theorem initKemCoins_eq_initiateKemCoins (t : List.Vector (BitVec 8) initiateTapeLen) :
    initKemCoins (t.toList.drop 32) = (initiateKemCoins t).toList := by
  have ht_len : t.toList.length = 192 := t.toList_length
  unfold initiateKemCoins; rw [List.Vector.toList_ofFn]
  apply List.ext_getElem; · simp [initKemCoins]
  intro i hi1 hi2; have hi32 : i < 32 := by simpa [initKemCoins] using hi1
  dsimp only [initKemCoins] at hi1 ⊢; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [coinsDraw_eq_take_of_le _ 4 (by simp [List.length_drop, ht_len]; omega), List.drop_drop]
  have hlt : 32 + 4 * i < t.toList.length := by omega
  rcases hd : t.toList.drop (32 + 4 * i) with _ | ⟨b, _⟩
  · have : 0 < (t.toList.drop (32 + 4 * i)).length := by simp [List.length_drop, ht_len]; omega
    rw [hd] at this; simp at this
  · have h0 : (t.toList.drop (32 + 4 * i))[0]? = some b := by simp [hd]
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt] at h0
    injection h0 with hb; subst hb
    simp [List.Vector.get_eq_get_toList, List.get_eq_getElem]

private theorem spqrInitialStateRes_a2b_false (pqrKey : List (BitVec 8)) (h32 : pqrKey.length = 32) :
    spqrInitialStateRes realCrypto.F realPqxdhPrims.K (initSpqrParams pqrKey false) =
      .ok ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 pqrKey)) := by
  have hpar : initSpqrParams pqrKey false = libsignalSpqrParams false .a2b (bytesToKey32 pqrKey) := by
    unfold initSpqrParams libsignalSpqrParams libsignalChainParams Direction.ofSpqrDirection
    simp [keyToBytes32_bytesToKey32 h32]
  rw [hpar]; unfold spqrInitialStateRes
  obtain ⟨st, hok, heq, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 pqrKey)
  rw [hok]; change Except.ok st = Except.ok (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 pqrKey))
  rw [heq]

@[expose] def dummyUnreachedPrims : UnreachedPqxdhPrimitives where
  sigPkGen := fun _ => []; sigSign := fun _ _ _ => []; scalarMul := fun _ _ => []
  scalarAdd := fun _ _ => []; kemKeyGen := fun _ => ([], []); pow8 := fun _ => []
  isValidDhTriple := fun _ _ _ => false

private theorem bytesOfString_validCliName_length {a : Address} (h : ValidCliAddress a) :
    (bytesOfString a.name).length = 36 := by
  simp [bytesOfString, isAciUuid_length h.1]

private theorem partyAddress_name_eq (P : Party) :
    (partyAddress P).name = partyAddressName P := by
  cases P <;> rfl

private theorem partyAddress_dev_eq (P : Party) :
    BitVec.ofNat 8 (partyAddress P).device = 1#8 := by
  cases P <;> rfl

private theorem readBundleData?_bounds {entries : FsPath → Option FsEntry} {dir : List (BitVec 8)}
    {rDev : BitVec 8} {bd : PreKeyBundleData} (hrd : readBundleData? entries dir rDev = some bd) :
    bd.signedPreKeySig.length < 2 ^ 61 ∧ bd.kyberPreKeySig.length < 2 ^ 61 ∧
      bd.kyberPreKeyPublicRaw.length = 1568 := by
  unfold readBundleData? at hrd; dsimp only [bind] at hrd; simp only [Option.bind_eq_some_iff] at hrd
  rcases hrd with ⟨_, _, _, _, _, _, _, _, spkF, _, ⟨_, _, spkSig⟩, hspk,
    kpkF, _, ⟨_, kpkKeyRaw, kpkSig⟩, hkpk, opkF, _, hopk_rest⟩
  have hsig_len {f : List (BitVec 8)} {i : BitVec 32} {kr sg : List (BitVec 8)}
      (hs : splitSigned f = some (i, kr, sg)) : sg.length < 2 ^ 61 := by
    unfold splitSigned at hs; rcases hsi : splitId f with _ | ⟨_, rest⟩ <;> rw [hsi] at hs
    · cases hs
    · dsimp only at hs; split_ifs at hs; injection hs with h'
      rcases Prod.mk.inj (Prod.mk.inj h').2 with ⟨_, rfl⟩; rw [List.length_drop]; omega
  have hkpk_raw {kr raw : List (BitVec 8)} (hk : (kemPublicKeyDecode kr).toOption = some raw) :
      raw.length = 1568 := by
    unfold kemPublicKeyDecode at hk; rcases kr with _ | ⟨b, rest⟩
    · simp [Except.toOption] at hk
    · by_cases hb : b = 8#8 <;> by_cases hl : rest.length = 1568 <;> simp [hb, hl, Except.toOption] at hk
      subst hk; exact hl
  cases he : opkF.isEmpty with
  | true =>
    rw [he] at hopk_rest; dsimp only [bind] at hopk_rest; simp only [↓reduceIte, Option.bind_some, Option.bind_eq_some_iff] at hopk_rest
    rcases hopk_rest with ⟨_, _, _, hk_dec, hbd⟩; injection hbd with hbd'; subst hbd'
    exact ⟨hsig_len hspk, hsig_len hkpk, hkpk_raw hk_dec⟩
  | false =>
    rw [he] at hopk_rest; dsimp only [bind] at hopk_rest; simp only [Bool.false_eq_true, ↓reduceIte] at hopk_rest
    rcases hsp : splitId opkF with _ | ⟨_, _⟩
    · simp [hsp, Option.bind] at hopk_rest
    · simp only [hsp, Option.bind_some, Option.bind_eq_some_iff] at hopk_rest
      rcases hopk_rest with ⟨_, _, _, _, _, hk_dec, hbd⟩; injection hbd with hbd'; subst hbd'
      exact ⟨hsig_len hspk, hsig_len hkpk, hkpk_raw hk_dec⟩

/-! ## 2. `handshakeInitDom_of_readBundleData?{,_for}` & `handshakeInitiate_bridge{,_for}` -/

private theorem handshakeInitDom_core {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hs_none : st.session = none) {extra : List (String × List (BitVec 8))}
    (hextra_f : BundleFilesFlatRaw extra) (t : List.Vector (BitVec 8) initiateTapeLen) {bd : PreKeyBundleData}
    (hrd : readBundleData?
      (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries
      (bytesOfString bundleDir) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) = some bd)
    (hload : evalLoadSession sops.sessDec
      (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries
      [] (bytesOfString (addrOfParty aA aB st.party.other).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) =
      some (st.session.map fun (x, g) => ([], some (.ofSession (pqSessionOf x g)))))
    (hdeser : ∀ {bs : List (BitVec 8)},
      dirGetOpt (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries
        sessionsDirBytes []
        (addressTextBytes (bytesOfString (addrOfParty aA aB st.party.other).name)
          (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)) = some bs →
      bs ≠ [] → sops.sessDeserBounded bs) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqInputsFor realPEParams aA aB st (.init peerAddr bundleDir) extra t.toList []
    handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops (initFsState (cliProcessInputs inp)).entries
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) [] [] [] bd t.toList := by
  intro peerAddr myAddr inp
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := .init peerAddr bundleDir) (coins := t.toList) (stdin := []) hpair (by simp) hextra_f
  have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
    rw [bytesOfString_validCliName_length (validCliAddress_of_pair hpair Q)]; decide
  have hbd_bounds := readBundleData?_bounds hrd
  unfold handshakeInitDom
  refine ⟨hp_len _, hp_len _, hbd_bounds.1, hbd_bounds.2.1, hbd_bounds.2.2,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun, ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 peerAddr (validCliAddress_of_pair hpair st.party.other) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 peerAddr (validCliAddress_of_pair hpair st.party.other) [] nofun,
    by decide, by decide,
    fun bs hg hne => hdeser hg hne,
    (fun prev curr hls => by dsimp only [inp] at hls; rw [hload, hs_none] at hls; cases hls), ?_⟩
  intro prev curr ourIk ourIdSk dh4Opt sendRk sendCk pqState localRegId hls _ _ baseKp tape1
  rcases hls with hls | ⟨_, rfl, rfl⟩
  · dsimp only [inp] at hls; rw [hload, hs_none] at hls; cases hls
  have hic : (initKemCoins tape1).length = 32 := by simp [initKemCoins]
  obtain ⟨kemOut, hkem_out⟩ := eq_self_ex
    (realPqxdhPrims.encaps ⟨bd.kyberPreKeyPublicRaw, hbd_bounds.2.2⟩ ⟨initKemCoins tape1, hic⟩)
  have hkem_eq : pops.kyberEncaps bd.kyberPreKeyPublicRaw (initKemCoins tape1) =
      (kemOut.1.toList, kemOut.2.toList) := by
    rw [hlaws.kyberEncaps_eq bd.kyberPreKeyPublicRaw (initKemCoins tape1) hbd_bounds.2.2 hic, hkem_out]
  simp only [hkem_eq, hlaws.deriveKeys_eq dummyUnreachedPrims, hlaws.promotePrev_nil_none]
  set secrets := toU8 (initBuildSecrets (x25519Ref ourIdSk.bytes bd.signedPreKeyPublic.bytes).toList
    (x25519Ref baseKp.privateKey.bytes bd.identityKey.publicKey.bytes).toList
    (x25519Ref baseKp.privateKey.bytes bd.signedPreKeyPublic.bytes).toList dh4Opt kemOut.2.toList)
  set dk := (modelPrims dummyUnreachedPrims realPEParams).hkdfDerive96 secrets
  obtain ⟨hrk32, _, hpqr32⟩ := hkdfDerive96_lengths dummyUnreachedPrims secrets
  intro hcc hspqr
  have hcc_cli := hlaws.createChainEval_eq (bytesToKey32 (ofU8 dk.rootKey)) bd.signedPreKeyPublic
    (initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)).privateKey
  rw [keyToBytes32_bytesToKey32 hrk32] at hcc_cli
  rw [hcc_cli] at hcc
  have hsendRk32 : sendRk.length = 32 := by
    obtain ⟨ccRes, hcc_res⟩ := eq_self_ex (rootCreateChain realCrypto (bytesToKey32 (ofU8 dk.rootKey))
      bd.signedPreKeyPublic (initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)).privateKey)
    rw [hcc_res] at hcc
    rcases ccRes with _ | ⟨rk', _⟩ <;> simp [Except.map] at hcc
    rcases hcc with ⟨rfl, _⟩; simp [keyToBytes32]
  rw [isSameAccountBool_validPair hpair st.party ourIk bd.identityKey, spqrInitialStateRes_a2b_false _ hpqr32] at hspqr
  injection hspqr with hpq_eq; subst hpq_eq
  exact hlaws.sessSerBounded_of_bounded [] _ (by simp) (fun _ h => nomatch h)
    (sessionDataBounded_initBuildSessionState _ _ _ _ _ _ _ _ _ _ hsendRk32
      (topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b _))
      kemOut.1.toList_length)

theorem handshakeInitDom_of_readBundleData?_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hs_none : st.session = none)
    {extra : List (String × List (BitVec 8))}
    (hextra_f : BundleFilesFlatRaw extra) (t : List.Vector (BitVec 8) initiateTapeLen) {bd : PreKeyBundleData}
    (hrd : readBundleData?
      (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries
      (bytesOfString bundleDir) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) = some bd) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqInputsFor realPEParams aA aB st (.init peerAddr bundleDir) extra t.toList []
    handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops (initFsState (cliProcessInputs inp)).entries
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) [] [] [] bd t.toList :=
  handshakeInitDom_core hlaws.toLegacy hpair hs_none hextra_f t hrd
    (evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
      (cmd := .init (addrOfParty aA aB st.party.other) bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f)
    (fun hg hne => sessDeserBounded_pqInputsFor hlaws hpair hdom
      (cmd := .init (addrOfParty aA aB st.party.other) bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f hg hne)

theorem handshakeInitDom_of_readBundleData? {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st) (hs_none : st.session = none)
    {extra : List (String × List (BitVec 8))}
    (hextra_f : BundleFilesFlatRaw extra) (t : List.Vector (BitVec 8) initiateTapeLen) {bd : PreKeyBundleData}
    (hrd : readBundleData?
      (initFsState (cliProcessInputs (pqInputs realPEParams st (.init (partyAddress st.party.other) bundleDir) extra t.toList []))).entries
      (bytesOfString bundleDir) 1#8 = some bd) :
    let inp := pqInputs realPEParams st (.init (partyAddress st.party.other) bundleDir) extra t.toList []
    handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops (initFsState (cliProcessInputs inp)).entries
      (bytesOfString (partyAddressName st.party.other)) 1#8
      (bytesOfString (partyAddressName st.party)) 1#8 [] [] [] bd t.toList := by
  have h := handshakeInitDom_core hlaws validAddressPair_partyAddress hs_none hextra_f t
    (by simpa only [addrOfParty_partyAddress, partyAddress_dev_eq, pqInputsFor_partyAddress] using hrd)
    (by
      simpa only [addrOfParty_partyAddress, partyAddress_name_eq, partyAddress_dev_eq,
        pqInputsFor_partyAddress] using
        evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom
          (cmd := .init (partyAddress st.party.other) bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f)
    (fun hg hne => by
      simp only [addrOfParty_partyAddress, partyAddress_name_eq, partyAddress_dev_eq,
        pqInputsFor_partyAddress] at hg
      exact sessDeserBounded_pqInputs (cmd := .init (partyAddress st.party.other) bundleDir)
        (coins := t.toList) (stdin := []) hlaws hdom (by simp) hextra_f hg hne)
  simpa only [addrOfParty_partyAddress, partyAddress_name_eq, partyAddress_dev_eq,
    pqInputsFor_partyAddress] using h

private noncomputable def initAfterDh4 (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8) (b : PreKeyBundleFields)
    (opkId : Option (BitVec 32)) (opkPub : Option PublicKey)
    (tape1 : List (BitVec 8)) (ourIk : IdentityKey) (baseKp : KeyPair) (selfSession : Bool)
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8))) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  let bundle : PreKeyBundleData := { bundleDataOfFields b rDev with preKeyId := opkId, preKeyPublic := opkPub }
  if bundle.kyberPreKeyPublicRaw.length != 1568 then .err else
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
    let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
    let tape2 := tape1.drop 128
    let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
    match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
    | .error _ => .err
    | .ok (sendRk, sendCk) =>
      match spqrInitialStateRes realCrypto.F realPqxdhPrims.K (initSpqrParams pqrKey selfSession) with
      | .error _ => .err
      | .ok pqState =>
        match evalGetLocalRegId entries [] with
        | none => .err
        | some localRegId =>
          let newSd := initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
          match sops.sessEnc (pops.promotePrev [] none) (some newSd) with
          | none => .err
          | some serBs => .ok ([], dirUpsert [] rName bundle.identityKey.publicKey.serialize, dirUpsert [] (addressTextBytes rName rDev) serBs)

private theorem handshakeInitiate_bridge_core {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (X : UnreachedPqxdhPrimitives)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hs_none : st.session = none) {extra : List (String × List (BitVec 8))}
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
    (hidkp : evalGetIdentityKeyPair
      (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries [] =
      some (⟨(keyPairOf realPEParams.C st.me.idPriv).publicKey⟩, (keyPairOf realPEParams.C st.me.idPriv).privateKey))
    (hregid : evalGetLocalRegId
      (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries [] =
      some st.me.regId)
    (hpeer : evalPeerIdentity
      (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries []
      (bytesOfString (addrOfParty aA aB st.party.other).name) = some st.peerId)
    (hload : evalLoadSession sops.sessDec
      (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries []
      (bytesOfString (addrOfParty aA aB st.party.other).name)
      (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) =
      some (st.session.map fun (x, g) => ([], some (.ofSession (pqSessionOf x g)))))
    (hsenc_init : ∀ x_out g_out, initiateState X realPEParams st.party st.me b t = some (x_out, g_out) →
      sops.sessEnc [] (some (.ofSession (pqSessionOf x_out g_out))) = some (encodeRecordUnderExtras (fun _ => x_out) g_out) ∧
      (encodeRecordUnderExtras (fun _ => x_out) g_out).length ≤ FS_SAFE_MAX_FILESIZE) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqInputsFor realPEParams aA aB st (.init peerAddr bundleDir) extra t.toList []
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let evalRes := handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs inp)).entries rName rDev
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) [] [] [] (bundleDataOfFields b rDev) t.toList
    match pqInitModelFor X realPEParams st b t with
    | none => evalRes = .panic
    | some none => evalRes = .err
    | some (some (st', out)) =>
      out = [] ∧
      ∃ x g,
        evalRes = .ok ([], [(rName, (⟨⟨b.idPub⟩⟩ : IdentityKey).publicKey.serialize)],
          [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x) g)]) ∧
        st' = { st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) } ∧
        (encodeRecordUnderExtras (fun _ => x) g).length ≤ FS_SAFE_MAX_FILESIZE := by
  intro peerAddr myAddr inp rName rDev evalRes
  have hev : handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs inp)).entries rName rDev
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) [] [] [] (bundleDataOfFields b rDev) t.toList = evalRes := rfl
  clear_value evalRes
  dsimp only [inp, rName, rDev, peerAddr, myAddr] at hev; unfold handshakeInitEval at hev; unfold pqInitModelFor pqInitModel
  rw [hpeer] at hev; dsimp only [bundleDataOfFields] at hev
  cases htr : st.trusts ⟨⟨b.idPub⟩⟩ with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h => absurd (by
      rcases hp : st.peerId with _ | kn
      · simp [PqParty.trusts, hp] at htr
      · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr) h] at hev
    exact hev.symm
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h => absurd h (by
      rcases hp : st.peerId with _ | kn
      · simp
      · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr)] at hev
    unfold initiateState SignalPqxdh.Model.initiateKeys initiateInput
    rw [show realPEParams.C = realCrypto from rfl]; dsimp only [bind, Option.bind, pure, guard]
    have hspk_sv := hlaws.sigVerify_eq X ⟨b.idPub⟩ (PublicKey.serialize ⟨b.spkPub⟩) b.spkSig.toList (by simp [PublicKey.serialize])
    have hkpk_sv := hlaws.sigVerify_eq X ⟨b.idPub⟩ (8#8 :: b.kpkPub.toList) b.kpkSig.toList (by simp)
    simp only [↓reduceIte, hspk_sv, hkpk_sv] at hev ⊢
    have hsig1 : toU8 (PublicKey.serialize ⟨b.spkPub⟩) = SignalPqxdh.encodeEC (vecU8 b.spkPub) := rfl
    have hsig2 : toU8 (8#8 :: b.kpkPub.toList) = SignalPqxdh.encodeKEM (vecU8 b.kpkPub) := rfl
    rw [show toU8 b.idPub.toList = vecU8 b.idPub from rfl, show toU8 b.spkSig.toList = vecU8 b.spkSig from rfl,
        show toU8 b.kpkSig.toList = vecU8 b.kpkSig from rfl, hsig1, hsig2] at hev
    cases hsv1 : (modelPrims X realPEParams).sigVerify (vecU8 b.idPub) (SignalPqxdh.encodeEC (vecU8 b.spkPub)) (vecU8 b.spkSig) with
    | false => simp [hsv1] at hev; exact hev.symm
    | true =>
      simp only [hsv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      cases hsv2 : (modelPrims X realPEParams).sigVerify (vecU8 b.idPub) (SignalPqxdh.encodeKEM (vecU8 b.kpkPub)) (vecU8 b.kpkSig) with
      | false => simp [hsv2] at hev; exact hev.symm
      | true =>
        simp only [hsv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev ⊢
        rw [hload, hs_none, Option.map_none, hidkp, show realPEParams.C = realCrypto from rfl] at hev
        dsimp only [] at hev
        have ht192 : t.toList.length = 192 := t.toList_length
        have h32_take : (t.toList.take 32).length = 32 := by simp [List.length_take, ht192]
        have hbase_kp : initKeyPairFromRaw32 (coinsDraw t.toList 32).1 (coinsDraw_fst_length t.toList 32) =
            keyPairOf realCrypto ⟨t.toList.take 32, h32_take⟩ := by
          rw [initKeyPairFromRaw32_eq_keyPairOf]; congr 1
          exact Subtype.ext (coinsDraw_eq_take_of_le _ 32 (by omega))
        rw [hbase_kp] at hev
        set idA := keyPairOf realCrypto st.me.idPriv with hidA_def
        set baseKp := keyPairOf realCrypto ⟨t.toList.take 32, h32_take⟩
        rw [isSameAccountBool_validPair hpair st.party ⟨idA.publicKey⟩ ⟨⟨b.idPub⟩⟩] at hev
        have hkem_mod : (modelPrims X realPEParams).kemEncaps (vecU8 b.kpkPub) (vecU8 (initiateKemCoins t)) =
            let (ct, ss) := realPqxdhPrims.encaps b.kpkPub (initiateKemCoins t); some (vecU8 ss, vecU8 ct) := by
          dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, SignalPqxdh.kyberPkLen]
          have hpk_len : ((vecU8 b.kpkPub).length == 1568) = true := by simp [vecU8, b.kpkPub.toList_length]
          simp only [hpk_len, ↓reduceIte, u8Vec_vecU8]; rfl
        rw [hkem_mod]; dsimp only
        set kemOut := realPqxdhPrims.encaps b.kpkPub (initiateKemCoins t)
        have hx_idA (pk : List.Vector (BitVec 8) 32) :
            (modelPrims X realPEParams).x25519 (vecU8 idA.privateKey.bytes) (vecU8 pk) =
              toU8 (x25519Ref idA.privateKey.bytes pk).toList := by
          dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
          rw [u8Vec_vecU8, u8Vec_vecU8, show realPEParams.C.X = x25519Ref from rfl, x25519Ref_clampScalar]; rfl
        have hx_base (pk : List.Vector (BitVec 8) 32) :
            (modelPrims X realPEParams).x25519 (toU8 (t.toList.take 32)) (vecU8 pk) =
              toU8 (x25519Ref baseKp.privateKey.bytes pk).toList := by
          dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]
          rw [u8Vec_toU8 _ 32 h32_take, u8Vec_vecU8]; rfl
        have hx_base_pub : (modelPrims X realPEParams).x25519Base (toU8 (t.toList.take 32)) =
            vecU8 baseKp.publicKey.bytes := by
          dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]
          rw [u8Vec_toU8 _ 32 h32_take]; rfl
        rw [hx_idA b.spkPub, hx_base b.idPub, hx_base b.spkPub, hx_base_pub,
            toU8_bne_zero32, toU8_bne_zero32, toU8_bne_zero32]
        cases hdh1 : ((x25519Ref idA.privateKey.bytes b.spkPub).toList == List.replicate 32 0#8) with
        | true => rw [hdh1] at hev; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hev ⊢; exact hev.symm
        | false =>
          rw [hdh1] at hev; simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hev ⊢
          cases hdh2 : ((x25519Ref baseKp.privateKey.bytes b.idPub).toList == List.replicate 32 0#8) with
          | true => rw [hdh2] at hev; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hev ⊢; exact hev.symm
          | false =>
            rw [hdh2] at hev; simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hev ⊢
            cases hdh3 : ((x25519Ref baseKp.privateKey.bytes b.spkPub).toList == List.replicate 32 0#8) with
            | true => rw [hdh3] at hev; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hev ⊢; exact hev.symm
            | false =>
              rw [hdh3] at hev; simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hev ⊢
              set dh4Mod := Option.map (fun x => (modelPrims X realPEParams).x25519 (toU8 (t.toList.take 32)) x.2)
                (Option.map (fun x => (u32 x.1, vecU8 x.2)) b.opk) with hdh4_def
              have hdh4_step : (evalRes = .err ∧ SignalPqxdh.dhOptNonZero dh4Mod = false) ∨
                  ∃ dh4Opt : Option (List (BitVec 8)),
                    SignalPqxdh.dhOptNonZero dh4Mod = true ∧ dh4Mod = dh4Opt.map toU8 ∧
                    initAfterDh4 pops sops (initFsState (cliProcessInputs inp)).entries rName rDev b
                      (b.opk.map (·.1)) (b.opk.map (fun x => ⟨x.2⟩)) (t.toList.drop 32) ⟨idA.publicKey⟩ baseKp false
                      (x25519Ref idA.privateKey.bytes b.spkPub).toList
                      (x25519Ref baseKp.privateKey.bytes b.idPub).toList
                      (x25519Ref baseKp.privateKey.bytes b.spkPub).toList dh4Opt = evalRes := by
                dsimp only [dh4Mod, inp, rName, rDev, peerAddr]; rcases hb_opk : b.opk with _ | ⟨_, opkV⟩
                · rw [hb_opk] at hev; dsimp only [Option.map, initAfterDh4, bundleDataOfFields] at hev ⊢
                  exact Or.inr ⟨none, rfl, rfl, hev⟩
                · rw [hb_opk] at hev; dsimp only [Option.map, SignalPqxdh.dhOptNonZero, initAfterDh4, bundleDataOfFields] at hev ⊢
                  rw [hx_base opkV, toU8_bne_zero32]
                  cases hz4 : ((x25519Ref baseKp.privateKey.bytes opkV).toList == List.replicate 32 0#8) with
                  | true => simp only [hz4, ↓reduceIte] at hev; exact Or.inl ⟨hev.symm, by simp⟩
                  | false =>
                    simp only [hz4, Bool.false_eq_true, ↓reduceIte] at hev
                    exact Or.inr ⟨some (x25519Ref baseKp.privateKey.bytes opkV).toList, by simp, rfl, hev⟩
              rcases hdh4_step with ⟨hev_err, h4f⟩ | ⟨dh4Opt, h4t, h4eq, hev_ok⟩
              · rw [h4f]; simp [hev_err]
              · rw [← hev_ok]; unfold initAfterDh4; dsimp only [bundleDataOfFields, inp, rName, rDev, peerAddr]
                rw [h4t, h4eq]
                simp only [↓reduceIte, b.kpkPub.toList_length, bne_self_eq_false, Bool.false_eq_true]
                have h32_kc : (initKemCoins (t.toList.drop 32)).length = 32 := by simp
                have hkem_eq : pops.kyberEncaps b.kpkPub.toList (initKemCoins (t.toList.drop 32)) =
                    (kemOut.1.toList, kemOut.2.toList) := by
                  rw [hlaws.kyberEncaps_eq b.kpkPub.toList _ b.kpkPub.toList_length h32_kc,
                      show (⟨b.kpkPub.toList, b.kpkPub.toList_length⟩ : List.Vector _ 1568) = b.kpkPub from Subtype.ext rfl,
                      show (⟨initKemCoins (t.toList.drop 32), h32_kc⟩ : List.Vector _ 32) = initiateKemCoins t from
                        Subtype.ext (initKemCoins_eq_initiateKemCoins t)]
                simp only [hkem_eq, hlaws.deriveKeys_eq X]
                have hsec_eq : toU8 (initBuildSecrets (x25519Ref idA.privateKey.bytes b.spkPub).toList
                    (x25519Ref baseKp.privateKey.bytes b.idPub).toList
                    (x25519Ref baseKp.privateKey.bytes b.spkPub).toList dh4Opt kemOut.2.toList) =
                    SignalPqxdh.buildSecrets (toU8 (x25519Ref idA.privateKey.bytes b.spkPub).toList)
                      (toU8 (x25519Ref baseKp.privateKey.bytes b.idPub).toList)
                      (toU8 (x25519Ref baseKp.privateKey.bytes b.spkPub).toList)
                      (dh4Opt.map toU8) (vecU8 kemOut.2) := by
                  unfold initBuildSecrets SignalPqxdh.buildSecrets SignalPqxdh.F_X25519
                  cases dh4Opt <;> simp [toU8, vecU8]
                rw [hsec_eq]
                unfold initializeInitiatorSession; dsimp (config := { zetaDelta := false }) only [bind, Except.bind, pure, Except.pure]
                set secrets := SignalPqxdh.buildSecrets (toU8 (x25519Ref idA.privateKey.bytes b.spkPub).toList)
                  (toU8 (x25519Ref baseKp.privateKey.bytes b.idPub).toList)
                  (toU8 (x25519Ref baseKp.privateKey.bytes b.spkPub).toList) (dh4Opt.map toU8) (vecU8 kemOut.2)
                set dk := (modelPrims X realPEParams).hkdfDerive96 secrets
                obtain ⟨hrk32, _, hpqr32⟩ := hkdfDerive96_lengths X secrets
                have h32_send : ((t.toList.drop 160).take 32).length = 32 := by simp [List.length_drop, ht192]
                have hsend_kp : initKeyPairFromRaw32 (coinsDraw ((t.toList.drop 32).drop 128) 32).1
                    (coinsDraw_fst_length ((t.toList.drop 32).drop 128) 32) =
                    KeyPair.generate realCrypto (bytesToKey32 ((t.toList.drop 160).take 32)) := by
                  rw [initKeyPairFromRaw32_eq_keyPairOf]; apply congrArg (keyPairOf realCrypto); apply Subtype.ext
                  have hcd : (coinsDraw ((t.toList.drop 32).drop 128) 32).1 = (t.toList.drop 160).take 32 := by
                    rw [List.drop_drop, coinsDraw_eq_take_of_le _ 32 (by simp [List.length_drop, ht192])]
                  exact hcd.trans (keyToBytes32_bytesToKey32 h32_send).symm
                rw [hsend_kp]
                set sendKp := KeyPair.generate realCrypto (bytesToKey32 ((t.toList.drop 160).take 32)) with hsend_def
                have hcc_cli := hlaws.createChainEval_eq (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩ sendKp.privateKey
                rw [keyToBytes32_bytesToKey32 hrk32] at hcc_cli
                rw [hcc_cli]
                rcases hcc : rootCreateChain realCrypto (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩ sendKp.privateKey with
                  _ | ⟨sendRk, sendCk⟩
                · rfl
                · dsimp only [Except.map]
                  simp only [spqrInitialStateRes_a2b_false (ofU8 dk.pqrKey) hpqr32, hregid, hlaws.promotePrev_nil_none]
                  have hu_ek : (⟨u8Vec 32 (vecU8 baseKp.publicKey.bytes)⟩ : PublicKey) = baseKp.publicKey := by rw [u8Vec_vecU8]
                  have hu_ct : u8Vec 1568 (vecU8 kemOut.1) = kemOut.1 := u8Vec_vecU8 _
                  rw [hu_ek, hu_ct]
                  set x_out := initiatorRecordExtras st.me b baseKp.publicKey kemOut.1
                  set s_out := (((SessionState.new currentVersion ⟨idA.publicKey⟩ ⟨⟨b.idPub⟩⟩ sendRk
                      ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)))).addReceiverChain
                      ⟨b.spkPub⟩ ⟨bytesToKey32 (ofU8 dk.chainKey), 0⟩).setSenderChain sendKp sendCk).setUnacknowledgedPreKeyMessage
                  set g_out : GhostState (List (BitVec 8)) := ⟨st.party, s_out, 0, [0]⟩
                  have hinit_ok : initiateState X realPEParams st.party st.me b t = some (x_out, g_out) := by
                    unfold initiateState SignalPqxdh.Model.initiateKeys initiateInput
                    rw [show realPEParams.C = realCrypto from rfl, ← hidA_def]
                    dsimp only [bind, Option.bind, pure, guard]
                    simp only [↓reduceIte, hsv1, hsv2, hkem_mod, hx_idA b.spkPub, hx_base b.idPub,
                      hx_base b.spkPub, hx_base_pub, toU8_bne_zero32, hdh1, hdh2, hdh3, Bool.not_false]
                    rw [← hdh4_def, h4t, h4eq]; simp only [↓reduceIte]
                    unfold initializeInitiatorSession; dsimp only [bind, Except.bind, pure, Except.pure]
                    rw [← hsend_def, hcc, hu_ek, hu_ct]
                  have hsd_eq : initBuildSessionState ⟨idA.publicKey⟩ (bundleDataOfFields b rDev)
                      baseKp.publicKey sendKp (keyToBytes32 sendRk) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk
                      ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)))
                      kemOut.1.toList st.me.regId = .ofSession (pqSessionOf x_out g_out) := rfl
                  obtain ⟨hsenc, hrec_le⟩ := hsenc_init x_out g_out hinit_ok
                  rw [← hsd_eq] at hsenc; dsimp only [bundleDataOfFields, rDev, peerAddr] at hsenc
                  refine ⟨trivial, x_out, g_out, ?_, rfl, hrec_le⟩
                  simp only [hsenc, dirUpsert]

theorem handshakeInitiate_bridge_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (X : UnreachedPqxdhPrimitives)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hs_none : st.session = none)
    {extra : List (String × List (BitVec 8))} (hextra_f : BundleFilesFlatRaw extra)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqInputsFor realPEParams aA aB st (.init peerAddr bundleDir) extra t.toList []
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let evalRes := handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs inp)).entries rName rDev
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) [] [] [] (bundleDataOfFields b rDev) t.toList
    match pqInitModelFor X realPEParams st b t with
    | none => evalRes = .panic
    | some none => evalRes = .err
    | some (some (st', out)) =>
      out = [] ∧
      ∃ x g,
        evalRes = .ok ([], [(rName, (⟨⟨b.idPub⟩⟩ : IdentityKey).publicKey.serialize)],
          [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x) g)]) ∧
        st' = { st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) } ∧
        (encodeRecordUnderExtras (fun _ => x) g).length ≤ FS_SAFE_MAX_FILESIZE := by
  have hst_ev := storesEval_pqInputsFor hpair hdom
    (cmd := .init (addrOfParty aA aB st.party.other) bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f
  have hload := evalLoadSession_pqInputsFor hlaws.toCliProtocolPureLawsFor hpair hdom
    (cmd := .init (addrOfParty aA aB st.party.other) bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f
  exact handshakeInitiate_bridge_core hlaws.toLegacy X hpair hs_none b t
    hst_ev.2.1 hst_ev.2.2.1 hst_ev.2.2.2.1 hload fun x_out g_out hinit_ok => by
      have hR_out := ReachablePqxdhSessionFor.initiate (aA := aA) (aB := aB) X st.party st.me b t x_out g_out hinit_ok
      exact ⟨hlaws.sessEnc_curr hR_out rfl, by
        have := reachPqFor_encodeRecord_le_1209331_of_eq hR_out rfl; unfold FS_SAFE_MAX_FILESIZE; omega⟩

theorem handshakeInitiate_bridge {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (X : UnreachedPqxdhPrimitives) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st) (hs_none : st.session = none)
    {extra : List (String × List (BitVec 8))} (hextra_f : BundleFilesFlatRaw extra)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    let inp := pqInputs realPEParams st (.init (partyAddress st.party.other) bundleDir) extra t.toList []
    let rName := bytesOfString (partyAddressName st.party.other)
    let evalRes := handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs inp)).entries rName 1#8
      (bytesOfString (partyAddressName st.party)) 1#8 [] [] [] (bundleDataOfFields b 1#8) t.toList
    match pqInitModel X realPEParams st b t with
    | none => evalRes = .panic
    | some none => evalRes = .err
    | some (some (st', out)) =>
      out = [] ∧
      ∃ x g,
        evalRes = .ok ([], [(rName, (⟨⟨b.idPub⟩⟩ : IdentityKey).publicKey.serialize)],
          [(addressTextBytes rName 1#8, encodeRecordUnderExtras (fun _ => x) g)]) ∧
        st' = { st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) } ∧
        (encodeRecordUnderExtras (fun _ => x) g).length ≤ FS_SAFE_MAX_FILESIZE := by
  have hst_ev := storesEval_pqInputs hdom (cmd := .init (partyAddress st.party.other) bundleDir)
    (coins := t.toList) (stdin := []) (by simp) hextra_f
  have hload := evalLoadSession_pqInputs hlaws.toCliProtocolPureLaws hdom
    (cmd := .init (partyAddress st.party.other) bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f
  have h := handshakeInitiate_bridge_core hlaws X validAddressPair_partyAddress hs_none b t
    (by simpa only [addrOfParty_partyAddress, pqInputsFor_partyAddress] using hst_ev.2.1)
    (by simpa only [addrOfParty_partyAddress, pqInputsFor_partyAddress] using hst_ev.2.2.1)
    (by simpa only [addrOfParty_partyAddress, partyAddress_name_eq, pqInputsFor_partyAddress] using hst_ev.2.2.2.1)
    (by simpa only [addrOfParty_partyAddress, partyAddress_name_eq, partyAddress_dev_eq, pqInputsFor_partyAddress] using hload)
    fun x_out g_out hinit_ok => by
      have hR_out := ReachablePqxdhSession.initiate X st.party st.me b t x_out g_out hinit_ok
      exact ⟨hlaws.sessEnc_curr hR_out rfl, by
        have := reachPq_encodeRecord_le_1209331_of_eq hR_out rfl; unfold FS_SAFE_MAX_FILESIZE; omega⟩
  rcases hmod : pqInitModel X realPEParams st b t with _ | _ | ⟨st', out⟩ <;>
    simpa only [addrOfParty_partyAddress, partyAddress_name_eq, partyAddress_dev_eq,
      pqInputsFor_partyAddress, pqInitModelFor_eq, hmod] using h

/-! ## 3. `SessionTargetReady` & `processPrekey` Helpers -/

theorem pksmParse_inner_tryFrom {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (h : pksmParse body = some pm) :
    SignalMessage.tryFrom protoSignalCodec pm.message.serialized = .ok pm.message := by
  rcases body with _ | ⟨_, rest⟩; · simp [pksmParse] at h
  dsimp only [pksmParse] at h; split_ifs at h
  rcases hd : decodeProto rest with _ | m; · rw [hd] at h; cases h
  rw [hd] at h; dsimp only at h
  rcases hbk : m.baseKey with _ | bk; · rw [hbk] at h; cases h
  rcases hik : m.identityKey with _ | ik; · rw [hbk, hik] at h; cases h
  rcases hmsg : m.message with _ | msg; · rw [hbk, hik, hmsg] at h; cases h
  rcases hsid : m.signedPreKeyId with _ | sid; · rw [hbk, hik, hmsg, hsid] at h; cases h
  rw [hbk, hik, hmsg, hsid] at h; dsimp only at h; split_ifs at h
  rcases h1 : PublicKey.deserialize bk with _ | _ <;> rcases h2 : PublicKey.deserialize ik with _ | _ <;>
    rcases h3 : SignalMessage.tryFrom protoSignalCodec msg with _ | _ <;> rw [h1, h2, h3] at h <;> try cases h
  dsimp only; rw [(signalMessage_tryFrom_bounds h3).1]; exact h3

theorem pkToE?_inv {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (hpk : pkToE? pm = some m) :
    pm.messageVersion = 4#8 ∧ pm.registrationId = m.regId ∧ pm.preKeyId = m.opkId ∧
    pm.signedPreKeyId = m.spkId ∧ pm.kyberPayload = some ⟨m.kpkId, 8#8 :: m.kyberCt.toList⟩ ∧
    pm.baseKey = ⟨m.baseKey⟩ ∧ pm.identityKey = ⟨⟨m.idPub⟩⟩ ∧ m.inner = pm.message.serialized := by
  unfold pkToE? at hpk; split_ifs at hpk with hv4; have hmv := Classical.not_not.mp hv4
  rcases hkp : pm.kyberPayload with _ | kp; · rw [hkp] at hpk; cases hpk
  rw [hkp] at hpk; dsimp only at hpk
  rcases hct : pkVecTag? 8#8 1568 kp.ciphertext with _ | ct; · rw [hct] at hpk; cases hpk
  rw [hct] at hpk; injection hpk with hm; subst hm
  have hct_eq : kp.ciphertext = 8#8 :: ct.toList := by
    unfold pkVecTag? at hct; rcases hcl : kp.ciphertext with _ | ⟨_, _⟩ <;> rw [hcl] at hct
    · cases hct
    · dsimp only at hct; split_ifs at hct with hc; rcases hc with ⟨rfl, _⟩; injection hct with hv; subst hv; rfl
  rcases kp with ⟨_, _⟩; rcases pm.baseKey with ⟨_⟩; rcases pm.identityKey with ⟨⟨_⟩⟩
  dsimp only at hct_eq ⊢; rw [hct_eq]; exact ⟨hmv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sessionTargetReady_and_post_of_parts_core {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB) (P : Party)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (sd : ProtoSessionData) (rc : BitVec 256)
    (hp : SessionDataParts sd)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (htr_inv : ∀ selfS : Bool, ∀ tr : TripleRatchet (List (BitVec 8)), pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000)) :
    let peerAddr := addrOfParty aA aB P.other
    let myAddr := addrOfParty aA aB P
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) (keyToBytes32 rc) ∧
    (∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) =
        .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  intro peerAddr myAddr
  have hbd := sessionDataBounded_of_parts hp
  have hpost : ∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) =
        .ok (pt, sd'') →
      SessionDataBounded sd'' := fun pt sd'' hev =>
    sessionDataBounded_of_parts (sessionDataParts_hsTryDecrypt hp
      (fun selfS tr htr => ⟨(htr_inv selfS tr htr).1, (htr_inv selfS tr htr).2.1⟩)
      (fun tr' => hlaws.trSessionAfter_apply tr' sd) hev)
  have hcap_val : stdinCapBytes = 2 ^ 20 := rfl
  have hp_lt (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length < 2 ^ 30 := by
    rw [bytesOfString_validCliName_length (validCliAddress_of_pair hpair Q)]; decide
  obtain ⟨_, _, _, hser_ge, hser_lt, hct_lt, hpq_lt, _⟩ := pksmParse_bounds hparse
  have htd_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K pops sd pm.message
      (bytesOfString peerAddr.name) (bytesOfString myAddr.name) (keyToBytes32 rc) := by
    refine ⟨by rw [hp.1]; decide, by rw [hp.2.1]; decide, hp_lt _,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair P.other),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair P),
      by omega, by simp only [List.length_cons] at hcap; omega,
      by simp only [List.length_cons] at hcap; omega,
      by simp only [List.length_cons] at hcap; unfold MAX_MALLOC_REQ; omega,
      fun selfS tr htr => ?_⟩
    obtain ⟨hrc_inv, htight, hmfj⟩ := htr_inv selfS tr htr
    obtain ⟨rcs, hrcs_eq, _⟩ := hp.2.2.2.2.2.2.1
    have hpq_le := topStateTight_length_le realCrypto.F realPqxdhPrims.K htight
    exact ⟨⟨rcs, hrcs_eq⟩, chainsOk_of_rcsSeedInv hrc_inv,
      fun hself => hmfj (by
        rw [hself]; unfold evalIsSelfSend
        cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey sd.localIdentityPublic
        · rfl
        · split_ifs
          · rfl
          · cases LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey sd.remoteIdentityPublic
            · rfl
            · exact isSameAccountBool_validPair hpair P _ _),
      fun rs1 ck hs => (chainsOk_of_hsEvalDhRatchetStep (chainsOk_of_rcsSeedInv hrc_inv) hs).2,
      by omega, hlaws.trPqrValid_topStateTight _ htight,
      by have := hrc_inv.1; omega,
      fun rc' hr' g hg => by have := (hrc_inv.2 rc' hr').2 g hg; omega,
      fun _ => by simp [keyToBytes32]⟩
  refine ⟨⟨hbd.1, hbd.2.2.2.2.2.2.2.2.1, hbd.2.1, hbd.2.2.1, htd_bnd,
    fun selfS tr htr rc' hr' => chainsOk_of_rcsSeedInv (htr_inv selfS tr htr).1 rc' hr',
    fun pt sd'' hev => ?_⟩, hpost⟩
  have hb' := hpost pt sd'' hev
  refine ⟨hb'.1, hb'.2.2.2.2.2.2.2.2.1, fun ch hch => ?_, fun ch hch => ?_⟩
  · obtain ⟨_, _, _, hlen, hmk_ok⟩ := hb'.2.2.2.2.2.2.2.2.2.1 ch hch
    refine ⟨hlen, fun mk hmk => ?_⟩
    obtain ⟨e1, e2, e3, h4⟩ := hmk_ok mk hmk; simp [e1, e2, e3, h4]
  · rw [(hb'.2.2.2.2.2.2.2.2.2.2.1 ch hch).2.2.2]
    exact ⟨Nat.zero_le _, fun _ hm => nomatch hm⟩

theorem sessionTargetReady_and_post_of_parts_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB) (P : Party)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (sd : ProtoSessionData) (rc : BitVec 256)
    (hp : SessionDataParts sd)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (htr_inv : ∀ selfS : Bool, ∀ tr : TripleRatchet (List (BitVec 8)), pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000)) :
    let peerAddr := addrOfParty aA aB P.other
    let myAddr := addrOfParty aA aB P
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) (keyToBytes32 rc) ∧
    (∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) =
        .ok (pt, sd'') →
      SessionDataBounded sd'') :=
  sessionTargetReady_and_post_of_parts_core hlaws.toLegacy hpair P sd rc hp hcap hparse htr_inv

theorem sessionTargetReady_and_post_of_parts {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (P : Party)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (sd : ProtoSessionData) (rc : BitVec 256)
    (hp : SessionDataParts sd)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (htr_inv : ∀ selfS : Bool, ∀ tr : TripleRatchet (List (BitVec 8)), pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧
      TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000)) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      (bytesOfString (partyAddressName P.other)) 1#8
      (bytesOfString (partyAddressName P)) 1#8 (keyToBytes32 rc) ∧
    (∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
        (bytesOfString (partyAddressName P.other)) ((1#8 : BitVec 8).zeroExtend 32)
        (bytesOfString (partyAddressName P)) ((1#8 : BitVec 8).zeroExtend 32) (keyToBytes32 rc) =
        .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  have h := sessionTargetReady_and_post_of_parts_core hlaws validAddressPair_partyAddress P sd rc hp hcap hparse htr_inv
  simpa only [addrOfParty_partyAddress, partyAddress_name_eq, partyAddress_dev_eq] using h

theorem sessionTargetReady_of_reachPqFor {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} {body : List (BitVec 8)} {pm : PreKeySignalMessage} {rc : BitVec 256}
    (hR : ReachablePqxdhSessionFor realPEParams aA aB st.me x g₀)
    (hsess : g₀.session = g.session)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) (keyToBytes32 rc) ∧
    (∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) =
        .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  intro peerAddr myAddr sd
  have inv := reachPqFor_invCli hR
  have htight0 := reachPqFor_topStateTight hR
  exact sessionTargetReady_and_post_of_parts_for hlaws hpair st.party sd rc
    (sessionDataParts_reachPqFor hR hsess) hcap hparse
    fun selfS tr htr => by
      obtain ⟨_, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr htr
      exact ⟨⟨by rw [hrcs_tr, ← hsess]; exact inv.receiverChains_len,
        fun rc' hr' => by
          rw [hrcs_tr, ← hsess] at hr'
          exact ⟨(inv.receiverChains_inv rc' hr').2.2.1, (inv.receiverChains_inv rc' hr').2.2.2⟩⟩,
        by rw [hpqr_tr, ← hsess]; exact htight0, hmfj⟩

theorem sessionTargetReady_of_reachPq {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} {body : List (BitVec 8)} {pm : PreKeySignalMessage} {rc : BitVec 256}
    (hR : ReachablePqxdhSession realPEParams st.me x g₀)
    (hsess : g₀.session = g.session)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      (bytesOfString (partyAddressName st.party.other)) 1#8
      (bytesOfString (partyAddressName st.party)) 1#8 (keyToBytes32 rc) ∧
    (∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
        (bytesOfString (partyAddressName st.party.other)) ((1#8 : BitVec 8).zeroExtend 32)
        (bytesOfString (partyAddressName st.party)) ((1#8 : BitVec 8).zeroExtend 32) (keyToBytes32 rc) =
        .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  intro sd
  have inv := reachPq_invCli hR
  have htight0 := reachPq_topStateTight hR
  exact sessionTargetReady_and_post_of_parts hlaws st.party sd rc (sessionDataParts_reachPq hR hsess) hcap hparse
    fun selfS tr htr => by
      obtain ⟨_, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr htr
      exact ⟨⟨by rw [hrcs_tr, ← hsess]; exact inv.receiverChains_len,
        fun rc' hr' => by
          rw [hrcs_tr, ← hsess] at hr'
          exact ⟨(inv.receiverChains_inv rc' hr').2.2.1, (inv.receiverChains_inv rc' hr').2.2.2⟩⟩,
        by rw [hpqr_tr, ← hsess]; exact htight0, hmfj⟩

theorem sessionTargetReady_of_bobInit_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {k : ResponderPreKeySecrets} {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    {m : PreKeyMessageFields} {dk : SignalPqxdh.DRKey} {rc : BitVec 256}
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm) :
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
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops bobSd pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) =
        .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  intro peerAddr myAddr ourIk ourSpk st0 bobSd
  set x0 := responderRecordExtras st.me m; set g0 : GhostState (List (BitVec 8)) := ⟨st.party, st0, 1, [1]⟩
  obtain ⟨hp_bob, htight_bob⟩ := sessionDataParts_bobInit realPEParams st.party st.me m ourIk ourSpk
    (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
  exact sessionTargetReady_and_post_of_parts_for hlaws hpair st.party bobSd rc hp_bob hcap hparse
    fun selfS tr htr => by
      obtain ⟨_, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x0 g0 selfS tr htr
      have hg0_rc : g0.session.receiverChains = [] := rfl
      exact ⟨⟨by rw [hrcs_tr, hg0_rc]; decide, fun _ hr' => by rw [hrcs_tr, hg0_rc] at hr'; cases hr'⟩,
        by rw [hpqr_tr]; exact htight_bob, hmfj⟩

theorem sessionTargetReady_of_bobInit {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty}
    {k : ResponderPreKeySecrets} {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    {m : PreKeyMessageFields} {dk : SignalPqxdh.DRKey} {rc : BitVec 256}
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm) :
    let ourIk : IdentityKey := ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩
    let ourSpk := keyPairOf realCrypto k.spkPriv
    let st0 := initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
      (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
    let bobSd := ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras st.me m) ⟨st.party, st0, 1, [1]⟩)
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops bobSd pm
      (bytesOfString (partyAddressName st.party.other)) 1#8
      (bytesOfString (partyAddressName st.party)) 1#8 (keyToBytes32 rc) ∧
    (∀ pt sd'',
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops bobSd pm.message .preKey
        (bytesOfString (partyAddressName st.party.other)) ((1#8 : BitVec 8).zeroExtend 32)
        (bytesOfString (partyAddressName st.party)) ((1#8 : BitVec 8).zeroExtend 32) (keyToBytes32 rc) =
        .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  intro ourIk ourSpk st0 bobSd
  set x0 := responderRecordExtras st.me m; set g0 : GhostState (List (BitVec 8)) := ⟨st.party, st0, 1, [1]⟩
  obtain ⟨hp_bob, htight_bob⟩ := sessionDataParts_bobInit realPEParams st.party st.me m ourIk ourSpk
    (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
  exact sessionTargetReady_and_post_of_parts hlaws st.party bobSd rc hp_bob hcap hparse
    fun selfS tr htr => by
      obtain ⟨_, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x0 g0 selfS tr htr
      have hg0_rc : g0.session.receiverChains = [] := rfl
      exact ⟨⟨by rw [hrcs_tr, hg0_rc]; decide, fun _ hr' => by rw [hrcs_tr, hg0_rc] at hr'; cases hr'⟩,
        by rw [hpqr_tr]; exact htight_bob, hmfj⟩

@[expose] noncomputable def bobPrekeyInitOpt (X : UnreachedPqxdhPrimitives) (st : PqParty) (m : PreKeyMessageFields) :
    Option (ResponderPreKeySecrets × SignalPqxdh.DRKey × SessionState (List (BitVec 8))) :=
  if !st.trusts ⟨⟨m.idPub⟩⟩ then none
  else
    match preKeysNamedBy st m with
    | none => none
    | some k =>
      match SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me k m) with
      | none => none
      | some dk =>
        let ourIk : IdentityKey := ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩
        let ourSpk := keyPairOf realCrypto k.spkPriv
        let st0 := initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
          (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
        some (k, dk, st0)

private theorem processPrekey_untyped_none_core {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty} {entries : FsPath → Option FsEntry}
    {rName lName : List (BitVec 8)} {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (curr : Option ProtoSessionData) (hpeer : evalPeerIdentity entries [] rName = some st.peerId)
    (hparse : pksmParse body = some pm) (huntyped : pkToE? pm = none)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr)) :
    handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] curr = none := by
  obtain ⟨_, hver34, _, _, _, _, _, _⟩ := pksmParse_bounds hparse
  have hite {α : Type} {c : Prop} [Decidable c] {x : Option α} (h : x = none) : (if c then none else x) = none := by
    rw [h, ite_self]
  unfold handshakeProcessPrekeyEval; rw [hpeer]; dsimp only
  apply hite; simp only [hpm_false]
  rcases hver34 with h3 | h4; · simp [h3]
  simp only [h4, show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
  unfold pkToE? at huntyped; rw [h4] at huntyped; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at huntyped
  rcases evalGetSignedPreKey _ [] pm.signedPreKeyId with _ | spkRec; · rfl
  dsimp only; rcases curveKeyPairDecode spkRec.publicKey spkRec.privateKey with _ | ourSpkKp; · rfl
  dsimp only; rcases hkp : pm.kyberPayload with _ | kp; · rfl
  rw [hkp] at huntyped; dsimp only at huntyped ⊢
  have htag_none : pkVecTag? 8#8 1568 kp.ciphertext = none := by
    rcases ht : pkVecTag? 8#8 1568 kp.ciphertext with _ | _ <;> [rfl; (rw [ht] at huntyped; cases huntyped)]
  rcases evalGetKyberPreKey _ [] [] kp.preKeyId with _ | kpkRec; · rfl
  dsimp only; rcases kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with _ | ⟨kpkPub, kpkSec⟩; · rfl
  dsimp only
  rcases pm.preKeyId with _ | opkId
  · dsimp only; rcases evalGetIdentityKeyPair _ [] with _ | ⟨ourIk, ourIdSk⟩; · rfl
    dsimp only; obtain ⟨_, he_bob⟩ := hlaws.bobEval_untyped_err ourIk ourIdSk ourSpkKp
      pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext none _ ourSpkKp htag_none
    rw [he_bob]
  · dsimp only; rcases evalGetPreKey _ [] opkId with _ | opkRec; · rfl
    dsimp only; rcases curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey with _ | kp0; · rfl
    dsimp only [Except.toOption, Option.map]; rcases evalGetIdentityKeyPair _ [] with _ | ⟨ourIk, ourIdSk⟩; · rfl
    dsimp only; obtain ⟨_, he_bob⟩ := hlaws.bobEval_untyped_err ourIk ourIdSk ourSpkKp
      pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext (some kp0) _ ourSpkKp htag_none
    rw [he_bob]

theorem processPrekey_untyped_none_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256) (curr : Option ProtoSessionData)
    (hparse : pksmParse body = some pm) (huntyped : pkToE? pm = none)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr)) :
    handshakeProcessPrekeyEval pops
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      pm (bytesOfString (addrOfParty aA aB st.party.other).name)
      (bytesOfString (addrOfParty aA aB st.party).name) [] [] [] [] [] [] curr = none :=
  processPrekey_untyped_none_core hlaws.toLegacy curr
    (storesEval_pqInputsFor hpair hdom (cmd := .recv (addrOfParty aA aB st.party.other))
      (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).2.2.2.1
    hparse huntyped hpm_false

theorem processPrekey_untyped_none {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256) (curr : Option ProtoSessionData)
    (hparse : pksmParse body = some pm) (huntyped : pkToE? pm = none)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr)) :
    handshakeProcessPrekeyEval pops
      (initFsState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc))).entries
      pm (bytesOfString (partyAddressName st.party.other))
      (bytesOfString (partyAddressName st.party)) [] [] [] [] [] [] curr = none :=
  processPrekey_untyped_none_core hlaws curr
    (storesEval_pqInputs hdom (cmd := .recv (partyAddress st.party.other))
      (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).2.2.2.1
    hparse huntyped hpm_false

private theorem processPrekey_typed_eq_core {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (X : UnreachedPqxdhPrimitives) {st : PqParty}
    {entries : FsPath → Option FsEntry} {rName lName : List (BitVec 8)}
    {pm : PreKeySignalMessage} {m : PreKeyMessageFields}
    (curr : Option ProtoSessionData)
    (hidkp : evalGetIdentityKeyPair entries [] =
      some (⟨(keyPairOf realPEParams.C st.me.idPriv).publicKey⟩, (keyPairOf realPEParams.C st.me.idPriv).privateKey))
    (hregid : evalGetLocalRegId entries [] = some st.me.regId)
    (hpeer : evalPeerIdentity entries [] rName = some st.peerId)
    (hspk : ∀ id : BitVec 32, evalGetSignedPreKey entries [] id =
      (List.lookup id st.signed).map fun k =>
        ⟨id, djbKey (keyPairOf realPEParams.C k.priv).publicKey.bytes, k.priv.toList, k.sig.toList, k.timestamp⟩)
    (hopk : ∀ id : BitVec 32, evalGetPreKey entries [] id =
      match List.lookup id st.oneTime with
      | some (some sk) => some ⟨⟨id, djbKey (keyPairOf realPEParams.C sk).publicKey.bytes, sk.toList⟩⟩
      | _ => none)
    (hkpk : ∀ id : BitVec 32, evalGetKyberPreKey entries [] [] id =
      (match List.lookup id st.kyberOneTime with
       | some (some k) => some k
       | _ => Option.map Prod.fst (List.lookup id st.kyberLastResort)).map fun (k : PqKyberKey) =>
        ⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩)
    (hself_false : ∀ k1 k2, isSameAccountBool k1 lName k2 rName = false)
    (hpk : pkToE? pm = some m)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr)) :
    let procRes := handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] curr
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
        some (m.kpkId, m.spkId), m.opkId) := by
  intro procRes
  obtain ⟨hmv4, hreg_eq, hopk_eq, hspk_eq, hkyb_eq, hbk_eq, hik_eq, _⟩ := pkToE?_inv hpk
  dsimp only [procRes]; unfold handshakeProcessPrekeyEval bobPrekeyInitOpt
  rw [hpeer]; dsimp only
  cases htr : st.trusts ⟨⟨m.idPub⟩⟩ with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h => absurd (by
      rw [hik_eq]; rcases hp : st.peerId with _ | kn
      · simp [PqParty.trusts, hp] at htr
      · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr) h]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h => absurd h (by
      rw [hik_eq]; rcases hp : st.peerId with _ | kn
      · simp
      · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr)]
    simp only [hpm_false]
    simp only [hmv4, show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hspk_eq, hkyb_eq, hopk_eq, hbk_eq, hik_eq, hreg_eq, hspk m.spkId, show realPEParams.C = realCrypto from rfl]
    rcases hspk_lk : List.lookup m.spkId st.signed with _ | spkKey
    · unfold preKeysNamedBy; simp [hspk_lk]
    have hkpk_step : ∃ kpkOpt : Option PqKyberKey,
        preKeysNamedBy st m = (kpkOpt.bind fun k =>
          (match m.opkId with | none => some none | some j => match List.lookup j st.oneTime with | some (some sk) => some (some (j, sk)) | _ => none).map fun opk =>
            { spkId := m.spkId, spkPriv := spkKey.priv, kpkId := m.kpkId, kpkPub := k.pub, kpkSec := k.sec, opk }) ∧
        evalGetKyberPreKey entries [] [] m.kpkId =
          (Option.map (fun k => ⟨m.kpkId, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩) kpkOpt) ∧
        (kpkOpt.isSome = true →
          (match List.lookup m.kpkId st.kyberOneTime with
            | some (some ky) => some ky | _ => Option.map Prod.fst (List.lookup m.kpkId st.kyberLastResort)).isSome = true) := by
      rw [hkpk m.kpkId]; unfold preKeysNamedBy; rw [hspk_lk]
      rcases List.lookup m.kpkId st.kyberOneTime with _ | (_ | k) <;>
        rcases List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩ <;> refine ⟨_, rfl, rfl, ?_⟩ <;> simp
    rcases hkpk_step with ⟨kpkOpt, hk1, hk2, hk3⟩
    dsimp only [Option.map]; rw [curveKeyPairDecode_keyPairOf spkKey.priv]; dsimp only
    rw [hk1, hk2]; rcases kpkOpt with _ | kpkKey; · rfl
    dsimp only [Option.bind, Option.map]; rw [kemKeyPairOpt_kyberKey kpkKey.pub kpkKey.sec]; dsimp only
    rcases hopk_m : m.opkId with _ | j
    · dsimp only [Option.map]; rw [hidkp, hregid, show realPEParams.C = realCrypto from rfl]; dsimp only
      rw [hself_false ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩]
      let kSec : ResponderPreKeySecrets := { spkId := m.spkId, spkPriv := spkKey.priv, kpkId := m.kpkId, kpkPub := kpkKey.pub, kpkSec := kpkKey.sec, opk := none }
      have hbob_law := hlaws.bobEval_typed_eq X st.party st.me kSec m rfl rfl (fun _ _ _ h => nomatch h) (by simp [kSec, hopk_m]); dsimp only [kSec, Option.map] at hbob_law
      rcases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me kSec m) with _ | dk <;> rw [hacc] at hbob_law
      · obtain ⟨_, he_b⟩ := hbob_law; rw [he_b]
      · obtain ⟨_, he_b, hbob_sd⟩ := hbob_law; rw [he_b]; dsimp only; rw [hbob_sd]
        exact ⟨rfl, rfl, hacc, hk3 rfl, nofun, rfl⟩
    · dsimp only; rw [hopk j, show realPEParams.C = realCrypto from rfl]
      cases hlk_o : List.lookup j st.oneTime with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some sk =>
          simp only [curveKeyPairDecode_keyPairOf, Except.toOption]
          rw [hidkp, hregid, show realPEParams.C = realCrypto from rfl]; dsimp only
          rw [hself_false ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩]
          let kSec : ResponderPreKeySecrets := { spkId := m.spkId, spkPriv := spkKey.priv, kpkId := m.kpkId, kpkPub := kpkKey.pub, kpkSec := kpkKey.sec, opk := some (j, sk) }
          have hbob_law := hlaws.bobEval_typed_eq X st.party st.me kSec m rfl rfl (by rintro _ _ _ ⟨rfl, rfl⟩ h; rw [hopk_m] at h; cases h; rfl) (by simp [kSec, hopk_m]); dsimp only [kSec, Option.map] at hbob_law
          rcases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me kSec m) with _ | dk <;> rw [hacc] at hbob_law
          · obtain ⟨_, he_b⟩ := hbob_law; rw [he_b]
          · obtain ⟨_, he_b, hbob_sd⟩ := hbob_law; rw [he_b]; dsimp only; rw [hbob_sd]
            exact ⟨rfl, rfl, hacc, hk3 rfl, by rintro _ ⟨rfl⟩; exact ⟨sk, hlk_o⟩, rfl⟩

theorem processPrekey_typed_eq_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (X : UnreachedPqxdhPrimitives)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields}
    (rc : BitVec 256) (curr : Option ProtoSessionData) (hpk : pkToE? pm = some m)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr)) :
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
        some (m.kpkId, m.spkId), m.opkId) := by
  have hst_ev := storesEval_pqInputsFor hpair hdom (cmd := .recv (addrOfParty aA aB st.party.other))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  exact processPrekey_typed_eq_core hlaws.toLegacy X curr hst_ev.2.1 hst_ev.2.2.1 hst_ev.2.2.2.1
    hst_ev.2.2.2.2.1 hst_ev.2.2.2.2.2.1 hst_ev.2.2.2.2.2.2
    (fun k1 k2 => isSameAccountBool_validPair hpair st.party k1 k2) hpk hpm_false

theorem processPrekey_typed_eq {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLaws pops sops) (X : UnreachedPqxdhPrimitives) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields}
    (rc : BitVec 256) (curr : Option ProtoSessionData) (hpk : pkToE? pm = some m)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr)) :
    let procRes := handshakeProcessPrekeyEval pops
      (initFsState (cliProcessInputs (pqRecvInputs realPEParams st (wirePrekey :: body) rc))).entries
      pm (bytesOfString (partyAddressName st.party.other))
      (bytesOfString (partyAddressName st.party)) [] [] [] [] [] [] curr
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
        some (m.kpkId, m.spkId), m.opkId) := by
  have hst_ev := storesEval_pqInputs hdom (cmd := .recv (partyAddress st.party.other))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  exact processPrekey_typed_eq_core hlaws X curr hst_ev.2.1 hst_ev.2.2.1 hst_ev.2.2.2.1
    hst_ev.2.2.2.2.1 hst_ev.2.2.2.2.2.1 hst_ev.2.2.2.2.2.2
    (fun k1 k2 => isSameAccountBool_party_other st.party k1 k2) hpk hpm_false

end LibsignalBinary.Proofs.Cli.MainBridge6
