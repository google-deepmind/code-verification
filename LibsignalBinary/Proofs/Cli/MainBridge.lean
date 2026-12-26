/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.SpecLemmas.FsFold
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDefs

/-!
# CLI Top-Level Pure Model ↔ `cliRunEval` / `cliExecEval` Bridge (`Cli.MainBridge`)

Merges the pre-key `recv` domain/evaluator bridges (`handshakeDecPrekey_*_for`), completes the
address-parametric `cliExecEval` pre-key bridges, assembles `CliExtendedForTwins`, derives
every clause of `CliExtendedElfCorrect` (`cliExtendedElfCorrect_of_exec_adequacy`), and proves
the `keygen` pure model ↔ `commitStoresEntries` bridge (`cli_bridge_keygen_for_ok`) and
`DirReadEquiv` framing (`dirReadEquiv_cliRun`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge

open Arm64
open Arm64.Process (ElfImage bytesOfString initFsState)
open AtomSep (ValidRelFilePath cStringOfBytes updateFsEntries)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey MessageKeyGenerator PrivateKey PublicKey ReceiverChain SenderChain
  SessionState SignalMessage initializeRecipientSession
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec
)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Fixed64Field encodeProto3Uint32Field le64Bytes
)
open CryptoVerification.E2E (
  LocalIdentity PreKeyMessageFields ReachablePqxdhSession RecordExtras UnreachedPqxdhPrimitives
  acceptInput bytesField djbKey encChainKey encMessageKey encReceiverChain encSenderChain
  encStateUnderExtras encodeRecordUnderExtras initiateTapeLen keyPairOf lenField modelPrims
  msgField ofU8 pqxdhSpqrSession responderRecordExtras uint32Field wirePrekey wireWhisper
)
open CryptoVerification.SignalSession (
  Address ArgvFitsInitialStack CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen
  CliRejectsMalformedCommandLine CliSpecDirReadEquiv Cmd Inputs LoadablePath NoFiles Outcome
  OutcomeDirReadEquiv OutcomeMatchesModelExceptPath OutcomeOrExcusedAbort PksmRejectedAt PqParty
  PqSessionMatches PqSessionMatchesPm PqxdhPartyInSpecDomain PrintableAsciiArg addressFile
  baseKeysBytes bundleDir cliProcessInputs
  cliRun coinsFile dirsFold encodeDirForNoEmptyBaseKeys encodeKeygenOutFor encodePublicDir
  fileCapBytes fileOfEntry filesFold filesOf FsTreeWf fsView fsView_initFsState identityKeyPairFile
  initFsState_entries keygenTapeLen kyberRecordBytes lastResortKyberPreKeyFile le32 markKyberUsed
  observe oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes partyAddress partyDirs
  pqInitInputs pqInputs pqKeygenInputsFor pqKeygenModel pqRecvInputs pqRecvPrekeyModel
  pqxdhExpectedOutcome preKeysNamedBy publicBundleOf publicIdentityKeyFile
  publicLastResortKyberPreKeyFile publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile
  publicRegistrationIdFile publicSignedPreKeyFile realCrypto realPEParams realPqxdhPrims
  registrationIdFile removeOpk sessionFile signedPreKeyFile signedRecordBytes stdinCapBytes
  stdioPaths textBytes
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (
  FilesVisibleRaw InputsEquivRaw LoadableFile initFsState_entries_eq_of_inputsEquiv_of_visible
)
open LibsignalBinary.Proofs.Protocol.BundlePure (privateKeyClamped_keyPairOf)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainKeyData ProtoMessageKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  CliSpecPqxdhKeygenForOrExcusedAbort NoMatchSessionFilePureFor OutcomeMatchesModelExceptPathFor
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair ValidCliAddress addrOfParty
  addrOfParty_partyAddress cliSpecPqxdhKeygen_of_for encodeDirFor isAciUuid_length
  outcomeMatchesModelExceptPathFor_partyAddress pqInitInputsFRawFor pqInitInputsFor_partyAddress
  pqInitModelFor_eq pqInputsFor pqInputsFor_partyAddress pqKeygenExpectedOutcomeFor pqRecvInputsFor
  pqRecvInputsFor_partyAddress pqRecvMatchingPmModelFor pqRecvPrekeyModelFor
  pqRecvPrekeyModelFor_partyAddress pqRecvWhisperModelFor_partyAddress pqSendInputsFor_partyAddress
  pqSendModelFor_partyAddress pqxdhExpectedOutcomeFor pqxdhExpectedOutcomeFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff pqxdhSessionParamsFor
  pqxdhSessionParamsFor_partyAddress recvPrekeyStateFor textBytes_validCliAddress
  validAddressPair_partyAddress validCliAddress_partyAddress validCliAddress_text_length
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState addressTextBytes decimalBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  baseKeysSuffixBytes dirUpsert evalLoadSession evalMarkKyberUsed evalPeerIdentity
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  pathBytes decimalBytes_length_pos decimalBytes_u32_length_le_ten decimalBytes_no_nul
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirEffectivePath identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitDirValid CommitStoresValid CommitStoresValidBounded coinsPathBytes commitDirChanges
  commitDirTree commitStoresEntries commitStoresTree pubDirBytes totalStoresEntries
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (KEYGEN_MAX_COMMIT_ENTRIES)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  keygenAddressFileBytes keygenCoinsOff keygenCurveKeyPair keygenKyberPair keygenKyberRecord
  keygenPubIdentityKeyFileBytes keygenSignedPreKeysSubdirBytes keygenStepKyberStores
  keygenStepOpkStores keygenStoresAfterPrelude keygenStoresFinal keygenStoresPrefix tapeSliceVec
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  SessionStructureArchiveBounded encodeSessionStructure
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.Spec (
  BundleFilesFlatRaw CliExtendedElfCorrect CliExtendedForInputsEquiv CliExtendedForTwins IsFsTwin
  NoMatchSessionFilePure SessMatchesPm noMatchRecordBytes pkToE? pqInitInputsFRaw
  pqRecvMatchingPmModel pqSessionOf
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  StdFsTree ValidComp
  cStringOfBytes_decimalBytes cStringOfBytes_pathBytes cStringOfBytes_static dirChangesToFiles
  ext_decimalBytes_eq ext_pathBytes_eq normalizePath_pair normalizePath_single normalizePath_triple
  revLookup revLookup_append storesChangesToFiles validComp_storeDirs validComp_toString_u32
  validRelFilePath_pair validRelFilePath_single validRelFilePath_triple
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  addressTextBytes_validCliAddress bundleFilesFlat_publicBundle filesVisibleRaw_of_flat
  flatTwoTierFiles_pqInputsFor loadableFile_coins reachPqFor_invCli serviceIdParse_validCliName
  toString_nat_inj validCliAddress_of_pair validComp_rootFiles
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor publicBundleOf_withinCap_and_parse
  reachPqFor_encodeRecord_le_1209331_of_eq readBundleData?_eq_none_of_not_withinCapFor
  readBundleData?_eq_none_of_parse_noneFor spkFileBounded_pqInputsFor
  sessionDataBounded_of_parts sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  CliProtocolFullLawsFor canonical_bytes_length_le commit_peer_session_fsView_for
  commit_prekey_recv_fsView_for decodeIdentityKey_serialize evalLoadSession_pqInputsFor
  evalMarkKyberUsed_pqInputsFor ext_dirValidRead_nil ext_spkFileBounded_nil
  noMatchRecordBytes_length_le_for pksmParse_bounds pksmParse_canonical_bytes
  reachPqFor_of_tryDecrypt sessMatchesPm_iff_pqSessionMatches storesEval_pqInputsFor
  varintAux_len_le
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bobPrekeyInitOpt bundleFlat_nil cliExecEval cliExecPre cliExec_entriesEq_transfer
  cliExec_fsReadEquiv_transfer
  cliExec_initFiles_for cliExec_initNone_for cliExec_pksmParseNone_for cliExec_pqRecvOther_for
  cliExec_pqRecvWhisper_for cliExec_pqSend_for cliExec_prekey_of_hrm_for
  cliExec_recvOverStdinCap_for concreteHrmModelOps eq_self_ex
  evalTryDecrypt_eq_tryDecryptFromRecord_for fsReadEquiv_coins_entry identityKey_beq_eq_decide
  inputsFsValid_iff_loadable nil_dirs_bundle pkToE?_inv pksmParse_inner_tryFrom
  pqCmd_argv_valid_for pqInputsFor_coins_entry pqInputsFor_files_loadable pqInputs_dirs_loadable
  processPrekey_typed_eq_for processPrekey_untyped_none_for publicBundle_files_loadable
  reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor sessionTargetReady_of_bobInit_for
  sessionTargetReady_of_reachPqFor stores_rebuild_eq
)

/-! ## 1. Canonical `encodeSessionStructure` Equivalence & Pre-Key `recv` Domain/Eval Bridges -/

private theorem bytesOfString_validCliName_length {a : Address} (h : ValidCliAddress a) :
    (bytesOfString a.name).length = 36 := by
  simp [bytesOfString, isAciUuid_length h.1]

private theorem encState_clr_le_1209331_for {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀) (hsess : g₀.session = g.session) :
    (encStateUnderExtras x { g.session with pendingPreKey := false }).length ≤ 1209331 := by
  have hrec := reachPqFor_encodeRecord_le_1209331_of_eq hR rfl
  have hclr : (encStateUnderExtras x { g.session with pendingPreKey := false }).length ≤
      (encStateUnderExtras x g₀.session).length := by
    rw [← hsess]; unfold encStateUnderExtras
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

private theorem sessionStructureArchiveBounded_of_reachPqFor {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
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
  obtain ⟨_, _, _, _, hl1, hl2, hl3, hl4, hrc5, hrcs, hsc, _, _⟩ :=
    sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess)
  refine ⟨henc, by dsimp only [oldSd, ProtoSessionData.ofSession, pqSessionOf]; exact hsess ▸ inv.sessionVersion_eq,
    rfl, rfl, hl1, hl2, hl3, hl4, by dsimp only [oldSd]; omega, hrc5, ?_, hrcs, by rw [henc]; omega⟩
  intro ch hch
  obtain ⟨hs1, hs2, hsck, hsmk⟩ := hsc ch hch
  exact ⟨⟨hs1, hs2, hsck, by simp [hsmk], fun _ h => by rw [hsmk] at h; cases h⟩, hsmk⟩

private theorem identityKey_pub_beq_iff (k1 k2 : IdentityKey) :
    (k1.publicKey == k2.publicKey) = decide (k1 = k2) := by
  rcases k1 with ⟨⟨_⟩⟩; rcases k2 with ⟨⟨_⟩⟩; simp [BEq.beq]

private theorem version_ne_of_bv4_ne {v8 : BitVec 8} (h : ¬ ((4#32 : BitVec 32) = v8.zeroExtend 32)) :
    4 ≠ v8.toNat := fun heq => h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth_of_le (by decide)]; exact heq))

private theorem preKeysNamedBy_ids {st : PqParty} {m : PreKeyMessageFields}
    {k : CryptoVerification.E2E.ResponderPreKeySecrets}
    (h : preKeysNamedBy st m = some k) : ¬ (m.spkId ≠ k.spkId ∨ m.kpkId ≠ k.kpkId) := by
  unfold preKeysNamedBy at h
  rcases h1 : List.lookup m.spkId st.signed with _ | s; · simp [h1] at h
  rw [h1] at h; dsimp only at h
  rcases h2 : List.lookup m.kpkId st.kyberOneTime with _ | (_ | _)
  · rw [h2] at h; rcases h3 : List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩ <;>
      [simp [h3] at h; (rw [h3] at h; dsimp only [Option.map_some] at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; simp)]
  · rw [h2] at h; rcases h3 : List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩ <;>
      [simp [h3] at h; (rw [h3] at h; dsimp only [Option.map_some] at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; simp)]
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
  rcases List.lookup m.kpkId st.kyberOneTime with _ | (_ | _) <;>
    [rcases List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩;
     rcases List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩; rfl] <;>
    first | rfl | (dsimp only; split_ifs <;> rfl)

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

private theorem handshakeDecPrekeyDom_of_process_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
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
            sd.sessionVersion = 4#32 ∧ oldSd.sessionVersion = 4#32 ∧
            SessionStructureArchiveBounded oldSd)) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let tree := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).tree
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops tree pm
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device)
      [] [] [] [] [] [] [] (keyToBytes32 rc) := by
  intro peerAddr myAddr tree
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
    rw [bytesOfString_validCliName_length (validCliAddress_of_pair hpair Q)]; decide
  obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := .recv peerAddr) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom (cmd := .recv peerAddr)
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := .recv peerAddr) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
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
    (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 pm.signedPreKeyId),
    fun opkId _ => ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.1 opkId [] nofun,
    fun kp _ => ⟨
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 kp.preKeyId [] nofun),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 kp.preKeyId [] rfl),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.2 kp.preKeyId [] nofun⟩,
    by decide, by decide, by decide, by decide, by decide,
    fun bs hg hne => sessDeserBounded_pqInputsFor hlaws hpair hdom
      (cmd := .recv peerAddr) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
      nil_dirs_bundle bundleFlat_nil hg hne, ?_, ?_, Or.inl hlaws.allow_excuse,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hlaws.bobPre_true _ _ _ _ _ _ _⟩
  · intro prev curr hls; dsimp only [tree, pqRecvInputsFor, peerAddr] at hls
    rw [show (initFsState _).tree.entries = (initFsState _).entries from rfl, hload] at hls
    cases hs : st.session with
    | none => simp [hs] at hls
    | some xg => rcases xg with ⟨_, _⟩; simp [hs] at hls; exact hls.1
  · intro curr hcurr
    have hcurr_eq : curr = st.session.map fun (x, g) => ProtoSessionData.ofSession (pqSessionOf x g) := by
      dsimp only [tree, pqRecvInputsFor, peerAddr] at hcurr
      rw [show (initFsState _).tree.entries = (initFsState _).entries from rfl, hload] at hcurr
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
        rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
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
      rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      simp only [hs, Option.map, hlaws.promoteMatch_ofSession pm hR hsess, Option.some.injEq, Prod.mk.injEq] at hpm
      rcases hpm with ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
      rw [hlaws.promotePrev_ofSession]
      exact ⟨hlaws.archiveCurrBounded_of_bounded _ (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess)),
        by simp, fun bs hbs => by
          rw [List.mem_singleton.mp hbs]
          have := encState_clr_le_1209331_for hR hsess; unfold MAX_MALLOC_REQ; omega⟩

private theorem handshakeDecPrekey_untypedReject_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (huntyped : pkToE? pm = none)
    (hno_match : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let tree := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).tree
    let entries := (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops tree pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) = .err := by
  intro peerAddr myAddr tree entries rName rDev lName lDev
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
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := .recv peerAddr) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hload_c : evalLoadSession sops.sessDec entries [] rName rDev =
      some (curr.map fun sd => (([] : List (List (BitVec 8))), some sd)) := by
    dsimp only [entries, rName, rDev, peerAddr, pqRecvInputsFor, curr] at hload ⊢
    rw [hload]; cases st.session <;> rfl
  unfold handshakeDecPrekeyEval; rw [hload_c]
  rcases hc : curr with _ | sd_c <;>
    (rw [hc] at hproc; dsimp only [Option.map, entries, rName, lName, peerAddr, myAddr, pqRecvInputsFor] at hproc ⊢; rw [hproc])

private theorem handshakeDecPrekey_matchingPathB_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (rc : BitVec 256) (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hs : st.session = some (x, g))
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hmatch : SessMatchesPm (pqSessionOf x g) pm) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let tree := (initFsState (cliProcessInputs inp)).tree
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops tree pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ stStores : StoresState,
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid tree stStores ∧
         fsView { initFsState (cliProcessInputs inp) with
           tree := commitStoresTree tree stStores } =
           filesOf (inp.files ++ encodeDirFor realPEParams aA aB st')) := by
  intro peerAddr myAddr inp tree entries rName rDev lName lDev evalRes
  obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
  have hpeer := (storesEval_pqInputsFor hpair hdom (cmd := .recv peerAddr)
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).2.2.2.1
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := .recv peerAddr) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  have hpm_true : pops.promoteMatch [] (some (.ofSession (pqSessionOf x g)))
      pm.messageVersion.toNat pm.baseKey.serialize = some (true, [], some (.ofSession (pqSessionOf x g))) := by
    rw [hlaws.promoteMatch_ofSession pm hR hsess, decide_eq_true hmatch]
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
    dsimp only [entries, rName, lName, inp, pqRecvInputsFor, peerAddr, myAddr]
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
      rw [hrem_dec]; dsimp only [Functor.map, Except.map]; rw [identityKey_pub_beq_iff]
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops tree pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc) := by
    refine handshakeDecPrekeyDom_of_process_for hlaws hpair hdom rc hcap hparse ?_
    dsimp only; rw [hs]; dsimp only [Option.map]
    dsimp only [entries, inp, rName, lName, peerAddr, myAddr] at hproc_eq; rw [hproc_eq]
    intro prevFinal sd kyberUsedOpt opkUsedOpt hsome
    split_ifs at hsome; injection hsome with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
    obtain ⟨hready, hpost⟩ := sessionTargetReady_of_reachPqFor hlaws hpair (rc := rc) hR hsess hcap hparse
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
        have htd1 := (evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair x g
          (hsess ▸ reachPqFor_senderChainClamped hR) hrem0 pm.message .preKey rc hver_g).1
        rw [show realPEParams.C = realCrypto from rfl]
        obtain ⟨⟨e_td | pt, s'⟩, hmod⟩ := eq_self_ex (SessionState.tryDecryptFromRecord realCrypto
          (pqxdhSpqrSession realPEParams) ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) pm.message .preKey rc g.session)
        · rw [hmod] at htd1 ⊢; rw [hg_party] at htd1; cases e_td <;> (dsimp only at htd1 ⊢; rw [htd1])
        · obtain ⟨_, hR', hsess'⟩ := reachPqFor_of_tryDecrypt hR hp_party hsess (pksmParse_inner_tryFrom hparse) hmod
          rw [hmod] at htd1 ⊢; rw [hg_party] at htd1; dsimp only at htd1 ⊢; rw [htd1]; dsimp only
          set g' : GhostState (List (BitVec 8)) := { g with session := s' }
          rw [hlaws.sessEnc_curr hR' hsess']; dsimp only [dirUpsert]
          have hrec_le : (encodeRecordUnderExtras (fun _ => x) g').length ≤ FS_SAFE_MAX_FILESIZE := by
            have := reachPqFor_encodeRecord_le_1209331_of_eq (x := x) (g := g') hR' hsess'
            unfold FS_SAFE_MAX_FILESIZE; omega
          have hcom := commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
            (cmd := .recv peerAddr) (coins := keyToBytes32 rc)
            (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil pm.identityKey x g' hrec_le
          exact ⟨_, ⟨rfl, rfl⟩, rfl, hcom.1, hcom.2⟩
      · have hbne_t : ((4#32 : BitVec 32) != pm.message.messageVersion.zeroExtend 32) = true := bne_iff_ne.mpr hver_in
        have hrec_v : g.session.version.toNat ≠ pm.message.messageVersion.toNat := by
          have hv4 : g.session.version.toNat = 4 := by unfold SessionState.version; rw [hsv4]; decide
          rw [hv4]; exact version_ne_of_bv4_ne hver_in
        simp only [hbne_t, ↓reduceIte]; unfold SessionState.tryDecryptFromRecord
        simp only [ne_eq, hrec_v, not_false_eq_true, ↓reduceIte]
    · have hne : some remIk0 ≠ some pm.identityKey := fun h => hik (Option.some.inj h).symm
      simp [hik, hne]

private theorem handshakeDecPrekey_nonMatching_typed_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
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
    let tree := (initFsState (cliProcessInputs inp)).tree
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops tree pm rName rDev lName lDev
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
         CommitStoresValid tree stStores ∧
         (st.session = none →
           fsView { initFsState (cliProcessInputs inp) with
             tree := commitStoresTree tree stStores } =
             filesOf (inp.files ++ encodeDirFor realPEParams aA aB st')) ∧
         (∀ x g, st.session = some (x, g) →
           fsView { initFsState (cliProcessInputs inp) with
             tree := commitStoresTree tree stStores }
             (sessionFile peerAddr) = some (noMatchRecordBytes x g x' g') ∧
           ∀ q, normalizePath q ≠ normalizePath (sessionFile peerAddr) →
             fsView { initFsState (cliProcessInputs inp) with
               tree := commitStoresTree tree stStores } q =
               filesOf (inp.files ++ encodeDirFor realPEParams aA aB st') q)) := by
  intro peerAddr myAddr inp tree entries rName rDev lName lDev evalRes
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
  have htyped := processPrekey_typed_eq_for hlaws X hpair hdom (body := body) rc curr hpk hpm_false
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := .recv peerAddr) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  obtain ⟨_, _, _, _, _, _, hik_eq, hinner_eq⟩ := pkToE?_inv hpk
  have htf_inner : SignalMessage.tryFrom protoSignalCodec m.inner = .ok pm.message :=
    hinner_eq ▸ pksmParse_inner_tryFrom hparse
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops tree pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc) := by
    refine handshakeDecPrekeyDom_of_process_for hlaws hpair hdom rc hcap hparse ?_
    dsimp only; intro prevFinal sd kyberUsedOpt opkUsedOpt hsome
    cases hb : bobPrekeyInitOpt X st m with
    | none => rw [hb] at htyped; rw [htyped] at hsome; cases hsome
    | some kds =>
      rcases kds with ⟨k, dk, st0⟩; obtain ⟨_, _, _, rfl⟩ := bobPrekeyInitOpt_unpack X st m hb
      rw [hb] at htyped; obtain ⟨_, _, _, _, _, hp_eq⟩ := htyped
      rw [hp_eq] at hsome; injection hsome with h'
      rcases Prod.mk.inj h' with ⟨hpf, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      subst hpf
      obtain ⟨hready, hpost⟩ := sessionTargetReady_of_bobInit_for hlaws hpair (st := st) (k := k) (m := m) (dk := dk) (rc := rc) hcap hparse
      refine ⟨hready, ?_, ?_⟩
      · intro pt sd'' hev
        have hbd'' := hpost pt sd'' hev
        dsimp only [curr]
        cases hs_c : st.session with
        | none =>
          rw [Option.map_none, hlaws.promotePrev_nil_none]
          exact hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun hbd''
        | some xg =>
          rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs_c
          dsimp only [Option.map]; rw [hlaws.promotePrev_ofSession]
          exact hlaws.sessSerBounded_of_bounded _ sd'' (by simp) (fun v hv => by
            rw [List.mem_singleton.mp hv]; have := encState_clr_le_1209331_for hR hsess; omega) hbd''
      · dsimp only [curr]
        cases hs_c : st.session with
        | none => exact Or.inl hlaws.promotePrev_nil_none
        | some xg =>
          rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs_c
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
  dsimp only [entries, inp, pqRecvInputsFor, rName, rDev, lName, lDev, peerAddr, myAddr] at htyped ⊢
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
          pm.message.messageVersion.zeroExtend 32 := by simp only [g0, hst0_eq]; exact hver_in
      have hrem0 : g0.session.remoteIdentity = some ⟨⟨m.idPub⟩⟩ := by dsimp only [g0]; rw [hst0_eq]; rfl
      simp only [← hver_in, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have htd1 := (evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair x0 g0
        (fun sc hsc => by dsimp only [g0] at hsc; rw [hst0_eq] at hsc; simp only [initializeRecipientSession, SessionState.setSenderChain, Option.some.injEq] at hsc; subst hsc; exact privateKeyClamped_keyPairOf realCrypto k.spkPriv)
        hrem0 pm.message .preKey rc hver_g0).1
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
        have hmky' := evalMarkKyberUsed_pqInputsFor hpair hdom (cmd := .recv peerAddr)
          (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil m hhas_kpk
        rw [markKyberUsed_session_none]
        obtain ⟨hbk_eq, _⟩ := (pkToE?_inv hpk).2.2.2.2.2
        rw [hbk_eq, hik_eq, hspk_id, hkpk_id]
        cases hmk : markKyberUsed st m with
        | none =>
          rw [hmk] at hmky'; dsimp only [Option.map]
          rcases emk : evalMarkKyberUsed _ [] [] m.kpkId m.spkId ⟨m.baseKey⟩ with ⟨okB, ot', lr'⟩
          dsimp only [peerAddr] at hmky'; rw [emk] at hmky'; dsimp only at hmky'; subst hmky'; rfl
        | some st1 =>
          rw [hmk] at hmky'; dsimp only [Option.map]
          rcases emk : evalMarkKyberUsed _ [] [] m.kpkId m.spkId ⟨m.baseKey⟩ with ⟨okB, cOt, cLr⟩
          dsimp only [peerAddr] at hmky'; rw [emk] at hmky'; obtain ⟨hok_t, hkyb_ch⟩ := hmky'; dsimp only at hok_t hkyb_ch; subst hok_t
          simp only [↓reduceIte, removeOpk_session_none, opk_dirUpsert_eq]
          cases hs_curr : st.session with
          | none =>
            have hcurr_n : curr = none := by simp [curr, hs_curr]
            rw [hcurr_n, hlaws.promotePrev_nil_none, hlaws.sessEnc_curr hR' rfl]
            dsimp only [dirUpsert]
            have hser_le : (encodeRecordUnderExtras (fun _ => x0) g').length ≤ FS_SAFE_MAX_FILESIZE := by
              have := reachPqFor_encodeRecord_le_1209331_of_eq (x := x0) (g := g') hR' rfl
              unfold FS_SAFE_MAX_FILESIZE; omega
            have hcom := commit_prekey_recv_fsView_for (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
              (idA := ⟨⟨m.idPub⟩⟩) (x' := x0) (g' := g') hpair hdom hmk hkyb_ch hopk_valid hser_le
            refine ⟨_, x0, g', ⟨rfl, rfl⟩, rfl, rfl, hcom.1, fun _ => hcom.2.2.2 rfl, nofun⟩
          | some xg =>
            rcases xg with ⟨x, g⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs_curr
            have hcurr_s : curr = some (.ofSession (pqSessionOf x g)) := by simp [curr, hs_curr]
            rw [hcurr_s, hlaws.promotePrev_ofSession, hlaws.sessEnc_noMatch hR hsess hR' rfl]
            dsimp only [dirUpsert]
            have hser_le := (noMatchRecordBytes_length_le_for hR hsess hR' rfl).2.2
            have hcom := commit_prekey_recv_fsView_for (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
              (idA := ⟨⟨m.idPub⟩⟩) (x' := x0) (g' := g') hpair hdom hmk hkyb_ch hopk_valid hser_le
            refine ⟨_, x0, g', ⟨rfl, rfl⟩, rfl, rfl, hcom.1, nofun, fun x1 g1 h1 => ?_⟩
            injection h1 with h1'; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
            exact ⟨hcom.2.1, hcom.2.2.1⟩
    · have hbne_t : ((4#32 : BitVec 32) != pm.message.messageVersion.zeroExtend 32) = true := bne_iff_ne.mpr hver_in
      have hst0_v : st0.version.toNat ≠ pm.message.messageVersion.toNat := by
        have hv4 : st0.version.toNat = 4 := by rw [hst0_eq]; rfl
        rw [hv4]; exact version_ne_of_bv4_ne hver_in
      simp only [hbne_t, ↓reduceIte]; unfold SessionState.tryDecryptFromRecord
      simp only [ne_eq, hst0_v, not_false_eq_true, ↓reduceIte]

private theorem handshakeDecPrekey_validMatch_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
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
    let tree := (initFsState (cliProcessInputs inp)).tree
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let lName := bytesOfString myAddr.name
    let lDev := BitVec.ofNat 8 myAddr.device
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
      lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops tree pm rName rDev lName lDev
      [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvPrekeyModelFor X realPEParams aA aB st m rc with
     | none => evalRes = .panic
     | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ stStores : StoresState,
         (stStores.signed = [] ∧ stStores.pubDir = []) ∧
         evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
           stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
         CommitStoresValid tree stStores ∧
         fsView { initFsState (cliProcessInputs inp) with
           tree := commitStoresTree tree stStores } =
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
    have hpb := handshakeDecPrekey_matchingPathB_for hlaws hpair rc hdom hs hcap hparse
      ((sessMatchesPm_iff_pqSessionMatches x g hpk).mpr hm_pq)
    obtain ⟨_, _, _, _, _, _, hik_eq, hinner_eq⟩ := pkToE?_inv hpk
    have htf : SignalMessage.tryFrom protoSignalCodec m.inner = .ok pm.message :=
      hinner_eq ▸ pksmParse_inner_tryFrom hparse
    have hmod_eq : pqRecvPrekeyModelFor X realPEParams aA aB st m rc =
        pqRecvMatchingPmModelFor realPEParams aA aB st x g pm rc := by
      unfold pqRecvPrekeyModelFor pqRecvMatchingPmModelFor
      rw [htf, hs, ← hik_eq]; dsimp only; simp only [hm_pq, ↓reduceIte]
    dsimp only at hpb ⊢; rw [hmod_eq]; exact hpb

/-! ## 2. Address-Parametric Pre-Key `recv` `cliExecPre` & `cliExecEval` Bridges -/

private theorem cliExec_prekey_model_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (modRes : Option (Option (PqParty × List (BitVec 8))))
    (hbr :
      let peerAddr := addrOfParty aA aB st.party.other
      let myAddr := addrOfParty aA aB st.party
      let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
      let tree := (initFsState (cliProcessInputs inp)).tree
      let entries := (initFsState (cliProcessInputs inp)).entries
      let rName := bytesOfString peerAddr.name
      let rDev := BitVec.ofNat 8 peerAddr.device
      let lName := bytesOfString myAddr.name
      let lDev := BitVec.ofNat 8 myAddr.device
      let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rName rDev
        lName lDev [] [] [] [] [] [] [] (keyToBytes32 rc)
      handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops tree pm rName rDev lName lDev
        [] [] [] [] [] [] [] (keyToBytes32 rc) ∧
      (match modRes with
       | none => evalRes = .panic
       | some none => evalRes = .err
       | some (some (st', pt)) =>
         ∃ stStores : StoresState,
           (stStores.signed = [] ∧ stStores.pubDir = []) ∧
           evalRes = .ok (pt, stStores.identityOwn, stStores.identityPeers,
             stStores.kyberOneTime, stStores.kyberLastResort, stStores.oneTime, stStores.sessions) ∧
           CommitStoresValid tree stStores ∧
           fsView { initFsState (cliProcessInputs inp) with
             tree := commitStoresTree tree stStores } =
             filesOf (inp.files ++ encodeDirFor realPEParams aA aB st'))) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.tree (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      pqxdhExpectedOutcomeFor realPEParams aA aB inp modRes := by
  obtain ⟨hd, hmatch⟩ := hbr
  have h := cliExec_prekey_of_hrm_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse hd
    fun st' out hok => by
      rcases modRes with _ | (_ | ⟨st_m, pt⟩)
      · rw [hmatch] at hok; cases hok
      · rw [hmatch] at hok; cases hok
      · obtain ⟨stS, hs0, hev, hcv, _⟩ := hmatch
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        rwa [stores_rebuild_eq stS hs0]
  refine ⟨h.1, ?_⟩; rw [h.2]; unfold pqxdhExpectedOutcomeFor observe
  rcases modRes with _ | (_ | ⟨st_m, pt⟩)
  · rw [hmatch]; rfl
  · rw [hmatch]; rfl
  · obtain ⟨stS, hs0, hev, _, hfs⟩ := hmatch; rw [hev]; dsimp only [Option.map]
    rw [stores_rebuild_eq stS hs0, hfs]

private theorem cliExec_untypedReject_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (huntyped : pkToE? pm = none)
    (hno_match : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.tree (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      .exited 1 [] (filesOf inp.files) := by
  obtain ⟨hd, hev⟩ := handshakeDecPrekey_untypedReject_for hlaws hpair hdom rc hcap hparse huntyped hno_match
  have h := cliExec_prekey_of_hrm_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse hd
    (by rw [hev]; nofun)
  exact ⟨h.1, by rw [h.2, hev]⟩

private theorem cliExec_validOver_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (X : UnreachedPqxdhPrimitives) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {x : RecordExtras} {g : GhostState (List (BitVec 8))} (hs : st.session = some (x, g))
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hpk : pkToE? pm = some m) (hno_match : ¬ PqSessionMatches x g m) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    let o := cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.tree (keyToBytes32 rc) (wirePrekey :: body) ∧
    OutcomeMatchesModelExceptPathFor realPEParams aA aB inp (sessionFile (addrOfParty aA aB st.party.other))
      (pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc) o ∧
    NoMatchSessionFilePureFor X realPEParams aA aB st x g m rc o := by
  have hnm_all : ∀ x1 g1, st.session = some (x1, g1) → ¬ PqSessionMatches x1 g1 m := by
    intro x1 g1 h1; rw [hs] at h1; injection h1 with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact hno_match
  obtain ⟨hd, hbr⟩ := handshakeDecPrekey_nonMatching_typed_for hlaws X hpair hdom rc hcap hparse hpk hnm_all
  have h := cliExec_prekey_of_hrm_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse hd
    fun st' out hok => by
      rcases hpq : pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc with
          _ | (_ | ⟨st_m, pt⟩) <;>
        rw [hpq] at hbr
      · rw [hbr] at hok; cases hok
      · rw [hbr] at hok; cases hok
      · obtain ⟨stS, _, _, hs0, _, hev, hcv, _, _⟩ := hbr
        rw [hev] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        rwa [stores_rebuild_eq stS hs0]
  refine ⟨h.1, ?_⟩
  set o := cliExecEval (cliRunEval (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack))
    (.recv (addrOfParty aA aB st.party.other))
    (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)))
    (keyToBytes32 rc) (wirePrekey :: body)
  obtain ⟨_ | (_ | ⟨st_m, pt⟩), hpq⟩ :=
    eq_self_ex (pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc)
  · rw [hpq] at hbr ⊢; have ho : o = .aborted := by rw [h.2, hbr]
    rw [ho]
    exact ⟨by unfold OutcomeMatchesModelExceptPathFor pqxdhExpectedOutcomeFor observe; rfl,
      fun _ _ _ _ hm1 => by rw [hpq] at hm1; cases hm1⟩
  · rw [hpq] at hbr ⊢
    have ho : o = .exited 1 [] (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files) := by
      rw [h.2, hbr]
    rw [ho]
    exact ⟨by unfold OutcomeMatchesModelExceptPathFor pqxdhExpectedOutcomeFor observe; rfl,
      fun _ _ _ _ hm1 => by rw [hpq] at hm1; cases hm1⟩
  · rw [hpq] at hbr ⊢
    obtain ⟨stS, x', g', hs0, hs_m, hev, _, _, hover⟩ := hbr
    obtain ⟨hsess_at, hexcept⟩ := hover x g hs
    let fs0 := initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))
    have ho : o = .exited 0 pt (fsView { fs0 with tree := commitStoresTree fs0.tree stS }) := by
      rw [h.2, hev]; dsimp only; rw [stores_rebuild_eq stS hs0]
    rw [ho]; constructor
    · unfold OutcomeMatchesModelExceptPathFor pqxdhExpectedOutcomeFor observe; dsimp only [Option.map]
      exact ⟨rfl, rfl, hexcept⟩
    · intro st1 out1 x1 g1 hm1 hs1 code1 out1' fs1 hoeq
      rw [hpq] at hm1; cases hm1; rw [hs_m] at hs1; cases hs1
      injection hoeq with _ _ hfs1; rw [← hfs1]; exact hsess_at

/-! ## 3. Plan-3 `FsReadEquiv`-Lifted `CliExtendedForTwins` & Master `CliExtendedElfCorrect` Assembly -/

theorem cliExtendedForTwins_of_exec_adequacy {elf : ElfImage}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (hexec : ∀ (i : Inputs) (peer : Address) (dir : String) (cmd : Cmd) (coins : List (BitVec 8))
        (Q : Outcome → Prop),
      let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
      let fs0 := initFsState (cliProcessInputs i)
      i.argv = cmd.argv →
      (cmd = .init peer dir ∨ cmd = .send peer ∨ cmd = .recv peer) →
      (∀ a ∈ i.argv, PrintableAsciiArg a) → ArgvFitsInitialStack i.argv →
      (∀ d ∈ i.dirs, LoadablePath d) → (∀ f ∈ i.files, LoadableFile f) →
      i.stdin.length ≤ 2 ^ 32 →
      fs0.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) →
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.tree coins i.stdin →
      Q (cliExecEval (cliRunEval hops) cmd fs0 coins i.stdin) →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Q) :
    CliExtendedForTwins elf := by
  let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
  have hrun_twin {aA aB : Address} (hpair : ValidAddressPair aA aB) (st : PqParty)
      (cmd : Cmd) (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8))
      (i₂ : Inputs) {Q : Outcome → Prop}
      (hcmd : cmd = .init (addrOfParty aA aB st.party.other) bundleDir ∨
        cmd = .send (addrOfParty aA aB st.party.other) ∨
        cmd = .recv (addrOfParty aA aB st.party.other))
      (hflat : BundleFilesFlatRaw extra) (hstdin_le : stdin.length ≤ 2 ^ 32)
      (htwin : IsFsTwin (pqInputsFor realPEParams aA aB st cmd extra coins stdin) i₂)
      (hpre₁ : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd
        (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st cmd extra coins stdin))).tree
        coins stdin)
      (hq : ∀ o₂,
        OutcomeDirReadEquiv
          (filesOf (pqInputsFor realPEParams aA aB st cmd extra coins stdin).files)
          (filesOf i₂.files)
          (cliExecEval (cliRunEval hops) cmd
            (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st cmd extra coins stdin)))
            coins stdin) o₂ → Q o₂) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂ Q := by
    obtain ⟨hvalid₂, hargv₂, hstdin₂, hfeq⟩ := htwin
    have hvPeer : ValidCliAddress (addrOfParty aA aB st.party.other) := by
      cases st.party <;> [exact hpair.2.1; exact hpair.1]
    obtain ⟨hascii, hfit, _⟩ := pqCmd_argv_valid_for hvPeer cmd hcmd
    obtain ⟨hd_load₂, hf_load₂⟩ := (inputsFsValid_iff_loadable i₂).mp hvalid₂
    have hcoins₁ := pqInputsFor_coins_entry realPEParams hpair st cmd hflat coins stdin
    have hcoins₂ := fsReadEquiv_coins_entry hfeq hcoins₁
    have hcmd_ex : (∃ peer, cmd = .init peer bundleDir) ∨ (∃ peer, cmd = .send peer) ∨
        (∃ peer, cmd = .recv peer) :=
      hcmd.imp (fun h => ⟨_, h⟩) (fun h => h.imp (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩))
    obtain ⟨hpre₂, hdir_ev⟩ := cliExec_fsReadEquiv_transfer (pops := pops) (sops := sops)
      initPhys initSlots hrmPhys hrmSlots hrmStack hcmd_ex
      (StdFsTree.initFsState _) (StdFsTree.initFsState _) hfeq hpre₁
    rw [fsView_initFsState, fsView_initFsState] at hdir_ev
    refine hexec i₂ (addrOfParty aA aB st.party.other) bundleDir cmd coins Q hargv₂ hcmd
      (hargv₂ ▸ hascii) (hargv₂ ▸ hfit) hd_load₂ hf_load₂
      (hstdin₂ ▸ hstdin_le) hcoins₂ (hstdin₂ ▸ hpre₂) ?_
    rw [hstdin₂]; exact hq _ hdir_ev
  have hrecv_cap_twin {aA aB : Address} (hpair : ValidAddressPair aA aB) (st : PqParty)
      (stdin : List (BitVec 8)) (rc : BitVec 256) (i₂ : Inputs) (exp : Outcome)
      (hlen : stdin.length ≤ 2 ^ 32)
      (htwin : IsFsTwin (pqRecvInputsFor realPEParams aA aB st stdin rc) i₂)
      (hin : stdin.length ≤ stdinCapBytes →
        cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (addrOfParty aA aB st.party.other))
          (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st stdin rc))).tree
          (keyToBytes32 rc) stdin ∧
        cliExecEval (cliRunEval hops) (.recv (addrOfParty aA aB st.party.other))
          (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st stdin rc)))
          (keyToBytes32 rc) stdin = exp) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i₂
        (OutcomeDirReadEquiv (filesOf (pqRecvInputsFor realPEParams aA aB st stdin rc).files) (filesOf i₂.files)
          (if stdin.length > stdinCapBytes then
            .exited 2 [] (filesOf (pqRecvInputsFor realPEParams aA aB st stdin rc).files) else exp)) := by
    by_cases hgt : stdin.length > stdinCapBytes
    · obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap_for (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hpair st stdin rc hgt
      refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
        stdin i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
      simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
    · obtain ⟨hp, hev⟩ := hin (Nat.le_of_not_lt hgt)
      refine hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
        stdin i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp ?_
      simp only [hgt, ↓reduceIte]; exact fun _ hdir => hev ▸ hdir
  exact {
    sendFor := fun {aA aB} hpair st hdom m r i₂ hm_lt htwin => by
      obtain ⟨hp, hev⟩ := cliExec_pqSend_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom m r hm_lt
      exact hrun_twin hpair st (.send (addrOfParty aA aB st.party.other)) [] r.toList m i₂
        (.inr (.inl rfl)) bundleFlat_nil (Nat.le_of_lt hm_lt) htwin hp (fun _ hdir => hev ▸ hdir)
    recvWhisperFor := fun {_ _} hpair st hdom body rc i₂ hblt htwin =>
      hrecv_cap_twin hpair st (wireWhisper :: body) rc i₂ _ (by simp only [List.length_cons]; omega) htwin
        (fun hcap => cliExec_pqRecvWhisper_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom body rc hcap)
    recvOtherFor := fun {_ _} hpair st hdom c rc i₂ hc_lt hn2 hn3 htwin =>
      hrecv_cap_twin hpair st c rc i₂ _ (Nat.le_of_lt hc_lt) htwin
        (fun hcap => cliExec_pqRecvOther_for (pops := pops) (sops := sops) initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom c rc hcap hn2 hn3)
    recvOverStdinCapFor := fun {aA aB} hpair st _ body rc i₂ hlen hgt htwin => by
      obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap_for (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hpair st (wirePrekey :: body) rc hgt
      exact hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
        (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp (fun _ hdir => hev ▸ hdir)
    pksmParseNoneFor := fun {_ _} hpair st hdom body rc i₂ hblt hnone htwin =>
      hrecv_cap_twin hpair st (wirePrekey :: body) rc i₂ _ (by simp only [List.length_cons]; omega) htwin
        (fun hcap => cliExec_pksmParseNone_for (pops := pops) (sops := sops) initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom body rc hcap hnone)
    untypedRejectFor := fun {_ _} hpair st hdom body pm rc i₂ hblt hparse huntyped hnm htwin =>
      hrecv_cap_twin hpair st (wirePrekey :: body) rc i₂ _ (by simp only [List.length_cons]; omega) htwin
        (fun hcap => cliExec_untypedReject_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse huntyped hnm)
    matchingPathBFor := fun {_ _} hpair st x g body pm rc i₂ hdom hs hblt hparse hmatch htwin =>
      hrecv_cap_twin hpair st (wirePrekey :: body) rc i₂ _ (by simp only [List.length_cons]; omega) htwin
        (fun hcap => cliExec_prekey_model_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse _
          (handshakeDecPrekey_matchingPathB_for hlaws hpair rc hdom hs hcap hparse hmatch))
    validMatchFor := fun X {_ _} hpair st hdom body pm m rc i₂ hblt hparse hpk _ hm_all htwin =>
      hrecv_cap_twin hpair st (wirePrekey :: body) rc i₂ _ (by simp only [List.length_cons]; omega) htwin
        (fun hcap => cliExec_prekey_model_for initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom rc hcap hparse _
          (handshakeDecPrekey_validMatch_for hlaws X hpair hdom rc hcap hparse hpk hm_all))
    validOverFor := fun X {aA aB} hpair st hdom x g hs body pm m rc i₂ hblt hparse hpk _ hnm htwin => by
      have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
      · obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap_for (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hpair st (wirePrekey :: body) rc hgt
        exact hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp
          (fun _ hdir => ⟨_, by simp only [hgt, ↓reduceIte], hev ▸ hdir⟩)
      · obtain ⟨hp, hom, hnm_f⟩ := cliExec_validOver_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
          X hpair hdom hs rc (Nat.le_of_not_lt hgt) hparse hpk hnm
        exact hrun_twin hpair st (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: body) i₂ (.inr (.inr rfl)) bundleFlat_nil hlen htwin hp
          (fun _ hdir => ⟨_, by simp only [hgt, ↓reduceIte]; exact ⟨hom, hnm_f⟩, hdir⟩)
    initFilesFor := fun X {aA aB} hpair st files b t i₂ hdom hs_none hflat_f hcap hparse htwin => by
      obtain ⟨hp, hev⟩ := cliExec_initFiles_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
        X hpair hdom hs_none hflat_f hcap hparse t
      exact hrun_twin hpair st (.init (addrOfParty aA aB st.party.other) bundleDir) files t.toList []
        i₂ (.inl rfl) hflat_f (by simp) htwin hp (fun _ hdir => hev ▸ hdir)
    initOverFileCapFor := fun {aA aB} hpair st files t i₂ hdom _ hflat_f hncap htwin => by
      obtain ⟨hp, hev⟩ := cliExec_initNone_for (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom hflat_f t
        (readBundleData?_eq_none_of_not_withinCapFor (W := realPEParams) (aA := aA) (aB := aB)
          (st := st) (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := [])
          hpair hflat_f hncap (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device))
      exact hrun_twin hpair st (.init (addrOfParty aA aB st.party.other) bundleDir) files t.toList []
        i₂ (.inl rfl) hflat_f (by simp) htwin hp (fun _ hdir => hev ▸ hdir)
    initRejectFor := fun {aA aB} hpair st files t i₂ hdom _ hflat_f hparse_n htwin => by
      obtain ⟨hp, hev⟩ := cliExec_initNone_for (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hpair hdom hflat_f t
        (readBundleData?_eq_none_of_parse_noneFor (W := realPEParams) (aA := aA) (aB := aB)
          (st := st) (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := [])
          hpair hflat_f hparse_n (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device))
      exact hrun_twin hpair st (.init (addrOfParty aA aB st.party.other) bundleDir) files t.toList []
        i₂ (.inl rfl) hflat_f (by simp) htwin hp (fun _ hdir => hev ▸ hdir)
  }

private theorem pqInitInputsFRawFor_partyAddress (st : PqParty)
    (files : List (String × List (BitVec 8))) (t : List.Vector (BitVec 8) initiateTapeLen) :
    pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) st files t =
      pqInitInputsFRaw realPEParams st files t := by
  unfold pqInitInputsFRawFor pqInitInputsFRaw; rw [addrOfParty_partyAddress, pqInputsFor_partyAddress]

private theorem pqRecvMatchingPmModelFor_partyAddress (st : PqParty)
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (pm : PreKeySignalMessage) (rc : BitVec 256) :
    pqRecvMatchingPmModelFor realPEParams (partyAddress .A) (partyAddress .B) st x g pm rc =
      pqRecvMatchingPmModel realPEParams st x g pm rc := by
  unfold pqRecvMatchingPmModelFor pqRecvMatchingPmModel; rw [pqxdhSessionParamsFor_partyAddress]
  dsimp only; split_ifs <;> rfl

private theorem noMatchSessionFilePureFor_partyAddress (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (m : PreKeyMessageFields)
    (rc : BitVec 256) (o : Outcome) :
    NoMatchSessionFilePureFor X realPEParams (partyAddress .A) (partyAddress .B) st x g m rc o ↔
      NoMatchSessionFilePure X realPEParams st x g m rc o := by
  unfold NoMatchSessionFilePureFor NoMatchSessionFilePure Spec.noMatchRecordBytes
  rw [pqRecvPrekeyModelFor_partyAddress, addrOfParty_partyAddress]

private theorem not_sessMatchesPm_of_not_pqSessionMatchesPm {body : List (BitVec 8)}
    {pm : PreKeySignalMessage} (hparse : pksmParse body = some pm)
    {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hnm : ¬ PqSessionMatchesPm x g pm) :
    ¬ SessMatchesPm (pqSessionOf x g) pm := by
  intro hsm
  apply hnm
  obtain ⟨hver, habk⟩ := hsm
  refine ⟨habk, ?_⟩
  have hver34 := (pksmParse_bounds hparse).2.1
  unfold pqSessionOf CryptoGames.LibsignalSession.SessionState.version at hver
  dsimp only at hver
  split_ifs at hver with h0
  · rcases hver34 with h3 | h4
    · rw [h3] at hver; cases hver
    · rw [h4] at hver; cases hver
  · exact hver

/-- Assembles `CliExtendedElfCorrect elf` from pure `MainBridge` equivalences plus a single
whole-process adequacy callback on valid `init`/`send`/`recv` calls and `CliRejectsMalformedCommandLine`. -/
theorem cliExtendedElfCorrect_of_exec_adequacy {elf : ElfImage}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (hmal : CliRejectsMalformedCommandLine (cliRun elf))
    (hkeygen_equiv :
      ∀ (P : Party) (addr : Address) (n : Nat),
        ValidCliAddress addr → n ≤ 100 →
        ∀ (t : List.Vector (BitVec 8) (keygenTapeLen n)) (i : Inputs),
          InputsEquivRaw i (pqKeygenInputsFor addr n t) →
          FilesVisibleRaw i.files →
          (∀ f ∈ i.files, LoadableFile f) →
          OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i
            (· = pqKeygenExpectedOutcomeFor realPEParams P addr n t))
    (hdirEq : CliExtendedForTwins elf →
      ∀ X : UnreachedPqxdhPrimitives,
        CliSpecDirReadEquiv (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams)
    (hexec : ∀ (i : Inputs) (peer : Address) (dir : String) (cmd : Cmd) (coins : List (BitVec 8))
        (Q : Outcome → Prop),
      let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
      let fs0 := initFsState (cliProcessInputs i)
      i.argv = cmd.argv →
      (cmd = .init peer dir ∨ cmd = .send peer ∨ cmd = .recv peer) →
      (∀ a ∈ i.argv, PrintableAsciiArg a) → ArgvFitsInitialStack i.argv →
      (∀ d ∈ i.dirs, LoadablePath d) → (∀ f ∈ i.files, LoadableFile f) →
      i.stdin.length ≤ 2 ^ 32 →
      fs0.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) →
      cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.tree coins i.stdin →
      Q (cliExecEval (cliRunEval hops) cmd fs0 coins i.stdin) →
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Q) :
    CliExtendedElfCorrect elf := by
  have hkeygen : CliSpecPqxdhKeygenForOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) realPEParams := by
    intro P addr n haddr hn t
    refine hkeygen_equiv P addr n haddr hn t (pqKeygenInputsFor addr n t)
      ⟨rfl, rfl, rfl, fun _ => rfl⟩ ?_ ?_
    · intro f hf
      simp only [pqKeygenInputsFor, List.mem_singleton] at hf; subst hf; dsimp only
      exact ⟨by decide, by decide⟩
    · intro f hf
      simp only [pqKeygenInputsFor, List.mem_singleton] at hf; subst hf
      have hlen : t.toList.length = 452 + 352 * n := t.2
      exact loadableFile_coins (by omega)
  have hextFor := cliExtendedForTwins_of_exec_adequacy hlaws initPhys initSlots hrmPhys hrmSlots hrmStack hexec
  let hpair0 := validAddressPair_partyAddress
  let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
  have hrun_pq_equiv (st : PqParty)
      (cmd : Cmd) (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8))
      (i : Inputs) {Q : Outcome → Prop}
      (heq : InputsEquivRaw i (pqInputs realPEParams st cmd extra coins stdin))
      (hvis : FilesVisibleRaw i.files) (hload : ∀ f ∈ i.files, LoadableFile f)
      (hcmd : cmd = .init (partyAddress st.party.other) bundleDir ∨
        cmd = .send (partyAddress st.party.other) ∨ cmd = .recv (partyAddress st.party.other))
      (hflat : BundleFilesFlatRaw extra) (hstdin_le : stdin.length ≤ 2 ^ 32)
      (hpre : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd
        (initFsState (cliProcessInputs (pqInputs realPEParams st cmd extra coins stdin))).tree coins stdin)
      (hq : Q (cliExecEval (cliRunEval hops) cmd
        (initFsState (cliProcessInputs (pqInputs realPEParams st cmd extra coins stdin))) coins stdin)) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Q := by
    have hd : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir := by
      rcases hcmd with rfl | rfl | rfl <;> simp
    have hflat_p := flatTwoTierFiles_pqInputsFor realPEParams hpair0 st cmd hflat coins stdin
    rw [pqInputsFor_partyAddress] at hflat_p
    have hvis_p := filesVisibleRaw_of_flat hflat_p
    have hfs_ent := initFsState_entries_eq_of_inputsEquiv_of_visible heq hvis hvis_p
    have hcmd_ex : (∃ peer, cmd = .init peer bundleDir) ∨ (∃ peer, cmd = .send peer) ∨
        (∃ peer, cmd = .recv peer) :=
      hcmd.imp (fun h => ⟨_, h⟩) (fun h => h.imp (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩))
    obtain ⟨hpre_i, hev_i⟩ := cliExec_entriesEq_transfer (pops := pops) (sops := sops)
      initPhys initSlots hrmPhys hrmSlots hrmStack hcmd_ex
      (StdFsTree.initFsState _) (StdFsTree.initFsState _) hfs_ent.symm hpre
    obtain ⟨hargv, hdirs, hstdin, _⟩ := heq
    obtain ⟨hascii, hfit, _⟩ := pqCmd_argv_valid_for (validCliAddress_partyAddress st.party.other) cmd hcmd
    have hd_load : ∀ d ∈ i.dirs, LoadablePath d := by
      rw [hdirs]; exact pqInputs_dirs_loadable realPEParams st cmd extra coins stdin hd
    have hcoins := pqInputsFor_coins_entry realPEParams hpair0 st cmd hflat coins stdin
    rw [pqInputsFor_partyAddress] at hcoins
    exact hexec i (partyAddress st.party.other) bundleDir cmd coins Q hargv hcmd
      (hargv ▸ hascii) (hargv ▸ hfit) hd_load hload
      (by rw [hstdin]; exact hstdin_le) (by rw [hfs_ent]; exact hcoins)
      (by rw [hstdin]; exact hpre_i)
      (by rw [hstdin]; change Q (cliExecEval _ _ _ _ stdin); rw [hev_i]; exact hq)
  have hself (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
      (cmd : Cmd) (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8))
      (hflat : BundleFilesFlatRaw extra) (hex_load : ∀ f ∈ extra, LoadableFile f)
      (hc_len : coins.length < 2 ^ 31) :
      let inp := pqInputs realPEParams st cmd extra coins stdin
      InputsEquivRaw inp inp ∧ FilesVisibleRaw inp.files ∧ (∀ f ∈ inp.files, LoadableFile f) := by
    have hflat_p := flatTwoTierFiles_pqInputsFor realPEParams hpair0 st cmd hflat coins stdin
    have hfload := pqInputsFor_files_loadable hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom)
      cmd hex_load hc_len stdin
    rw [pqInputsFor_partyAddress] at hflat_p hfload
    exact ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, filesVisibleRaw_of_flat hflat_p, hfload⟩
  have hrc_lt (rc : BitVec 256) : (keyToBytes32 rc).length < 2 ^ 31 := by simp [keyToBytes32]
  have hrecv_over_equiv (st : PqParty) (stdin : List (BitVec 8)) (rc : BitVec 256) (i : Inputs)
      (heq : InputsEquivRaw i (pqRecvInputs realPEParams st stdin rc))
      (hvis : FilesVisibleRaw i.files) (hload : ∀ f ∈ i.files, LoadableFile f)
      (hlen : stdin.length ≤ 2 ^ 32) (hgt : stdin.length > stdinCapBytes)
      {Q : Outcome → Prop}
      (hq : Q (.exited 2 [] (filesOf (pqRecvInputs realPEParams st stdin rc).files))) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i Q := by
    obtain ⟨hp, hev⟩ := cliExec_recvOverStdinCap_for (pops := pops) (sops := sops)
      initPhys initSlots hrmPhys hrmSlots hrmStack hpair0 st stdin rc hgt
    rw [addrOfParty_partyAddress, pqRecvInputsFor_partyAddress] at hp hev
    exact hrun_pq_equiv st (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
      stdin i heq hvis hload (.inr (.inr rfl)) bundleFlat_nil hlen hp (hev.symm ▸ hq)
  have hrecv_cap_equiv (st : PqParty) (stdin : List (BitVec 8)) (rc : BitVec 256) (i : Inputs)
      (heq : InputsEquivRaw i (pqRecvInputs realPEParams st stdin rc))
      (hvis : FilesVisibleRaw i.files) (hload : ∀ f ∈ i.files, LoadableFile f)
      (exp : Outcome) (hlen : stdin.length ≤ 2 ^ 32)
      (hin : stdin.length ≤ stdinCapBytes →
        cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other))
          (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) st stdin rc))).tree
          (keyToBytes32 rc) stdin ∧
        cliExecEval (cliRunEval hops) (.recv (addrOfParty (partyAddress .A) (partyAddress .B) st.party.other))
          (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) st stdin rc)))
          (keyToBytes32 rc) stdin = exp) :
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
        (· = if stdin.length > stdinCapBytes then
          .exited 2 [] (filesOf (pqRecvInputs realPEParams st stdin rc).files) else exp) := by
    by_cases hgt : stdin.length > stdinCapBytes
    · refine hrecv_over_equiv st stdin rc i heq hvis hload hlen hgt ?_; simp only [hgt, ↓reduceIte]
    · obtain ⟨hp, hev⟩ := hin (Nat.le_of_not_lt hgt)
      rw [addrOfParty_partyAddress, pqRecvInputsFor_partyAddress] at hp hev
      refine hrun_pq_equiv st (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
        stdin i heq hvis hload (.inr (.inr rfl)) bundleFlat_nil hlen hp ?_
      simp only [hgt, ↓reduceIte]; exact hev
  have hvalid_over_equiv (X : UnreachedPqxdhPrimitives) (st : PqParty)
      (hdom : PqxdhPartyInSpecDomain realPEParams st) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
      (hs : st.session = some (x, g)) (body : List (BitVec 8)) (pm : PreKeySignalMessage)
      (m : PreKeyMessageFields) (rc : BitVec 256) (i : Inputs) (hblt : body.length < 2 ^ 32)
      (hparse : pksmParse body = some pm) (hpk : pkToE? pm = some m) (hnm : ¬ PqSessionMatches x g m)
      (heq : InputsEquivRaw i (pqRecvInputs realPEParams st (wirePrekey :: body) rc))
      (hvis : FilesVisibleRaw i.files) (hload : ∀ f ∈ i.files, LoadableFile f) :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
        (fun o => if (wirePrekey :: body).length > stdinCapBytes then o = .exited 2 [] (filesOf inp.files)
          else OutcomeMatchesModelExceptPath realPEParams inp (sessionFile (partyAddress st.party.other))
              (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o ∧
            NoMatchSessionFilePure X realPEParams st x g m rc o) := by
    have hlen : (wirePrekey :: body).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
    by_cases hgt : (wirePrekey :: body).length > stdinCapBytes
    · refine hrecv_over_equiv st (wirePrekey :: body) rc i heq hvis hload hlen hgt ?_; simp only [hgt, ↓reduceIte]
    · obtain ⟨hp, hom, hnm_f⟩ := cliExec_validOver_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
        X hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs rc
        (Nat.le_of_not_lt hgt) hparse hpk hnm
      rw [addrOfParty_partyAddress, pqRecvInputsFor_partyAddress] at hp hom hnm_f
      rw [pqRecvPrekeyModelFor_partyAddress, outcomeMatchesModelExceptPathFor_partyAddress] at hom
      rw [noMatchSessionFilePureFor_partyAddress] at hnm_f
      refine hrun_pq_equiv st (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
        (wirePrekey :: body) i heq hvis hload (.inr (.inr rfl)) bundleFlat_nil hlen hp ?_
      simp only [hgt, ↓reduceIte]; exact ⟨hom, hnm_f⟩
  have hcanon_over_equiv (X : UnreachedPqxdhPrimitives) (st : PqParty)
      (hdom : PqxdhPartyInSpecDomain realPEParams st) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
      (hs : st.session = some (x, g)) (m : PreKeyMessageFields) (rc : BitVec 256) (i : Inputs)
      (hin : m.inner.length + 2048 < 2 ^ 32) (hnm : ¬ PqSessionMatches x g m)
      (heq : InputsEquivRaw i (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc))
      (hvis : FilesVisibleRaw i.files) (hload : ∀ f ∈ i.files, LoadableFile f) :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
        (fun o => if (wirePrekey :: m.bytes).length > stdinCapBytes then o = .exited 2 [] (filesOf inp.files)
          else OutcomeMatchesModelExceptPath realPEParams inp (sessionFile (partyAddress st.party.other))
              (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o ∧
            NoMatchSessionFilePure X realPEParams st x g m rc o) := by
    have hblt := canonical_bytes_length_le m hin
    have hlen : (wirePrekey :: m.bytes).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
    by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
    · refine hrecv_over_equiv st (wirePrekey :: m.bytes) rc i heq hvis hload hlen hgt ?_; simp only [hgt, ↓reduceIte]
    · obtain ⟨hcan_err, hcan_ok⟩ := pksmParse_canonical_bytes m (by omega)
      rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with e | inner
      · obtain ⟨hp, hev⟩ := cliExec_pksmParseNone_for (pops := pops) (sops := sops)
          initPhys initSlots hrmPhys hrmSlots hrmStack hpair0
          (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) m.bytes rc
          (Nat.le_of_not_lt hgt) (hcan_err e htf)
        rw [addrOfParty_partyAddress, pqRecvInputsFor_partyAddress] at hp hev
        have hmod_e : pqRecvPrekeyModel X realPEParams { st with session := none } m rc = some none := by
          unfold pqRecvPrekeyModel; rw [htf]
        refine hrun_pq_equiv st (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
          (wirePrekey :: m.bytes) i heq hvis hload (.inr (.inr rfl)) bundleFlat_nil hlen hp ?_
        simp only [hgt, ↓reduceIte]; rw [hmod_e]
        exact ⟨by unfold OutcomeMatchesModelExceptPath pqxdhExpectedOutcome observe; exact hev,
          fun _ _ _ _ hm1 => by rw [hmod_e] at hm1; cases hm1⟩
      · obtain ⟨pm, hparse, hpk, _⟩ := hcan_ok inner htf
        exact hvalid_over_equiv X st hdom x g hs m.bytes pm m rc i hblt hparse hpk hnm heq hvis hload
  have hvalid_match_equiv (X : UnreachedPqxdhPrimitives) (st : PqParty)
      (hdom : PqxdhPartyInSpecDomain realPEParams st) (body : List (BitVec 8))
      (pm : PreKeySignalMessage) (m : PreKeyMessageFields) (rc : BitVec 256) (i : Inputs)
      (hblt : body.length < 2 ^ 32) (hparse : pksmParse body = some pm) (hpk : pkToE? pm = some m)
      (hm_all : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m)
      (heq : InputsEquivRaw i (pqRecvInputs realPEParams st (wirePrekey :: body) rc))
      (hvis : FilesVisibleRaw i.files) (hload : ∀ f ∈ i.files, LoadableFile f) :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i
        (· = if (wirePrekey :: body).length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
          else pqxdhExpectedOutcome realPEParams inp (pqRecvPrekeyModel X realPEParams st m rc)) :=
    hrecv_cap_equiv st (wirePrekey :: body) rc i heq hvis hload _ (by simp only [List.length_cons]; omega) fun hcap => by
      obtain ⟨hp, hev⟩ := cliExec_prekey_model_for initPhys initSlots hrmPhys hrmSlots hrmStack
        hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) rc hcap hparse _
        (handshakeDecPrekey_validMatch_for hlaws X hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) rc hcap hparse hpk hm_all)
      exact ⟨hp, by rw [hev, pqRecvPrekeyModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress, pqRecvInputsFor_partyAddress]⟩
  have hextEq : CliExtendedForInputsEquiv elf := {
    init := fun X st hdom b t i hs_none heq hvis hload => by
      obtain ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
      obtain ⟨hp, hev⟩ := cliExec_initFiles_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
        X hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs_none (bundleFilesFlat_publicBundle b) hcap hparse t
      rw [addrOfParty_partyAddress, pqInitInputsFRawFor_partyAddress] at hp hev
      rw [AddressParamDefs.pqInitModelFor_eq, pqxdhExpectedOutcomeFor_partyAddress] at hev
      exact hrun_pq_equiv st (.init (partyAddress st.party.other) bundleDir)
        ((publicBundleOf b).files bundleDir) t.toList [] i heq hvis hload (.inl rfl)
        (bundleFilesFlat_publicBundle b) (by simp) hp hev
    send := fun st hdom m r i hm_lt heq hvis hload => by
      obtain ⟨hp, hev⟩ := cliExec_pqSend_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
        hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) m r hm_lt
      rw [addrOfParty_partyAddress, pqSendInputsFor_partyAddress] at hp hev
      rw [pqSendModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress] at hev
      exact hrun_pq_equiv st (.send (partyAddress st.party.other)) [] r.toList m i heq hvis hload
        (.inr (.inl rfl)) bundleFlat_nil (Nat.le_of_lt hm_lt) hp hev
    recvWhisper := fun st hdom body rc i hblt heq hvis hload =>
      hrecv_cap_equiv st (wireWhisper :: body) rc i heq hvis hload _ (by simp only [List.length_cons]; omega) fun hcap => by
        obtain ⟨hp, hev⟩ := cliExec_pqRecvWhisper_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
          hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) body rc hcap
        exact ⟨hp, by rw [hev, pqRecvWhisperModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress, pqRecvInputsFor_partyAddress]⟩
    recvPrekey := fun X st hdom m rc i hin hm_all heq hvis hload => by
      have hblt := canonical_bytes_length_le m hin
      have hlen : (wirePrekey :: m.bytes).length ≤ 2 ^ 32 := by simp only [List.length_cons]; omega
      by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
      · refine hrecv_over_equiv st (wirePrekey :: m.bytes) rc i heq hvis hload hlen hgt ?_; simp only [hgt, ↓reduceIte]
      · obtain ⟨hcan_err, hcan_ok⟩ := pksmParse_canonical_bytes m (by omega)
        rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with e | inner
        · obtain ⟨hp, hev⟩ := cliExec_pksmParseNone_for (pops := pops) (sops := sops)
            initPhys initSlots hrmPhys hrmSlots hrmStack hpair0
            (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) m.bytes rc (Nat.le_of_not_lt hgt) (hcan_err e htf)
          rw [addrOfParty_partyAddress, pqRecvInputsFor_partyAddress] at hp hev
          have hmod_e : pqRecvPrekeyModel X realPEParams st m rc = some none := by unfold pqRecvPrekeyModel; rw [htf]
          refine hrun_pq_equiv st (.recv (partyAddress st.party.other)) [] (keyToBytes32 rc)
            (wirePrekey :: m.bytes) i heq hvis hload (.inr (.inr rfl)) bundleFlat_nil hlen hp ?_
          simp only [hgt, ↓reduceIte]; rw [hmod_e]; unfold pqxdhExpectedOutcome observe; exact hev
        · obtain ⟨pm, hparse, hpk, _⟩ := hcan_ok inner htf
          exact hvalid_match_equiv X st hdom m.bytes pm m rc i hblt hparse hpk hm_all heq hvis hload
    canonicalNoMatch := fun X st hdom x g hs m rc i hin hnm heq hvis hload =>
      hcanon_over_equiv X st hdom x g hs m rc i hin hnm heq hvis hload
    recvOther := fun st hdom c rc i hc_lt hn2 hn3 heq hvis hload =>
      hrecv_cap_equiv st c rc i heq hvis hload _ (Nat.le_of_lt hc_lt) fun hcap => by
        obtain ⟨hp, hev⟩ := cliExec_pqRecvOther_for (pops := pops) (sops := sops) initPhys initSlots hrmPhys hrmSlots hrmStack
          hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) c rc hcap hn2 hn3
        exact ⟨hp, by rw [hev, pqRecvInputsFor_partyAddress]⟩
    recvOverStdinCap := fun st _ body rc i hlt hgt heq hvis hload =>
      hrecv_over_equiv st (wirePrekey :: body) rc i heq hvis hload (Nat.le_of_lt hlt) hgt rfl
    pksmParseNone := fun st hdom body rc i hblt hnone heq hvis hload =>
      hrecv_cap_equiv st (wirePrekey :: body) rc i heq hvis hload _ (by simp only [List.length_cons]; omega) fun hcap => by
        obtain ⟨hp, hev⟩ := cliExec_pksmParseNone_for (pops := pops) (sops := sops) initPhys initSlots hrmPhys hrmSlots hrmStack
          hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) body rc hcap hnone
        exact ⟨hp, by rw [hev, pqRecvInputsFor_partyAddress]⟩
    untypedReject := fun st hdom body pm rc i hblt hparse huntyped hnm heq hvis hload =>
      hrecv_cap_equiv st (wirePrekey :: body) rc i heq hvis hload _ (by simp only [List.length_cons]; omega) fun hcap => by
        obtain ⟨hp, hev⟩ := cliExec_untypedReject_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
          hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) rc hcap hparse huntyped hnm
        exact ⟨hp, by rw [hev, pqRecvInputsFor_partyAddress]⟩
    matchingPathB := fun st x g body pm rc i hdom hs hblt hparse hmatch heq hvis hload =>
      hrecv_cap_equiv st (wirePrekey :: body) rc i heq hvis hload _ (by simp only [List.length_cons]; omega) fun hcap => by
        obtain ⟨hp, hev⟩ := cliExec_prekey_model_for initPhys initSlots hrmPhys hrmSlots hrmStack
          hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) rc hcap hparse _
          (handshakeDecPrekey_matchingPathB_for hlaws hpair0 rc (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs hcap hparse hmatch)
        exact ⟨hp, by rw [hev, pqRecvMatchingPmModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress, pqRecvInputsFor_partyAddress]⟩
    validMatch := fun X st hdom body pm m rc i hblt hparse hpk _ hm_all heq hvis hload =>
      hvalid_match_equiv X st hdom body pm m rc i hblt hparse hpk hm_all heq hvis hload
    validOver := fun X st hdom x g hs body pm m rc i hblt hparse hpk _ hnm heq hvis hload =>
      hvalid_over_equiv X st hdom x g hs body pm m rc i hblt hparse hpk hnm heq hvis hload
  }
  refine {
    pqxdh_correct := fun X =>
      ⟨fun st hdom => ⟨
        fun b t hs_none => by
          obtain ⟨heq, hvis, hload⟩ := hself st hdom _ _ t.toList [] (bundleFilesFlat_publicBundle b)
            (publicBundle_files_loadable b) (by rw [t.toList_length]; decide)
          exact hextEq.init X st hdom b t _ hs_none heq hvis hload,
        fun m r hm_lt => by
          obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] r.toList m bundleFlat_nil nofun
            (by rw [r.toList_length]; decide)
          exact hextEq.send st hdom m r _ hm_lt heq hvis hload,
        fun c rc hc_lt => by
          obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wireWhisper :: c)
            bundleFlat_nil nofun (hrc_lt rc)
          exact hextEq.recvWhisper st hdom c rc _ hc_lt heq hvis hload,
        fun m rc hin hm_all => by
          obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: m.bytes)
            bundleFlat_nil nofun (hrc_lt rc)
          exact hextEq.recvPrekey X st hdom m rc _ hin hm_all heq hvis hload,
        fun c rc hc_lt hn2 hn3 => by
          obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) c
            bundleFlat_nil nofun (hrc_lt rc)
          exact hextEq.recvOther st hdom c rc _ hc_lt hn2 hn3 heq hvis hload,
        fun body rc hblt hrej => by
          obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: body)
            bundleFlat_nil nofun (hrc_lt rc)
          rcases hrej with hnone | ⟨pm, hparse, huntyped, hnm⟩
          · exact hextEq.pksmParseNone st hdom body rc _ hblt hnone heq hvis hload
          · exact hextEq.untypedReject st hdom body pm rc _ hblt hparse huntyped
              (fun x g hs => not_sessMatchesPm_of_not_pqSessionMatchesPm hparse (hnm x g hs)) heq hvis hload⟩,
        fun st hdom x g hs m rc hin hnm => by
          obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: m.bytes)
            bundleFlat_nil nofun (hrc_lt rc)
          rcases hextEq.canonicalNoMatch X st hdom x g hs m rc _ hin hnm heq hvis hload with ⟨o, hrun_o, hpost⟩ | hexc
          · refine Or.inl ⟨o, hrun_o, ?_⟩
            by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes <;>
              [ (simp only [hgt, ↓reduceIte] at hpost ⊢; exact hpost);
                (simp only [hgt, ↓reduceIte] at hpost ⊢; exact hpost.1) ]
          · exact Or.inr hexc,
        cliSpecPqxdhKeygen_of_for hkeygen, hdirEq hextFor X⟩
    rejects_malformed := hmal
    recvOverStdinCap := fun st hdom body rc hlt hgt => by
      obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: body)
        bundleFlat_nil nofun (hrc_lt rc)
      exact hextEq.recvOverStdinCap st hdom body rc _ hlt hgt heq hvis hload
    canonicalNoMatch := fun X st hdom x g hs m rc hin hnm => by
      obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: m.bytes)
        bundleFlat_nil nofun (hrc_lt rc)
      exact hextEq.canonicalNoMatch X st hdom x g hs m rc _ hin hnm heq hvis hload
    pksmParseNone := fun st hdom body rc hblt hnone => by
      obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: body)
        bundleFlat_nil nofun (hrc_lt rc)
      exact hextEq.pksmParseNone st hdom body rc _ hblt hnone heq hvis hload
    untypedReject := fun st hdom body pm rc hblt hparse huntyped hnm => by
      obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: body)
        bundleFlat_nil nofun (hrc_lt rc)
      exact hextEq.untypedReject st hdom body pm rc _ hblt hparse huntyped hnm heq hvis hload
    matchingPathB := fun st x g body pm rc hdom hs hblt hparse hmatch => by
      obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: body)
        bundleFlat_nil nofun (hrc_lt rc)
      exact hextEq.matchingPathB st x g body pm rc _ hdom hs hblt hparse hmatch heq hvis hload
    validMatch := fun X st hdom body pm m rc hblt hparse hpk hinner hm_all => by
      obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: body)
        bundleFlat_nil nofun (hrc_lt rc)
      exact hextEq.validMatch X st hdom body pm m rc _ hblt hparse hpk hinner hm_all heq hvis hload
    validOver := fun X st hdom x g hs body pm m rc hblt hparse hpk hinner hnm => by
      obtain ⟨heq, hvis, hload⟩ := hself st hdom _ [] (keyToBytes32 rc) (wirePrekey :: body)
        bundleFlat_nil nofun (hrc_lt rc)
      exact hextEq.validOver X st hdom x g hs body pm m rc _ hblt hparse hpk hinner hnm heq hvis hload
    initFiles := fun X st files b t i heq hvis hload hdom hs_none hflat_f hcap hparse => by
      obtain ⟨hp, hev⟩ := cliExec_initFiles_for hlaws initPhys initSlots hrmPhys hrmSlots hrmStack
        X hpair0 (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hs_none hflat_f hcap hparse t
      rw [addrOfParty_partyAddress, pqInitInputsFRawFor_partyAddress] at hp hev
      rw [AddressParamDefs.pqInitModelFor_eq, pqxdhExpectedOutcomeFor_partyAddress] at hev
      exact hrun_pq_equiv st (.init (partyAddress st.party.other) bundleDir) files t.toList []
        i heq hvis hload (.inl rfl) hflat_f (by simp) hp hev
    initOverFileCap := fun st files t i heq hvis hload hdom _ hflat_f hncap => by
      have hrd_n := readBundleData?_eq_none_of_not_withinCapFor (W := realPEParams)
        (aA := partyAddress .A) (aB := partyAddress .B) (st := st) (peer := partyAddress st.party.other)
        (coins := t.toList) (stdin := []) hpair0 hflat_f hncap (BitVec.ofNat 8 (partyAddress st.party.other).device)
      obtain ⟨hp, hev⟩ := cliExec_initNone_for (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hpair0
        (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hflat_f t
        (by simpa only [addrOfParty_partyAddress, pqInitInputsFRawFor] using hrd_n)
      rw [addrOfParty_partyAddress, pqInitInputsFRawFor_partyAddress] at hp hev
      exact hrun_pq_equiv st (.init (partyAddress st.party.other) bundleDir) files t.toList []
        i heq hvis hload (.inl rfl) hflat_f (by simp) hp hev
    initReject := fun st files t i heq hvis hload hdom _ hflat_f hparse_n => by
      have hrd_n := readBundleData?_eq_none_of_parse_noneFor (W := realPEParams)
        (aA := partyAddress .A) (aB := partyAddress .B) (st := st) (peer := partyAddress st.party.other)
        (coins := t.toList) (stdin := []) hpair0 hflat_f hparse_n (BitVec.ofNat 8 (partyAddress st.party.other).device)
      obtain ⟨hp, hev⟩ := cliExec_initNone_for (pops := pops) (sops := sops)
        initPhys initSlots hrmPhys hrmSlots hrmStack hpair0
        (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom) hflat_f t
        (by simpa only [addrOfParty_partyAddress, pqInitInputsFRawFor] using hrd_n)
      rw [addrOfParty_partyAddress, pqInitInputsFRawFor_partyAddress] at hp hev
      exact hrun_pq_equiv st (.init (partyAddress st.party.other) bundleDir) files t.toList []
        i heq hvis hload (.inl rfl) hflat_f (by simp) hp hev
    keygenFor := hkeygen
    keygenForInputsEquiv := hkeygen_equiv
    extendedFor := hextFor
    extendedForInputsEquiv := hextEq
  }

/-! ## 4. `keygen` Pure Model ↔ `commitStoresEntries` Bridge & `DirReadEquiv` Framing -/

private theorem keygenCurveKeyPair_priv (tape : List (BitVec 8)) (off : Nat) :
    (keygenCurveKeyPair tape off).privateKey.bytes = clampScalar (tapeSliceVec tape off 32) := by
  unfold keygenCurveKeyPair keyPairOf; dsimp only
  have h0 : ∀ b : BitVec 8, (b &&& 0xf8#8) &&& 0xf8#8 = b &&& 0xf8#8 := by decide
  have h31 : ∀ b : BitVec 8, (((b &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by decide
  apply List.Vector.ext; intro i; unfold clampScalar
  by_cases h31i : i = 31
  · subst h31i; simp only [List.Vector.get_set_same, List.Vector.get_set_of_ne (by decide : (31 : Fin 32) ≠ 0), h31]
  · by_cases h0i : i = 0
    · subst h0i; simp only [List.Vector.get_set_of_ne (by decide : (31 : Fin 32) ≠ 0), List.Vector.get_set_same, h0]
    · simp only [List.Vector.get_set_of_ne (Ne.symm h31i), List.Vector.get_set_of_ne (Ne.symm h0i)]

private theorem encodeProto3Uint32Field_length_le (tag : Nat) (v : BitVec 32) :
    (encodeProto3Uint32Field tag v).length ≤ 20 := by
  unfold encodeProto3Uint32Field; split
  · simp
  · unfold encodeUint32Field encodeKey encodeVarint; simp only [List.length_append]
    have := varintAux_len_le 10 (BitVec.ofNat 64 (tag * 8 + CryptoVerification.LibsignalProtoCodec.WireType.varint.toNat))
    have := varintAux_len_le 10 (v.zeroExtend 64); omega

private theorem encodeProto3BytesField_length_le (tag : Nat) (bs : List (BitVec 8)) :
    (encodeProto3BytesField tag bs).length ≤ 20 + bs.length := by
  unfold encodeProto3BytesField; split
  · simp
  · unfold encodeBytesField encodeKey encodeVarint; simp only [List.length_append]
    have := varintAux_len_le 10 (BitVec.ofNat 64 (tag * 8 + CryptoVerification.LibsignalProtoCodec.WireType.lengthDelimited.toNat))
    have := varintAux_len_le 10 (BitVec.ofNat 64 bs.length); omega

private theorem encodeProto3Fixed64Field_length_le (tag : Nat) (v : BitVec 64) :
    (encodeProto3Fixed64Field tag v).length ≤ 18 := by
  unfold encodeProto3Fixed64Field; split
  · simp
  · unfold encodeKey encodeVarint le64Bytes; simp only [List.length_append, List.length_cons, List.length_nil]
    have := varintAux_len_le 10 (BitVec.ofNat 64 (tag * 8 + CryptoVerification.LibsignalProtoCodec.WireType.sixtyFourBit.toNat)); omega

private theorem dirUpsert_eq_append_of_not_mem {ch : DirChanges} {k v : List (BitVec 8)}
    (h : ∀ kv ∈ ch, kv.1 ≠ k) : StoresDefs.dirUpsert ch k v = ch ++ [(k, v)] := by
  induction ch with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [StoresDefs.dirUpsert, h (k', v') (List.mem_cons_self ..), ↓reduceIte, List.cons_append]
    exact congrArg _ (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem decimalBytes_inj {a b : Nat} (h : decimalBytes a = decimalBytes b) : a = b := by
  have hs := congrArg cStringOfBytes h
  rw [cStringOfBytes_decimalBytes, cStringOfBytes_decimalBytes] at hs; exact toString_nat_inj hs

private noncomputable def kgOpkEntries (tape : List (BitVec 8)) (n : Nat) : DirChanges :=
  (List.range n).map fun k =>
    let opkId := BitVec.ofNat 32 (k + 1)
    let opkKp := keygenCurveKeyPair tape (keygenCoinsOff k)
    (decimalBytes opkId.toNat, PreKeyRecordStructure.encode ⟨opkId, opkKp.publicKey.serialize, opkKp.privateKey.bytes.toList⟩)

private noncomputable def kgKotEntries (idPriv : PrivateKey) (tape : List (BitVec 8)) (n : Nat) : DirChanges :=
  (List.range n).map fun k =>
    let off := keygenCoinsOff k; let kotId := BitVec.ofNat 32 (k + 2)
    (decimalBytes kotId.toNat, SignedPreKeyRecordStructure.encode (keygenKyberRecord idPriv tape kotId (off + 32) (off + 288)))

private noncomputable def kgPubLoopEntries (idPriv : PrivateKey) (tape : List (BitVec 8)) (n : Nat) : DirChanges :=
  ((List.range n).map fun k =>
    let off := keygenCoinsOff k; let opkId := BitVec.ofNat 32 (k + 1); let kotId := BitVec.ofNat 32 (k + 2)
    let kotRec := keygenKyberRecord idPriv tape kotId (off + 32) (off + 288)
    [(pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat), le32 opkId ++ (keygenCurveKeyPair tape off).publicKey.serialize),
     (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat), le32 kotId ++ kotRec.publicKey ++ kotRec.signature)]).flatten

private theorem pathBytes_inj_dir_or_name {d1 d2 n1 n2 : List (BitVec 8)}
    (hd1 : ValidComp (cStringOfBytes d1)) (hn1 : ValidComp (cStringOfBytes n1))
    (hd2 : ValidComp (cStringOfBytes d2)) (hn2 : ValidComp (cStringOfBytes n2))
    (h : pathBytes d1 n1 = pathBytes d2 n2) :
    cStringOfBytes d1 = cStringOfBytes d2 ∧ cStringOfBytes n1 = cStringOfBytes n2 := by
  have hs := congrArg (fun bs => normalizePath (cStringOfBytes bs)) h
  rw [cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, normalizePath_pair hd1 hn1, normalizePath_pair hd2 hn2] at hs
  injection hs with h1 h2; injection h2 with h3 _; exact ⟨h1, h3⟩

private theorem keygenStoresPrefix_eq (meName : List (BitVec 8)) (meDev : BitVec 8)
    (tape : List (BitVec 8)) :
    ∀ k : Nat, k ≤ 100 →
      keygenStoresPrefix meName meDev tape k =
        let pre := keygenStoresAfterPrelude meName meDev tape
        let idPriv := (keygenCurveKeyPair tape 0).privateKey
        { pre with kyberOneTime := kgKotEntries idPriv tape k
                   oneTime := kgOpkEntries tape k
                   pubDir := pre.pubDir ++ kgPubLoopEntries idPriv tape k } := by
  obtain ⟨_, _, vc_spk, vc_opk, vc_kot, vc_klr, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  have hspk_sub : cStringOfBytes keygenSignedPreKeysSubdirBytes = "signed-pre-keys" := by decide
  have hpub_id : cStringOfBytes keygenPubIdentityKeyFileBytes = "identity-key" := by decide
  have hopk_vc : ValidComp (cStringOfBytes oneTimePreKeysDirBytes) := hs.2.2.2.2.2.2.2.1 ▸ vc_opk
  have hkot_vc : ValidComp (cStringOfBytes oneTimeKyberDirBytes) := hs.2.2.2.2.2.2.2.2.1 ▸ vc_kot
  have hspk_vc : ValidComp (cStringOfBytes keygenSignedPreKeysSubdirBytes) := hspk_sub ▸ vc_spk
  have hklr_vc : ValidComp (cStringOfBytes lastResortKyberDirBytes) := hs.2.2.2.2.2.2.2.2.2.1 ▸ vc_klr
  have hdec_vc : ∀ id : BitVec 32, ValidComp (cStringOfBytes (decimalBytes id.toNat)) := fun id => by
    rw [cStringOfBytes_decimalBytes]; exact validComp_toString_u32 id
  have hbv : ∀ m : Nat, m < 2 ^ 32 → (BitVec.ofNat 32 m).toNat = m := fun m hm => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  intro k; induction k with
  | zero => intro _; simp [keygenStoresPrefix, kgKotEntries, kgOpkEntries, kgPubLoopEntries, keygenStoresAfterPrelude]
  | succ k ih =>
    intro hk; dsimp only [keygenStoresPrefix]; rw [ih (by omega)]
    dsimp only [keygenStepKyberStores, keygenStepOpkStores]
    let pre := keygenStoresAfterPrelude meName meDev tape
    let idPriv := (keygenCurveKeyPair tape 0).privateKey
    let opkId := BitVec.ofNat 32 (k + 1); let kotId := BitVec.ofNat 32 (k + 2)
    have hopk_nm : ∀ kv ∈ kgOpkEntries tape k, kv.1 ≠ decimalBytes opkId.toNat := by
      intro kv hkv heq; rcases List.mem_map.mp hkv with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      have := decimalBytes_inj heq; rw [hbv _ (by omega), hbv _ (by omega)] at this; omega
    have hkot_nm : ∀ kv ∈ kgKotEntries idPriv tape k, kv.1 ≠ decimalBytes kotId.toNat := by
      intro kv hkv heq; rcases List.mem_map.mp hkv with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      have := decimalBytes_inj heq; rw [hbv _ (by omega), hbv _ (by omega)] at this; omega
    have hpre_ne : ∀ (d : List (BitVec 8)) (id : BitVec 32),
        (cStringOfBytes d = "one-time-pre-keys" ∨ cStringOfBytes d = "one-time-kyber-pre-keys") →
        ∀ kv ∈ pre.pubDir, kv.1 ≠ pathBytes d (decimalBytes id.toNat) := by
      intro d id hd kv hkv heq
      have hvc_d : ValidComp (cStringOfBytes d) := hd.elim (· ▸ vc_opk) (· ▸ vc_kot)
      have hnorm : normalizePath (cStringOfBytes (pathBytes d (decimalBytes id.toNat))) = [cStringOfBytes d, toString id.toNat] := by
        rw [cStringOfBytes_pathBytes, cStringOfBytes_decimalBytes]; exact normalizePath_pair hvc_d (validComp_toString_u32 id)
      dsimp only [pre, keygenStoresAfterPrelude] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl
      · have := congrArg (fun bs => normalizePath (cStringOfBytes bs)) heq
        rw [hpub_id, normalizePath_single ⟨by decide, by decide, by decide, by decide, by decide⟩, hnorm] at this; simp at this
      · have := congrArg (fun bs => normalizePath (cStringOfBytes bs)) heq
        rw [hs.2.2.1, normalizePath_single validComp_rootFiles.2.2.1, hnorm] at this; simp at this
      · have ⟨hd_eq, _⟩ := pathBytes_inj_dir_or_name hspk_vc (hdec_vc 1#32) hvc_d (hdec_vc id) heq
        rw [hspk_sub] at hd_eq; rcases hd with h | h <;> (rw [h] at hd_eq; simp at hd_eq)
      · have ⟨hd_eq, _⟩ := pathBytes_inj_dir_or_name hklr_vc (hdec_vc 1#32) hvc_d (hdec_vc id) heq
        rw [hs.2.2.2.2.2.2.2.2.2.1] at hd_eq; rcases hd with h | h <;> (rw [h] at hd_eq; simp at hd_eq)
    have hloop_ne : ∀ (isKot : Bool), ∀ kv ∈ kgPubLoopEntries idPriv tape k,
        kv.1 ≠ if isKot then pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat)
               else pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat) := by
      intro isKot kv hkv heq
      rw [kgPubLoopEntries, List.mem_flatten] at hkv
      rcases hkv with ⟨pair, hpair, hkv_p⟩; rcases List.mem_map.mp hpair with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv_p
      cases isKot <;> rcases hkv_p with rfl | rfl <;> dsimp only at heq
      · have ⟨_, hn⟩ := pathBytes_inj_dir_or_name hopk_vc (hdec_vc _) hopk_vc (hdec_vc _) heq
        rw [cStringOfBytes_decimalBytes, cStringOfBytes_decimalBytes] at hn
        have := toString_nat_inj hn; rw [hbv _ (by omega), hbv _ (by omega)] at this; omega
      · have ⟨hd, _⟩ := pathBytes_inj_dir_or_name hkot_vc (hdec_vc _) hopk_vc (hdec_vc _) heq
        rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1] at hd; simp at hd
      · have ⟨hd, _⟩ := pathBytes_inj_dir_or_name hopk_vc (hdec_vc _) hkot_vc (hdec_vc _) heq
        rw [hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1] at hd; simp at hd
      · have ⟨_, hn⟩ := pathBytes_inj_dir_or_name hkot_vc (hdec_vc _) hkot_vc (hdec_vc _) heq
        rw [cStringOfBytes_decimalBytes, cStringOfBytes_decimalBytes] at hn
        have := toString_nat_inj hn; rw [hbv _ (by omega), hbv _ (by omega)] at this; omega
    have hpub_opk_nm : ∀ kv ∈ pre.pubDir ++ kgPubLoopEntries idPriv tape k,
        kv.1 ≠ pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat) := fun kv hkv =>
      (List.mem_append.mp hkv).elim (hpre_ne _ opkId (Or.inl hs.2.2.2.2.2.2.2.1) kv) (hloop_ne false kv)
    have hpub_kot_nm : ∀ kv ∈ (pre.pubDir ++ kgPubLoopEntries idPriv tape k) ++
        [(pathBytes oneTimePreKeysDirBytes (decimalBytes opkId.toNat),
          le32 opkId ++ (keygenCurveKeyPair tape (keygenCoinsOff k)).publicKey.serialize)],
        kv.1 ≠ pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat) := by
      intro kv hkv; rcases List.mem_append.mp hkv with h1 | h2
      · exact (List.mem_append.mp h1).elim (hpre_ne _ kotId (Or.inr hs.2.2.2.2.2.2.2.2.1) kv) (hloop_ne true kv)
      · rw [List.mem_singleton] at h2; subst h2; intro heq
        have ⟨hd, _⟩ := pathBytes_inj_dir_or_name hopk_vc (hdec_vc opkId) hkot_vc (hdec_vc kotId) heq
        rw [hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1] at hd; simp at hd
    simp only [ext_pathBytes_eq]
    rw [dirUpsert_eq_append_of_not_mem hopk_nm, dirUpsert_eq_append_of_not_mem hkot_nm,
        dirUpsert_eq_append_of_not_mem hpub_opk_nm, dirUpsert_eq_append_of_not_mem hpub_kot_nm]
    congr 1
    · simp only [kgKotEntries, List.range_succ, List.map_append, List.map_singleton]; rfl
    · simp only [kgOpkEntries, List.range_succ, List.map_append, List.map_singleton]; rfl
    · simp only [kgPubLoopEntries, List.range_succ, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton, List.append_assoc, List.cons_append, List.nil_append]; rfl

private def keygenDirPaths : List FsPath :=
  [["identities"], ["sessions"], ["signed-pre-keys"], ["one-time-pre-keys"],
   ["one-time-kyber-pre-keys"], ["last-resort-kyber-pre-keys"], ["public"],
   ["public", "signed-pre-keys"], ["public", "one-time-pre-keys"],
   ["public", "one-time-kyber-pre-keys"], ["public", "last-resort-kyber-pre-keys"]]

private def IsKeygenFilePath (q : FsPath) : Prop := q ≠ [] ∧ q ∉ keygenDirPaths
private def isKeygenFilePathB (q : FsPath) : Bool := !q.isEmpty && !keygenDirPaths.any (fun d => q == d)

private theorem isKeygenFilePathB_iff (q : FsPath) : isKeygenFilePathB q = true ↔ IsKeygenFilePath q := by
  unfold isKeygenFilePathB IsKeygenFilePath; constructor
  · intro h; simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact ⟨by cases q with | nil => simp at h | cons _ _ => simp, fun hm => h.2 q hm rfl⟩
  · rintro ⟨hne, hnm⟩
    have h1 : (!q.isEmpty) = true := by cases q <;> [exact absurd rfl hne; rfl]
    have h2 : (!keygenDirPaths.any (fun d => q == d)) = true := by
      rw [Bool.not_eq_true', List.any_eq_false]; intro d hd
      rw [beq_false_of_ne (show q ≠ d from fun heq => hnm (heq ▸ hd))]; simp
    simp [h1, h2]

private def KeygenFilesOk (files : List (String × List (BitVec 8))) : Prop :=
  ∀ f ∈ files, IsKeygenFilePath (normalizePath f.1) ∧
    ∀ pref ∈ (FsPath.nonEmptyPrefixes (normalizePath f.1)).dropLast, pref ∈ keygenDirPaths

private theorem keygenFilesOk_append {l1 l2 : List (String × List (BitVec 8))}
    (h1 : KeygenFilesOk l1) (h2 : KeygenFilesOk l2) : KeygenFilesOk (l1 ++ l2) :=
  fun f hf => (List.mem_append.mp hf).elim (h1 f) (h2 f)

private theorem foldl_setEntry_dir_kg (fs : FsState) (hwf : FsTreeWf fs.tree) (l : List FsPath) (q : FsPath) :
    (l.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).entries q =
      if q ∈ l then some .dir else fs.entries q := by
  induction l generalizing fs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih (fs.setEntry x (some .dir)) (FsTreeWf.setEntry hwf x (some .dir)),
        FsTreeWf.state_entries_setEntry hwf x q (some .dir)]
    simp only [List.mem_cons]
    by_cases hqx : q = x <;> simp [hqx]

private theorem dirsFold_partyDirs_kg (q : FsPath) :
    (dirsFold partyDirs {}).entries q = if q = [] ∨ q ∈ keygenDirPaths then some .dir else none := by
  have hd : ∀ (ds : List String) (fs : FsState), FsTreeWf fs.tree → (dirsFold ds fs).entries q =
      if q ∈ (ds.map fun d => FsPath.nonEmptyPrefixes (normalizePath d)).flatten then some .dir else fs.entries q := by
    intro ds; induction ds with
    | nil => intro fs _; simp [dirsFold]
    | cons d rest ih =>
      intro fs hwf
      show (dirsFold rest ((FsPath.nonEmptyPrefixes (normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs)).entries q = _
      rw [ih _ (FsTreeWf.foldl_dir hwf _), foldl_setEntry_dir_kg fs hwf]; simp only [List.map_cons, List.flatten_cons, List.mem_append]
      by_cases h1 : q ∈ (rest.map fun d => FsPath.nonEmptyPrefixes (normalizePath d)).flatten
      · simp [h1]
      · by_cases h2 : q ∈ FsPath.nonEmptyPrefixes (normalizePath d) <;> simp [h1, h2]
  have hp : q ∈ (partyDirs.map fun d => FsPath.nonEmptyPrefixes (normalizePath d)).flatten ↔ q ∈ keygenDirPaths :=
    ⟨(by decide : ∀ p ∈ _, p ∈ keygenDirPaths) q, (by decide : ∀ p ∈ keygenDirPaths, p ∈ _) q⟩
  rw [hd _ _ FsTreeWf.base]; simp only [hp]; by_cases hm : q ∈ keygenDirPaths
  · simp [hm]
  · simp only [hm, ↓reduceIte, or_false]; cases q <;> rfl

private theorem filesFold_entries_of_keygenFilesOk {files : List (String × List (BitVec 8))}
    (hok : KeygenFilesOk files) (a : FsState) (hwf : FsTreeWf a.tree) :
    (∀ q, IsKeygenFilePath q →
      (filesFold files a).entries q = match revLookup files q with | some bs => some (.file bs) | none => a.entries q) ∧
    (∀ q, ¬ IsKeygenFilePath q → fileOfEntry (a.entries q) = none → fileOfEntry ((filesFold files a).entries q) = none) := by
  induction files generalizing a with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ h => h⟩
  | cons f rest ih =>
    rcases f with ⟨p, bs⟩; obtain ⟨hfp_q, hfp_anc⟩ := hok (p, bs) (List.mem_cons_self ..)
    let aAnc := ((FsPath.nonEmptyPrefixes (normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a
    have hwfAnc : FsTreeWf aAnc.tree := FsTreeWf.foldl_dir hwf _
    let step := aAnc.setFile p (some (.file bs))
    have hwfStep : FsTreeWf step.tree := FsTreeWf.setEntry hwfAnc (normalizePath p) (some (.file bs))
    obtain ⟨ih_q, ih_nf⟩ := ih (fun x hx => hok x (List.mem_cons_of_mem _ hx)) step hwfStep
    have hstep : ∀ u : FsPath, step.entries u =
        if u = normalizePath p then some (.file bs)
        else if u ∈ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast then some .dir else a.entries u := fun u => by
      dsimp only [step, FsState.setFile]
      rw [FsTreeWf.state_entries_setEntry hwfAnc (normalizePath p) u (some (.file bs))]
      by_cases hu : u = normalizePath p
      · subst hu; simp
      · simp only [hu, ↓reduceIte]; exact foldl_setEntry_dir_kg a hwf _ u
    have hff : filesFold ((p, bs) :: rest) a = filesFold rest step := by
      have hne : (normalizePath p).isEmpty = false := by
        cases hn : normalizePath p with
        | nil => exact absurd hn hfp_q.1
        | cons _ _ => rfl
      unfold filesFold; dsimp only [List.foldl_cons]; rw [hne]; rfl
    rw [hff]
    refine ⟨fun q hq => ?_, fun q hnq hnf => ih_nf q hnq ?_⟩
    · rw [ih_q q hq]; dsimp only [revLookup]
      cases revLookup rest q with
      | some v => rfl
      | none =>
        rw [hstep q]; by_cases hqp : normalizePath p = q
        · subst hqp; simp
        · simp [hqp, Ne.symm hqp, show q ∉ (FsPath.nonEmptyPrefixes (normalizePath p)).dropLast from fun ha => hq.2 (hfp_anc q ha)]
    · rw [hstep q]; simp only [show q ≠ normalizePath p from fun he => hnq (he ▸ hfp_q), ↓reduceIte]; split <;> [rfl; exact hnf]

private theorem filesOf_eq_of_keygenFilesOk {files : List (String × List (BitVec 8))}
    (hok : KeygenFilesOk files) (p : String) :
    filesOf files p =
      if normalizePath p ∈ stdioPaths.map normalizePath then none
      else if isKeygenFilePathB (normalizePath p) then revLookup files (normalizePath p) else none := by
  unfold filesOf fsView; by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hstd]
  · simp only [hstd, ↓reduceIte]; show fileOfEntry ((initFsState { files := files }).files p) = _
    simp only [FsState.files, FsState.getEntry, FsTree.getEntry]
    cases hemp : (normalizePath p).isEmpty with
    | true => rw [List.isEmpty_iff.mp hemp]; rfl
    | false =>
      change fileOfEntry ((initFsState { files := files }).entries (normalizePath p)) = _
      rw [initFsState_entries { files := files } (normalizePath p) hstd]
      obtain ⟨hfq, hnfq⟩ := filesFold_entries_of_keygenFilesOk hok (dirsFold [] {}) (FsTreeWf.dirsFold FsTreeWf.base [])
      have hno := NoFiles.dirsFold_none [] (normalizePath p)
      by_cases hq : isKeygenFilePathB (normalizePath p) = true
      · simp only [hq, ↓reduceIte, hfq _ ((isKeygenFilePathB_iff _).mp hq)]
        cases revLookup files (normalizePath p) <;> [exact hno; rfl]
      · simp only [Bool.not_eq_true] at hq; simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact hnfq _ (fun h => absurd ((isKeygenFilePathB_iff _).mpr h) (by simp [hq])) hno

private def KeygenCommitEntryOk (dirBytes k v : List (BitVec 8)) : Prop :=
  let s := cStringOfBytes (dirEffectivePath dirBytes k)
  let q := normalizePath s
  1 ≤ k.length ∧ k.length ≤ 250 ∧ dirBytes.length ≤ 32 ∧ 0#8 ∉ dirBytes ∧ 0#8 ∉ k ∧
  v.length ≤ FS_SAFE_MAX_FILESIZE ∧ ValidRelFilePath s ∧ IsKeygenFilePath q ∧
  (∀ t : FsTree, StdFsTree t → (∀ d ∈ keygenDirPaths, t.entries d = some .dir) → t.entries q ≠ some .dir →
    resolveAtPath ({ tree := t } : FsState) AT_FDCWD_W32 s (followLast := true) =
      .ok (some (AtomSep.parentDir q), some q, t.lookupName q) ∧
    t.entries (AtomSep.parentDir q) = some .dir) ∧
  (∀ pref ∈ (FsPath.nonEmptyPrefixes q).dropLast, pref ∈ keygenDirPaths)

private theorem keygenCommitEntryOk_single {k v : List (BitVec 8)} {nm : String}
    (hk1 : 1 ≤ k.length) (hk250 : k.length ≤ 250) (hk_nul : 0#8 ∉ k)
    (hstr : cStringOfBytes k = nm) (hvc : ValidComp nm) (hndir : [nm] ∉ keygenDirPaths)
    (hv : v.length ≤ FS_SAFE_MAX_FILESIZE) : KeygenCommitEntryOk [] k v := by
  unfold KeygenCommitEntryOk; dsimp only; rw [show dirEffectivePath [] k = k from rfl, hstr, normalizePath_single hvc]
  exact ⟨hk1, hk250, by decide, by decide, hk_nul, hv, validRelFilePath_single hvc,
    ⟨by simp, hndir⟩, fun t ht _ hnd => ⟨ht.resolveAtPath_single hvc hnd, ht.entries_root⟩, fun _ h => nomatch h⟩

private theorem keygenCommitEntryOk_pair {dirBytes k v : List (BitVec 8)} {d nm : String}
    (hd_ne : dirBytes.isEmpty = false) (hd_len : dirBytes.length ≤ 32) (hd_nul : 0#8 ∉ dirBytes)
    (hd_str : cStringOfBytes dirBytes = d) (hd_vc : ValidComp d) (hd_in : [d] ∈ keygenDirPaths)
    (hk1 : 1 ≤ k.length) (hk250 : k.length ≤ 250) (hk_nul : 0#8 ∉ k)
    (hk_str : cStringOfBytes k = nm) (hk_vc : ValidComp nm) (hndir : [d, nm] ∉ keygenDirPaths)
    (hv : v.length ≤ FS_SAFE_MAX_FILESIZE) : KeygenCommitEntryOk dirBytes k v := by
  unfold KeygenCommitEntryOk; dsimp only
  have hs : cStringOfBytes (dirEffectivePath dirBytes k) = d ++ "/" ++ nm := by
    rw [show dirEffectivePath dirBytes k = pathBytes dirBytes k by simp [dirEffectivePath, hd_ne],
        cStringOfBytes_pathBytes, hd_str, hk_str]
  rw [hs, normalizePath_pair hd_vc hk_vc]
  exact ⟨hk1, hk250, hd_len, hd_nul, hk_nul, hv, validRelFilePath_pair hd_vc hk_vc, ⟨by simp, hndir⟩,
    fun t ht hd hnd => ⟨ht.resolveAtPath_pair hd_vc hk_vc (hd [d] hd_in) hnd, hd [d] hd_in⟩,
    fun pref hp => by change pref ∈ [[d]] at hp; rw [List.mem_singleton] at hp; exact hp ▸ hd_in⟩

private theorem keygenCommitEntryOk_triple {subBytes nmBytes v : List (BitVec 8)} {sub nm : String}
    (hsub_len : subBytes.length ≤ 32) (hsub_nul : 0#8 ∉ subBytes)
    (hsub_str : cStringOfBytes subBytes = sub) (hsub_vc : ValidComp sub)
    (hsub_in : ["public", sub] ∈ keygenDirPaths)
    (hnm1 : 1 ≤ nmBytes.length) (hnm200 : nmBytes.length ≤ 200) (hnm_nul : 0#8 ∉ nmBytes)
    (hnm_str : cStringOfBytes nmBytes = nm) (hnm_vc : ValidComp nm)
    (hv : v.length ≤ FS_SAFE_MAX_FILESIZE) :
    KeygenCommitEntryOk pubDirBytes (pathBytes subBytes nmBytes) v := by
  unfold KeygenCommitEntryOk; dsimp only
  have hpub_vc : ValidComp "public" := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hs : cStringOfBytes (dirEffectivePath pubDirBytes (pathBytes subBytes nmBytes)) =
      "public" ++ "/" ++ sub ++ "/" ++ nm := by
    change cStringOfBytes (pathBytes pubDirBytes (pathBytes subBytes nmBytes)) = _
    rw [cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, (by decide : cStringOfBytes pubDirBytes = "public"),
        hsub_str, hnm_str]; simp only [String.append_assoc]
  have hk_len : (pathBytes subBytes nmBytes).length = subBytes.length + 1 + nmBytes.length := by unfold pathBytes; simp; omega
  have hndir : ["public", sub, nm] ∉ keygenDirPaths := fun hm => by
    have := (by decide : ∀ p ∈ keygenDirPaths, p.length ≤ 2) _ hm; simp at this
  rw [hs, normalizePath_triple hpub_vc hsub_vc hnm_vc]
  exact ⟨by omega, by omega, by decide, by decide, by unfold pathBytes; simp [hsub_nul, hnm_nul], hv,
    validRelFilePath_triple hpub_vc hsub_vc hnm_vc, ⟨by simp, hndir⟩,
    fun t ht hd hnd => ⟨ht.resolveAtPath_triple hpub_vc hsub_vc hnm_vc (hd ["public"] (by decide)) (hd _ hsub_in) hnd, hd _ hsub_in⟩,
    fun pref hp => by
      change pref ∈ [["public"], ["public", sub]] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> [decide; exact hsub_in]⟩

private theorem commitDirChanges_keygen_ok {dirBytes : List (BitVec 8)} :
    ∀ (ch : DirChanges) (t : FsTree),
      StdFsTree t →
      (∀ kv ∈ ch, KeygenCommitEntryOk dirBytes kv.1 kv.2) →
      (∀ d ∈ keygenDirPaths, t.entries d = some .dir) →
      (∀ q, IsKeygenFilePath q → t.entries q ≠ some .dir) →
      CommitDirValid dirBytes t ch ∧ KeygenFilesOk (dirChangesToFiles dirBytes ch) ∧
      StdFsTree (commitDirTree dirBytes t ch) ∧
      (commitDirTree dirBytes t ch).entries = commitDirChanges dirBytes t.entries ch ∧
      (∀ d ∈ keygenDirPaths, (commitDirTree dirBytes t ch).entries d = some .dir) ∧
      (∀ q, IsKeygenFilePath q → (commitDirTree dirBytes t ch).entries q ≠ some .dir) ∧
      (∀ q, fileOfEntry ((commitDirTree dirBytes t ch).entries q) =
        if isKeygenFilePathB q then (revLookup (dirChangesToFiles dirBytes ch) q).or (fileOfEntry (t.entries q))
        else fileOfEntry (t.entries q)) := by
  intro ch; induction ch with
  | nil =>
    intro t ht _ hdirs hndir
    refine ⟨trivial, (fun _ h => nomatch h), ht, rfl, hdirs, hndir, fun q => ?_⟩
    simp only [commitDirTree, dirChangesToFiles, List.map_nil, revLookup]; split <;> cases fileOfEntry (t.entries q) <;> rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; intro t ht hch hdirs hndir
    obtain ⟨hk1, hk250, hd32, hd_nul, hk_nul, hv_max, hvrp, hfq, hres, hprefs⟩ := hch (k, v) (List.mem_cons_self ..)
    dsimp only at hk1 hk250 hd32 hd_nul hk_nul hv_max hvrp hfq hres hprefs
    let eff := dirEffectivePath dirBytes k
    have heff_len : eff.length < 4096 := by dsimp only [eff, dirEffectivePath]; split <;> [omega; (unfold pathBytes; simp; omega)]
    have heff_nul : 0#8 ∉ eff := by dsimp only [eff, dirEffectivePath]; split <;> [exact hk_nul; (unfold pathBytes; simp [hd_nul, hk_nul])]
    obtain ⟨hres_eq, hpdir⟩ := hres t ht hdirs (hndir _ hfq)
    have htail := ht.commitEntryTail_of_resolve hfq.1 (hndir _ hfq) hpdir hres_eq
    let t1 := IoDefs.writeFileTree t (normalizePath (cStringOfBytes eff)) v
    obtain ⟨ht1, hent1⟩ := ht.writeFileTree hfq.1 (hndir _ hfq) v
    have hdirs1 : ∀ d ∈ keygenDirPaths, t1.entries d = some .dir := fun d hd => by
      dsimp only [t1]; rw [hent1]
      rw [AtomSep.updateFsEntries_ne _ _ (show d ≠ normalizePath (cStringOfBytes eff) from fun heq => hfq.2 (heq ▸ hd))]
      exact hdirs d hd
    have hndir1 : ∀ q, IsKeygenFilePath q → t1.entries q ≠ some .dir := fun q hq => by
      dsimp only [t1]; rw [hent1]; by_cases hqp : q = normalizePath (cStringOfBytes eff)
      · subst hqp; dsimp only [eff]; simp
      · dsimp only [eff] at hqp ⊢; rw [AtomSep.updateFsEntries_ne _ _ hqp]; exact hndir q hq
    obtain ⟨ih_val, ih_ok, ih_std, ih_ent, ih_dirs, ih_ndir, ih_foe⟩ :=
      ih t1 ht1 (fun x hx => hch x (List.mem_cons_of_mem _ hx)) hdirs1 hndir1
    refine ⟨⟨⟨hk1, by omega, by omega, heff_len, heff_nul, hv_max, hvrp, htail.1, htail.2.1, htail.2.2.1, htail.2.2.2⟩, ih_val⟩,
      ?_, ih_std, ?_, ih_dirs, ih_ndir, fun q => ?_⟩
    · intro f hf; simp only [dirChangesToFiles, List.map_cons, List.mem_cons] at hf
      exact hf.elim (fun hr => hr ▸ ⟨hfq, hprefs⟩) (ih_ok f)
    · simp only [commitDirTree, commitDirChanges]; rw [ih_ent]; dsimp only [t1, eff]; rw [hent1]
    · simp only [commitDirTree]; rw [ih_foe q]
      change (if isKeygenFilePathB q then _ else _) = if isKeygenFilePathB q then
        (match revLookup (dirChangesToFiles dirBytes rest) q with
         | some w => some w | none => if normalizePath (cStringOfBytes eff) = q then some v else none).or _ else _
      by_cases hq : isKeygenFilePathB q = true
      · simp only [hq, ↓reduceIte]
        cases revLookup (dirChangesToFiles dirBytes rest) q with
        | some _ => rfl
        | none =>
          dsimp only [Option.or, t1]; rw [hent1]
          by_cases hqp : normalizePath (cStringOfBytes eff) = q
          · subst hqp; dsimp only [eff]; simp [fileOfEntry]
          · simp only [hqp, ↓reduceIte]; dsimp only [eff] at hqp ⊢; rw [AtomSep.updateFsEntries_ne _ _ (Ne.symm hqp)]
      · simp only [Bool.not_eq_true] at hq; simp only [hq, Bool.false_eq_true, ↓reduceIte, t1, eff]; rw [hent1]
        rw [AtomSep.updateFsEntries_ne _ _ (fun he => absurd ((isKeygenFilePathB_iff _).mpr hfq) (by rw [← he]; simp [hq]))]

private theorem keygenStoresFinal_all_entries_ok_for (addr : Address) (haddr : ValidCliAddress addr)
    (n : Nat) (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let st := keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList
    totalStoresEntries st ≤ KEYGEN_MAX_COMMIT_ENTRIES ∧
    (∀ kv ∈ st.identityOwn, KeygenCommitEntryOk [] kv.1 kv.2) ∧
    (∀ kv ∈ st.identityPeers, KeygenCommitEntryOk identitiesDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.signed, KeygenCommitEntryOk signedPreKeysDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.kyberOneTime, KeygenCommitEntryOk oneTimeKyberDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.kyberLastResort, KeygenCommitEntryOk lastResortKyberDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.oneTime, KeygenCommitEntryOk oneTimePreKeysDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.sessions, KeygenCommitEntryOk sessionsDirBytes kv.1 kv.2) ∧
    (∀ kv ∈ st.pubDir, KeygenCommitEntryOk pubDirBytes kv.1 kv.2) := by
  intro st
  have hst := keygenStoresPrefix_eq (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) t.toList n hn
  have hpub_loop_len : (kgPubLoopEntries (keygenCurveKeyPair t.toList 0).privateKey t.toList n).length = 2 * n := by
    unfold kgPubLoopEntries
    have hgo : ∀ (f : Nat → List (List (BitVec 8) × List (BitVec 8))), (∀ k, (f k).length = 2) →
        ∀ l : List Nat, (l.map f).flatten.length = 2 * l.length := fun f hf l => by
      induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, hf, ih]; omega
    rw [hgo _ (fun _ => rfl), List.length_range]
  have hfs_max : FS_SAFE_MAX_FILESIZE = 0xffffffff := rfl
  have hle32_len : ∀ v : BitVec 32, (le32 v).length = 4 := fun _ => rfl
  have hpub_len : ∀ pk : PublicKey, pk.serialize.length = 33 := fun _ => by unfold PublicKey.serialize; simp
  have hspk_le : ∀ (id : BitVec 32) (pk sk sig : List (BitVec 8)) (ts : BitVec 64),
      pk.length ≤ 2000 → sk.length ≤ 4000 → sig.length ≤ 100 →
      (SignedPreKeyRecordStructure.encode ⟨id, pk, sk, sig, ts⟩).length ≤ FS_SAFE_MAX_FILESIZE := by
    intro id pk sk sig ts _ _ _; unfold SignedPreKeyRecordStructure.encode; simp only [List.length_append]
    have := encodeProto3Uint32Field_length_le 1 id; have := encodeProto3BytesField_length_le 2 pk
    have := encodeProto3BytesField_length_le 3 sk; have := encodeProto3BytesField_length_le 4 sig
    have := encodeProto3Fixed64Field_length_le 5 ts; omega
  have hopk_le : ∀ (id : BitVec 32) (pk sk : List (BitVec 8)), pk.length ≤ 100 → sk.length ≤ 100 →
      (PreKeyRecordStructure.encode ⟨id, pk, sk⟩).length ≤ FS_SAFE_MAX_FILESIZE := by
    intro id pk sk _ _; unfold PreKeyRecordStructure.encode; simp only [List.length_append]
    have := encodeProto3Uint32Field_length_le 1 id; have := encodeProto3BytesField_length_le 2 pk
    have := encodeProto3BytesField_length_le 3 sk; omega
  have hdec : ∀ id : BitVec 32, 1 ≤ (decimalBytes id.toNat).length ∧ (decimalBytes id.toNat).length ≤ 10 ∧
      0#8 ∉ decimalBytes id.toNat := fun id => by
    rw [ext_decimalBytes_eq]; exact ⟨decimalBytes_length_pos _, decimalBytes_u32_length_le_ten id.isLt, decimalBytes_no_nul _⟩
  have hkyb : ∀ (idPriv : PrivateKey) (id : BitVec 32) (sOff gOff : Nat),
      (keygenKyberRecord idPriv t.toList id sOff gOff).publicKey.length = 1569 ∧
      (keygenKyberRecord idPriv t.toList id sOff gOff).privateKey.length = 3169 ∧
      (keygenKyberRecord idPriv t.toList id sOff gOff).signature.length = 64 := fun _ _ _ _ => by
    unfold keygenKyberRecord keygenKyberPair; dsimp only; exact ⟨by simp, by simp, by simp⟩
  have mkPair : ∀ {dirBytes v : List (BitVec 8)} {d : String} (id : BitVec 32),
      dirBytes.isEmpty = false → dirBytes.length ≤ 32 → 0#8 ∉ dirBytes →
      cStringOfBytes dirBytes = d → ValidComp d → [d] ∈ keygenDirPaths →
      (∀ p ∈ keygenDirPaths, p.head? = some d → p.length = 1) →
      v.length ≤ FS_SAFE_MAX_FILESIZE → KeygenCommitEntryOk dirBytes (decimalBytes id.toNat) v :=
    fun id hne hl hnu hcs hvc hin hchk hv =>
      have hd := hdec id
      keygenCommitEntryOk_pair hne hl hnu hcs hvc hin hd.1 (by omega) hd.2.2 (cStringOfBytes_decimalBytes _)
        (validComp_toString_u32 id) (fun hm => by have := hchk _ hm rfl; simp at this) hv
  have mkTriple : ∀ {subBytes v : List (BitVec 8)} {sub : String} (id : BitVec 32),
      subBytes.length ≤ 32 → 0#8 ∉ subBytes → cStringOfBytes subBytes = sub → ValidComp sub →
      ["public", sub] ∈ keygenDirPaths → v.length ≤ FS_SAFE_MAX_FILESIZE →
      KeygenCommitEntryOk pubDirBytes (pathBytes subBytes (decimalBytes id.toNat)) v :=
    fun id hl hnu hcs hvc hin hv =>
      have hd := hdec id
      keygenCommitEntryOk_triple hl hnu hcs hvc hin hd.1 (by omega) hd.2.2 (cStringOfBytes_decimalBytes _)
        (validComp_toString_u32 id) hv
  obtain ⟨_, _, vc_spk, vc_opk, vc_kot, vc_klr, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  have hpub_vc : ValidComp "public" := ⟨by decide, by decide, by decide, by decide, by decide⟩
  dsimp only [st, keygenStoresFinal]; rw [hst]; dsimp only [keygenStoresAfterPrelude]
  refine ⟨?_, ?_, (fun _ h => nomatch h), ?_, ?_, ?_, ?_, (fun _ h => nomatch h), ?_⟩
  · unfold totalStoresEntries KEYGEN_MAX_COMMIT_ENTRIES
    simp only [kgKotEntries, kgOpkEntries, List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_nil, hpub_loop_len]; omega
  · intro kv hkv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> dsimp only
    · refine keygenCommitEntryOk_single (by decide) (by decide) (by decide) (by decide) validComp_rootFiles.1 (by decide) ?_
      rw [addressTextBytes_validCliAddress haddr]
      have : (bytesOfString addr.text).length = addr.text.length := by simp [bytesOfString, String.length_toList]
      have := (validCliAddress_text_length haddr).2; omega
    · refine keygenCommitEntryOk_single (by decide) (by decide) (by decide) hs.2.1 validComp_rootFiles.2.1 (by decide) ?_
      unfold IdentityKeyPairStructure.encode; simp only [List.length_append]
      have := encodeProto3BytesField_length_le 1 (keygenCurveKeyPair t.toList 0).publicKey.serialize
      have := encodeProto3BytesField_length_le 2 (keygenCurveKeyPair t.toList 0).privateKey.bytes.toList
      have := hpub_len (keygenCurveKeyPair t.toList 0).publicKey
      have : (keygenCurveKeyPair t.toList 0).privateKey.bytes.toList.length = 32 := by simp
      omega
    · exact keygenCommitEntryOk_single (by decide) (by decide) (by decide) hs.2.2.1
        validComp_rootFiles.2.2.1 (by decide) (by rw [hle32_len, hfs_max]; decide)
  · intro kv hkv; rw [List.mem_singleton] at hkv; subst hkv
    exact mkPair 1#32 (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.1 vc_spk (by decide) (by decide)
      (hspk_le _ _ _ _ _ (by rw [hpub_len]; omega) (by simp) (by simp))
  · intro kv hkv; rcases List.mem_map.mp hkv with ⟨k, _, rfl⟩
    exact mkPair (BitVec.ofNat 32 (k + 2)) (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.1 vc_kot (by decide) (by decide)
      (hspk_le _ _ _ _ _ (by simp) (by simp) (by simp))
  · intro kv hkv; rw [List.mem_singleton] at hkv; subst hkv
    exact mkPair 1#32 (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.1 vc_klr (by decide) (by decide)
      (hspk_le _ _ _ _ _ (by simp) (by simp) (by simp))
  · intro kv hkv; rcases List.mem_map.mp hkv with ⟨k, _, rfl⟩
    exact mkPair (BitVec.ofNat 32 (k + 1)) (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.1 vc_opk (by decide) (by decide)
      (hopk_le _ _ _ (by rw [hpub_len]; omega) (by simp))
  · intro kv hkv; rcases List.mem_append.mp hkv with hpre | hloop
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl | rfl | rfl <;> dsimp only
      · exact keygenCommitEntryOk_pair (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.1 hpub_vc (by decide)
          (by decide) (by decide) (by decide) (by decide : cStringOfBytes keygenPubIdentityKeyFileBytes = "identity-key")
          ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by rw [hpub_len, hfs_max]; decide)
      · exact keygenCommitEntryOk_pair (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.1 hpub_vc (by decide)
          (by decide) (by decide) (by decide) hs.2.2.1 validComp_rootFiles.2.2.1 (by decide) (by rw [hle32_len, hfs_max]; decide)
      · rw [ext_pathBytes_eq]
        exact mkTriple 1#32 (by decide) (by decide) (by decide : cStringOfBytes keygenSignedPreKeysSubdirBytes = "signed-pre-keys")
          vc_spk (by decide) (by simp only [List.length_append, hle32_len, hpub_len, List.Vector.toList_length, hfs_max]; decide)
      · rw [ext_pathBytes_eq]; have hl := hkyb (keygenCurveKeyPair t.toList 0).privateKey 1#32 132 388
        exact mkTriple 1#32 (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.1 vc_klr (by decide)
          (by simp only [List.length_append, hle32_len]; omega)
    · rw [kgPubLoopEntries, List.mem_flatten] at hloop
      rcases hloop with ⟨pair, hpair, hkv_p⟩; rcases List.mem_map.mp hpair with ⟨k, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv_p
      rcases hkv_p with rfl | rfl <;> dsimp only
      · exact mkTriple (BitVec.ofNat 32 (k + 1)) (by decide) (by decide) hs.2.2.2.2.2.2.2.1 vc_opk (by decide)
          (by simp only [List.length_append, hle32_len, hpub_len, hfs_max]; decide)
      · have hl := hkyb (keygenCurveKeyPair t.toList 0).privateKey (BitVec.ofNat 32 (k + 2)) (keygenCoinsOff k + 32) (keygenCoinsOff k + 288)
        exact mkTriple (BitVec.ofNat 32 (k + 2)) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.1 vc_kot (by decide)
          (by simp only [List.length_append, hle32_len]; omega)

private theorem initFsState_pqKeygenInputsFor_entries (addr : Address) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) (q : FsPath) :
    (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries q =
      if q = ["coins"] then some (.file t.toList) else if q = [] ∨ q ∈ keygenDirPaths then some .dir else none := by
  have hcoins : normalizePath coinsFile = ["coins"] := by decide
  change (((FsPath.nonEmptyPrefixes (normalizePath coinsFile)).dropLast.foldl
    (fun acc pref => acc.setEntry pref (some .dir)) (dirsFold partyDirs {})).setFile
      coinsFile (some (.file t.toList))).entries q = _
  rw [show (FsPath.nonEmptyPrefixes (normalizePath coinsFile)).dropLast = [] by rw [hcoins]; rfl, List.foldl_nil]
  dsimp only [FsState.setFile]
  rw [FsTreeWf.state_entries_setEntry (FsTreeWf.dirsFold FsTreeWf.base partyDirs) (normalizePath coinsFile) q (some (.file t.toList)), hcoins]
  by_cases hqc : q = ["coins"]
  · subst hqc; simp
  · simp only [hqc, ↓reduceIte]; exact dirsFold_partyDirs_kg q

private theorem revLookup_none_of_forall_ne {l : List (String × List (BitVec 8))} {q : FsPath}
    (h : ∀ f ∈ l, normalizePath f.1 ≠ q) : revLookup l q = none := by
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, bs⟩; dsimp only [revLookup]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]; simp [h (p, bs) (List.mem_cons_self ..)]

private theorem revLookup_append_comm {l1 l2 : List (String × List (BitVec 8))} (q : FsPath)
    (hdisj : ∀ a ∈ l1, ∀ b ∈ l2, normalizePath a.1 ≠ normalizePath b.1) :
    revLookup (l1 ++ l2) q = revLookup (l2 ++ l1) q := by
  rw [revLookup_append, revLookup_append]
  cases h1 : revLookup l1 q with
  | none => cases revLookup l2 q <;> rfl
  | some v1 =>
    have hm1 : ∃ a ∈ l1, normalizePath a.1 = q := by
      by_contra hno; push Not at hno; rw [revLookup_none_of_forall_ne hno] at h1; cases h1
    rcases hm1 with ⟨a, ha, rfl⟩
    rw [revLookup_none_of_forall_ne fun b hb heq => hdisj a ha b hb heq.symm]; rfl

private theorem revLookup_interleave_eq {α : Type} (xs : List α)
    (f g : α → String × List (BitVec 8)) (q : FsPath)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, normalizePath (f x).1 ≠ normalizePath (g y).1) :
    revLookup ((xs.map fun x => [f x, g x]).flatten) q = revLookup (xs.map f ++ xs.map g) q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
    rw [show f x :: g x :: (rest.map fun a => [f a, g a]).flatten =
          ([f x] ++ [g x]) ++ (rest.map fun a => [f a, g a]).flatten from rfl,
        revLookup_append, ih fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
        revLookup_append, revLookup_append,
        show f x :: (rest.map f ++ g x :: rest.map g) = [f x] ++ (rest.map f ++ ([g x] ++ rest.map g)) from rfl,
        revLookup_append, revLookup_append, revLookup_append]
    have hcomm : (revLookup [g x] q).or (revLookup (rest.map f) q) =
        (revLookup (rest.map f) q).or (revLookup [g x] q) := by
      simpa only [revLookup_append] using revLookup_append_comm (l1 := rest.map f) (l2 := [g x]) q (by
        intro a ha b hb; rcases List.mem_map.mp ha with ⟨y, hy, rfl⟩; rw [List.mem_singleton] at hb; subst hb
        exact hdisj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..))
    simp only [Option.or_assoc]
    rw [← Option.or_assoc (o₁ := revLookup (rest.map f) q) (o₂ := revLookup [g x] q), ← hcomm, Option.or_assoc]

private theorem keygenStoresFinal_commit_and_fsView (P : Party) (addr : Address) (haddr : ValidCliAddress addr)
    (n : Nat) (hn : n ≤ 100) (t : List.Vector (BitVec 8) (keygenTapeLen n))
    (fs0 : FsState) (hstd0 : StdFsTree fs0.tree)
    (hfs_ent : fs0.entries = (initFsState (cliProcessInputs (pqKeygenInputsFor addr n t))).entries) :
    let kgSt := keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList
    let (st, pub) := pqKeygenModel realPEParams realXeddsaSignVec P n t
    CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree kgSt ∧
    fsView { fs0 with tree := commitStoresTree fs0.tree kgSt } =
      filesOf (encodeKeygenOutFor realPEParams addr st pub t.toList) := by
  intro kgSt; dsimp only
  let st := (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
  let pub := (pqKeygenModel realPEParams realXeddsaSignVec P n t).2
  have hkg := keygenStoresPrefix_eq (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) t.toList n hn
  obtain ⟨htot, h0, h1, h2, h3, h4, h5, h6, h7⟩ := keygenStoresFinal_all_entries_ok_for addr haddr n hn t
  have hdirs0 : ∀ d ∈ keygenDirPaths, fs0.tree.entries d = some .dir := fun d hd => by
    change fs0.entries d = some .dir; rw [hfs_ent, initFsState_pqKeygenInputsFor_entries]
    simp [show d ≠ ["coins"] from fun heq => (by decide : ["coins"] ∉ keygenDirPaths) (heq ▸ hd), hd]
  have hndir0 : ∀ q, IsKeygenFilePath q → fs0.tree.entries q ≠ some .dir := fun q hq => by
    change fs0.entries q ≠ some .dir; rw [hfs_ent, initFsState_pqKeygenInputsFor_entries]; by_cases hqc : q = ["coins"] <;> simp [hqc, hq.1, hq.2]
  obtain ⟨cv0, ok0, st0, _, dr0, nd0, fe0⟩ := commitDirChanges_keygen_ok _ fs0.tree hstd0 h0 hdirs0 hndir0
  obtain ⟨cv1, ok1, st1, _, dr1, nd1, fe1⟩ := commitDirChanges_keygen_ok _ _ st0 h1 dr0 nd0
  obtain ⟨cv2, ok2, st2, _, dr2, nd2, fe2⟩ := commitDirChanges_keygen_ok _ _ st1 h2 dr1 nd1
  obtain ⟨cv3, ok3, st3, _, dr3, nd3, fe3⟩ := commitDirChanges_keygen_ok _ _ st2 h3 dr2 nd2
  obtain ⟨cv4, ok4, st4, _, dr4, nd4, fe4⟩ := commitDirChanges_keygen_ok _ _ st3 h4 dr3 nd3
  obtain ⟨cv5, ok5, st5, _, dr5, nd5, fe5⟩ := commitDirChanges_keygen_ok _ _ st4 h5 dr4 nd4
  obtain ⟨cv6, ok6, st6, _, dr6, nd6, fe6⟩ := commitDirChanges_keygen_ok _ _ st5 h6 dr5 nd5
  obtain ⟨cv7, ok7, _, _, _, _, fe7⟩ := commitDirChanges_keygen_ok _ _ st6 h7 dr6 nd6
  refine ⟨⟨htot, cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7⟩, ?_⟩
  have hcoins_ok : KeygenFilesOk [(coinsFile, t.toList)] := fun f hf => by
    rw [List.mem_singleton] at hf; subst hf; dsimp only
    exact ⟨⟨by decide, by decide⟩, fun _ hp => by rw [(by decide : (FsPath.nonEmptyPrefixes (normalizePath coinsFile)).dropLast = [])] at hp; nomatch hp⟩
  have hst_ok : KeygenFilesOk (storesChangesToFiles kgSt) :=
    keygenFilesOk_append (keygenFilesOk_append (keygenFilesOk_append (keygenFilesOk_append
      (keygenFilesOk_append (keygenFilesOk_append (keygenFilesOk_append ok0 ok1) ok2) ok3) ok4) ok5) ok6) ok7
  have hs := cStringOfBytes_static; have hpriv0 := keygenCurveKeyPair_priv t.toList 0; have hpriv36 := keygenCurveKeyPair_priv t.toList 36
  have hown_eq : dirChangesToFiles [] kgSt.identityOwn =
      [(addressFile, textBytes addr.text),
       (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf realPEParams.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
       (registrationIdFile, le32 st.me.regId)] := by
    change dirChangesToFiles [] (keygenStoresPrefix _ _ _ n).identityOwn = _; rw [hkg]
    simp only [dirChangesToFiles, keygenStoresAfterPrelude, List.map_cons, List.map_nil, dirEffectivePath, List.isEmpty_nil, ↓reduceIte, st, pqKeygenModel]
    rw [(by decide : cStringOfBytes keygenAddressFileBytes = addressFile), addressTextBytes_validCliAddress haddr, textBytes_validCliAddress haddr, hs.2.1, hs.2.2.1, hpriv0]; rfl
  have hsigned_eq : dirChangesToFiles signedPreKeysDirBytes kgSt.signed =
      st.signed.map fun (i, k) => (signedPreKeyFile i, signedRecordBytes realPEParams.C i k) := by
    change dirChangesToFiles _ (keygenStoresPrefix _ _ _ n).signed = _; rw [hkg]
    simp only [dirChangesToFiles, keygenStoresAfterPrelude, List.map_cons, List.map_nil, dirEffectivePath,
      (by decide : signedPreKeysDirBytes.isEmpty = false), Bool.false_eq_true, ↓reduceIte, ext_pathBytes_eq,
      st, pqKeygenModel, signedRecordBytes, signedPreKeyFile]
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hpriv0, hpriv36]; rfl
  have hklr_eq : dirChangesToFiles lastResortKyberDirBytes kgSt.kyberLastResort =
      (st.kyberLastResort.map fun (i, k, seen) => (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
        if seen.isEmpty then [] else [(CryptoVerification.SignalSession.baseKeysFile i, CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten := by
    change dirChangesToFiles _ (keygenStoresPrefix _ _ _ n).kyberLastResort = _; rw [hkg]
    simp only [dirChangesToFiles, keygenStoresAfterPrelude, List.map_cons, List.map_nil, dirEffectivePath,
      (by decide : lastResortKyberDirBytes.isEmpty = false), Bool.false_eq_true, ↓reduceIte, ext_pathBytes_eq,
      List.isEmpty_nil, List.flatten_cons, List.flatten_nil, List.append_nil, st, pqKeygenModel,
      kyberRecordBytes, lastResortKyberPreKeyFile, keygenKyberRecord, keygenKyberPair]
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hpriv0]; rfl
  have hopk_eq : dirChangesToFiles oneTimePreKeysDirBytes kgSt.oneTime =
      st.oneTime.map fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes realPEParams.C i sk | none => []) := by
    change dirChangesToFiles _ (keygenStoresPrefix _ _ _ n).oneTime = _; rw [hkg]
    dsimp only [dirChangesToFiles, kgOpkEntries, st, pqKeygenModel]; simp only [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_apply, dirEffectivePath, oneTimePreKeyFile, oneTimeRecordBytes]
    simp only [(by decide : oneTimePreKeysDirBytes.isEmpty = false), Bool.false_eq_true, ↓reduceIte]
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, keygenCurveKeyPair_priv]; rfl
  have hkot_eq : dirChangesToFiles oneTimeKyberDirBytes kgSt.kyberOneTime =
      st.kyberOneTime.map fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => []) := by
    change dirChangesToFiles _ (keygenStoresPrefix _ _ _ n).kyberOneTime = _; rw [hkg]
    dsimp only [dirChangesToFiles, kgKotEntries, st, pqKeygenModel]; simp only [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_apply, dirEffectivePath, oneTimeKyberPreKeyFile, kyberRecordBytes, keygenKyberRecord, keygenKyberPair]
    simp only [(by decide : oneTimeKyberDirBytes.isEmpty = false), Bool.false_eq_true, ↓reduceIte]
    rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hpriv0]; rfl
  have hpub_pre_eq : dirChangesToFiles pubDirBytes
      (keygenStoresAfterPrelude (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) t.toList).pubDir =
      [(publicIdentityKeyFile, pub.identityKey), (publicRegistrationIdFile, le32 pub.regId),
       (publicSignedPreKeyFile pub.signedPreKey.1, le32 pub.signedPreKey.1 ++ pub.signedPreKey.2.1 ++ pub.signedPreKey.2.2),
       (publicLastResortKyberPreKeyFile pub.lastResort.1, le32 pub.lastResort.1 ++ pub.lastResort.2.1 ++ pub.lastResort.2.2)] := by
    simp only [dirChangesToFiles, keygenStoresAfterPrelude, List.map_cons, List.map_nil, dirEffectivePath,
      (by decide : pubDirBytes.isEmpty = false), Bool.false_eq_true, ↓reduceIte, ext_pathBytes_eq, pub, pqKeygenModel,
      publicIdentityKeyFile, publicRegistrationIdFile, publicSignedPreKeyFile, publicLastResortKyberPreKeyFile,
      keygenKyberRecord, keygenKyberPair]
    rw [cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, cStringOfBytes_pathBytes,
        cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
        (by decide : cStringOfBytes keygenPubIdentityKeyFileBytes = "identity-key"),
        (by decide : cStringOfBytes keygenSignedPreKeysSubdirBytes = "signed-pre-keys"),
        cStringOfBytes_decimalBytes, hpriv0]; rfl
  let fPubOpk : Nat → String × List (BitVec 8) := fun k =>
    let opkId := BitVec.ofNat 32 (k + 1)
    (publicOneTimePreKeyFile opkId, le32 opkId ++ (keygenCurveKeyPair t.toList (keygenCoinsOff k)).publicKey.serialize)
  let fPubKot : Nat → String × List (BitVec 8) := fun k =>
    let off := keygenCoinsOff k; let kotId := BitVec.ofNat 32 (k + 2)
    let kotRec := keygenKyberRecord (keygenCurveKeyPair t.toList 0).privateKey t.toList kotId (off + 32) (off + 288)
    (publicOneTimeKyberPreKeyFile kotId, le32 kotId ++ kotRec.publicKey ++ kotRec.signature)
  have hpub_loop_eq : dirChangesToFiles pubDirBytes (kgPubLoopEntries (keygenCurveKeyPair t.toList 0).privateKey t.toList n) =
      ((List.range n).map fun k => [fPubOpk k, fPubKot k]).flatten := by
    unfold dirChangesToFiles kgPubLoopEntries; rw [List.map_flatten, List.map_map]; congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, List.map_cons, List.map_nil, dirEffectivePath,
      (by decide : pubDirBytes.isEmpty = false), Bool.false_eq_true, ↓reduceIte,
      fPubOpk, fPubKot, publicOneTimePreKeyFile, publicOneTimeKyberPreKeyFile]
    rw [cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, cStringOfBytes_pathBytes, cStringOfBytes_pathBytes,
        hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
        cStringOfBytes_decimalBytes, cStringOfBytes_decimalBytes]; rfl
  have hpub_opk_rhs : pub.oneTime.map (fun (id, pk) => (publicOneTimePreKeyFile id, le32 id ++ pk)) = (List.range n).map fPubOpk := by
    dsimp only [pub, pqKeygenModel, fPubOpk]; simp only [List.map_map]; exact List.map_congr_left fun _ _ => rfl
  have hpub_kot_rhs : pub.kyberOneTime.map (fun (id, pk, sig) => (publicOneTimeKyberPreKeyFile id, le32 id ++ pk ++ sig)) = (List.range n).map fPubKot := by
    dsimp only [pub, pqKeygenModel, fPubKot, keygenKyberRecord, keygenKyberPair]; simp only [List.map_map]
    refine List.map_congr_left fun _ _ => ?_; dsimp only [Function.comp_apply]; rw [hpriv0]; rfl
  have hpub_split : dirChangesToFiles pubDirBytes kgSt.pubDir =
      dirChangesToFiles pubDirBytes (keygenStoresAfterPrelude (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) t.toList).pubDir ++
      dirChangesToFiles pubDirBytes (kgPubLoopEntries (keygenCurveKeyPair t.toList 0).privateKey t.toList n) := by
    change dirChangesToFiles _ (keygenStoresPrefix _ _ _ n).pubDir = _; rw [hkg]; exact List.map_append
  have hst_empty : st.peerId = none ∧ st.session = none := ⟨rfl, rfl⟩
  have hkg_empty : kgSt.identityPeers = [] ∧ kgSt.sessions = [] := by
    change (keygenStoresPrefix _ _ _ n).identityPeers = [] ∧ (keygenStoresPrefix _ _ _ n).sessions = []
    rw [hkg]; exact ⟨rfl, rfl⟩
  have hnil_d : ∀ b, dirChangesToFiles b [] = [] := fun _ => rfl
  have hrhs_ok : KeygenFilesOk (encodeKeygenOutFor realPEParams addr st pub t.toList) := fun f hf => by
    refine (keygenFilesOk_append hcoins_ok hst_ok) f ?_
    unfold encodeKeygenOutFor encodeDirForNoEmptyBaseKeys encodePublicDir at hf; rw [hst_empty.1, hst_empty.2] at hf
    unfold storesChangesToFiles
    rw [hkg_empty.1, hkg_empty.2, hown_eq, hsigned_eq, hopk_eq, hkot_eq, hklr_eq, hpub_split, hpub_pre_eq, hpub_loop_eq]
    simp only [hnil_d, List.append_nil, List.mem_append] at hf ⊢
    rcases hf with ((hc | (((((ho | hsgn) | hopk) | hkot) | hklr))) | ((hpp | hpopk) | hpkot))
    · exact Or.inl hc
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ho)))))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hsgn)))))
    · exact Or.inr (Or.inl (Or.inr hopk))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hkot))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr hklr)))
    · exact Or.inr (Or.inr (Or.inl hpp))
    · rw [hpub_opk_rhs] at hpopk; rcases List.mem_map.mp hpopk with ⟨k, hk, rfl⟩
      exact Or.inr (Or.inr (Or.inr (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, by simp⟩)))
    · rw [hpub_kot_rhs] at hpkot; rcases List.mem_map.mp hpkot with ⟨k, hk, rfl⟩
      exact Or.inr (Or.inr (Or.inr (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, by simp⟩)))
  have hrev_eq : ∀ q : FsPath,
      revLookup ([(coinsFile, t.toList)] ++ storesChangesToFiles kgSt) q =
        revLookup (encodeKeygenOutFor realPEParams addr st pub t.toList) q := fun q => by
    unfold encodeKeygenOutFor encodeDirForNoEmptyBaseKeys encodePublicDir storesChangesToFiles
    rw [hst_empty.1, hst_empty.2, hkg_empty.1, hkg_empty.2]; simp only [hnil_d, List.append_nil]
    rw [hown_eq, hsigned_eq, hopk_eq, hkot_eq, hklr_eq, hpub_split, hpub_pre_eq, hpub_loop_eq, hpub_opk_rhs, hpub_kot_rhs]
    have hpriv : revLookup ((st.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
        (st.kyberLastResort.map fun (i, k, seen) => (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
          if seen.isEmpty then [] else [(CryptoVerification.SignalSession.baseKeysFile i, CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten) ++
        st.oneTime.map (fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes realPEParams.C i sk | none => []))) q =
        revLookup (st.oneTime.map (fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes realPEParams.C i sk | none => [])) ++
        (st.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
        (st.kyberLastResort.map fun (i, k, seen) => (lastResortKyberPreKeyFile i, kyberRecordBytes i k) ::
          if seen.isEmpty then [] else [(CryptoVerification.SignalSession.baseKeysFile i, CryptoVerification.SignalSession.baseKeysBytes seen)]).flatten)) q :=
      revLookup_append_comm q fun a ha b hb heq => by
        rcases List.mem_map.mp hb with ⟨⟨idO, _⟩, _, rfl⟩
        have hnb := normalizePath_pair validComp_storeDirs.2.2.2.1 (validComp_toString_u32 idO)
        change normalizePath ("one-time-pre-keys" ++ "/" ++ toString idO.toNat) = _ at hnb
        rcases List.mem_append.mp ha with hka | hlr
        · rcases List.mem_map.mp hka with ⟨⟨idK, _⟩, _, rfl⟩
          have hna := normalizePath_pair validComp_storeDirs.2.2.2.2.1 (validComp_toString_u32 idK)
          change normalizePath ("one-time-kyber-pre-keys" ++ "/" ++ toString idK.toNat) = _ at hna
          dsimp only at heq; rw [show oneTimeKyberPreKeyFile idK = "one-time-kyber-pre-keys" ++ "/" ++ toString idK.toNat from rfl,
            show oneTimePreKeyFile idO = "one-time-pre-keys" ++ "/" ++ toString idO.toNat from rfl, hna, hnb] at heq; simp at heq
        · rw [List.mem_flatten] at hlr; rcases hlr with ⟨chunk, hchunk, hf_c⟩
          rcases List.mem_map.mp hchunk with ⟨⟨idK, kK, seen⟩, hmem_klr, rfl⟩
          have hseen : seen = [] := by dsimp only [st, pqKeygenModel] at hmem_klr; rw [List.mem_singleton] at hmem_klr; exact congrArg (·.2.2) hmem_klr
          subst hseen; simp only [List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hf_c; subst hf_c
          have hna := normalizePath_pair validComp_storeDirs.2.2.2.2.2.1 (validComp_toString_u32 idK)
          change normalizePath ("last-resort-kyber-pre-keys" ++ "/" ++ toString idK.toNat) = _ at hna
          dsimp only at heq; rw [show lastResortKyberPreKeyFile idK = "last-resort-kyber-pre-keys" ++ "/" ++ toString idK.toNat from rfl,
            show oneTimePreKeyFile idO = "one-time-pre-keys" ++ "/" ++ toString idO.toNat from rfl, hna, hnb] at heq; simp at heq
    have hpub : revLookup (((List.range n).map fun k => [fPubOpk k, fPubKot k]).flatten) q =
        revLookup ((List.range n).map fPubOpk ++ (List.range n).map fPubKot) q :=
      revLookup_interleave_eq (List.range n) fPubOpk fPubKot q fun x _ y _ heq => by
        have hpub_vc : ValidComp "public" := ⟨by decide, by decide, by decide, by decide, by decide⟩
        have h1 := normalizePath_triple hpub_vc validComp_storeDirs.2.2.2.1 (validComp_toString_u32 (BitVec.ofNat 32 (x + 1)))
        have h2 := normalizePath_triple hpub_vc validComp_storeDirs.2.2.2.2.1 (validComp_toString_u32 (BitVec.ofNat 32 (y + 2)))
        dsimp only [fPubOpk, fPubKot, publicOneTimePreKeyFile, publicOneTimeKyberPreKeyFile] at heq
        rw [show "public/one-time-pre-keys/" ++ toString (BitVec.ofNat 32 (x + 1)).toNat = "public" ++ "/" ++ "one-time-pre-keys" ++ "/" ++ toString (BitVec.ofNat 32 (x + 1)).toNat from rfl,
            show "public/one-time-kyber-pre-keys/" ++ toString (BitVec.ofNat 32 (y + 2)).toNat = "public" ++ "/" ++ "one-time-kyber-pre-keys" ++ "/" ++ toString (BitVec.ofNat 32 (y + 2)).toNat from rfl,
            h1, h2] at heq; simp at heq
    have hreasm : ∀ {a b c d e f g h i j : List (String × List (BitVec 8))},
        revLookup ((e ++ f) ++ d) q = revLookup (d ++ (e ++ f)) q → revLookup h q = revLookup (i ++ j) q →
        revLookup (a ++ ((((((b ++ c) ++ e) ++ f) ++ d) ++ (g ++ h)))) q =
          revLookup ((a ++ ((((b ++ c) ++ d) ++ e) ++ f)) ++ ((g ++ i) ++ j)) q := by
      intro a b c d e f g h i j hp1 hp2
      simp only [revLookup_append, Option.or_assoc] at hp1 hp2 ⊢
      rw [hp2, Option.or_assoc]; congr 1; congr 1; congr 1
      rw [← Option.or_assoc (o₁ := revLookup f q) (o₂ := revLookup e q),
          ← Option.or_assoc (o₁ := revLookup d q) (o₂ := (revLookup f q).or (revLookup e q)), hp1]
      simp only [Option.or_assoc]
    exact hreasm hpriv hpub
  funext p; rw [filesOf_eq_of_keygenFilesOk hrhs_ok p]; unfold fsView
  by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
  · simp [hstd]
  · simp only [hstd, ↓reduceIte]
    show fileOfEntry (if (normalizePath p).isEmpty then some .dir else (commitStoresTree fs0.tree kgSt).entries (normalizePath p)) = _
    cases hemp : (normalizePath p).isEmpty with
    | true => rw [List.isEmpty_iff.mp hemp]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; unfold commitStoresTree
      rw [fe7, fe6, fe5, fe4, fe3, fe2, fe1, fe0]
      have hfoe0 : ∀ q : FsPath, fileOfEntry (fs0.tree.entries q) =
          if isKeygenFilePathB q then revLookup [(coinsFile, t.toList)] q else none := fun q => by
        change fileOfEntry (fs0.entries q) = _
        rw [hfs_ent, initFsState_pqKeygenInputsFor_entries]; by_cases hqc : q = ["coins"]
        · subst hqc; have hrc : revLookup [(coinsFile, t.toList)] ["coins"] = some t.toList := by
            dsimp only [revLookup]; rw [(by decide : normalizePath coinsFile = ["coins"])]; simp
          simp [(by decide : isKeygenFilePathB ["coins"] = true), hrc, fileOfEntry]
        · by_cases hkb : isKeygenFilePathB q = true
          · have hq := (isKeygenFilePathB_iff q).mp hkb
            have hrc : revLookup [(coinsFile, t.toList)] q = none := by
              dsimp only [revLookup]; rw [(by decide : normalizePath coinsFile = ["coins"])]; simp [Ne.symm hqc]
            simp [hqc, hq.1, hq.2, hkb, hrc, fileOfEntry]
          · simp only [Bool.not_eq_true] at hkb; simp only [hqc, ↓reduceIte, hkb, Bool.false_eq_true]; split <;> rfl
      rw [hfoe0]; by_cases hfq : isKeygenFilePathB (normalizePath p) = true
      · simp only [hfq, ↓reduceIte]
        have hlhs := hrev_eq (normalizePath p); unfold storesChangesToFiles at hlhs
        simp only [revLookup_append, Option.or_assoc] at hlhs ⊢; exact hlhs
      · simp only [Bool.not_eq_true] at hfq; simp [hfq]

/-- `0-sorry` assembly of address-parametric `CliSpecPqxdhKeygenForOrExcusedAbort` from `C18`
adequacy and `C19` pure filesystem bridges. -/
theorem cli_bridge_keygen_for_ok {elf : ElfImage}
    (hexec : ∀ (addr : Address) (n : Nat), ValidCliAddress addr → n ≤ 100 →
      ∀ t : List.Vector (BitVec 8) (keygenTapeLen n),
        let inp := pqKeygenInputsFor addr n t
        let fs0 := initFsState (cliProcessInputs inp)
        let tree' :=
          commitStoresTree fs0.tree
            (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
        CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
          (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList) →
        OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) inp
          (· = .exited 0 [] (fsView { fs0 with tree := tree' }))) :
    CliSpecPqxdhKeygenForOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) realPEParams := by
  intro P addr n haddr hn t
  obtain ⟨hcv, hfs⟩ := keygenStoresFinal_commit_and_fsView P addr haddr n hn t _
    (StdFsTree.initFsState _) rfl
  rcases hexec addr n haddr hn t hcv with ⟨o, ho, hpost⟩ | hexc
  · refine Or.inl ⟨o, ho, ?_⟩; rw [hpost]; unfold pqKeygenExpectedOutcomeFor; exact congrArg (CryptoVerification.SignalSession.Outcome.exited 0 []) hfs
  · exact Or.inr hexc

/-- `0-sorry` assembly of `InputsEquivRaw`-lifted address-parametric `keygen` correctness from
`C18` adequacy and `C19` pure filesystem bridges. -/
theorem cli_bridge_keygen_for_inputsEquiv_ok {elf : ElfImage}
    (hexec : ∀ (addr : Address) (n : Nat), ValidCliAddress addr → n ≤ 100 →
      ∀ (t : List.Vector (BitVec 8) (keygenTapeLen n)) (i : Inputs),
        InputsEquivRaw i (pqKeygenInputsFor addr n t) →
        FilesVisibleRaw i.files →
        (∀ f ∈ i.files, LoadableFile f) →
        let fs0 := initFsState (cliProcessInputs i)
        let tree' :=
          commitStoresTree fs0.tree
            (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList)
        CommitStoresValidBounded KEYGEN_MAX_COMMIT_ENTRIES fs0.tree
          (keygenStoresFinal (bytesOfString addr.name) (BitVec.ofNat 8 addr.device) n t.toList) →
        OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i
          (· = .exited 0 [] (fsView { fs0 with tree := tree' }))) :
    ∀ (P : Party) (addr : Address) (n : Nat),
      ValidCliAddress addr → n ≤ 100 →
      ∀ (t : List.Vector (BitVec 8) (keygenTapeLen n)) (i : Inputs),
        InputsEquivRaw i (pqKeygenInputsFor addr n t) →
        FilesVisibleRaw i.files →
        (∀ f ∈ i.files, LoadableFile f) →
        OutcomeOrExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i
          (· = pqKeygenExpectedOutcomeFor realPEParams P addr n t) := by
  intro P addr n haddr hn t i heq hvis hload
  have hvis_pq : FilesVisibleRaw (pqKeygenInputsFor addr n t).files := by
    intro f hf
    simp only [pqKeygenInputsFor, List.mem_singleton] at hf; subst hf; dsimp only
    exact ⟨by decide, by decide⟩
  have hfs_ent := initFsState_entries_eq_of_inputsEquiv_of_visible heq hvis hvis_pq
  obtain ⟨hcv, hfs⟩ := keygenStoresFinal_commit_and_fsView P addr haddr n hn t _
    (StdFsTree.initFsState _) hfs_ent
  rcases hexec addr n haddr hn t i heq hvis hload hcv with ⟨o, ho, hpost⟩ | hexc
  · refine Or.inl ⟨o, ho, ?_⟩; rw [hpost]; unfold pqKeygenExpectedOutcomeFor
    exact congrArg (CryptoVerification.SignalSession.Outcome.exited 0 []) hfs
  · exact Or.inr hexc

/-- Directory read-equivalence framing (`CliSpecDirReadEquiv`) for `cliRun elf`, specialized from
the address-parametric Plan-3 `CliExtendedForTwins` contract (`C19`). -/
theorem dirReadEquiv_cliRun {elf : ElfImage} (h : CliExtendedForTwins elf)
    (X : UnreachedPqxdhPrimitives) :
    CliSpecDirReadEquiv (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams := by
  intro st hdom
  have hp := validAddressPair_partyAddress
  have hdomF := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b t i₂ i₁ hs_none hfs hargv hstdin hfeq
    obtain ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
    have hi : pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B) st
        ((publicBundleOf b).files bundleDir) t = pqInitInputs realPEParams st b t :=
      pqInitInputsFor_partyAddress realPEParams st b t
    simpa only [hi, pqInitModelFor_eq, pqxdhExpectedOutcomeFor_partyAddress] using
      h.initFilesFor X hp st ((publicBundleOf b).files bundleDir) b t i₂ hdomF hs_none
        (bundleFilesFlat_publicBundle b) hcap hparse
        ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
  · intro m r i₂ i₁ hm_lt hfs hargv hstdin hfeq
    have hi := pqSendInputsFor_partyAddress realPEParams st m r
    simpa only [hi, pqSendModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress] using
      h.sendFor hp st hdomF m r i₂ hm_lt ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
  · intro c rc i₂ i₁ hc_lt hfs hargv hstdin hfeq
    have hi := pqRecvInputsFor_partyAddress realPEParams st (wireWhisper :: c) rc
    simpa only [hi, pqRecvWhisperModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress] using
      h.recvWhisperFor hp st hdomF c rc i₂ hc_lt ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
  · intro m rc i₂ i₁ hin hm_all hfs hargv hstdin hfeq
    have hblt := canonical_bytes_length_le m hin
    have hi := pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: m.bytes) rc
    obtain ⟨hcan_err, hcan_ok⟩ := pksmParse_canonical_bytes m (by omega)
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with e | inner
    · have hmod_e : pqRecvPrekeyModel X realPEParams st m rc = some none := by unfold pqRecvPrekeyModel; rw [htf]
      simpa only [hi, hmod_e, pqxdhExpectedOutcome, observe, Option.map_some, Option.map_none] using
        h.pksmParseNoneFor hp st hdomF m.bytes rc i₂ hblt (hcan_err e htf)
          ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
    · obtain ⟨pm, hparse, hpk, _⟩ := hcan_ok inner htf
      simpa only [hi, pqRecvPrekeyModelFor_partyAddress, pqxdhExpectedOutcomeFor_partyAddress] using
        h.validMatchFor X hp st hdomF m.bytes pm m rc i₂ hblt hparse hpk hin hm_all
          ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
  · intro c rc i₂ i₁ hc_lt hn2 hn3 hfs hargv hstdin hfeq
    have hi := pqRecvInputsFor_partyAddress realPEParams st c rc
    simpa only [hi] using h.recvOtherFor hp st hdomF c rc i₂ hc_lt hn2 hn3
      ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
  · intro body rc i₂ i₁ hblt hrej hfs hargv hstdin hfeq
    have hi := pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: body) rc
    rcases hrej with hnone | ⟨pm, hparse, huntyped, hnm⟩
    · simpa only [hi] using h.pksmParseNoneFor hp st hdomF body rc i₂ hblt hnone
        ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
    · simpa only [hi] using h.untypedRejectFor hp st hdomF body pm rc i₂ hblt hparse huntyped
        (fun x g hs => not_sessMatchesPm_of_not_pqSessionMatchesPm hparse (hnm x g hs))
        ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩
  · intro x g hs m rc i₂ i₁ hin hnm hfs hargv hstdin hfeq
    have hblt := canonical_bytes_length_le m hin
    have hi := pqRecvInputsFor_partyAddress realPEParams st (wirePrekey :: m.bytes) rc
    obtain ⟨hcan_err, hcan_ok⟩ := pksmParse_canonical_bytes m (by omega)
    rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with e | inner
    · have hmod_e : pqRecvPrekeyModel X realPEParams { st with session := none } m rc = some none := by unfold pqRecvPrekeyModel; rw [htf]
      rcases h.pksmParseNoneFor hp st hdomF m.bytes rc i₂ hblt (hcan_err e htf)
          ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩ with ⟨o₂, ho₂, hpost⟩ | hexc
      · refine Or.inl ⟨o₂, ho₂, ?_⟩; rw [hi] at hpost
        by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
        · simp only [hgt, ↓reduceIte] at hpost ⊢; exact hpost
        · simp only [hgt, ↓reduceIte] at hpost ⊢
          exact ⟨.exited 1 [] (filesOf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc).files),
            by rw [hmod_e]; unfold OutcomeMatchesModelExceptPath pqxdhExpectedOutcome observe; rfl, hpost⟩
      · exact Or.inr hexc
    · obtain ⟨pm, hparse, hpk, _⟩ := hcan_ok inner htf
      rcases h.validOverFor X hp st hdomF x g hs m.bytes pm m rc i₂ hblt hparse hpk hin hnm
          ⟨hfs, by rw [hi]; exact hargv.symm, by rw [hi]; exact hstdin.symm, by rw [hi]; exact hfeq⟩ with ⟨o₂, ho₂, ⟨o₁, hmatch, hdir⟩⟩ | hexc
      · refine Or.inl ⟨o₂, ho₂, ?_⟩; rw [hi] at hdir
        rw [hi, addrOfParty_partyAddress, pqRecvPrekeyModelFor_partyAddress, outcomeMatchesModelExceptPathFor_partyAddress] at hmatch
        by_cases hgt : (wirePrekey :: m.bytes).length > stdinCapBytes
        · simp only [hgt, ↓reduceIte] at hmatch ⊢; exact hmatch ▸ hdir
        · simp only [hgt, ↓reduceIte] at hmatch ⊢; exact ⟨o₁, hmatch.1, hdir⟩
      · exact Or.inr hexc

end LibsignalBinary.Proofs.Cli.MainBridge
