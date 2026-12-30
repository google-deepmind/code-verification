/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalPqxdh.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.RecordCodecs.RoundTrip
import LibsignalBinary.Proofs.Runtime.Utf8Core
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopSend
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-! # CLI Stores Evaluators/Commits, `CliProtocolFullLawsFor`, Wire Bounds, Canonical PKSM, & SPQR Totality (`Cli.MainBridge5`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge5

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open AtomSep (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32 toBEBytes)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519PubFromSecretRef x25519Pubkey)
open CryptoGames.Ratchet (clampScalar keyToBytesVec32)
open CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey KeyPair MessageType Mut OutgoingTripleRatchet PrivateKey
  ProtoSignalMessage PublicKey RatchetState SessionState ShaCompress SignalMessage
  SignalProtocolError TripleRatchet currentVersion djbType initializeRecipientSession liftE
  macLength maxReceiverChains preKyberVersion rootCreateChain versionByte zoom
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (bytesField uint32Field)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeKey decodeKey_encodeKey decodeKey_length decodeLoop decodeVarint_length
  emptyProtoSignalMessage encodeBytesField encodeKey encodeVarint encodeVarintAux
  encodeVarint_ne_nil mergeBytes mergeBytes_encode mergeField mergeUint32 mergeUint32_encode
  protoSignalCodec skip_length
)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
  PreKeyRecord SignedPreKeyRecord KyberPreKeyRecord encodeProto3BytesField
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Bytes Direction EpochSecret KEY_GENERATION_SEED_SIZE MlKem SHARED_SECRET_SIZE
  States bytesToVector? encaps1 expectEncodeBytes generate hkdfToVecUnchecked hkdfToVec_of_le
  liftSpqrPanic messageKeyToSalt? sckaKeyInfoPrefix send sendAfterStates sendPanicsB
  sendPanicsPureB spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi spqrV1 toSpqrModel u64ToBeBytes
)
open CryptoVerification.SpqrV1Sync.InSync (St)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk chainOk_congr)
open CryptoVerification.SpqrV1Sync.TopSync (
  PartyTop chainCur chainCur_send_key epoch_sub_one_le_chainCur send_facts send_topBytes topBytes top_send
)
open CryptoVerification.SpqrV1Sync.SendTotal (
  BOk EncWF Encaps1Total st_bCodec st_encNew st_encNext tsnd_send_addEpoch
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (mlkem768Incremental_encaps1Total)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyMessageFields RecordExtras ResponderPreKeySecrets
  UnreachedPqxdhPrimitives acceptInput djbKey encStateUnderExtras encodeRecordUnderExtras
  keyPairOf kyberKey lenField modelPrims msgField ofU8 pqxdhSpqrSession responderRecordExtras toU8
)
open CryptoVerification.SignalSession (
  Address Cmd PqKyberKey PqParty realCrypto realPqxdhPrims realPEParams
  stdioPaths partyDirs bundleDir fileCapBytes cliProcessInputs fsView
  addressFile identityKeyPairFile registrationIdFile coinsFile identityFile sessionFile
  signedPreKeyFile oneTimePreKeyFile oneTimeKyberPreKeyFile lastResortKyberPreKeyFile baseKeysFile
  textBytes le32 signedRecordBytes oneTimeRecordBytes kyberRecordBytes baseKeysBytes
  markKyberUsed removeOpk filesOf
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  decodeProto decodeProtoLoop emptyProto kyberOk kyberPayloadOf mergeProtoField pksmParse
)
open LibsignalBinary.Proofs.Runtime.Defs (utf8Validate utf8ValidateAux)
open LibsignalBinary.Proofs.Runtime.Utf8Core (utf8ValidateAux_step_ascii)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight TopStateTightW TopWitness sendAfterStates_err_of_sendKey_err sendKey_err_of_ge topStateTightW_length_le
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (SenderChainClamped)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes StoresState)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  baseKeysSuffixBytes lastResortKyberDirBytes hasChunk37
  evalPeerIdentity evalGetIdentityKeyPair evalGetLocalRegId evalLoadSession
  evalGetSignedPreKey evalGetPreKey evalGetKyberPreKey evalMarkKyberUsed
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (bytesToVector?_eq_some_of_length)
open LibsignalBinary.Proofs.Cli.MainExecDefs (CommitStoresValid commitStoresTree)
open LibsignalBinary.Proofs.Cli.MainRunDefs (resolveOwnAddress?)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw SessMatchesPm noMatchRecordBytes pkToE? pkVecTag? pqSessionOf)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidCliAddress ValidAddressPair addrOfParty pqxdhSessionParamsFor ReachablePqxdhSessionFor
  encodeDirFor pqInputsFor PqxdhPartyInSpecDomainFor serializedAddressesFor
  validCliAddress_text_ascii cStringOfBytes_validCliName cStringOfBytes_validCliAddress utf8_validCliName
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  ext_pathBytes_eq cStringOfBytes_decimalBytes cStringOfBytes_pathBytes cStringOfBytes_static
  normalizePath_pair validComp_toString_u32 validComp_baseKeys_u32 validComp_storeDirs
  revLookup revLookup_append isFileQueryPathB filesOf_eq_of_flat
  storesChangesToFiles StoresCommitBounded commitStoresValid_and_fsView
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  u32_toString_inj validCliAddress_of_pair validComp_validCliName_mb validComp_validCliAddressText_mb
  addressTextBytes_validCliAddress parseCliAddress_validCliAddress
  validStoreKey_validCliName validStoreKey_validCliAddr validStoreKey_decimal_u32 validStoreKey_baseKeys_u32
  normalizePath_encodeDir_paths normalizePath_encodeDirFor_paths
  flatTwoTierFiles_encodeDirFor flatTwoTierFiles_pqInputsFor
  revLookup_eq_none_of_forall revLookup_sec_root revLookup_sec_ne revLookup_map_nodup revLookup_klr_nodup
  baseKeysBytes_length reachPqFor_topStateTight reachPqFor_encodeRecordX_length_le_1209331
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  SessionDataBounded dirGetOpt_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
)

/-! ## 1. `StoresDefs` ↔ `ExtDepsStoresLayout` Alignment & Pure `Stores` Evaluators -/

private theorem ext_dirEffectivePath_eq (d n : List (BitVec 8)) :
    ExtDepsStoresLayout.dirEffectivePath d n = StoresDefs.dirEffectivePath d n := by
  unfold ExtDepsStoresLayout.dirEffectivePath StoresDefs.dirEffectivePath; rw [ext_pathBytes_eq]

theorem ext_dirValidRead_nil (tree : FsTree) (d n : List (BitVec 8)) :
    ExtDepsStoresLayout.DirValidRead tree d [] n = StoresDefs.DirValidRead tree d [] n := by
  unfold ExtDepsStoresLayout.DirValidRead StoresDefs.DirValidRead ExtDepsStoresLayout.dirLookup StoresDefs.dirLookup
  dsimp only; rw [ext_dirEffectivePath_eq]
  cases tree.entries (normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath d n))) with
  | none => rfl
  | some e => cases e <;> rfl

theorem ext_dirGetOpt_nil (entries : FsPath → Option FsEntry) (d n : List (BitVec 8)) :
    ExtDepsStoresLayout.dirGetOpt entries d [] n = StoresDefs.dirGetOpt entries d [] n := by
  unfold ExtDepsStoresLayout.dirGetOpt StoresDefs.dirGetOpt ExtDepsStoresLayout.dirLookup StoresDefs.dirLookup
  rw [ext_dirEffectivePath_eq]; cases entries (normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath d n))) <;> rfl

private theorem ext_spkDecodeSteps_eq :
    ∀ (fuel : Nat) (rec : SignedPreKeyRecordStructure) (bs : List (BitVec 8)),
      ExtDepsStoresLayout.spkDecodeSteps fuel rec bs = StoresDefs.spkDecodeSteps fuel rec bs
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | fuel + 1, rec, b :: rest => by
    unfold ExtDepsStoresLayout.spkDecodeSteps StoresDefs.spkDecodeSteps
    rcases decodeKey (b :: rest) with _ | ⟨⟨tag, wt⟩, r1⟩
    · rfl
    · dsimp only; cases SignedPreKeyRecordStructure.mergeField rec tag wt r1 with
      | none => rfl | some rn => exact congrArg (1 + ·) (ext_spkDecodeSteps_eq fuel rn.1 rn.2)

theorem ext_spkFileBounded_nil (entries : FsPath → Option FsEntry) (d n : List (BitVec 8)) :
    ExtDepsStoresLayout.SpkFileBounded entries d [] n ↔ StoresDefs.SpkFileBounded entries d [] n := by
  unfold ExtDepsStoresLayout.SpkFileBounded StoresDefs.SpkFileBounded; simp only [ext_dirGetOpt_nil, ext_spkDecodeSteps_eq]

private theorem proto3Bytes2_ne_nil {bs : List (BitVec 8)} (h : bs ≠ []) : encodeProto3BytesField 2 bs ≠ [] := by
  unfold encodeProto3BytesField; simp only [h, ↓reduceIte]; unfold encodeBytesField; dsimp only
  rw [show encodeKey 2 .lengthDelimited = [18#8] from rfl]; simp

private theorem spkEncode_ne_nil {m : SignedPreKeyRecordStructure} (hpub : m.publicKey ≠ []) : m.encode ≠ [] := fun he =>
  proto3Bytes2_ne_nil hpub (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2

private theorem preKeyEncode_ne_nil {m : PreKeyRecordStructure} (hpub : m.publicKey ≠ []) : m.encode ≠ [] := fun he =>
  proto3Bytes2_ne_nil hpub (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).2

private theorem hasChunk37_baseKeysBytes (seen : List (BitVec 32 × List.Vector (BitVec 8) 32))
    (sid : BitVec 32) (bk : List.Vector (BitVec 8) 32) :
    hasChunk37 (baseKeysBytes seen) (le32 sid ++ djbKey bk) = decide ((sid, bk) ∈ seen) := by
  have hbeq {s1 s2 : BitVec 32} {b1 b2 : List.Vector (BitVec 8) 32} :
      (le32 s1 ++ djbKey b1 == le32 s2 ++ djbKey b2) = decide ((s1, b1) = (s2, b2)) := by
    by_cases h : (s1, b1) = (s2, b2)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne]; intro he
      obtain ⟨hs, hb⟩ := List.append_inj he (rfl : (le32 s1).length = (le32 s2).length)
      have hr (x : BitVec 32) : Spec.readU32LE (le32 x) = some x := congrArg some (AtomSep.Pure.word32OfBytesLE_leBytes32 x)
      have hsp := congrArg Spec.readU32LE hs; rw [hr, hr, Option.some.injEq] at hsp
      unfold djbKey at hb; injection hb with _ htl; exact h (Prod.ext hsp (Subtype.ext htl))
  induction seen with
  | nil => unfold baseKeysBytes hasChunk37; simp
  | cons sb rest ih =>
    rcases sb with ⟨s, b⟩
    have h37 : (le32 s ++ djbKey b).length = 37 := by rw [List.length_append, show (le32 s).length = 4 from rfl]; unfold djbKey; rw [List.length_cons, List.Vector.toList_length]
    change hasChunk37 ((le32 s ++ djbKey b) ++ baseKeysBytes rest) _ = _; conv_lhs => unfold hasChunk37
    cases hcons : (le32 s ++ djbKey b) ++ baseKeysBytes rest with
    | nil => exact absurd hcons (by unfold le32; simp)
    | cons hd tl =>
      dsimp only; have hge : ¬ ((hd :: tl).length < 37) := by rw [← hcons, List.length_append, h37]; omega
      simp only [hge, ↓reduceDIte]; rw [← hcons, List.take_left' h37, List.drop_left' h37, hbeq, ih]
      by_cases heq : (sid, bk) = (s, b)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · simp [heq, Ne.symm heq]

private theorem utf8ValidateAux_ascii : ∀ (bs : List (BitVec 8)) (idx : Nat), (∀ b ∈ bs, b.toNat < 0x80) → utf8ValidateAux idx bs = none
  | [], _, _ => by unfold utf8ValidateAux; rfl
  | b :: rest, idx, h => by rw [utf8ValidateAux_step_ascii (h b (List.mem_cons_self ..))]; exact utf8ValidateAux_ascii rest (idx + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem storesEval_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let entries := (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
    let myAddr := addrOfParty aA aB st.party
    let peerAddr := addrOfParty aA aB st.party.other
    resolveOwnAddress? entries [] = some (bytesOfString myAddr.name, BitVec.ofNat 8 myAddr.device) ∧
    evalGetIdentityKeyPair entries [] = some (⟨(keyPairOf W.C st.me.idPriv).publicKey⟩, (keyPairOf W.C st.me.idPriv).privateKey) ∧
    evalGetLocalRegId entries [] = some st.me.regId ∧
    evalPeerIdentity entries [] (bytesOfString peerAddr.name) = some st.peerId ∧
    (∀ id : BitVec 32, evalGetSignedPreKey entries [] id = (List.lookup id st.signed).map fun k => ⟨id, djbKey (keyPairOf W.C k.priv).publicKey.bytes, k.priv.toList, k.sig.toList, k.timestamp⟩) ∧
    (∀ id : BitVec 32, evalGetPreKey entries [] id = match List.lookup id st.oneTime with | some (some sk) => some ⟨⟨id, djbKey (keyPairOf W.C sk).publicKey.bytes, sk.toList⟩⟩ | _ => none) ∧
    (∀ id : BitVec 32, evalGetKyberPreKey entries [] [] id =
      (match List.lookup id st.kyberOneTime with | some (some k) => some k | _ => Option.map Prod.fst (List.lookup id st.kyberLastResort)).map fun (k : PqKyberKey) =>
        ⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩) := by
  dsimp only
  have hd := dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f
  have hdec_ik : ∀ k : IdentityKey, decodeIdentityKey k.serialize = .ok k := CryptoVerification.RecordCodecs.decodeIdentityKey_serialize
  have hdjb_lt (v : List.Vector (BitVec 8) 32) : (djbKey v).length < 2 ^ 64 := by unfold djbKey; rw [List.length_cons, List.Vector.toList_length]; decide
  have hkyb_lt (v : List.Vector (BitVec 8) 1568) : (kyberKey v).length < 2 ^ 64 := by unfold kyberKey; rw [List.length_cons, List.Vector.toList_length]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold resolveOwnAddress?; rw [hd.1]; dsimp only; have hme := validCliAddress_of_pair hpair st.party
    have hasc : ∀ b ∈ bytesOfString (addrOfParty aA aB st.party).text, b.toNat < 0x80 := fun b hb => by
      rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩; have := (validCliAddress_text_ascii hme c hc).2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact this
    unfold utf8Validate; rw [utf8ValidateAux_ascii _ 0 hasc, parseCliAddress_validCliAddress hme]
  · unfold evalGetIdentityKeyPair ExtDepsStoresLayout.tryFromIdentityKeyPair
    rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.idKeyPairFileBytes = StoresDefs.idKeyPairFileBytes from rfl, hd.2.1]; dsimp only
    rw [IdentityKeyPairStructure.decode_encode ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩ (hdjb_lt _)
      (by show st.me.idPriv.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)]
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [show djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes = (⟨(keyPairOf W.C st.me.idPriv).publicKey⟩ : IdentityKey).serialize from rfl, hdec_ik]; dsimp only
    unfold ExtDepsStoresLayout.deserializePrivateKey; have hl : st.me.idPriv.toList.length = 32 := List.Vector.toList_length _
    simp only [hl, ↓reduceDIte, Except.toOption]; rw [show (⟨st.me.idPriv.toList, hl⟩ : List.Vector (BitVec 8) 32) = st.me.idPriv from Subtype.ext rfl]; rfl
  · unfold evalGetLocalRegId; rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.regIdFileBytes = StoresDefs.regIdFileBytes from rfl, hd.2.2.1]
    exact congrArg some (AtomSep.Pure.word32OfBytesLE_leBytes32 st.me.regId)
  · unfold evalPeerIdentity; rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.identitiesDirBytes = StoresDefs.identitiesDirBytes from rfl, hd.2.2.2.1]
    cases st.peerId with | none => rfl | some k =>
      dsimp only; cases hk : k.serialize with | nil => exact absurd hk (by unfold IdentityKey.serialize PublicKey.serialize; simp) | cons _ _ => dsimp only; rw [← hk, hdec_ik k]; rfl
  · intro id; unfold evalGetSignedPreKey; rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.signedPreKeysDirBytes = StoresDefs.signedPreKeysDirBytes from rfl, hd.2.2.2.2.2.1 id]
    cases List.lookup id st.signed with | none => rfl | some k =>
      dsimp only; cases hs : signedRecordBytes W.C id k with
      | nil => exact absurd hs (spkEncode_ne_nil (by unfold djbKey; simp))
      | cons _ _ => dsimp only; rw [← hs]; unfold signedRecordBytes SignedPreKeyRecord.deserialize
                    rw [SignedPreKeyRecordStructure.decode_encode _ (hdjb_lt _) (by show k.priv.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide) (by show k.sig.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)]; rfl
  · intro id; unfold evalGetPreKey; rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.oneTimePreKeysDirBytes = StoresDefs.oneTimePreKeysDirBytes from rfl, hd.2.2.2.2.2.2.1 id]
    rcases List.lookup id st.oneTime with _ | _ | sk
    · rfl
    · rfl
    · dsimp only; cases hs : oneTimeRecordBytes W.C id sk with
      | nil => exact absurd hs (preKeyEncode_ne_nil (by unfold djbKey; simp))
      | cons _ _ => dsimp only; rw [← hs]; unfold oneTimeRecordBytes PreKeyRecord.deserialize
                    rw [PreKeyRecordStructure.decode_encode _ (hdjb_lt _) (by show sk.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)]; rfl
  · intro id; unfold evalGetKyberPreKey; dsimp only; rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.oneTimeKyberDirBytes = StoresDefs.oneTimeKyberDirBytes from rfl, hd.2.2.2.2.2.2.2.1 id]
    have hdes (k : PqKyberKey) : kyberRecordBytes id k ≠ [] ∧ KyberPreKeyRecord.deserialize (kyberRecordBytes id k) = .ok ⟨⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩⟩ :=
      ⟨spkEncode_ne_nil (by unfold kyberKey; simp), by unfold kyberRecordBytes KyberPreKeyRecord.deserialize; rw [SignedPreKeyRecordStructure.decode_encode _ (hkyb_lt _) (by show (0x08#8 :: k.sec.toList).length < 2 ^ 64; rw [List.length_cons, List.Vector.toList_length]; decide) (by show k.sig.toList.length < 2 ^ 64; rw [List.Vector.toList_length]; decide)]⟩
    have hlr_eval : (match ExtDepsStoresLayout.dirGetOpt (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries lastResortKyberDirBytes [] (decimalBytes id.toNat) with
        | none | some [] => none | some bs => (KyberPreKeyRecord.deserialize bs).toOption.map (·.signedPreKey)) =
        (Option.map Prod.fst (List.lookup id st.kyberLastResort)).map fun (k : PqKyberKey) => ⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩ := by
      rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.lastResortKyberDirBytes = StoresDefs.lastResortKyberDirBytes from rfl, hd.2.2.2.2.2.2.2.2.1 id]
      rcases List.lookup id st.kyberLastResort with _ | ⟨klr, _⟩
      · rfl
      · dsimp only; obtain ⟨hne, hok⟩ := hdes klr; cases hs : kyberRecordBytes id klr with | nil => exact absurd hs hne | cons _ _ => dsimp only; rw [← hs, hok]; rfl
    rcases List.lookup id st.kyberOneTime with _ | _ | k
    · exact hlr_eval
    · exact hlr_eval
    · dsimp only; obtain ⟨hne, hok⟩ := hdes k; cases hs : kyberRecordBytes id k with | nil => exact absurd hs hne | cons _ _ => dsimp only; rw [← hs, hok]; rfl

theorem evalMarkKyberUsed_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) (m : PreKeyMessageFields)
    (hhas_kpk : (match List.lookup m.kpkId st.kyberOneTime with | some (some k) => some k | _ => Option.map Prod.fst (List.lookup m.kpkId st.kyberLastResort)).isSome = true) :
    let entries := (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
    let res := evalMarkKyberUsed entries [] [] m.kpkId m.spkId ⟨m.baseKey⟩
    match markKyberUsed st m with
    | none => res.1 = false
    | some _ => res.1 = true ∧
      ((∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧ res.2 = ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
       ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧ 37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
          res.2 = ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes, baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))]))) := by
  dsimp only
  have hd := dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f
  set entries := (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
  by_cases hhas_ot : ∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k)
  · rcases hhas_ot with ⟨k, hkot⟩
    have hmk : (markKyberUsed st m).isSome = true := by unfold markKyberUsed; rw [hkot]; rfl
    have hres : evalMarkKyberUsed entries [] [] m.kpkId m.spkId ⟨m.baseKey⟩ = (true, [(decimalBytes m.kpkId.toNat, [])], []) := by
      unfold evalMarkKyberUsed; dsimp only; rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.oneTimeKyberDirBytes = StoresDefs.oneTimeKyberDirBytes from rfl, hd.2.2.2.2.2.2.2.1 m.kpkId, hkot]; dsimp only
      cases hs : kyberRecordBytes m.kpkId k with | nil => exact absurd hs (spkEncode_ne_nil (by unfold kyberKey; simp)) | cons _ _ => rfl
    cases hm : markKyberUsed st m with | none => rw [hm] at hmk; cases hmk | some _ => rw [hres]; exact ⟨rfl, Or.inl ⟨k, hkot, rfl⟩⟩
  · have hnot : ∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k) := fun k hk => hhas_ot ⟨k, hk⟩
    have hd_ot : ExtDepsStoresLayout.dirGetOpt entries ExtDepsStoresLayout.oneTimeKyberDirBytes [] (decimalBytes m.kpkId.toNat) = some [] := by
      rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.oneTimeKyberDirBytes = StoresDefs.oneTimeKyberDirBytes from rfl, hd.2.2.2.2.2.2.2.1 m.kpkId]
      rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | k <;> [rfl; rfl; exact absurd hlk (hnot k)]
    have hlr_ex : ∃ klr seen, List.lookup m.kpkId st.kyberLastResort = some (klr, seen) := by
      rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | k
      · rw [hlk] at hhas_kpk; rcases hlr : List.lookup m.kpkId st.kyberLastResort with _ | ⟨klr, seen⟩ <;> [simp [hlr] at hhas_kpk; exact ⟨klr, seen, rfl⟩]
      · rw [hlk] at hhas_kpk; rcases hlr : List.lookup m.kpkId st.kyberLastResort with _ | ⟨klr, seen⟩ <;> [simp [hlr] at hhas_kpk; exact ⟨klr, seen, rfl⟩]
      · exact absurd hlk (hnot k)
    rcases hlr_ex with ⟨klr, seen, hlr⟩
    have hmk_eq : markKyberUsed st m = if 37 * seen.length > fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen then none
        else some { st with kyberLastResort := st.kyberLastResort.map fun (i, k, s) => if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s) } := by
      unfold markKyberUsed; rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | k <;> [rw [hlr]; rw [hlr]; exact absurd hlk (hnot k)]
    rw [hmk_eq]; unfold evalMarkKyberUsed; dsimp only; rw [hd_ot]; dsimp only
    rw [ext_dirGetOpt_nil, show ExtDepsStoresLayout.lastResortKyberDirBytes = StoresDefs.lastResortKyberDirBytes from rfl,
        show ExtDepsStoresLayout.baseKeysSuffixBytes = StoresDefs.baseKeysSuffixBytes from rfl, hd.2.2.2.2.2.2.2.2.2 m.kpkId, hlr]; dsimp only
    by_cases hcap : 37 * seen.length ≤ fileCapBytes
    · have hgt : ¬ (37 * seen.length > fileCapBytes) := by omega
      have hmod : ((baseKeysBytes seen).length % 37 != 0) = false := by rw [baseKeysBytes_length]; simp
      have hused : leBytes32 m.spkId ++ (⟨m.baseKey⟩ : PublicKey).serialize = le32 m.spkId ++ djbKey m.baseKey := rfl
      simp only [hcap, ↓reduceIte, hgt, false_or, hmod, Bool.false_eq_true, hused, hasChunk37_baseKeysBytes]
      by_cases hmem : (m.spkId, m.baseKey) ∈ seen
      · simp [hmem]
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [show baseKeysBytes seen ++ (le32 m.spkId ++ djbKey m.baseKey) = baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]) by unfold baseKeysBytes; rw [List.map_append, List.flatten_append]; simp]
        exact ⟨trivial, Or.inr ⟨hnot, klr, seen, rfl, hcap, hmem, rfl⟩⟩
    · simp [hcap, show 37 * seen.length > fileCapBytes by omega]

/-! ## 2. Store Commits (`commit_peer_session_fsView_for`, `commit_prekey_recv_fsView_for`) & `noMatchRecordBytes` -/

private theorem norm_store_paths_for {peer : Address} (hpeer : ValidCliAddress peer) (id : BitVec 32) :
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.identitiesDirBytes (bytesOfString peer.name))) = ["identities", peer.name] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.sessionsDirBytes (addressTextBytes (bytesOfString peer.name) (BitVec.ofNat 8 peer.device)))) = ["sessions", peer.text] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.oneTimePreKeysDirBytes (decimalBytes id.toNat))) = ["one-time-pre-keys", toString id.toNat] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.oneTimeKyberDirBytes (decimalBytes id.toNat))) = ["one-time-kyber-pre-keys", toString id.toNat] ∧
    normalizePath (cStringOfBytes (StoresDefs.dirEffectivePath StoresDefs.lastResortKyberDirBytes (decimalBytes id.toNat ++ baseKeysSuffixBytes))) = ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  have hs := cStringOfBytes_static; obtain ⟨vd_id, vd_se, _, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  exact ⟨
    by show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _; rw [cStringOfBytes_pathBytes, hs.2.2.2.2.1, cStringOfBytes_validCliName hpeer]; exact normalizePath_pair vd_id (validComp_validCliName_mb hpeer),
    by show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _; rw [addressTextBytes_validCliAddress hpeer, cStringOfBytes_pathBytes, hs.2.2.2.2.2.1, cStringOfBytes_validCliAddress hpeer]; exact normalizePath_pair vd_se (validComp_validCliAddressText_mb hpeer),
    by show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _; rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]; exact normalizePath_pair vd_op (validComp_toString_u32 id),
    by show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _; rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes]; exact normalizePath_pair vd_ko (validComp_toString_u32 id),
    by show normalizePath (cStringOfBytes (ParseDefs.pathBytes _ _)) = _; rw [cStringOfBytes_pathBytes, hs.2.2.2.2.2.2.2.2.2.1, MainBridge1.cStringOfBytes_append, cStringOfBytes_decimalBytes, show baseKeysSuffixBytes = StoresDefs.baseKeysSuffixBytes from rfl, hs.2.2.2.2.2.2.2.2.2.2.2.1]; exact normalizePath_pair vd_kl (validComp_baseKeys_u32 id)⟩

private def encSignedList (W : PEParams) (xs : List (BitVec 32 × CryptoVerification.SignalSession.PqSignedKey)) := xs.map fun x => (signedPreKeyFile x.1, signedRecordBytes W.C x.1 x.2)
private def encOtList (W : PEParams) (xs : List (BitVec 32 × Option (List.Vector (BitVec 8) 32))) := xs.map fun x => (oneTimePreKeyFile x.1, x.2.elim [] (oneTimeRecordBytes W.C x.1))
private def encKotList (xs : List (BitVec 32 × Option PqKyberKey)) := xs.map fun x => (oneTimeKyberPreKeyFile x.1, x.2.elim [] (kyberRecordBytes x.1))
private def encKlrList (xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32))) :=
  (xs.map fun x => [(lastResortKyberPreKeyFile x.1, kyberRecordBytes x.1 x.2.1), (baseKeysFile x.1, baseKeysBytes x.2.2)]).flatten

private theorem encodeDirFor_eq_lists (W : PEParams) (aA aB : Address) (st : PqParty) :
    encodeDirFor W aA aB st =
      [(addressFile, textBytes (addrOfParty aA aB st.party).text),
       (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
       (registrationIdFile, le32 st.me.regId)] ++
      (match st.peerId with | some k => [(identityFile (addrOfParty aA aB st.party.other).name, k.serialize)] | none => []) ++
      (match st.session with | some (x, g) => [(sessionFile (addrOfParty aA aB st.party.other), encodeRecordUnderExtras (fun _ => x) g)] | none => []) ++
      encSignedList W st.signed ++ encOtList W st.oneTime ++ encKotList st.kyberOneTime ++ encKlrList st.kyberLastResort := by
  unfold encodeDirFor encSignedList encOtList encKotList encKlrList; dsimp only
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_) rfl <;> (congr 1; funext ⟨_, k⟩; cases k <;> rfl)

private theorem exists_mem_of_revLookup_some :
    ∀ {l : List (String × List (BitVec 8))} {q : FsPath} {v : List (BitVec 8)}, revLookup l q = some v → ∃ f ∈ l, normalizePath f.1 = q
  | [], _, _, h => by cases h
  | f :: rest, q, v, h => by
    unfold revLookup at h; cases hr : revLookup rest q with
    | some _ => obtain ⟨g, hg, hq⟩ := exists_mem_of_revLookup_some hr; exact ⟨g, List.mem_cons_of_mem _ hg, hq⟩
    | none => rw [hr] at h; dsimp only at h; split at h <;> [exact ⟨f, List.mem_cons_self .., ‹_›⟩; cases h]

private theorem sec_klr (xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32))) :
    ∀ f ∈ encKlrList xs, ∃ s, normalizePath f.1 = ["last-resort-kyber-pre-keys", s] := fun f hf => by
  rcases List.mem_flatten.mp hf with ⟨subL, hsubL, hfin⟩; rcases List.mem_map.mp hsubL with ⟨⟨i, _, _⟩, -, rfl⟩
  have hpi := normalizePath_encodeDir_paths .A i
  rcases List.mem_cons.mp hfin with rfl | hfin2
  · exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.1⟩
  · rw [List.mem_singleton] at hfin2; subst hfin2; exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.2⟩

private theorem commit_stores_core_for {pi : ProcessInputs}
    {W : PEParams} {aA aB : Address} {st st_mid : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins : List (BitVec 8)}
    {cOt cLr cOpk : List (List (BitVec 8) × List (BitVec 8))}
    {idA : IdentityKey} {x' : RecordExtras} {g' : GhostState (List (BitVec 8))} {serBs : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hdirs : pi.dirs = partyDirs ++ (match cmd with | .init _ dir => [dir] | _ => []))
    (hfiles : pi.files = encodeDirFor W aA aB st ++ extra ++ [(coinsFile, coins)])
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE)
    (hmid_hdr : st_mid.party = st.party ∧ st_mid.me = st.me ∧ st_mid.signed = st.signed)
    (hkot_bnd : cOt.length ≤ 1 ∧ ∀ kv ∈ cOt, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hklr_bnd : cLr.length ≤ 1 ∧ ∀ kv ∈ cLr, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hopk_bnd : cOpk.length ≤ 1 ∧ ∀ kv ∈ cOpk, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE)
    (hkot_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt, ∃ sub, normalizePath f.1 = ["one-time-kyber-pre-keys", sub])
    (hklr_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr, ∃ sub, normalizePath f.1 = ["last-resort-kyber-pre-keys", sub])
    (hopk_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk, ∃ sub, normalizePath f.1 = ["one-time-pre-keys", sub])
    (hopk_rev : ∀ q, revLookup (encOtList W st_mid.oneTime) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk) q).or (revLookup (encOtList W st.oneTime) q))
    (hkyb_rev : ∀ q, revLookup (encKotList st_mid.kyberOneTime ++ encKlrList st_mid.kyberLastResort) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt ++ MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr) q).or
        (revLookup (encKotList st.kyberOneTime ++ encKlrList st.kyberLastResort) q)) :
    let peerAddr := addrOfParty aA aB st.party.other
    let stStores : StoresState :=
      { identityOwn := [], signed := [], pubDir := [], identityPeers := [(bytesOfString peerAddr.name, idA.publicKey.serialize)],
        kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk, sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
    let st_new : PqParty := { st_mid with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).tree stStores ∧
    fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } (sessionFile peerAddr) = some serBs ∧
    (∀ q, normalizePath q ≠ normalizePath (sessionFile peerAddr) →
      fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } q = filesOf (pi.files ++ encodeDirFor W aA aB st_new) q) ∧
    (serBs = encodeRecordUnderExtras (fun _ => x') g' →
      fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } = filesOf (pi.files ++ encodeDirFor W aA aB st_new)) := by
  dsimp only; set peerAddr := addrOfParty aA aB st.party.other
  set stStores : StoresState :=
    { identityOwn := [], signed := [], pubDir := [], identityPeers := [(bytesOfString peerAddr.name, idA.publicKey.serialize)],
      kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk, sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
  set st_new : PqParty := { st_mid with peerId := some idA, session := some (x', g') }
  have hpeer : ValidCliAddress peerAddr := validCliAddress_of_pair hpair st.party.other
  have hflat : MainBridge1.FlatTwoTierFiles pi.files := by rw [hfiles]; exact flatTwoTierFiles_pqInputsFor W hpair st cmd hextra_f coins []
  have hbnd : StoresCommitBounded stStores := ⟨rfl, rfl, rfl,
    by unfold MainExecDefs.totalStoresEntries; dsimp only [stStores]; have := hkot_bnd.1; have := hklr_bnd.1; have := hopk_bnd.1; simp only [List.length_singleton, List.length_nil]; omega,
    fun kv hkv => by rw [List.mem_singleton] at hkv; subst hkv; exact ⟨validStoreKey_validCliName hpeer, by unfold PublicKey.serialize FS_SAFE_MAX_FILESIZE; simp⟩,
    hkot_bnd.2, hklr_bnd.2, hopk_bnd.2,
    fun kv hkv => by rw [List.mem_singleton] at hkv; subst hkv; exact ⟨validStoreKey_validCliAddr hpeer, hser_len⟩⟩
  obtain ⟨hcv, _, hflat_ch, hfs⟩ := commitStoresValid_and_fsView hdirs hextra_d hflat hbnd
  have hflat_rhs := MainBridge1.flatTwoTierFiles_append hflat (flatTwoTierFiles_encodeDirFor W hpair st_new)
  have hflat_lhs := MainBridge1.flatTwoTierFiles_append hflat hflat_ch
  obtain ⟨hn_id, hn_se, _, _, _⟩ := norm_store_paths_for hpeer 0#32
  have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
  have hsec_sg : ∀ xs, ∀ f ∈ encSignedList W xs, ∃ s, normalizePath f.1 = ["signed-pre-keys", s] := fun _ f hf => by
    rcases List.mem_map.mp hf with ⟨⟨i, _⟩, -, rfl⟩; exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.1⟩
  have hsec_op : ∀ xs, ∀ f ∈ encOtList W xs, ∃ s, normalizePath f.1 = ["one-time-pre-keys", s] := fun _ f hf => by
    rcases List.mem_map.mp hf with ⟨⟨i, _⟩, -, rfl⟩; exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.1⟩
  have hsec_ko : ∀ xs, ∀ f ∈ encKotList xs, ∃ s, normalizePath f.1 = ["one-time-kyber-pre-keys", s] := fun _ f hf => by
    rcases List.mem_map.mp hf with ⟨⟨i, _⟩, -, rfl⟩; exact ⟨_, (normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.2.1⟩
  have hch_sec : ∀ f ∈ storesChangesToFiles stStores, ∃ sec ∈ ["identities", "sessions", "one-time-pre-keys", "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"], ∃ sub, normalizePath f.1 = [sec, sub] := fun f hf => by
    unfold storesChangesToFiles at hf; dsimp only [stStores] at hf
    simp only [MainBridge1.dirChangesToFiles, List.map_nil, List.nil_append, List.append_nil, List.mem_append] at hf
    rcases hf with (((hf1 | hf2) | hf3) | hf4) | hf5
    · simp at hf1; subst hf1; exact ⟨"identities", by decide, _, hn_id⟩
    · obtain ⟨sub, h⟩ := hkot_sec f hf2; exact ⟨"one-time-kyber-pre-keys", by decide, sub, h⟩
    · obtain ⟨sub, h⟩ := hklr_sec f hf3; exact ⟨"last-resort-kyber-pre-keys", by decide, sub, h⟩
    · obtain ⟨sub, h⟩ := hopk_sec f hf4; exact ⟨"one-time-pre-keys", by decide, sub, h⟩
    · simp at hf5; subst hf5; exact ⟨"sessions", by decide, _, hn_se⟩
  have hse_at : fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } (sessionFile peerAddr) = some serBs := by
    rw [hfs, filesOf_eq_of_flat hflat_lhs (sessionFile peerAddr), hp0.2.2.2.2.2.1]
    have hns : ["sessions", peerAddr.text] ∉ stdioPaths.map normalizePath := fun hm => (by decide : ∀ q ∈ stdioPaths.map normalizePath, q.head? ≠ some "sessions") _ hm rfl
    have hfq : isFileQueryPathB ["sessions", peerAddr.text] = true := (MainBridge1.isFileQueryPathB_iff _).mpr ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with h1 _; revert h1; decide⟩
    simp only [hns, ↓reduceIte, hfq, revLookup_append]; unfold storesChangesToFiles; dsimp only [stStores]
    simp [revLookup_append, MainBridge1.dirChangesToFiles, revLookup, hn_se]
  have hpointwise : ∀ p : String, (normalizePath p ≠ ["sessions", peerAddr.text] ∨ serBs = encodeRecordUnderExtras (fun _ => x') g') →
      fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } p = filesOf (pi.files ++ encodeDirFor W aA aB st_new) p := fun p hcond => by
    rw [hfs, filesOf_eq_of_flat hflat_lhs p, filesOf_eq_of_flat hflat_rhs p]
    by_cases hstd : normalizePath p ∈ stdioPaths.map normalizePath
    · simp [hstd]
    · simp only [hstd, ↓reduceIte]
      by_cases hfq : isFileQueryPathB (normalizePath p) = true
      · simp only [hfq, ↓reduceIte, revLookup_append]; set q := normalizePath p
        by_cases hq_cb : q = ["coins"] ∨ ∃ sub, q = ["bundle", sub]
        · have hc1 : revLookup (storesChangesToFiles stStores) q = none := revLookup_eq_none_of_forall fun f hf => by
            obtain ⟨sec, hsec, _, hfn⟩ := hch_sec f hf; rw [hfn]; rcases hq_cb with hqc | ⟨_, hqb⟩
            · rw [hqc]; simp
            · rw [hqb]; intro he; injection he with h1 _; subst h1; revert hsec; decide
          have hc2 : revLookup (encodeDirFor W aA aB st_new) q = none := by
            rw [encodeDirFor_eq_lists]; dsimp only [st_new]; rw [hmid_hdr.1]; repeat rw [revLookup_append]
            rcases hq_cb with hqc | ⟨_, hqb⟩
            · rw [hqc, revLookup_sec_root (sec_klr _), revLookup_sec_root (hsec_ko _), revLookup_sec_root (hsec_op _), revLookup_sec_root (hsec_sg _)]
              simp [revLookup, peerAddr, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1]
            · rw [hqb, revLookup_sec_ne "bundle" (sec_klr _) (by decide), revLookup_sec_ne "bundle" (hsec_ko _) (by decide),
                  revLookup_sec_ne "bundle" (hsec_op _) (by decide), revLookup_sec_ne "bundle" (hsec_sg _) (by decide)]
              simp [revLookup, peerAddr, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1]
          rw [hc1, hc2]
        · have hinp_rev : revLookup pi.files q = revLookup (encodeDirFor W aA aB st) q := by
            rw [hfiles]
            have hco : revLookup [(coinsFile, coins)] q = none := revLookup_eq_none_of_forall fun f hf => by rw [List.mem_singleton] at hf; subst hf; rw [hp0.2.2.2.1]; exact fun he => hq_cb (Or.inl he.symm)
            have hex : revLookup extra q = none := revLookup_eq_none_of_forall fun f hf => by obtain ⟨sub, hfn⟩ := (hextra_f f hf).1; rw [hfn]; exact fun he => hq_cb (Or.inr ⟨sub, he.symm⟩)
            rw [revLookup_append, revLookup_append, hco, hex, Option.none_or, Option.none_or]
          rw [hinp_rev]
          suffices hsec_eq : revLookup (encodeDirFor W aA aB st_new) q = (revLookup (storesChangesToFiles stStores) q).or (revLookup (encodeDirFor W aA aB st) q) by
            rw [hsec_eq]; cases revLookup (storesChangesToFiles stStores) q <;> cases revLookup (encodeDirFor W aA aB st) q <;> rfl
          rw [encodeDirFor_eq_lists W aA aB st_new, encodeDirFor_eq_lists W aA aB st]
          unfold storesChangesToFiles; dsimp only [st_new, stStores]; rw [hmid_hdr.1, hmid_hdr.2.1, hmid_hdr.2.2]
          rw [show MainBridge1.dirChangesToFiles [] [] = [] from rfl, show MainBridge1.dirChangesToFiles StoresDefs.signedPreKeysDirBytes [] = [] from rfl,
              show MainBridge1.dirChangesToFiles MainExecDefs.pubDirBytes [] = [] from rfl, List.nil_append, List.append_nil, List.append_nil]
          have hgrp : ∀ a b c d e f g : List (String × List (BitVec 8)), a ++ b ++ c ++ d ++ e ++ f ++ g = (a ++ b ++ c ++ d ++ e) ++ (f ++ g) := by intros; simp [List.append_assoc]
          rw [hgrp, hgrp, revLookup_append (_ ++ _ ++ _ ++ _ ++ _) (_ ++ _), hkyb_rev q, revLookup_append (_ ++ _ ++ _ ++ _) _, hopk_rev q]; repeat rw [revLookup_append]
          have htail_miss (sec0 sub0 : String) (hsec0 : sec0 ∈ ["identities", "sessions"]) :
              revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt) [sec0, sub0] = none ∧
              revLookup (MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr) [sec0, sub0] = none ∧
              revLookup (encKotList st.kyberOneTime) [sec0, sub0] = none ∧ revLookup (encKlrList st.kyberLastResort) [sec0, sub0] = none ∧
              revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk) [sec0, sub0] = none ∧
              revLookup (encOtList W st.oneTime) [sec0, sub0] = none ∧ revLookup (encSignedList W st.signed) [sec0, sub0] = none :=
            ⟨revLookup_sec_ne sec0 hkot_sec (by intro h; subst h; revert hsec0; decide), revLookup_sec_ne sec0 hklr_sec (by intro h; subst h; revert hsec0; decide),
             revLookup_sec_ne sec0 (hsec_ko _) (by intro h; subst h; revert hsec0; decide), revLookup_sec_ne sec0 (sec_klr _) (by intro h; subst h; revert hsec0; decide),
             revLookup_sec_ne sec0 hopk_sec (by intro h; subst h; revert hsec0; decide), revLookup_sec_ne sec0 (hsec_op _) (by intro h; subst h; revert hsec0; decide),
             revLookup_sec_ne sec0 (hsec_sg _) (by intro h; subst h; revert hsec0; decide)⟩
          by_cases hq_se : q = ["sessions", peerAddr.text]
          · rcases hcond with hne_se | rfl
            · exact absurd hq_se hne_se
            · rw [hq_se]; obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := htail_miss "sessions" peerAddr.text (by decide)
              rw [m1, m2, m3, m4, m5, m6, m7]; simp [MainBridge1.dirChangesToFiles, revLookup, peerAddr, hn_se, hp0.2.2.2.2.2.1]
          · by_cases hq_id : q = ["identities", peerAddr.name]
            · rw [hq_id]; obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := htail_miss "identities" peerAddr.name (by decide)
              rw [m1, m2, m3, m4, m5, m6, m7]; simp [MainBridge1.dirChangesToFiles, revLookup, IdentityKey.serialize, peerAddr, hn_id, hn_se, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1]
            · have hp_n1 : revLookup [(identityFile peerAddr.name, idA.serialize)] q = none := by simp [revLookup, hp0.2.2.2.2.1, Ne.symm hq_id]
              have hp_n2 : revLookup [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x') g')] q = none := by simp [revLookup, hp0.2.2.2.2.2.1, Ne.symm hq_se]
              have hp_o1 : revLookup (match st.peerId with | some k => [(identityFile peerAddr.name, k.serialize)] | none => []) q = none := by cases st.peerId <;> simp [revLookup, hp0.2.2.2.2.1, Ne.symm hq_id]
              have hp_o2 : revLookup (match st.session with | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)] | none => []) q = none := by rcases st.session with _ | ⟨x, g⟩ <;> [rfl; simp [revLookup, hp0.2.2.2.2.2.1, Ne.symm hq_se]]
              have hch_id : revLookup (MainBridge1.dirChangesToFiles StoresDefs.identitiesDirBytes [(bytesOfString peerAddr.name, idA.publicKey.serialize)]) q = none := by simp [MainBridge1.dirChangesToFiles, revLookup, hn_id, Ne.symm hq_id]
              have hch_se : revLookup (MainBridge1.dirChangesToFiles StoresDefs.sessionsDirBytes [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)]) q = none := by simp [MainBridge1.dirChangesToFiles, revLookup, hn_se, Ne.symm hq_se]
              dsimp only [peerAddr] at hp_n1 hp_n2 hp_o1 hp_o2; rw [hp_n1, hp_n2, hp_o1, hp_o2, hch_id, hch_se]
              cases h_copk : revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk) q with
              | none => simp only [Option.none_or, Option.or_none, Option.or_assoc]
              | some _ =>
                obtain ⟨f, hf, hfq⟩ := exists_mem_of_revLookup_some h_copk; obtain ⟨sub, hsub⟩ := hopk_sec f hf
                rw [hfq.symm.trans hsub, revLookup_sec_ne "one-time-pre-keys" hklr_sec (by decide), revLookup_sec_ne "one-time-pre-keys" hkot_sec (by decide),
                    revLookup_sec_ne "one-time-pre-keys" (sec_klr _) (by decide), revLookup_sec_ne "one-time-pre-keys" (hsec_ko _) (by decide)]
                simp only [Option.none_or, Option.or_none, Option.some_or]
      · simp only [Bool.not_eq_true] at hfq; simp [hfq]
  exact ⟨hcv, hse_at, fun p hne => hpointwise p (Or.inl (by rwa [hp0.2.2.2.2.2.1] at hne)), fun hser => funext fun p => hpointwise p (Or.inr hser)⟩

theorem commit_peer_session_fsView_for {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) (idA : IdentityKey) (x' : RecordExtras) (g' : GhostState (List (BitVec 8)))
    (hrec_len : (encodeRecordUnderExtras (fun _ => x') g').length ≤ FS_SAFE_MAX_FILESIZE) :
    let inp := pqInputsFor W aA aB st cmd extra coins stdin
    let pi := cliProcessInputs inp
    let peerAddr := addrOfParty aA aB st.party.other
    let stStores : StoresState :=
      { identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [], oneTime := [], pubDir := [],
        identityPeers := [(bytesOfString peerAddr.name, idA.publicKey.serialize)],
        sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), encodeRecordUnderExtras (fun _ => x') g')] }
    let st_new : PqParty := { st with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).tree stStores ∧
    fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } = filesOf (inp.files ++ encodeDirFor W aA aB st_new) := by
  have hc := commit_stores_core_for (pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))
    (W := W) (aA := aA) (aB := aB) (st := st) (st_mid := st) (cmd := cmd) (extra := extra) (coins := coins)
    (cOt := []) (cLr := []) (cOpk := []) (idA := idA) (x' := x') (g' := g')
    hpair rfl rfl hextra_d hextra_f hrec_len ⟨rfl, rfl, rfl⟩ ⟨Nat.zero_le _, nofun⟩ ⟨Nat.zero_le _, nofun⟩
    ⟨Nat.zero_le _, nofun⟩ nofun nofun nofun (fun _ => rfl) (fun _ => rfl)
  exact ⟨hc.1, hc.2.2.2 rfl⟩

theorem varintAux_len_le : ∀ (n : Nat) (v : BitVec 64), (encodeVarintAux n v).length ≤ n
  | 0, _ => Nat.zero_le _
  | n + 1, v => by unfold encodeVarintAux; by_cases hv : v.toNat < 128 <;> [simp [hv]; (simp only [hv, ↓reduceIte, List.length_cons]; have := varintAux_len_le n (v >>> 7); omega)]

theorem noMatchRecordBytes_length_le_for {W : PEParams} {aA aB : Address} {me : LocalIdentity}
    {x x' : RecordExtras} {g₀ g g₀' g' : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hsess : g₀.session = g.session)
    (hR' : ReachablePqxdhSessionFor W aA aB me x' g₀') (hsess' : g₀'.session = g'.session) :
    (noMatchRecordBytes x g x' g').length ≤ 2418680 ∧
    (noMatchRecordBytes x g x' g').length ≤ 2 * FILE_CAP ∧
    (noMatchRecordBytes x g x' g').length ≤ FS_SAFE_MAX_FILESIZE := by
  have h1 := reachPqFor_encodeRecord_le_1209331_of_eq hR' hsess'
  have h2_full := reachPqFor_encodeRecordX_length_le_1209331 hR
  unfold noMatchRecordBytes; set s_clr : SessionState (List (BitVec 8)) := { g.session with pendingPreKey := false }
  have hclr_le : (encStateUnderExtras x s_clr).length ≤ (encStateUnderExtras x g₀.session).length := by
    dsimp only [s_clr]; rw [← hsess]; unfold encStateUnderExtras
    by_cases hp : g₀.session.pendingPreKey <;> [ (simp only [hp, ↓reduceIte, Bool.false_eq_true]; unfold msgField; simp only [List.length_append, List.length_nil]; omega); simp [hp]]
  have hfull_ge : (encStateUnderExtras x g₀.session).length ≤ (encodeRecordUnderExtras (fun _ => x) g₀).length := by
    unfold encodeRecordUnderExtras msgField lenField; dsimp only; simp only [List.length_append]; omega
  have hlen_f : (lenField 2 (encStateUnderExtras x s_clr)).length ≤ 11 + (encStateUnderExtras x s_clr).length := by
    unfold lenField encodeVarint; rw [show encodeKey 2 .lengthDelimited = [18#8] from rfl]
    have := varintAux_len_le 10 (BitVec.ofNat 64 (encStateUnderExtras x s_clr).length); simp only [List.length_append, List.length_singleton]; omega
  have htot : (encodeRecordUnderExtras (fun _ => x') g' ++ lenField 2 (encStateUnderExtras x s_clr)).length ≤ 2418680 := by rw [List.length_append]; omega
  exact ⟨htot, by unfold FILE_CAP; omega, by unfold FS_SAFE_MAX_FILESIZE; omega⟩

private theorem map_fst_upd {α : Type} (j : BitVec 32) (f : α → α) :
    ∀ xs : List (BitVec 32 × α), (xs.map fun (i, v) => if i = j then (i, f v) else (i, v)).map (·.1) = xs.map (·.1)
  | [] => rfl
  | (i, _) :: rest => by simp only [List.map_cons, map_fst_upd j f rest]; by_cases h : i = j <;> simp [h]

private theorem lookup_map_upd {α : Type} (j : BitVec 32) (f : α → α) :
    ∀ (xs : List (BitVec 32 × α)) {v₀ : α}, List.lookup j xs = some v₀ →
      List.lookup j (xs.map fun (i, v) => if i = j then (i, f v) else (i, v)) = some (f v₀)
  | [], _, h => by cases h
  | (i, v) :: rest, _, h => by
    rw [List.map_cons]; by_cases hij : j = i
    · subst hij; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h; subst h; simp
    · rw [List.lookup_cons, beq_false_of_ne hij] at h; simp only [Ne.symm hij, ↓reduceIte, List.lookup_cons, beq_false_of_ne hij]; exact lookup_map_upd j f rest h

private theorem revLookup_map_upd_ne {α : Type} (fn : BitVec 32 → String) (val : BitVec 32 → α → List (BitVec 8))
    (j : BitVec 32) (v' : α) (q : FsPath) (hq : q ≠ normalizePath (fn j)) :
    ∀ (xs : List (BitVec 32 × α)),
      revLookup ((xs.map fun (i, v) => if i = j then (i, v') else (i, v)).map fun x => (fn x.1, val x.1 x.2)) q =
      revLookup (xs.map fun x => (fn x.1, val x.1 x.2)) q
  | [] => rfl
  | (i, _) :: rest => by
    simp only [List.map_cons, revLookup, revLookup_map_upd_ne fn val j v' q hq rest]
    by_cases hij : i = j <;> [(subst hij; cases revLookup (rest.map fun x => (fn x.1, val x.1 x.2)) q <;> simp [Ne.symm hq]); simp [hij]]

private theorem revLookup_klr_upd_ne (j : BitVec 32)
    (s' : List (BitVec 32 × List.Vector (BitVec 8) 32) → List (BitVec 32 × List.Vector (BitVec 8) 32)) (q : FsPath)
    (hq : q ≠ ["last-resort-kyber-pre-keys", toString j.toNat ++ ".base-keys"]) :
    ∀ (xs : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32))),
      revLookup (encKlrList (xs.map fun (i, k, s) => if i = j then (i, k, s' s) else (i, k, s))) q = revLookup (encKlrList xs) q
  | [] => rfl
  | (i, _, _) :: rest => by
    unfold encKlrList; rw [List.map_cons, List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons]
    have ih := revLookup_klr_upd_ne j s' q hq rest; unfold encKlrList at ih
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, List.cons_append, List.nil_append, revLookup, ih]
      rw [(normalizePath_encodeDir_paths .A i).2.2.2.2.2.2.2.2.2.2]
      cases revLookup ((rest.map fun x => [(lastResortKyberPreKeyFile x.1, kyberRecordBytes x.1 x.2.1), (baseKeysFile x.1, baseKeysBytes x.2.2)]).flatten) q <;> simp only [Ne.symm hq, ↓reduceIte]
    · simp only [hij, ↓reduceIte, List.cons_append, List.nil_append, revLookup, ih]

theorem commit_prekey_recv_fsView_for {W : PEParams} {aA aB : Address} {st st1 : PqParty}
    {coins stdin : List (BitVec 8)} {m : PreKeyMessageFields}
    {cOt cLr : List (List (BitVec 8) × List (BitVec 8))}
    {idA : IdentityKey} {x' : RecordExtras} {g' : GhostState (List (BitVec 8))} {serBs : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hdom : PqxdhPartyInSpecDomainFor W aA aB st) (hmk_eq : markKyberUsed st m = some st1)
    (hkyb_ch :
      (∃ k, List.lookup m.kpkId st.kyberOneTime = some (some k) ∧ (cOt, cLr) = ([(decimalBytes m.kpkId.toNat, [])], [])) ∨
      ((∀ k, List.lookup m.kpkId st.kyberOneTime ≠ some (some k)) ∧
        ∃ k seen, List.lookup m.kpkId st.kyberLastResort = some (k, seen) ∧ 37 * seen.length ≤ fileCapBytes ∧ (m.spkId, m.baseKey) ∉ seen ∧
          (cOt, cLr) = ([], [(decimalBytes m.kpkId.toNat ++ baseKeysSuffixBytes, baseKeysBytes (seen ++ [(m.spkId, m.baseKey)]))])))
    (hopk : ∀ j, m.opkId = some j → ∃ sk, List.lookup j st.oneTime = some (some sk))
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE) :
    let peerAddr := addrOfParty aA aB st.party.other
    let inp := pqInputsFor W aA aB st (.recv peerAddr) [] coins stdin
    let pi := cliProcessInputs inp
    let cOpk := match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => []
    let stStores : StoresState :=
      { identityOwn := [], signed := [], pubDir := [],
        identityPeers := [(bytesOfString peerAddr.name, idA.publicKey.serialize)],
        kyberOneTime := cOt, kyberLastResort := cLr, oneTime := cOpk,
        sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
    let st_new : PqParty := { removeOpk st1 m with peerId := some idA, session := some (x', g') }
    CommitStoresValid (initFsState pi).tree stStores ∧
    fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } (sessionFile peerAddr) = some serBs ∧
    (∀ q, normalizePath q ≠ normalizePath (sessionFile peerAddr) →
      fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } q = filesOf (inp.files ++ encodeDirFor W aA aB st_new) q) ∧
    (serBs = encodeRecordUnderExtras (fun _ => x') g' →
      fsView { initFsState pi with tree := commitStoresTree (initFsState pi).tree stStores } = filesOf (inp.files ++ encodeDirFor W aA aB st_new)) := by
  have hpeer := validCliAddress_of_pair hpair st.party.other
  set cOpk0 : List (List (BitVec 8) × List (BitVec 8)) := match m.opkId with | some j => [(decimalBytes j.toNat, [])] | none => []
  have hlr_step (h : (match List.lookup m.kpkId st.kyberLastResort with
       | none => none
       | some (_, seen) =>
           if 37 * seen.length > fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen then none
           else some { st with kyberLastResort := st.kyberLastResort.map fun (i, k, s) => if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s) }) = some st1) :
      st1 = { st with kyberLastResort := st.kyberLastResort.map fun (i, k, s) => if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s) } := by
    rcases hlr : List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, seen⟩ <;> rw [hlr] at h
    · cases h
    · by_cases hc : 37 * seen.length > fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen <;> [simp [hc] at h; (simp only [hc, ↓reduceIte, Option.some.injEq] at h; exact h.symm)]
  have hst1_fields : st1.party = st.party ∧ st1.me = st.me ∧ st1.signed = st.signed ∧ st1.oneTime = st.oneTime := by
    unfold markKyberUsed at hmk_eq; rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | k <;> rw [hlk] at hmk_eq
    · rw [hlr_step hmk_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [hlr_step hmk_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
    · injection hmk_eq with h'; rw [← h']; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, hnk_kpk, hnl_kpk⟩ := norm_store_paths_for hpeer m.kpkId
  have hmid_hdr : (removeOpk st1 m).party = st.party ∧ (removeOpk st1 m).me = st.me ∧ (removeOpk st1 m).signed = st.signed := by
    unfold removeOpk; cases m.opkId <;> exact ⟨hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1⟩
  have hkot_bnd : cOt.length ≤ 1 ∧ ∀ kv ∈ cOt, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE := by
    rcases hkyb_ch with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, _, hp⟩ <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    · exact ⟨Nat.le_refl _, fun kv hkv => by rw [List.mem_singleton] at hkv; subst hkv; exact ⟨validStoreKey_decimal_u32 m.kpkId, Nat.zero_le _⟩⟩
    · exact ⟨Nat.zero_le _, nofun⟩
  have hklr_bnd : cLr.length ≤ 1 ∧ ∀ kv ∈ cLr, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE := by
    rcases hkyb_ch with ⟨_, _, hp⟩ | ⟨_, _, seen, _, hcap, _, hp⟩ <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    · exact ⟨Nat.zero_le _, nofun⟩
    · refine ⟨Nat.le_refl _, fun kv hkv => ?_⟩; rw [List.mem_singleton] at hkv; subst hkv; dsimp only
      rw [show baseKeysSuffixBytes = StoresDefs.baseKeysSuffixBytes from rfl]; refine ⟨validStoreKey_baseKeys_u32 m.kpkId, ?_⟩
      rw [baseKeysBytes_length, List.length_append, List.length_singleton]; unfold fileCapBytes at hcap; unfold FS_SAFE_MAX_FILESIZE; omega
  have hopk_bnd : cOpk0.length ≤ 1 ∧ ∀ kv ∈ cOpk0, MainBridge1.ValidStoreKey kv.1 ∧ kv.2.length ≤ FS_SAFE_MAX_FILESIZE := by
    dsimp only [cOpk0]; cases m.opkId with
    | none => exact ⟨Nat.zero_le _, nofun⟩
    | some j => exact ⟨Nat.le_refl _, fun kv hkv => by rw [List.mem_singleton] at hkv; subst hkv; exact ⟨validStoreKey_decimal_u32 j, Nat.zero_le _⟩⟩
  have hkot_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt, ∃ sub, normalizePath f.1 = ["one-time-kyber-pre-keys", sub] := fun f hf => by
    rcases hkyb_ch with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, _, hp⟩ <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    · simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; exact ⟨_, hnk_kpk⟩
    · simp only [MainBridge1.dirChangesToFiles, List.map_nil, List.not_mem_nil] at hf
  have hklr_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr, ∃ sub, normalizePath f.1 = ["last-resort-kyber-pre-keys", sub] := fun f hf => by
    rcases hkyb_ch with ⟨_, _, hp⟩ | ⟨_, _, _, _, _, _, hp⟩ <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    · simp only [MainBridge1.dirChangesToFiles, List.map_nil, List.not_mem_nil] at hf
    · simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; exact ⟨_, hnl_kpk⟩
  have hopk_sec : ∀ f ∈ MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk0, ∃ sub, normalizePath f.1 = ["one-time-pre-keys", sub] := fun f hf => by
    dsimp only [cOpk0] at hf; cases hm : m.opkId <;> rw [hm] at hf
    · simp only [MainBridge1.dirChangesToFiles, List.map_nil, List.not_mem_nil] at hf
    · rename_i j; simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.mem_singleton] at hf; subst hf; exact ⟨_, (norm_store_paths_for hpeer j).2.2.1⟩
  have hopk_rev : ∀ q, revLookup (encOtList W (removeOpk st1 m).oneTime) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimePreKeysDirBytes cOpk0) q).or (revLookup (encOtList W st.oneTime) q) := fun q => by
    dsimp only [cOpk0]; unfold removeOpk; cases hm_opk : m.opkId with
    | none => dsimp only; rw [hst1_fields.2.2.2]; simp only [MainBridge1.dirChangesToFiles, List.map_nil, revLookup, Option.none_or]
    | some j =>
      dsimp only; rw [hst1_fields.2.2.2]; obtain ⟨_, hlk_j⟩ := hopk j hm_opk
      have hno := (norm_store_paths_for hpeer j).2.2.1; have hfn_j := (normalizePath_encodeDir_paths .A j).2.2.2.2.2.2.2.1
      by_cases hqj : q = ["one-time-pre-keys", toString j.toNat]
      · subst hqj
        have hnd' : ((st.oneTime.map fun (i, k) => if i = j then (i, none) else (i, k)).map (·.1)).Nodup := by rw [map_fst_upd j (fun _ => none)]; exact hdom.2.2.2.1
        have hrm := revLookup_map_nodup oneTimePreKeyFile (fun i (k : Option (List.Vector (BitVec 8) 32)) => k.elim [] (oneTimeRecordBytes W.C i))
          (fun i1 i2 he => by rw [(normalizePath_encodeDir_paths .A i1).2.2.2.2.2.2.2.1, (normalizePath_encodeDir_paths .A i2).2.2.2.2.2.2.2.1] at he; exact u32_toString_inj (List.cons.inj (List.cons.inj he).2).1) _ j hnd'
        rw [hfn_j, lookup_map_upd j (fun _ => none) st.oneTime hlk_j] at hrm
        rw [show encOtList W _ = List.map (fun (i, k) => (oneTimePreKeyFile i, k.elim [] (oneTimeRecordBytes W.C i))) _ from List.map_congr_left fun ⟨_, _⟩ _ => rfl, hrm]
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, revLookup, hno, ↓reduceIte, Option.some_or, Option.map_some, Option.elim]
      · rw [← hfn_j] at hqj; unfold encOtList; rw [revLookup_map_upd_ne oneTimePreKeyFile (fun i (k : Option (List.Vector (BitVec 8) 32)) => k.elim [] (oneTimeRecordBytes W.C i)) j none q hqj st.oneTime]
        rw [hfn_j] at hqj; simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, revLookup, hno, Ne.symm hqj, ↓reduceIte, Option.none_or]
  have hkyb_rev : ∀ q, revLookup (encKotList (removeOpk st1 m).kyberOneTime ++ encKlrList (removeOpk st1 m).kyberLastResort) q =
      (revLookup (MainBridge1.dirChangesToFiles StoresDefs.oneTimeKyberDirBytes cOt ++ MainBridge1.dirChangesToFiles StoresDefs.lastResortKyberDirBytes cLr) q).or
        (revLookup (encKotList st.kyberOneTime ++ encKlrList st.kyberLastResort) q) := fun q => by
    have hnew_k : (removeOpk st1 m).kyberOneTime = st1.kyberOneTime ∧ (removeOpk st1 m).kyberLastResort = st1.kyberLastResort := by unfold removeOpk; cases m.opkId <;> exact ⟨rfl, rfl⟩
    rw [hnew_k.1, hnew_k.2]
    rcases hkyb_ch with ⟨_, hlk_ot, hp_ch⟩ | ⟨hnot_ot, _, seen, hlk_lr, _, _, hp_ch⟩ <;> rcases Prod.mk.inj hp_ch with ⟨rfl, rfl⟩
    · have hst1_ot : st1.kyberOneTime = st.kyberOneTime.map (fun (i, k) => if i = m.kpkId then (i, none) else (i, k)) ∧ st1.kyberLastResort = st.kyberLastResort := by
        unfold markKyberUsed at hmk_eq; rw [hlk_ot] at hmk_eq; injection hmk_eq with hst1; rw [← hst1]; exact ⟨rfl, rfl⟩
      rw [hst1_ot.1, hst1_ot.2]; have hfn_k := (normalizePath_encodeDir_paths .A m.kpkId).2.2.2.2.2.2.2.2.1
      by_cases hqk : q = ["one-time-kyber-pre-keys", toString m.kpkId.toNat]
      · subst hqk
        have hnd' : ((st.kyberOneTime.map fun (i, k) => if i = m.kpkId then (i, none) else (i, k)).map (·.1)).Nodup := by rw [map_fst_upd m.kpkId (fun _ => none)]; exact hdom.2.2.2.2.1
        have hrm := revLookup_map_nodup oneTimeKyberPreKeyFile (fun i (k : Option PqKyberKey) => k.elim [] (kyberRecordBytes i))
          (fun i1 i2 he => by rw [(normalizePath_encodeDir_paths .A i1).2.2.2.2.2.2.2.2.1, (normalizePath_encodeDir_paths .A i2).2.2.2.2.2.2.2.2.1] at he; exact u32_toString_inj (List.cons.inj (List.cons.inj he).2).1) _ m.kpkId hnd'
        rw [hfn_k, lookup_map_upd m.kpkId (fun _ => none) st.kyberOneTime hlk_ot] at hrm
        rw [revLookup_append, revLookup_sec_ne "one-time-kyber-pre-keys" (sec_klr _) (by decide),
            show encKotList _ = List.map (fun (i, k) => (oneTimeKyberPreKeyFile i, k.elim [] (kyberRecordBytes i))) _ from List.map_congr_left fun ⟨_, _⟩ _ => rfl, hrm]
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.append_nil, revLookup, hnk_kpk, ↓reduceIte, Option.none_or, Option.some_or, Option.map_some, Option.elim]
      · rw [← hfn_k] at hqk; rw [revLookup_append]; unfold encKotList
        rw [revLookup_map_upd_ne oneTimeKyberPreKeyFile (fun i (k : Option PqKyberKey) => k.elim [] (kyberRecordBytes i)) m.kpkId none q hqk st.kyberOneTime]
        rw [hfn_k] at hqk; simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.append_nil, revLookup_append, revLookup, hnk_kpk, Ne.symm hqk, ↓reduceIte, Option.none_or]
    · have hst1_lr : st1.kyberOneTime = st.kyberOneTime ∧ st1.kyberLastResort = st.kyberLastResort.map fun (i, k, s) => if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s) := by
        unfold markKyberUsed at hmk_eq; rcases hko : List.lookup m.kpkId st.kyberOneTime with _ | _ | k <;> rw [hko] at hmk_eq <;> [(rw [hlr_step hmk_eq]; exact ⟨rfl, rfl⟩); (rw [hlr_step hmk_eq]; exact ⟨rfl, rfl⟩); exact absurd hko (hnot_ot k)]
      rw [hst1_lr.1, hst1_lr.2]
      by_cases hql : q = ["last-resort-kyber-pre-keys", toString m.kpkId.toNat ++ ".base-keys"]
      · subst hql
        have hnd' : ((st.kyberLastResort.map fun (i, k, s) => if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s)).map (·.1)).Nodup := by
          rw [map_fst_upd m.kpkId (fun (k, s) => (k, s ++ [(m.spkId, m.baseKey)])) st.kyberLastResort]; exact hdom.2.2.2.2.2
        have hrm := (revLookup_klr_nodup m.kpkId _ hnd').2
        rw [lookup_map_upd m.kpkId (fun (k, s) => (k, s ++ [(m.spkId, m.baseKey)])) st.kyberLastResort hlk_lr] at hrm
        rw [revLookup_append, show encKlrList _ = (List.map (fun (i, k, seen) => [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]) _).flatten from congrArg List.flatten (List.map_congr_left fun ⟨_, _, _⟩ _ => rfl), hrm]
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.nil_append, revLookup_append, revLookup, hnl_kpk, ↓reduceIte, Option.map_some, Option.some_or]
      · rw [revLookup_append, revLookup_klr_upd_ne m.kpkId (· ++ [(m.spkId, m.baseKey)]) q hql st.kyberLastResort]
        simp only [MainBridge1.dirChangesToFiles, List.map_cons, List.map_nil, List.nil_append, revLookup_append, revLookup, hnl_kpk, Ne.symm hql, ↓reduceIte, Option.none_or]
  exact commit_stores_core_for (pi := cliProcessInputs (pqInputsFor W aA aB st (.recv (addrOfParty aA aB st.party.other)) [] coins stdin))
    (W := W) (aA := aA) (aB := aB) (st := st) (st_mid := removeOpk st1 m) (cmd := .recv (addrOfParty aA aB st.party.other)) (extra := [])
    hpair rfl rfl nofun nofun hser_len hmid_hdr hkot_bnd hklr_bnd hopk_bnd hkot_sec hklr_sec hopk_sec hopk_rev hkyb_rev

/-! ## 3. `Mut` Helpers, Varint, `ReachablePqxdhSessionFor` Preservation, `CliProtocolFullLawsFor`, & `coinsTapePad` -/

theorem mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  cases h : m s with
  | mk r s' =>
    cases r with
    | error _ => simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, StateT.run, ExceptT.run]; rfl
    | ok _ => simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, StateT.run, ExceptT.run]

theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl

theorem mut_exec_onRatchet {PQ α : Type} (m : Mut RatchetState α) (tr : TripleRatchet PQ) :
    Mut.exec (TripleRatchet.onRatchet m) tr = let p := Mut.exec m tr.ratchet; (p.1, { tr with ratchet := p.2 }) := by
  unfold TripleRatchet.onRatchet zoom; rw [mut_exec_bind]
  have hg : Mut.exec (get : Mut (TripleRatchet PQ) _) tr = (.ok tr, tr) := rfl
  rw [hg]; dsimp only; rcases Mut.exec m tr.ratchet with ⟨_ | a, rs'⟩ <;> rfl

private theorem prostVarint_eq_aux :
    ∀ (k n : Nat), n < 128 ^ (k + 1) → n < 2 ^ 64 →
      CryptoGames.LibsignalSessionApi.Prost.varint n = encodeVarintAux (k + 1) (BitVec.ofNat 64 n)
  | k, n, hpow, h64 => by
    rw [CryptoGames.LibsignalSessionApi.Prost.varint]; unfold encodeVarintAux
    have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
    by_cases hn : n < 128
    · simp only [hn, ↓reduceDIte, htn, ↓reduceIte, List.cons.injEq, and_true]; apply BitVec.eq_of_toNat_eq; simp
    · cases k with
      | zero => simp at hpow; omega
      | succ k' =>
        simp only [hn, ↓reduceDIte, htn, ↓reduceIte, List.cons.injEq]; refine ⟨?_, ?_⟩
        · have h16 : ∀ a b : Fin 16, (((BitVec.ofNat 8 (16 * a.1 + b.1)) &&& 0x7F#8) ||| 0x80#8) = BitVec.ofNat 8 ((16 * a.1 + b.1) % 128 + 128) := by decide
          have hb : (((BitVec.ofNat 64 n &&& 0x7F) ||| 0x80).setWidth 8) = (((BitVec.ofNat 8 (n % 256)) &&& 0x7F#8) ||| 0x80#8) := by apply BitVec.eq_of_toNat_eq; simp
          have hm := h16 ⟨(n % 256) / 16, by omega⟩ ⟨(n % 256) % 16, by omega⟩
          rw [Nat.div_add_mod] at hm; rw [hb, hm]; congr 1; omega
        · have hsh : BitVec.ofNat 64 n >>> 7 = BitVec.ofNat 64 (n / 128) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, htn, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hsh]; exact prostVarint_eq_aux k' (n / 128) (by rw [Nat.pow_succ] at hpow; omega) (by omega)

theorem prostVarint_eq_encodeVarint {n : Nat} (h64 : n < 2 ^ 64) :
    CryptoGames.LibsignalSessionApi.Prost.varint n = encodeVarint (BitVec.ofNat 64 n) :=
  prostVarint_eq_aux 9 n (Nat.lt_trans h64 (by decide)) h64

theorem reachPqFor_of_messageEncrypt {W : PEParams} {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} {ptext r : List (BitVec 8)}
    {msg : SignalMessage} {s' : SessionState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hp : g₀.party = g.party) (hs : g₀.session = g.session)
    (hok : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W) ((pqxdhSessionParamsFor W aA aB).sendAddrs g.party) ptext r g.session = (.ok msg, s')) :
    ∃ g₀', ReachablePqxdhSessionFor W aA aB me x g₀' ∧ g₀'.session = s' := by
  have hlt : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by have := reachPqFor_encodeRecordX_length_le_1209331 hR; omega
  exact ⟨((pqxdhSessionParamsFor W aA aB).send g₀ ptext r).1, ReachablePqxdhSessionFor.send ptext r hR hlt,
    by unfold CryptoGames.LibsignalSession.Params.send; dsimp only [pqxdhSessionParamsFor] at hok ⊢; rw [hp, hs, hok]⟩

theorem reachPqFor_of_tryDecrypt {W : PEParams} {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} {body : List (BitVec 8)} {sm : SignalMessage}
    {ty : MessageType} {rc : BitVec 256} {pt : List (BitVec 8)} {s' : SessionState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hp : g₀.party = g.party) (hs : g₀.session = g.session)
    (htf : SignalMessage.tryFrom protoSignalCodec body = .ok sm)
    (hok : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W) ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) sm ty rc g.session = (.ok pt, s')) :
    ∃ g₀', ReachablePqxdhSessionFor W aA aB me x g₀' ∧ g₀'.session = s' := by
  have hlt : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by have := reachPqFor_encodeRecordX_length_le_1209331 hR; omega
  have hcmk {their ck ctr rs rs' mkg} (h : Mut.exec (RatchetState.consumeMessageKey W.C.F their ck ctr ty) rs = (.ok mkg, rs')) :
      Mut.exec (RatchetState.consumeMessageKey W.C.F their ck ctr .whisper) rs = (.ok mkg, rs') := by
    unfold RatchetState.consumeMessageKey Mut.exec at h ⊢
    dsimp only [StateM, Id.run, ExceptT.run, StateT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure, ExceptT.pure, StateT.pure,
      MonadState.get, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map] at h ⊢
    by_cases hlt : ctr < ck.index
    · simp only [hlt, ↓reduceIte] at h ⊢; dsimp only [StateT.bind, StateT.pure, ExceptT.bindCont, Id.instMonad] at h ⊢
      rcases hsk : RatchetState.takeSkippedKey their ctr rs with ⟨_ | _ | _, _⟩ <;> simp only [hsk, Bind.bind, Pure.pure, StateT.bind, StateT.pure, ExceptT.bindCont] at h ⊢ <;> [cases h; cases h; exact h]
    · simp only [hlt, ↓reduceIte] at h ⊢; dsimp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, StateT.get, StateT.map, ExceptT.bindCont, Id.instMonad] at h ⊢
      by_cases hjump : rs.maxForwardJumps < (ctr - ck.index).toNat
      · simp only [hjump, ↓reduceIte] at h; dsimp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, ExceptT.bindCont, Id.instMonad] at h; cases h
      · simp only [hjump, ↓reduceIte] at h ⊢; exact h
  have hok_w : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W) ((pqxdhSessionParamsFor W aA aB).expectedAddrs g₀.party) sm .whisper rc g₀.session = (.ok pt, s') := by
    rw [hp, hs]; unfold SessionState.tryDecryptFromRecord at hok ⊢
    by_cases hv : g.session.version.toNat ≠ sm.messageVersion.toNat
    · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at hok; cases hok
    · simp only [hv, ↓reduceIte] at hok ⊢; unfold SessionState.tryDecryptWithState at hok ⊢; rw [mut_exec_bind] at hok ⊢
      rcases hfrom : Mut.exec TripleRatchet.fromSessionState g.session with ⟨_ | tr0, _⟩ <;> simp only [hfrom] at hok ⊢
      · cases hok
      · suffices hdec : ∀ p tr', Mut.exec (TripleRatchet.decrypt W.C (pqxdhSpqrSession W) ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) sm ty rc) tr0 = (.ok p, tr') →
            Mut.exec (TripleRatchet.decrypt W.C (pqxdhSpqrSession W) ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) sm .whisper rc) tr0 = (.ok p, tr') by
          rcases hd1 : Mut.exec (TripleRatchet.decrypt W.C (pqxdhSpqrSession W) ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) sm ty rc) tr0 with ⟨_ | p1, tr'⟩
          · rw [mut_exec_bind, hd1] at hok; cases hok
          · rw [mut_exec_bind, hd1] at hok; rw [mut_exec_bind, hdec p1 tr' hd1]; exact hok
        intro p1 tr' hd; unfold TripleRatchet.decrypt at hd ⊢; rw [mut_exec_bind] at hd ⊢
        rcases hens : Mut.exec (TripleRatchet.onRatchet (RatchetState.ensureReceiverChain W.C sm.senderRatchetKey rc)) tr0 with ⟨_ | ck, tr1⟩ <;> simp only [hens] at hd ⊢
        · cases hd
        · rw [mut_exec_bind, mut_exec_onRatchet] at hd ⊢
          rcases hc1 : Mut.exec (RatchetState.consumeMessageKey W.C.F sm.senderRatchetKey ck sm.counter ty) tr1.ratchet with ⟨_ | mkg, _⟩
          · rw [hc1] at hd; cases hd
          · rw [hc1] at hd; rw [hcmk hc1]; dsimp only at hd ⊢; rw [mut_exec_bind, show Mut.exec (get : Mut _ _) _ = (.ok _, _) from rfl] at hd ⊢; dsimp only at hd ⊢
            cases hpan : (pqxdhSpqrSession W).recvPanics tr1.pqrState sm.pqRatchet
            · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hd ⊢
              cases hrecv : (pqxdhSpqrSession W).recv tr1.pqrState sm.pqRatchet with
              | error b => cases b <;> (simp only [hrecv, mut_exec_bind] at hd; cases hd)
              | ok pair =>
                rcases pair with ⟨_, salt⟩; simp only [hrecv, mut_exec_bind, show Mut.exec (pure _ : Mut _ _) _ = (.ok _, _) from rfl] at hd ⊢
                by_cases hmac : (!sm.verifyMacWithAddresses W.C.F ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) tr1.remoteIdentityKey tr1.localIdentityKey ((mkg.generateKeys W.C.F salt).macKey)) = true
                · simp only [hmac, ↓reduceIte] at hd; cases hd
                · simp only [hmac, Bool.false_eq_true, ↓reduceIte] at hd ⊢
                  cases hdec : CryptoGames.LibsignalSession.aesCbcDecrypt W.C.D (mkg.generateKeys W.C.F salt).cipherKey (mkg.generateKeys W.C.F salt).iv sm.ciphertext with
                  | none => simp only [hdec] at hd; cases hd | some _ => simp only [hdec] at hd ⊢; exact hd
            · simp only [hpan, ↓reduceIte] at hd; cases hd
  have hrec : ∃ g₁ msgEp idx, (pqxdhSessionParamsFor W aA aB).receive g₀ body rc = some (g₁, msgEp, idx, pt) ∧ g₁.session = s' := by
    unfold CryptoGames.LibsignalSession.Params.receive; dsimp only [pqxdhSessionParamsFor] at hok_w ⊢; rw [htf]; dsimp only; rw [hok_w]; exact ⟨_, _, _, rfl, rfl⟩
  obtain ⟨g₁, _, _, hrec_eq, hs₁⟩ := hrec; exact ⟨g₁, ReachablePqxdhSessionFor.recv hR hlt hrec_eq, hs₁⟩

theorem send_fst_coinsTapePad_64 (F : ShaCompress) (K : MlKem) (stBs tape : List (BitVec 8)) (h64 : 64 ≤ tape.length) :
    (send (spqrDeps F K) (spqrHkdfWith F) stBs (coinsTapePad tape)).1 = (send (spqrDeps F K) (spqrHkdfWith F) stBs tape).1 := by
  have hgen : (generate K (coinsTapePad tape)).map Prod.fst = (generate K tape).map Prod.fst := by
    unfold generate coinsTapePad KEY_GENERATION_SEED_SIZE
    have hl : (tape.take 64).length = 64 := by simp [h64]
    rw [List.take_append_of_le_length h64, bytesToVector?_eq_some_of_length hl]; dsimp only; cases K.fromSeed ⟨tape.take 64, hl⟩; rfl
  have henc1 (hdr : List (BitVec 8)) : (encaps1 K hdr (coinsTapePad tape)).map Prod.fst = (encaps1 K hdr tape).map Prod.fst := by
    unfold encaps1 coinsTapePad SHARED_SECRET_SIZE
    have hl : (tape.take 32).length = 32 := by simp [show 32 ≤ tape.length by omega]
    rw [List.take_append_of_le_length (by omega), bytesToVector?_eq_some_of_length hl]; dsimp only; cases K.encaps1 hdr ⟨tape.take 32, hl⟩ <;> rfl
  have hst_send (st0 : States spqrPolyApi (spqrAuthApi F)) :
      ((spqrDeps F K).statesSend st0 (coinsTapePad tape)).1 = ((spqrDeps F K).statesSend st0 tape).1 := by
    dsimp only [spqrDeps]
    have hmap : (st0.send K (coinsTapePad tape)).map Prod.fst = (st0.send K tape).map Prod.fst := by
      cases st0 with
      | keysUnsampled s =>
        have hsh : (s.uc.send_header K (coinsTapePad tape)).map (fun (u, h, m, _) => (u, h, m)) = (s.uc.send_header K tape).map (fun (u, h, m, _) => (u, h, m)) := by
          unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header; dsimp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift]
          rcases hg1 : generate K (coinsTapePad tape) with _ | ⟨k1, _⟩ <;> rcases hg2 : generate K tape with _ | ⟨k2, _⟩ <;> (rw [hg1, hg2] at hgen; dsimp only [Except.map] at hgen; cases hgen)
          · rfl
          · dsimp only; cases (spqrAuthApi F).mac_hdr s.uc.auth s.uc.epoch k1.hdr <;> rfl
        unfold States.send CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk
        dsimp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
        rcases hu1 : s.uc.send_header K (coinsTapePad tape) with _ | ⟨_, _, _, _⟩ <;> rcases hu2 : s.uc.send_header K tape with _ | ⟨_, _, _, _⟩ <;> (rw [hu1, hu2] at hsh; dsimp only [Except.map] at hsh; cases hsh)
        · rfl
        · dsimp only; cases expectEncodeBytes spqrPolyApi "v1/chunked/send_ek.rs:63" _ <;> [rfl; dsimp only]; cases spqrPolyApi.next_chunk _ <;> rfl
      | headerReceived s =>
        have hsc : (s.uc.send_ct1 K (coinsTapePad tape)).map (fun (u, c, e, _) => (u, c, e)) = (s.uc.send_ct1 K tape).map (fun (u, c, e, _) => (u, c, e)) := by
          unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1; dsimp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift]; have he := henc1 s.uc.hdr
          rcases hc1 : encaps1 K s.uc.hdr (coinsTapePad tape) with _ | ⟨⟨_, _, _⟩, _⟩ <;> rcases hc2 : encaps1 K s.uc.hdr tape with _ | ⟨⟨_, _, _⟩, _⟩ <;> (rw [hc1, hc2] at he; dsimp only [Except.map] at he; cases he)
          · rfl
          · dsimp only; split <;> [rfl; (split <;> rfl)]
        unfold States.send CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk
        dsimp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
        rcases hu1 : s.uc.send_ct1 K (coinsTapePad tape) with _ | ⟨_, _, _, _⟩ <;> rcases hu2 : s.uc.send_ct1 K tape with _ | ⟨_, _, _, _⟩ <;> (rw [hu1, hu2] at hsc; dsimp only [Except.map] at hsc; cases hsc)
        · rfl
        · dsimp only; cases expectEncodeBytes spqrPolyApi "v1/chunked/send_ct.rs:131" _ <;> [rfl; dsimp only]; cases spqrPolyApi.next_chunk _ <;> rfl
      | _ => unfold States.send; dsimp only [bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]; first | rfl | (split <;> rfl)
    cases hr1 : st0.send K (coinsTapePad tape) <;> cases hr2 : st0.send K tape <;> simp only [hr1, hr2, Except.map] at hmap
    · rename_i e1 _; have he := Except.error.inj hmap; subst he; cases e1 <;> rfl
    · nomatch hmap
    · nomatch hmap
    · rename_i p1 p2; have hp : p1.1 = p2.1 := Except.ok.inj hmap; rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩; dsimp only at hp; subst hp; rfl
  unfold send
  cases CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) stBs with | error _ => rfl | ok spb =>
  dsimp only; cases spb.inner with | none => rfl | some pb =>
  dsimp only; cases (spqrDeps F K).statesFromPb pb with | error _ => rfl | ok st0 =>
  dsimp only; rw [hst_send st0]; rcases ((spqrDeps F K).statesSend st0 tape).1 with _ | ⟨_, _, _⟩ <;> rfl

private def SendKeyOk : CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send → Prop
  | .ok s => (messageKeyToSalt? s.key).isNone = false | .error _ => True

private theorem sendKeyOk_bind {α : Type} (m : CryptoVerification.LibsignalSpqrV1.SpqrApiResult α)
    (k : α → CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send)
    (hk : ∀ a, m = .ok a → SendKeyOk (k a)) : SendKeyOk (m >>= k) := by
  cases m with | error _ => trivial | ok a => exact hk a rfl

private theorem sendKeyOk_jp1 (F : ShaCompress) (K : MlKem) (msg : (spqrDeps F K).MessageV1)
    (key : Option EpochSecret)
    (k : BitVec 32 × List (BitVec 8) × Option CryptoVerification.LibsignalSpqrV1.ChainPB → CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send)
    (hsk_len : ∀ ch1 ep ch2 idx mk, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult (CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) ch1 ep) = .ok (ch2, idx, mk) → mk.length = 32)
    (hk : ∀ x, (x.2.1 = [] ∨ x.2.1.length = 32) → SendKeyOk (k x)) (chain : Option CryptoVerification.LibsignalSpqrV1.Chain) :
    SendKeyOk
      (match chain with
       | none => if key.isNone = true then do let __x ← pure (0#32, [], none); k __x else do let __x ← Except.error (.panic .sendKeySomeWithoutChain); k __x
       | some chain0 =>
         have __do_jp : CryptoVerification.LibsignalSpqrV1.Chain → CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send := fun chain1 =>
           have epoch := (spqrDeps F K).msgEpoch msg
           if (epoch == 0#64) = true then do let __x ← Except.error (.panic .sendEpochUnderflow); k __x
           else do let __x ← CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult (CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) chain1 (epoch - 1#64))
                   match __x with | (chain2, idx, mk) => do let __x ← pure (idx, mk, some chain2.intoPb); k __x
         match key with | some es => do let ch1 ← CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainPanic (chain0.addEpoch (spqrHkdfWith F) es); __do_jp ch1
                        | none => do let ch1 ← pure chain0; __do_jp ch1) := by
  cases chain with
  | none => by_cases hkn : key.isNone = true <;> [(simp only [hkn, ↓reduceIte, pure, Except.pure, bind, Except.bind]; exact hk _ (Or.inl rfl)); (simp only [hkn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]; trivial)]
  | some chain0 =>
    have hc1 (chain1 : CryptoVerification.LibsignalSpqrV1.Chain) : SendKeyOk (have epoch := (spqrDeps F K).msgEpoch msg
        if (epoch == 0#64) = true then do let __x ← Except.error (.panic .sendEpochUnderflow); k __x
        else do let __x ← CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult (CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) chain1 (epoch - 1#64))
                match __x with | (chain2, idx, mk) => do let __x ← pure (idx, mk, some chain2.intoPb); k __x) := by
      dsimp only; by_cases hep : ((spqrDeps F K).msgEpoch msg == 0#64) = true
      · simp only [hep, ↓reduceIte, bind, Except.bind]; trivial
      · simp only [hep, Bool.false_eq_true, ↓reduceIte]; exact sendKeyOk_bind _ _ fun ⟨_, _, _⟩ hsk => hk _ (Or.inr (hsk_len _ _ _ _ _ hsk))
    cases key with | none => dsimp only [pure, Except.pure, bind, Except.bind]; exact hc1 chain0 | some _ => exact sendKeyOk_bind _ _ fun ch1 _ => hc1 ch1

theorem sendPanicsB_eq_sendPanicsPureB (F : ShaCompress) (K : MlKem) (stBs tape : List (BitVec 8)) :
    sendPanicsB (spqrDeps F K) (spqrHkdfWith F) stBs tape = sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stBs tape := by
  have hebo {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β} (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
    cases m with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩
  have hsendKey_len (ch1 ep ch2 idx mk) (hsk : CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult (CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) ch1 ep) = .ok (ch2, idx, mk)) : mk.length = 32 := by
    rw [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult_eq_ok] at hsk
    unfold CryptoVerification.LibsignalSpqrV1.Chain.sendKey at hsk; split at hsk; · nomatch hsk
    rcases hebo hsk with ⟨_, _, hsk⟩; dsimp only at hsk; split at hsk; · nomatch hsk
    rcases hebo hsk with ⟨⟨_, _, _⟩, hnk, hsk⟩; rw [CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic_eq_ok] at hnk
    unfold CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKey at hnk
    rcases hebo hnk with ⟨⟨_, _, _, _⟩, hnki, hnk⟩
    have h32 := CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal_key_length F _ _ hnki
    injection hnk with hnk'; injection hsk with hsk'
    rcases Prod.mk.inj hnk' with ⟨_, hnk2⟩; rcases Prod.mk.inj (Prod.mk.inj hsk').2 with ⟨rfl, rfl⟩; rw [← (Prod.mk.inj hnk2).2]; exact h32
  have hafter (statePb msg key st1) : SendKeyOk (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) statePb msg key st1) := by
    unfold sendAfterStates
    have hjp2 (vn? : Option CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB)
        (x : BitVec 32 × List (BitVec 8) × Option CryptoVerification.LibsignalSpqrV1.ChainPB)
        (hmk : x.2.1 = [] ∨ x.2.1.length = 32) :
        SendKeyOk (match x with
          | (index, msgKey, chainPb) =>
            have msgBytes := (spqrDeps F K).msgSerialize msg index
            match msgBytes with
            | [] => Except.error (.panic .sendMsgEmpty)
            | b0 :: _ =>
              if (b0 != CryptoVerification.LibsignalSpqrV1.Version.v1.toU8) = true then Except.error (.panic .sendMsgBadVersion)
              else Except.ok { state := (spqrDeps F K).encodeState { inner := some ((spqrDeps F K).statesIntoPb st1), versionNegotiation := vn?, chain := chainPb },
                               msg := msgBytes, key := if msgKey.isEmpty = true then none else some msgKey }) := by
      rcases x with ⟨index, msgKey, _⟩; dsimp only; cases (spqrDeps F K).msgSerialize msg index; · trivial
      dsimp only; split; · trivial
      rcases hmk with rfl | h32
      · rfl
      · have hne : msgKey.isEmpty = false := by cases msgKey <;> [simp at h32; rfl]
        dsimp only [SendKeyOk]; simp [hne, messageKeyToSalt?, h32]
    cases statePb.chain with
    | some _ =>
      refine sendKeyOk_bind _ _ fun c _ => ?_
      have hc := sendKeyOk_jp1 F K msg key _ hsendKey_len (hjp2 statePb.versionNegotiation) (some c)
      dsimp only [pure, Except.pure, bind, Except.bind] at hc ⊢; cases key <;> exact hc
    | none => cases statePb.versionNegotiation with
      | none => trivial
      | some vn =>
        by_cases hslt : CryptoVerification.LibsignalSpqrV1.Version.v0.toI32.slt vn.minVersion = true
        · simp only [hslt, ↓reduceIte]; refine sendKeyOk_bind _ _ fun c _ => ?_
          have hc := sendKeyOk_jp1 F K msg key _ hsendKey_len (hjp2 (some vn)) (some c)
          dsimp only [pure, Except.pure, bind, Except.bind] at hc ⊢; cases key <;> exact hc
        · have hc := sendKeyOk_jp1 F K msg key _ hsendKey_len (hjp2 (some vn)) none
          simp only [hslt, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hc ⊢; exact hc
  unfold sendPanicsB sendPanicsPureB
  rcases hs : (send (spqrDeps F K) (spqrHkdfWith F) stBs tape).1 with e | s
  · cases e <;> rfl
  · suffices hok : SendKeyOk (.ok s) from hok
    rw [← hs]; clear hs hsendKey_len; generalize spqrDeps F K = D at hafter ⊢; unfold send
    cases CryptoVerification.LibsignalSpqrV1.decodeState D stBs with | error _ => trivial | ok spb =>
    dsimp only; cases spb.inner with | none => rfl | some pb =>
    dsimp only; cases D.statesFromPb pb with | error _ => trivial | ok st0 =>
    dsimp only; rcases (D.8 st0 tape).1 with _ | ⟨m0, k0, s1⟩ <;> [trivial; exact hafter spb m0 k0 s1]

/-- Address-parametric full pure behavioral laws for `(pops, sops)` over arbitrary `(aA, aB)`. -/
structure CliProtocolFullLawsFor (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Prop where
  allow_excuse : pops.allowSampleNttExcuse
  allow_verify_mac : pops.allowSignalMsgVerifyMac
  dhRatchetEvict_eq : pops.dhRatchetEvict = true
  commitSpqrState_eq : pops.commitSpqrState = true
  allow_alloc_format : pops.allowAllocFormat
  allow_set_session_state : pops.allowSetSessionState
  allow_consume_mk : pops.allowConsumeMk
  allow_pksm_try_from : pops.allowPksmTryFrom
  allow_set_unack : pops.allowSetUnack
  allow_ml_kem : pops.allowMlKem
  signalMsgTryFromDom_true : ∀ bs, pops.signalMsgTryFromDom bs
  signalMsgTryFromEval_eq : pops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec
  tryDecryptPred_true : ∀ sd sm mt sN sD rN rD tp, pops.tryDecryptPred sd sm mt sN sD rN rD tp
  consumeMkDom_true : ∀ ek ck ctr mt rs, pops.consumeMkDom ek ck ctr mt rs
  bobPre_true : ∀ oIk oSk oSpk tIk tEk ct oOpk, pops.bobPre oIk oSk oSpk tIk tEk ct oOpk
  otrSendPre_true : ∀ otr pt sa tp, sops.otrSendPre otr pt sa tp
  consumeMkEval_eq : pops.consumeMkEval = RatchetState.consumeMessageKey
  verifyMacEval_eq : pops.verifyMacEval = fun F sm => sm.verifyMacWithAddresses F
  otrEncryptEval_eq : sops.otrEncryptEval = SpqrSendExtDeps.otrEncryptPure
  sessDec_record : ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session → sops.sessDec (encodeRecordUnderExtras (fun _ => x) g) = some ([], some (.ofSession (pqSessionOf x g)))
  sessEnc_curr : ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session → sops.sessEnc [] (some (.ofSession (pqSessionOf x g))) = some (encodeRecordUnderExtras (fun _ => x) g)
  sessEnc_noMatch : ∀ {aA aB : Address} {me : LocalIdentity} {x x' : RecordExtras} {g₀ g g₀' g' : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session → ReachablePqxdhSessionFor realPEParams aA aB me x' g₀' → g₀'.session = g'.session →
    sops.sessEnc [encStateUnderExtras x { g.session with pendingPreKey := false }] (some (.ofSession (pqSessionOf x' g'))) = some (noMatchRecordBytes x g x' g')
  otrExtract_ofSession : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    SenderChainClamped g.session.senderChain → pops.otrExtract (.ofSession (pqSessionOf x g)) = (Mut.exec OutgoingTripleRatchet.fromSessionState g.session).1
  unackEval_ofSession : ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session →
    pops.unackEval (.ofSession (pqSessionOf x g)) = if g.session.pendingPreKey then some (some (x.pending.preKeyId, x.kyber.map (·.preKeyId), x.pending.timestamp, 0#32, x.pending.baseKey, x.kyber.map (·.ciphertext), x.pending.signedPreKeyId)) else some none
  pksmBuild_eq : ∀ ver regId opkId spkId kyberOpt bk ik sm, pops.pksmBuild ver regId opkId spkId kyberOpt bk ik sm = .ok (PreKeySignalMessage.new ver regId opkId spkId kyberOpt bk ik sm)
  trExtract_false : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    SenderChainClamped g.session.senderChain → pops.trExtract (.ofSession (pqSessionOf x g)) false = (Mut.exec TripleRatchet.fromSessionState g.session).1
  trExtract_ok : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))) (selfS : Bool) (tr : TripleRatchet (List (BitVec 8))),
    pops.trExtract (.ofSession (pqSessionOf x g)) selfS = .ok tr →
    g.session.remoteIdentity = some tr.remoteIdentityKey ∧ tr.pqrState = g.session.pqRatchetState ∧ tr.ratchet.receiverChains = g.session.receiverChains ∧ (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000)
  createChainEval_eq : ∀ rk their our, pops.createChainEval (keyToBytes32 rk) their our = (rootCreateChain realCrypto rk their our).map fun (rk', ck) => (keyToBytes32 rk', ck)
  trPqrValid_topStateTight : ∀ stateBs, TopStateTight realCrypto.F realPqxdhPrims.K stateBs → pops.trPqrValid stateBs
  otrPqrValid_topStateTight : ∀ bs, TopStateTight realCrypto.F realPqxdhPrims.K bs → sops.otrPqrValid bs
  otrSessionAfter_apply : ∀ otr sd, applyOtrProto otr (pops.otrSessionAfter sd) = applyOtrProto otr sd
  trSessionAfter_apply : ∀ tr sd, applyTrProto tr (pops.trSessionAfter sd) = applyTrProto tr sd
  sessDeserBounded_record : ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session → sops.sessDeserBounded (encodeRecordUnderExtras (fun _ => x) g)
  sessSerBounded_of_bounded : ∀ prev sd, prev.length ≤ 1 → (∀ v ∈ prev, v.length ≤ 2097152) → SessionDataBounded sd → sops.sessSerBounded prev (some sd)
  archiveCurrBounded_none : pops.archiveCurrBounded none
  archiveCurrBounded_of_bounded : ∀ sd, SessionDataBounded sd → pops.archiveCurrBounded (some sd)
  promoteMatchingBounded_nil : ∀ curr, pops.archiveCurrBounded curr → pops.promoteMatchingBounded [] curr
  promotePrev_nil_none : pops.promotePrev [] none = []
  promotePrev_ofSession : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    pops.promotePrev [] (some (.ofSession (pqSessionOf x g))) = [encStateUnderExtras x { g.session with pendingPreKey := false }]
  promoteMatch_none : ∀ ver bk, pops.promoteMatch [] none ver bk = some (false, [], none)
  promoteMatch_ofSession : ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))} (pm : PreKeySignalMessage),
    ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session →
    pops.promoteMatch [] (some (.ofSession (pqSessionOf x g))) pm.messageVersion.toNat pm.baseKey.serialize =
      some (decide (SessMatchesPm (pqSessionOf x g) pm), [], some (.ofSession (pqSessionOf x g)))
  sigVerify_eq : ∀ (X : UnreachedPqxdhPrimitives) (pk : PublicKey) (msg sig : List (BitVec 8)), 64 + msg.length < 2 ^ 61 →
    pops.sigVerify pk msg sig = (modelPrims X realPEParams).sigVerify (toU8 pk.bytes.toList) (toU8 msg) (toU8 sig)
  kyberEncaps_eq : ∀ (pkBs coinsBs : List (BitVec 8)) (hpk : pkBs.length = 1568) (hc : coinsBs.length = 32),
    pops.kyberEncaps pkBs coinsBs = let (ct, ss) := realPqxdhPrims.encaps ⟨pkBs, hpk⟩ ⟨coinsBs, hc⟩; (ct.toList, ss.toList)
  deriveKeys_eq : ∀ (X : UnreachedPqxdhPrimitives) (secretsBs : List (BitVec 8)),
    pops.deriveKeys secretsBs = let dk := (modelPrims X realPEParams).hkdfDerive96 (toU8 secretsBs); (ofU8 dk.rootKey, ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩, ofU8 dk.pqrKey)
  bobEval_untyped_err : ∀ ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfS ourRatchetKp,
    pkVecTag? 8#8 1568 ctBs = none → ∃ e, pops.bobEval ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfS ourRatchetKp = .error e
  bobEval_typed_eq :
    ∀ (X : UnreachedPqxdhPrimitives) (P : Party) (me : LocalIdentity) (k : ResponderPreKeySecrets) (m : PreKeyMessageFields),
      k.spkId = m.spkId → k.kpkId = m.kpkId → (∀ i sk j, k.opk = some (i, sk) → m.opkId = some j → i = j) → k.opk.isSome = m.opkId.isSome →
      let ourIk : IdentityKey := ⟨(keyPairOf realCrypto me.idPriv).publicKey⟩
      let ourIdSk := (keyPairOf realCrypto me.idPriv).privateKey
      let ourSpk := keyPairOf realCrypto k.spkPriv
      let ourOpk := k.opk.map fun (_, sk) => keyPairOf realCrypto sk
      match SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams me k m) with
      | none => ∃ e, pops.bobEval ourIk ourIdSk ourSpk ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩ k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList) ourOpk false ourSpk = .error e
      | some dk => ∃ bobSd0,
          pops.bobEval ourIk ourIdSk ourSpk ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩ k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList) ourOpk false ourSpk = .ok bobSd0 ∧
          { bobSd0 with remoteRegistrationId := m.regId, localRegistrationId := me.regId } =
            .ofSession (pqSessionOf (responderRecordExtras me m)
              ⟨P, initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
                    (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey)), 1, [1]⟩)

/-! ## 4. Byte/Address/Store Helpers, Wire Bounds, Canonical PKSM, & SPQR Send Totality -/

private theorem getLsbD_bytesToKey32 (bs : List (BitVec 8)) :
    ∀ (j k : Nat), k < 8 → 8 * j + k < 256 → (bytesToKey32 bs).getLsbD (8 * j + k) = (bs[j]?.getD 0#8).getLsbD k := by
  have hstep (b : BitVec 8) (acc : BitVec 256) (m : Nat) (hm : m < 256) :
      ((acc <<< 8) ||| b.zeroExtend 256).getLsbD m = if m < 8 then b.getLsbD m else acc.getLsbD (m - 8) := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h8 : m < 8 <;> [simp [h8, hm]; simp [h8, hm, show 8 ≤ m by omega]]
  induction bs with
  | nil => intro j k _ _; simp [bytesToKey32]
  | cons b tl ih =>
    intro j k hk hlt; change ((bytesToKey32 tl <<< 8) ||| b.zeroExtend 256).getLsbD (8 * j + k) = _
    rw [hstep b (bytesToKey32 tl) (8 * j + k) hlt]
    cases j with | zero => simp [hk] | succ j' => simp [show ¬ (8 * (j' + 1) + k < 8) by omega, show 8 * (j' + 1) + k - 8 = 8 * j' + k by omega, ih j' k hk (by omega)]

theorem bytesToKey32_keyToBytes32 (x : BitVec 256) : bytesToKey32 (keyToBytes32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  have hm8 : m / 8 < (keyToBytes32 x).length := by simp [keyToBytes32]; omega
  rw [show m = 8 * (m / 8) + m % 8 from (Nat.div_add_mod m 8).symm, getLsbD_bytesToKey32 (keyToBytes32 x) (m / 8) (m % 8) (by omega) (by omega), getElem?_pos (keyToBytes32 x) (m / 8) hm8, Option.getD_some]
  simp only [keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb']; simp [show m % 8 < 8 by omega]

theorem keyToBytes32_bytesToKey32 {bs : List (BitVec 8)} (h : bs.length = 32) : keyToBytes32 (bytesToKey32 bs) = bs := by
  apply List.ext_getElem (by simp [keyToBytes32, h])
  intro j hj1 hj2; simp only [keyToBytes32, List.getElem_ofFn]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', getLsbD_bytesToKey32 bs j k hk (by simp [keyToBytes32] at hj1; omega), getElem?_pos bs j hj2, Option.getD_some]; simp [hk]

theorem bytesToKey_keyToBytes32 (x : BitVec 256) : bytesToKey (keyToBytes32 x) = x := bytesToKey32_keyToBytes32 x

private theorem bv8_zeroExtend32_truncate8 (d : BitVec 8) : (d.zeroExtend 32).truncate 8 = d := by apply BitVec.eq_of_toNat_eq; simp

theorem serializeAddrs_send_for (W : PEParams) (aA aB : Address) (hpair : ValidAddressPair aA aB) (P : Party) :
    serializeProtocolAddresses uuidTryParse (bytesOfString (addrOfParty aA aB P).name) ((BitVec.ofNat 8 (addrOfParty aA aB P).device).zeroExtend 32)
      (bytesOfString (addrOfParty aA aB P.other).name) ((BitVec.ofNat 8 (addrOfParty aA aB P.other).device).zeroExtend 32) = (pqxdhSessionParamsFor W aA aB).sendAddrs P := by
  unfold serializeProtocolAddresses pqxdhSessionParamsFor serializedAddressesFor
  rw [bv8_zeroExtend32_truncate8, bv8_zeroExtend32_truncate8, ← utf8_validCliName (validCliAddress_of_pair hpair P), ← utf8_validCliName (validCliAddress_of_pair hpair P.other)]; cases P <;> rfl

theorem serializeAddrs_expected_for (W : PEParams) (aA aB : Address) (hpair : ValidAddressPair aA aB) (P : Party) :
    serializeProtocolAddresses uuidTryParse (bytesOfString (addrOfParty aA aB P.other).name) ((BitVec.ofNat 8 (addrOfParty aA aB P.other).device).zeroExtend 32)
      (bytesOfString (addrOfParty aA aB P).name) ((BitVec.ofNat 8 (addrOfParty aA aB P).device).zeroExtend 32) = (pqxdhSessionParamsFor W aA aB).expectedAddrs P := by
  unfold serializeProtocolAddresses pqxdhSessionParamsFor serializedAddressesFor
  rw [bv8_zeroExtend32_truncate8, bv8_zeroExtend32_truncate8, ← utf8_validCliName (validCliAddress_of_pair hpair P.other), ← utf8_validCliName (validCliAddress_of_pair hpair P)]; cases P <;> rfl

theorem evalLoadSession_pqInputsFor {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {cmd : Cmd} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let entries := (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st cmd extra coins stdin))).entries
    let peerAddr := addrOfParty aA aB st.party.other
    evalLoadSession sops.sessDec entries [] (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device) =
      some (st.session.map fun (x, g) => ([], some (.ofSession (pqSessionOf x g)))) := by
  intro entries peerAddr
  have hget := (dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f).2.2.2.2.1
  unfold evalLoadSession; rw [ext_dirGetOpt_nil]
  change (match StoresDefs.dirGetOpt entries StoresDefs.sessionsDirBytes [] _ with | none => none | some [] => some none | some bs => (sops.sessDec bs).map some) = _
  rw [hget]
  cases hs : st.session with
  | none => rfl
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
    cases hrec : encodeRecordUnderExtras (fun _ => x) g with
    | nil => exact absurd hrec (by unfold encodeRecordUnderExtras msgField lenField; rw [show encodeKey 1 .lengthDelimited = [0x0a#8] by decide]; simp)
    | cons _ _ => dsimp only; rw [← hrec, hlaws.sessDec_record hR hsess]; rfl

theorem prostVarint_len_one {n : Nat} (hn : n < 128) : (CryptoGames.LibsignalSessionApi.Prost.varint n).length = 1 := by
  rw [prostVarint_eq_encodeVarint (by omega)]; unfold encodeVarint encodeVarintAux
  have hlt : (BitVec.ofNat 64 n).toNat < 128 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn
  rw [ite_eq_left_iff.mpr fun h => absurd hlt h]; rfl

theorem prostKey_len_one {t w : Nat} (hw : 8 * t + w < 128) : (CryptoGames.LibsignalSessionApi.Prost.key t w).length = 1 := prostVarint_len_one hw

private theorem mergeBytes_lt {wt : WireType} {bs v r : List (BitVec 8)} (h : mergeBytes wt bs = some (v, r)) : v.length < bs.length ∧ r.length ≤ bs.length := by
  unfold mergeBytes at h; split at h; · simp at h
  split at h; · simp at h
  rename_i len rest hv; split at h; · simp at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have := decodeVarint_length hv; simp only [List.length_take, List.length_drop]; omega

private theorem mergeUint32_le {wt : WireType} {bs r : List (BitVec 8)} {v : BitVec 32} (h : mergeUint32 wt bs = some (v, r)) : r.length ≤ bs.length := by
  unfold mergeUint32 at h; split at h; · simp at h
  split at h; · simp at h
  rename_i _ rest hv; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2 ▸ Nat.le_of_lt (decodeVarint_length hv)

private theorem decodeLoop_signal_lengths :
    ∀ (fuel n : Nat) (m0 m : ProtoSignalMessage) (bs : List (BitVec 8)),
      ((∀ v, m0.ciphertext = some v → v.length ≤ n) ∧ (∀ v, m0.pqRatchet = some v → v.length ≤ n)) →
      bs.length ≤ n → decodeLoop fuel m0 bs = some m →
      (∀ v, m.ciphertext = some v → v.length ≤ n) ∧ (∀ v, m.pqRatchet = some v → v.length ≤ n)
  | 0, _, m0, m, [], h0, _, hd => by injection hd with hd'; exact hd' ▸ h0
  | 0, _, _, _, _ :: _, _, _, hd => by simp [decodeLoop] at hd
  | _ + 1, _, m0, m, [], h0, _, hd => by injection hd with hd'; exact hd' ▸ h0
  | fuel + 1, n, m0, m, b :: bs', h0, hbs, hd => by
    simp only [decodeLoop] at hd
    cases hk : decodeKey (b :: bs') with | none => simp [hk] at hd | some p =>
      obtain ⟨⟨tag, wt⟩, rest⟩ := p; simp only [hk] at hd; have hrest := decodeKey_length hk
      cases hm : mergeField m0 tag wt rest with | none => simp [hm] at hd | some q =>
        obtain ⟨m', rest'⟩ := q; simp only [hm] at hd
        have hstep : ((∀ v, m'.ciphertext = some v → v.length ≤ n) ∧ (∀ v, m'.pqRatchet = some v → v.length ≤ n)) ∧ rest'.length ≤ rest.length := by
          unfold mergeField at hm; split at hm <;> simp only [Option.map_eq_some_iff] at hm <;> rcases hm with ⟨p', hv, he⟩ <;> injection he with hm' hr' <;> subst hm' hr'
          · exact ⟨h0, (mergeBytes_lt hv).2⟩
          · exact ⟨h0, mergeUint32_le hv⟩
          · exact ⟨h0, mergeUint32_le hv⟩
          · have ⟨h1, h2⟩ := mergeBytes_lt hv; exact ⟨⟨by rintro _ ⟨rfl⟩; omega, h0.2⟩, h2⟩
          · have ⟨h1, h2⟩ := mergeBytes_lt hv; exact ⟨⟨h0.1, by rintro _ ⟨rfl⟩; omega⟩, h2⟩
          · exact ⟨h0, (mergeBytes_lt hv).2⟩
          · exact ⟨h0, (skip_length _).1 _ _ _ _ _ hv⟩
        exact decodeLoop_signal_lengths fuel n m' m rest' hstep.1 (by omega) hd

private theorem decodeProtoLoop_pksm_lengths :
    ∀ (fuel n : Nat) (m0 m : ProtoPreKeySignalMessage) (bs : List (BitVec 8)),
      ((∀ v, m0.message = some v → v.length < n) ∧ (∀ v, m0.kyberCiphertext = some v → v.length < n)) →
      bs.length ≤ n → decodeProtoLoop fuel m0 bs = some m →
      (∀ v, m.message = some v → v.length < n) ∧ (∀ v, m.kyberCiphertext = some v → v.length < n)
  | 0, _, m0, m, [], h0, _, hd => by injection hd with hd'; exact hd' ▸ h0
  | 0, _, _, _, _ :: _, _, _, hd => by simp [decodeProtoLoop] at hd
  | _ + 1, _, m0, m, [], h0, _, hd => by injection hd with hd'; exact hd' ▸ h0
  | fuel + 1, n, m0, m, b :: bs', h0, hbs, hd => by
    simp only [decodeProtoLoop] at hd
    cases hk : decodeKey (b :: bs') with | none => simp [hk] at hd | some p =>
      obtain ⟨⟨tag, wt⟩, rest⟩ := p; simp only [hk] at hd; have hrest := decodeKey_length hk
      cases hm : mergeProtoField m0 tag wt rest with | none => simp [hm] at hd | some q =>
        obtain ⟨m', rest'⟩ := q; simp only [hm] at hd
        have hstep : ((∀ v, m'.message = some v → v.length < n) ∧ (∀ v, m'.kyberCiphertext = some v → v.length < n)) ∧ rest'.length ≤ rest.length := by
          unfold mergeProtoField at hm; split at hm <;> simp only [Option.map_eq_some_iff] at hm <;> rcases hm with ⟨p', hv, he⟩ <;> injection he with hm' hr' <;> subst hm' hr'
          · exact ⟨h0, mergeUint32_le hv⟩
          · exact ⟨h0, (mergeBytes_lt hv).2⟩
          · exact ⟨h0, (mergeBytes_lt hv).2⟩
          · have ⟨h1, h2⟩ := mergeBytes_lt hv; exact ⟨⟨by rintro _ ⟨rfl⟩; omega, h0.2⟩, h2⟩
          · exact ⟨h0, mergeUint32_le hv⟩
          · exact ⟨h0, mergeUint32_le hv⟩
          · exact ⟨h0, mergeUint32_le hv⟩
          · have ⟨h1, h2⟩ := mergeBytes_lt hv; exact ⟨⟨h0.1, by rintro _ ⟨rfl⟩; omega⟩, h2⟩
          · exact ⟨h0, (skip_length _).1 _ _ _ _ _ hv⟩
        exact decodeProtoLoop_pksm_lengths fuel n m' m rest' hstep.1 (by omega) hd

theorem signalMessage_tryFrom_bounds {body : List (BitVec 8)} {sm : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec body = .ok sm) :
    sm.serialized = body ∧ 9 ≤ sm.serialized.length ∧ sm.ciphertext.length ≤ body.length ∧ sm.pqRatchet.length ≤ body.length := by
  unfold SignalMessage.tryFrom at h; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hmac : macLength = 8 := rfl; split_ifs at h with hshort hv1 hv2
  cases hd : protoSignalCodec.decode ((body.take (body.length - macLength)).drop 1) with | none => rw [hd] at h; cases h | some p =>
    rw [hd] at h; dsimp only at h
    rcases hrk : p.ratchetKey with _ | rk; · rw [hrk] at h; cases h
    rw [hrk] at h; dsimp only at h
    rcases hpk : PublicKey.deserialize rk with _ | pk; · rw [hpk] at h; cases h
    rw [hpk] at h; dsimp only at h
    rcases hctr : p.counter with _ | ctr; · rw [hctr] at h; cases h
    rw [hctr] at h; dsimp only at h
    rcases hct : p.ciphertext with _ | ct; · rw [hct] at h; cases h
    rw [hct] at h; injection h with hsm; subst hsm
    have hslice_le : ((body.take (body.length - macLength)).drop 1).length ≤ body.length := by simp only [List.length_drop, List.length_take]; omega
    have ⟨hct_le, hpq_le⟩ := decodeLoop_signal_lengths _ body.length emptyProtoSignalMessage p _ ⟨by simp [emptyProtoSignalMessage], by simp [emptyProtoSignalMessage]⟩ hslice_le hd
    dsimp only; refine ⟨rfl, by omega, hct_le ct hct, ?_⟩; cases hpq : p.pqRatchet <;> [simp; exact hpq_le _ hpq]

theorem pksmParse_bounds {body : List (BitVec 8)} {pm : PreKeySignalMessage} (h : pksmParse body = some pm) :
    pm.serialized = body ∧ (pm.messageVersion = 3#8 ∨ pm.messageVersion = 4#8) ∧
    (pm.messageVersion = 4#8 → ∃ kp, pm.kyberPayload = some kp) ∧ 9 ≤ pm.message.serialized.length ∧
    pm.message.serialized.length < body.length ∧ pm.message.ciphertext.length < body.length ∧
    pm.message.pqRatchet.length < body.length ∧ (∀ kp, pm.kyberPayload = some kp → kp.ciphertext.length < body.length) := by
  cases body with
  | nil => simp [pksmParse] at h
  | cons vb rest =>
    dsimp only [pksmParse] at h; split_ifs at h with hver
    cases hd : decodeProto rest with | none => rw [hd] at h; cases h | some m =>
      rw [hd] at h; dsimp only at h
      rcases hbk : m.baseKey with _ | bk; · rw [hbk] at h; cases h
      rcases hik : m.identityKey with _ | ik; · rw [hbk, hik] at h; cases h
      rcases hmsg : m.message with _ | msg; · rw [hbk, hik, hmsg] at h; cases h
      rcases hsid : m.signedPreKeyId with _ | sid; · rw [hbk, hik, hmsg, hsid] at h; cases h
      rw [hbk, hik, hmsg, hsid] at h; dsimp only at h; split_ifs at h with hkyb
      rcases h1 : PublicKey.deserialize bk with _ | baseKey; · rw [h1] at h; cases h
      rcases h2 : PublicKey.deserialize ik with _ | idKey; · rw [h1, h2] at h; cases h
      rcases h3 : SignalMessage.tryFrom protoSignalCodec msg with _ | inner; · rw [h1, h2, h3] at h; cases h
      rw [h1, h2, h3] at h; injection h with hpm; subst hpm
      have hflt := decodeProtoLoop_pksm_lengths _ rest.length emptyProto m rest ⟨by simp [emptyProto], by simp [emptyProto]⟩ (Nat.le_refl _) hd
      have hmsg_lt : msg.length < (vb :: rest).length := Nat.lt_succ_of_lt (hflt.1 msg hmsg)
      obtain ⟨hser_in, h9, hct_le, hpq_le⟩ := signalMessage_tryFrom_bounds h3
      have hver34 : vb >>> 4 = 3#8 ∨ vb >>> 4 = 4#8 := by
        rw [show preKyberVersion = 3#8 from rfl, show currentVersion = 4#8 from rfl, not_or, BitVec.not_lt, BitVec.not_lt, BitVec.le_def, BitVec.le_def] at hver
        have h3n : (3#8 : BitVec 8).toNat = 3 := rfl; have h4n : (4#8 : BitVec 8).toNat = 4 := rfl
        rcases (by omega : (vb >>> 4).toNat = 3 ∨ (vb >>> 4).toNat = 4) with h3' | h4'
        · exact .inl (BitVec.eq_of_toNat_eq (h3'.trans h3n.symm))
        · exact .inr (BitVec.eq_of_toNat_eq (h4'.trans h4n.symm))
      dsimp only; refine ⟨rfl, hver34, ?_, h9, hser_in ▸ hmsg_lt, by omega, by omega, ?_⟩
      · intro hv4; rw [hv4] at hkyb
        simp only [kyberOk, show decide ((4#8 : BitVec 8) ≤ preKyberVersion) = false from rfl, Bool.and_false, Bool.or_false, Bool.and_eq_true, Option.isSome_iff_exists] at hkyb
        rcases hkyb with ⟨⟨kid, hkid⟩, ⟨kct, hkct⟩⟩; exact ⟨⟨kid, kct⟩, by simp [kyberPayloadOf, hkid, hkct]⟩
      · intro kp hkp; cases hkid : m.kyberPreKeyId <;> cases hkct : m.kyberCiphertext <;> simp [kyberPayloadOf, hkid, hkct] at hkp
        subst hkp; exact Nat.lt_succ_of_lt (hflt.2 _ hkct)

private def PksmLoopsTo (m0 : ProtoPreKeySignalMessage) (bs : List (BitVec 8)) (r : ProtoPreKeySignalMessage) : Prop :=
  ∀ n, bs.length ≤ n → decodeProtoLoop n m0 bs = some r

private theorem pksmLoopsTo_field {m0 m1 r : ProtoPreKeySignalMessage} (t : Nat) (wt : WireType)
    (h1 : 1 ≤ t) (h2 : t < 2 ^ 28) (body rest : List (BitVec 8))
    (hmerge : mergeProtoField m0 t wt (body ++ rest) = some (m1, rest)) (h : PksmLoopsTo m1 rest r) :
    PksmLoopsTo m0 (encodeKey t wt ++ (body ++ rest)) r := by
  intro n hn; cases hk_eq : encodeKey t wt with
  | nil => exact absurd hk_eq (encodeVarint_ne_nil _)
  | cons kb krest =>
    cases n with | zero => simp [hk_eq] at hn | succ fuel =>
      have hlen : rest.length ≤ fuel := by rw [hk_eq] at hn; simp only [List.cons_append, List.length_cons, List.length_append] at hn; omega
      rw [List.cons_append]; simp only [decodeProtoLoop]; rw [← List.cons_append, ← hk_eq, decodeKey_encodeKey t wt (body ++ rest) h1 h2]; dsimp only; rw [hmerge]; exact h fuel hlen

private theorem prostKey_u32_eq (t : Nat) (h : 8 * t < 2 ^ 64) (v : BitVec 32) :
    uint32Field t (some v) = encodeKey t .varint ++ encodeVarint (v.zeroExtend 64) := by
  dsimp only [uint32Field, CryptoGames.LibsignalSessionApi.Prost.key, encodeKey]
  rw [Nat.add_zero, prostVarint_eq_encodeVarint h, prostVarint_eq_encodeVarint (by have := v.isLt; omega), show WireType.varint.toNat = 0 from rfl, Nat.add_zero, Nat.mul_comm 8 t]
  congr 2; apply BitVec.eq_of_toNat_eq; simp

private theorem prostKey_bytes_eq (t : Nat) (h : 8 * t + 2 < 2 ^ 64) {b : List (BitVec 8)} (hb : b.length < 2 ^ 64) :
    bytesField t (some b) = encodeKey t .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 b.length) ++ b) := by
  dsimp only [bytesField, CryptoGames.LibsignalSessionApi.Prost.key, encodeKey]
  rw [prostVarint_eq_encodeVarint h, prostVarint_eq_encodeVarint hb, show WireType.lengthDelimited.toNat = 2 from rfl, Nat.mul_comm 8 t, List.append_assoc]

private theorem decodeProto_canonical (m : PreKeyMessageFields) (hin : m.inner.length < 2 ^ 64) :
    let pm0 : ProtoPreKeySignalMessage :=
      { registrationId := some m.regId, preKeyId := m.opkId, signedPreKeyId := some m.spkId,
        kyberPreKeyId := some m.kpkId, kyberCiphertext := some (kyberKey m.kyberCt),
        baseKey := some (djbKey m.baseKey), identityKey := some (djbKey m.idPub), message := some m.inner }
    decodeProto pm0.encode = some pm0 := by
  intro pm0; suffices hloop : PksmLoopsTo emptyProto pm0.encode pm0 from hloop _ (Nat.le_refl _)
  dsimp only [pm0, ProtoPreKeySignalMessage.encode]
  have hdjb32 (v : List.Vector (BitVec 8) 32) : (djbKey v).length < 2 ^ 64 := by simp [djbKey]
  have hkyb (v : List.Vector (BitVec 8) 1568) : (kyberKey v).length < 2 ^ 64 := by simp [kyberKey]
  rw [prostKey_bytes_eq 2 (by omega) (hdjb32 m.baseKey), prostKey_bytes_eq 3 (by omega) (hdjb32 m.idPub),
      prostKey_bytes_eq 4 (by omega) hin, prostKey_u32_eq 5 (by omega) m.regId,
      prostKey_u32_eq 6 (by omega) m.spkId, prostKey_u32_eq 7 (by omega) m.kpkId, prostKey_bytes_eq 8 (by omega) (hkyb m.kyberCt)]
  let m1 : ProtoPreKeySignalMessage := { emptyProto with preKeyId := m.opkId }
  let m2 : ProtoPreKeySignalMessage := { m1 with baseKey := some (djbKey m.baseKey) }
  let m3 : ProtoPreKeySignalMessage := { m2 with identityKey := some (djbKey m.idPub) }
  let m4 : ProtoPreKeySignalMessage := { m3 with message := some m.inner }
  let m5 : ProtoPreKeySignalMessage := { m4 with registrationId := some m.regId }
  let m6 : ProtoPreKeySignalMessage := { m5 with signedPreKeyId := some m.spkId }
  let m7 : ProtoPreKeySignalMessage := { m6 with kyberPreKeyId := some m.kpkId }
  let b2 := encodeVarint (BitVec.ofNat 64 (djbKey m.baseKey).length) ++ djbKey m.baseKey
  let b3 := encodeVarint (BitVec.ofNat 64 (djbKey m.idPub).length) ++ djbKey m.idPub
  let b4 := encodeVarint (BitVec.ofNat 64 m.inner.length) ++ m.inner
  let b5 := encodeVarint (m.regId.zeroExtend 64); let b6 := encodeVarint (m.spkId.zeroExtend 64); let b7 := encodeVarint (m.kpkId.zeroExtend 64)
  let b8 := encodeVarint (BitVec.ofNat 64 (kyberKey m.kyberCt).length) ++ kyberKey m.kyberCt
  have h8 : PksmLoopsTo m7 (encodeKey 8 .lengthDelimited ++ (b8 ++ [])) pm0 :=
    pksmLoopsTo_field (m0 := m7) (m1 := pm0) 8 .lengthDelimited (by decide) (by decide) b8 []
      (by dsimp only [b8, m7, m6, m5, m4, m3, m2, m1, emptyProto, pm0, mergeProtoField]; rw [List.append_assoc, mergeBytes_encode _ [] (hkyb m.kyberCt)]; rfl) (fun n _ => by cases n <;> rfl)
  rw [List.append_nil] at h8
  have h7 := pksmLoopsTo_field (m0 := m6) (m1 := m7) 7 .varint (by decide) (by decide) b7 _ (by simp [b7, m7, mergeProtoField, mergeUint32_encode]) h8
  have h6 := pksmLoopsTo_field (m0 := m5) (m1 := m6) 6 .varint (by decide) (by decide) b6 _ (by simp [b6, m6, mergeProtoField, mergeUint32_encode]) h7
  have h5 := pksmLoopsTo_field (m0 := m4) (m1 := m5) 5 .varint (by decide) (by decide) b5 _ (by simp [b5, m5, mergeProtoField, mergeUint32_encode]) h6
  have h4 := pksmLoopsTo_field (m0 := m3) (m1 := m4) 4 .lengthDelimited (by decide) (by decide) b4 _ (by simp [b4, m4, mergeProtoField, List.append_assoc, mergeBytes_encode _ _ hin]) h5
  have h3 := pksmLoopsTo_field (m0 := m2) (m1 := m3) 3 .lengthDelimited (by decide) (by decide) b3 _ (by simp [b3, m3, mergeProtoField, List.append_assoc, mergeBytes_encode _ _ (hdjb32 m.idPub)]) h4
  have h2 := pksmLoopsTo_field (m0 := m1) (m1 := m2) 2 .lengthDelimited (by decide) (by decide) b2 _ (by simp [b2, m2, mergeProtoField, List.append_assoc, mergeBytes_encode _ _ (hdjb32 m.baseKey)]) h3
  dsimp only [b2, b3, b4, b5, b6, b7, b8] at h2; simp only [List.append_assoc] at h2
  cases hopk : m.opkId with
  | none =>
    have hm1 : m1 = emptyProto := by dsimp [m1, emptyProto]; rw [hopk]
    rw [hm1] at h2; dsimp only [pm0] at h2 ⊢; rw [hopk] at h2; simpa only [uint32Field, List.nil_append, List.append_assoc] using h2
  | some opk =>
    have hm1 : m1 = { emptyProto with preKeyId := some opk } := by dsimp [m1]; rw [hopk]
    rw [hm1] at h2; dsimp only [pm0] at h2 ⊢; rw [hopk] at h2; rw [prostKey_u32_eq 1 (by omega) opk]; simp only [List.append_assoc]
    exact pksmLoopsTo_field (m0 := emptyProto) (m1 := { emptyProto with preKeyId := some opk }) 1 .varint (by decide) (by decide) (encodeVarint (opk.zeroExtend 64)) _ (by simp [mergeProtoField, mergeUint32_encode]) h2

theorem deserialize_djbKey (v : List.Vector (BitVec 8) 32) : PublicKey.deserialize (djbKey v) = .ok ⟨v⟩ := by
  unfold PublicKey.deserialize djbKey
  have hne : ¬ ((5#8 : BitVec 8) ≠ djbType) := by decide
  have h32 : 32 ≤ v.toList.length := by simp [List.Vector.toList_length]
  simp only [hne, ↓reduceIte, h32, ↓reduceDIte, Except.ok.injEq]; congr 1; apply Subtype.ext; exact List.take_of_length_le (Nat.le_of_eq v.2)

theorem pksmParse_canonical_bytes (m : PreKeyMessageFields) (hin : m.inner.length < 2 ^ 64) :
    (∀ e, SignalMessage.tryFrom protoSignalCodec m.inner = .error e → pksmParse m.bytes = none) ∧
    (∀ inner, SignalMessage.tryFrom protoSignalCodec m.inner = .ok inner →
      ∃ pm, pksmParse m.bytes = some pm ∧ pkToE? pm = some m ∧ pm.message = inner ∧
        pm.serialized = m.bytes ∧ pm.messageVersion = 4#8 ∧ pm.registrationId = m.regId ∧
        pm.preKeyId = m.opkId ∧ pm.signedPreKeyId = m.spkId ∧
        pm.kyberPayload = some ⟨m.kpkId, kyberKey m.kyberCt⟩ ∧ pm.baseKey = ⟨m.baseKey⟩ ∧ pm.identityKey = ⟨⟨m.idPub⟩⟩) := by
  have hd := decodeProto_canonical m hin
  have hv_ok : ¬ ((versionByte currentVersion >>> 4) < preKyberVersion ∨ currentVersion < (versionByte currentVersion >>> 4)) := by decide
  have hv4 : versionByte currentVersion >>> 4 = 4#8 := by decide
  have hkyb_ok : kyberOk (versionByte currentVersion >>> 4)
      { registrationId := some m.regId, preKeyId := m.opkId, signedPreKeyId := some m.spkId,
        kyberPreKeyId := some m.kpkId, kyberCiphertext := some (kyberKey m.kyberCt),
        baseKey := some (djbKey m.baseKey), identityKey := some (djbKey m.idPub), message := some m.inner } = true := rfl
  refine ⟨fun e he => ?_, fun inner hok => ?_⟩
  · dsimp only [PreKeyMessageFields.bytes, pksmParse]; rw [ite_eq_right_iff.mpr fun h => absurd h hv_ok, hd]; dsimp only
    rw [ite_eq_left_iff.mpr fun h => absurd hkyb_ok h, deserialize_djbKey m.baseKey, deserialize_djbKey m.idPub, he]
  · refine ⟨{ messageVersion := versionByte currentVersion >>> 4, registrationId := m.regId, preKeyId := m.opkId,
              signedPreKeyId := m.spkId, kyberPayload := some ⟨m.kpkId, kyberKey m.kyberCt⟩,
              baseKey := ⟨m.baseKey⟩, identityKey := ⟨⟨m.idPub⟩⟩, message := inner, serialized := m.bytes },
            ?_, ?_, rfl, rfl, hv4, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [PreKeyMessageFields.bytes, pksmParse]; rw [ite_eq_right_iff.mpr fun h => absurd h hv_ok, hd]; dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hkyb_ok h, deserialize_djbKey m.baseKey, deserialize_djbKey m.idPub, hok]; rfl
    · unfold pkToE? kyberKey pkVecTag?; rw [hv4]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.Vector.toList_length, and_self, ↓reduceDIte, Option.some.injEq]
      rw [(signalMessage_tryFrom_bounds hok).1]; cases m; rfl

theorem sessMatchesPm_iff_pqSessionMatches (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (hpk : pkToE? pm = some m) :
    SessMatchesPm (pqSessionOf x g) pm ↔ CryptoVerification.SignalSession.PqSessionMatches x g m := by
  unfold pkToE? at hpk; split_ifs at hpk with hv4; have hmv : pm.messageVersion = 4#8 := Classical.not_not.mp hv4
  rcases hkp : pm.kyberPayload with _ | kp; · rw [hkp] at hpk; cases hpk
  rw [hkp] at hpk; dsimp only at hpk
  rcases hct : pkVecTag? 8#8 1568 kp.ciphertext with _ | ct; · rw [hct] at hpk; cases hpk
  rw [hct] at hpk; injection hpk with hm_eq; subst hm_eq
  unfold SessMatchesPm pqSessionOf CryptoVerification.SignalSession.PqSessionMatches SessionState.version; dsimp only
  rw [hmv, show (4#8 : BitVec 8).zeroExtend 32 = 4#32 from rfl, show pm.baseKey.serialize = djbKey pm.baseKey.bytes from rfl]
  exact ⟨fun ⟨hv, habk⟩ => ⟨habk, by split_ifs at hv <;> [cases hv; exact hv]⟩, fun ⟨habk, hsv⟩ => by rw [hsv]; exact ⟨rfl, habk⟩⟩

theorem canonical_bytes_length_le (m : PreKeyMessageFields) (hin : m.inner.length + 2048 < 2 ^ 32) : m.bytes.length < 2 ^ 32 := by
  have hp2 : (2 ^ 32 : Nat) = 4294967296 := rfl
  have hdjb (t : Nat) (ht : 8 * t + 2 < 128) (v : List.Vector (BitVec 8) 32) : (bytesField t (some (djbKey v))).length ≤ 53 := by
    unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one ht, show (djbKey v).length = 33 by simp [djbKey], prostVarint_len_one (by omega)]; omega
  have hu32 (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) : (uint32Field t o).length ≤ 11 := by
    cases o with | none => simp [uint32Field] | some v =>
      unfold uint32Field; rw [List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
      have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat); unfold encodeVarint; omega
  have h1 := hu32 1 (by omega) m.opkId; have h2 := hdjb 2 (by omega) m.baseKey; have h3 := hdjb 3 (by omega) m.idPub
  have h4 : (bytesField 4 (some m.inner)).length ≤ m.inner.length + 11 := by
    unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by omega)]
    have := varintAux_len_le 10 (BitVec.ofNat 64 m.inner.length); unfold encodeVarint; omega
  have h5 := hu32 5 (by omega) (some m.regId); have h6 := hu32 6 (by omega) (some m.spkId); have h7 := hu32 7 (by omega) (some m.kpkId)
  have h8 : (bytesField 8 (some (kyberKey m.kyberCt))).length ≤ 1580 := by
    unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one (by omega),
      show (kyberKey m.kyberCt).length = 1569 by rw [kyberKey, List.length_cons, List.Vector.toList_length],
      prostVarint_eq_encodeVarint (by decide), show (encodeVarint (BitVec.ofNat 64 1569)).length = 2 from rfl]; omega
  unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode; dsimp only; rw [List.length_cons]; repeat rw [List.length_append]
  omega

private theorem dite_true {α : Sort _} {P : Prop} [inst : Decidable P] (h : P) (t : P → α) (e : ¬ P → α) : (if hp : P then t hp else e hp) = t h := by
  cases inst with | isFalse hn => exact absurd h hn | isTrue _ => rfl

theorem evalDhRatchetStep_eq {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (rs : RatchetState) (theirEk : PublicKey) (rc : BitVec 256) :
    HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk (keyToBytes32 rc) =
      (Mut.exec (RatchetState.dhRatchetStep realCrypto theirEk rc) rs).1.toOption.map
        (fun ck => ((Mut.exec (RatchetState.dhRatchetStep realCrypto theirEk rc) rs).2, ck)) ∧
    RatchetDefs.evalDhRatchetStep pops rs theirEk (keyToBytes32 rc) =
      HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk (keyToBytes32 rc) := by
  refine ⟨?_, rfl⟩; unfold HandshakeTryDecrypt0.evalDhRatchetStep RatchetState.dhRatchetStep
  rw [mut_exec_bind, show Mut.exec (get : Mut RatchetState _) rs = (.ok rs, rs) from rfl]; dsimp only
  cases hsc : rs.senderChain with
  | none => rfl
  | some oldSc =>
    dsimp only; rw [mut_exec_bind, show Mut.exec RatchetState.takeRootKey rs = (.ok rs.rootKey, { rs with rootKey := 0 }) from rfl]; dsimp only
    rw [hlaws.createChainEval_eq, mut_exec_bind, mut_exec_liftE]
    cases hcc1 : rootCreateChain realCrypto rs.rootKey theirEk oldSc.ratchetKey.privateKey with
    | error _ => rfl
    | ok pair1 =>
      rcases pair1 with ⟨rk1, recvCk⟩; dsimp only [Except.map]
      have hlen32 : (keyToBytes32 rc).length = 32 := by simp [keyToBytes32]
      have h32 : ((keyToBytes32 rc).take 32).length = 32 := by simp [hlen32]
      rw [dite_true h32]
      have hvec : (⟨(keyToBytes32 rc).take 32, h32⟩ : List.Vector (BitVec 8) 32) = keyToBytesVec32 rc := Subtype.ext (by simp [keyToBytesVec32, List.take_of_length_le (Nat.le_of_eq hlen32)])
      have hkp : (⟨⟨⟨x25519Pubkey (clampScalar ⟨(keyToBytes32 rc).take 32, h32⟩).toList, HandshakeTryDecrypt0.hs_x25519Pubkey_len _⟩⟩, ⟨clampScalar ⟨(keyToBytes32 rc).take 32, h32⟩⟩⟩ : KeyPair) = KeyPair.generate realCrypto rc := by
        unfold KeyPair.generate realCrypto x25519PubFromSecretRef; dsimp only; rw [hvec]
      have hpriv : (⟨clampScalar ⟨(keyToBytes32 rc).take 32, h32⟩⟩ : PrivateKey) = (KeyPair.generate realCrypto rc).privateKey := by rw [← hkp]
      rw [hlaws.createChainEval_eq, mut_exec_bind, mut_exec_liftE]
      conv_lhs => rw [hkp]; rw [hpriv]
      cases rootCreateChain realCrypto rk1 theirEk (KeyPair.generate realCrypto rc).privateKey with
      | error _ => rfl
      | ok pair2 =>
        rcases pair2 with ⟨rk2, sendCk⟩; dsimp only [Except.map]; rw [bytesToKey32_keyToBytes32, mut_exec_bind, hlaws.dhRatchetEvict_eq]
        change some _ = (Except.toOption (.ok recvCk)).map _; dsimp only [Except.toOption, Option.map]; congr 2
        cases rs; dsimp only [RatchetState.evictReceiverChains, show maxReceiverChains = 5 from rfl, ↓reduceIte]
        congr 1; by_cases hi : oldSc.chainKey.index = 0#32 <;> simp [hi]

theorem decodeIdentityKey_serialize (ik : IdentityKey) : decodeIdentityKey ik.serialize = .ok ik := by
  cases ik with | mk pk => cases pk with | mk v => exact congrArg (Except.map IdentityKey.mk) (deserialize_djbKey v)

private theorem braid_send_ok (F : ShaCompress) (K : MlKem) (hK : Encaps1Total K) (st : St F) (tape : Bytes) (hbok : BOk st) (htape : 64 ≤ tape.length) :
    ∃ v tape', st.send K tape = .ok (v, tape') := by
  have hnc_ok {len : Nat} {e} (hwf : EncWF len e) (hle : len ≤ 2 ^ 20) : ∃ e' c, spqrPolyApi.next_chunk e = .ok (e', c) :=
    let ⟨e', c, hnc, _⟩ := st_encNext len e hwf hle; ⟨e', c, by simp [spqrPolyApi, hnc, Except.mapError]⟩
  have hexp_ok (site : String) {msg : Bytes} (hev : msg.length % 2 = 0) (hle : msg.length ≤ 2 ^ 20) :
      ∃ e, expectEncodeBytes spqrPolyApi site msg = .ok e ∧ EncWF msg.length e :=
    let ⟨e, henc, hwf⟩ := st_encNew msg hev hle
    ⟨e, by simp [expectEncodeBytes, spqrPolyApi, henc, Except.mapError, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic], hwf⟩
  cases st with
  | ekSentCt1Received _ | noHeaderReceived _ | ct1Acknowledged _ => exact ⟨_, _, rfl⟩
  | keysSampled _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | headerSent _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2.1 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.send_ek_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct1Received _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.send_ek_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct1Sampled _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2.1 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.send_ct1_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ekReceivedCt1Sampled _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct2Sampled _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.send_ct2_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | keysUnsampled s =>
    have htake64 : (tape.take KEY_GENERATION_SEED_SIZE).length = KEY_GENERATION_SEED_SIZE := by simp [KEY_GENERATION_SEED_SIZE]; omega
    let seed : List.Vector (BitVec 8) KEY_GENERATION_SEED_SIZE := ⟨tape.take KEY_GENERATION_SEED_SIZE, htake64⟩; let ktr := K.fromSeed seed
    have hgen : generate K tape = .ok ({ ek := ktr.2.1.toList, dk := ktr.2.2.toList, hdr := ktr.1.toList }, tape.drop KEY_GENERATION_SEED_SIZE) := by simp [generate, bytesToVector?, htake64, seed, ktr]
    have hhdr64 : ktr.1.toList.length = 64 := ktr.1.2
    have hmac : (spqrAuthApi F).mac_hdr s.uc.auth s.uc.epoch ktr.1.toList = .ok (Authenticator.macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList) :=
      Authenticator.macHdr_of_lt F s.uc.auth s.uc.epoch ktr.1.toList (by have := hbok.2; omega) (by rw [List.length_append, List.length_append, show Authenticator.hdrLabel.length = 33 by decide, show (toBEBytes 8 s.uc.epoch).length = 8 by simp [toBEBytes], hhdr64]; decide)
    have hmac_len : (Authenticator.macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList).length = 32 := Authenticator.length_macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList
    have hfull_len : (ktr.1.toList ++ Authenticator.macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList).length = 96 := by rw [List.length_append, hhdr64, hmac_len]
    obtain ⟨e0, henc, hwf0⟩ := hexp_ok "v1/chunked/send_ek.rs:63" (by rw [hfull_len]) (by rw [hfull_len]; decide)
    obtain ⟨_, _, hnc⟩ := hnc_ok hwf0 (by rw [hfull_len]; decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header]
    rw [hgen]; dsimp only [Bind.bind, Except.bind]; rw [hmac]; dsimp only [Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic]
    rw [henc]; dsimp only [Bind.bind, Except.bind]; rw [hnc]; exact ⟨_, _, rfl⟩
  | headerReceived s =>
    have htake32 : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE := by simp [SHARED_SECRET_SIZE]; omega
    let rand : List.Vector (BitVec 8) SHARED_SECRET_SIZE := ⟨tape.take SHARED_SECRET_SIZE, htake32⟩
    obtain ⟨⟨ct1V, esV, ssV⟩, henc1⟩ := Option.isSome_iff_exists.mp (hK s.uc.hdr rand hbok.2.1)
    have hencaps : encaps1 K s.uc.hdr tape = .ok ((ct1V.toList, esV.toList, ssV.toList), tape.drop SHARED_SECRET_SIZE) := by simp [encaps1, bytesToVector?, htake32, rand, henc1]
    have hhkdf : (spqrAuthApi F).hkdf_to_vec (List.replicate 32 0#8) ssV.toList (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) 32 =
        .ok (hkdfToVecUnchecked F (List.replicate 32 0#8) ssV.toList (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) 32) :=
      hkdfToVec_of_le F (List.replicate 32 0#8) ssV.toList (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) (okmLen := 32) (by decide)
    obtain ⟨e0, henc, hwf0⟩ := hexp_ok "v1/chunked/send_ct.rs:131" (msg := ct1V.toList) (by rw [List.Vector.toList_length]) (by rw [List.Vector.toList_length]; decide)
    obtain ⟨_, _, hnc⟩ := hnc_ok hwf0 (by rw [List.Vector.toList_length]; decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1]
    rw [hencaps]; dsimp only [Bind.bind, Except.bind]; rw [hhkdf]; dsimp only [Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic, spqrAuthApi]
    rw [henc]; dsimp only [Bind.bind, Except.bind]; rw [hnc]; exact ⟨_, _, rfl⟩

private theorem spqr_send_some_of_tightW (F : ShaCompress) (K : MlKem) (hK : Encaps1Total K)
    {bytes tape : Bytes} {w : TopWitness F} (hw : TopStateTightW F K bytes w) (h64 : 64 ≤ tape.length)
    (hnp : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) bytes tape = false) :
    ((spqrV1 F K).send bytes tape).isSome = true := by
  have hsize : bytes.length < 2 ^ 64 := by have := topStateTightW_length_le F K hw; omega
  have hcodec := st_bCodec F w.st hw.hbok.1
  obtain ⟨⟨m, key, st'⟩, tape', hsendB⟩ := braid_send_ok F K hK w.st tape hw.hbok.1 h64
  have hep_pos : 1 ≤ w.st.epoch.toNat := by have := hw.htop.hsendLe; omega
  obtain ⟨hm_ep, _, -, -⟩ := send_facts F K w.st st' tape tape' m key hsendB
  have htop := send_topBytes F K w.st st' w.vn? w.ch? tape tape' m key (hw.htop.hbytes ▸ hsize) hcodec hsendB
  let secret' : Nat → Bytes := match key with | none => w.secret | some es => Function.update w.secret (chainCur w.st + 1) es.secret
  have hok' : ChainOk F w.authKey w.dir secret' w.sendCtr w.recvSet w.chE :=
    chainOk_congr F w.authKey w.dir w.secret secret' w.sendCtr w.recvSet w.chE hw.htop.hok
      (fun e _ he => by have := hw.htop.hcur; cases key with | none => rfl | some _ => exact Function.update_of_ne (by omega) _ _)
  have hsec : ∀ es, key = some es → es.secret = secret' es.epoch.toNat := fun es hk => by
    subst hk; obtain ⟨hes_ep, -⟩ := chainCur_send_key F K w.st st' tape tape' m es hep_pos hsendB
    change es.secret = Function.update w.secret (chainCur w.st + 1) es.secret es.epoch.toNat; rw [hes_ep, Function.update_self]
  obtain ⟨chain1, hadd, hok1, _, hsend1, hle1⟩ :=
    tsnd_send_addEpoch F K w.authKey w.dir secret' w.st st' w.sendCtr w.recvSet w.chE hok' hw.htop.hcur hep_pos tape tape' m key hsendB hsec
  have he_ne0 : (m.epoch == 0#64) = false := by rw [beq_eq_false_iff_ne]; intro h0; have : m.epoch.toNat = 0 := congrArg BitVec.toNat h0; rw [hm_ep] at this; omega
  have hebv_nat : (m.epoch - 1#64).toNat = w.st.epoch.toNat - 1 := by
    rw [hm_ep, BitVec.toNat_sub_of_le]
    · rfl
    · show 1 ≤ w.st.epoch.toNat; exact hep_pos
  by_cases hctr_lt : w.sendCtr (w.st.epoch.toNat - 1) + 1 < 2 ^ 32
  · have hpt' : PartyTop F K w.authKey w.dir secret' w.st w.sendEp w.sendCtr w.recvSet bytes := ⟨w.vn?, w.ch?, w.chE, { hw.htop with hok := hok' }⟩
    obtain ⟨_, hsendTop, _⟩ := top_send F K w.authKey w.dir secret' w.st st' w.sendEp w.sendCtr w.recvSet bytes hpt' hsize hcodec tape tape' m key hsendB hsec hctr_lt
    rw [hsendTop]; rfl
  · exfalso
    have herr := sendKey_err_of_ge F w.authKey w.dir secret' w.sendCtr w.recvSet chain1 hok1 (m.epoch - 1#64) (by rw [hsend1, hw.htop.hsendEp, hebv_nat]; have := hw.htop.hsendLe; omega) (by rw [hebv_nat]; exact (epoch_sub_one_le_chainCur w.st).trans hle1) (by rw [hebv_nat]; exact hctr_lt)
    have hafter := sendAfterStates_err_of_sendKey_err F K w.authKey w.dir secret' w.st st' w.sendCtr w.recvSet w.vn? w.ch? w.chE chain1 hw.htop.hch hok' m key hadd he_ne0 herr
    unfold sendPanicsPureB at hnp; rw [hw.htop.hbytes, htop, hafter] at hnp; cases hnp

theorem reachPqFor_spqr_send_some_or_panic {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ : GhostState (List (BitVec 8))} (hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀)
    {tape : List (BitVec 8)} (h64 : 64 ≤ tape.length)
    (hnp : (pqxdhSpqrSession realPEParams).sendPanics g₀.session.pqRatchetState tape = false) :
    ((pqxdhSpqrSession realPEParams).send g₀.session.pqRatchetState tape).isSome = true := by
  obtain ⟨w, hw⟩ := reachPqFor_topStateTight hR
  exact spqr_send_some_of_tightW realCrypto.F realPqxdhPrims.K mlkem768Incremental_encaps1Total hw h64 hnp

end LibsignalBinary.Proofs.Cli.MainBridge5
