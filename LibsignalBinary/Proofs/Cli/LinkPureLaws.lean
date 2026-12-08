/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.CoreVerify2a
import LibsignalBinary.Proofs.Protocol.CodecsPksm1
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild4b
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionEncode5a
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.Pqxdh1
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Protocol.PoolAlloc3a
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.MainBridge3

/-!
# Concrete `CliProtocolFullLaws` Discharge (`Cli.LinkPureLaws`)

Proves `cliProtocolFullLaws_holds : CliProtocolFullLaws cliProtocolOps cliStoresSpqrOps`,
bridging all 26 pure codec, session-record, ratchet, signature, ML-KEM, and PQXDH operations in
`cliProtocolOps` and `cliStoresSpqrOps` to the `CryptoGames` / `CryptoVerification.E2E` models for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPureLaws

open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator
  PrivateKey PublicKey ReceiverChain SenderChain SessionState SignalProtocolError TripleRatchet
  initializeRecipientSession rootCreateChain)
open CryptoGames.LibsignalSessionApi (PendingKyberPreKey PendingPreKey PreKeySignalMessage Session)
open CryptoVerification.LibsignalProtoCodec (encodeKey)
open CryptoVerification.E2E (LocalIdentity PreKeyMessageFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput bytesField djbKey encChainKey
  encMessageKey encPendingKyberX encPendingPreKeyX encReceiverChain encSenderChain
  encStateUnderExtras encodeRecordUnderExtras int32FieldX keyPairOf lenField modelPrims msgField
  ofU8 optUint32FieldX pqxdhSpqrSession responderRecordExtras toU8 uint32Field uint64FieldX)
open CryptoVerification.SignalSession (Address realCrypto realPEParams realPqxdhPrims)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainKeyData
  ProtoMessageKeyData ProtoPendingKyberData ProtoPendingPreKeyData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (varintLen_bounds u32Proto3FieldLen
  i32Proto3FieldLen u64Proto3FieldLen bytesProto3FieldLen optU32FieldLen nestedMsgFieldLen
  protoMessageKeyEncodedLen)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (protoChainKeyEncodedLen optChainKeyFieldLen
  protoMessageKeyListEncodedLen protoChainEncodedLen optChainFieldLen protoChainListEncodedLen
  protoPendingPreKeyEncodedLen optPendingPreKeyFieldLen protoPendingKyberEncodedLen
  optPendingKyberFieldLen sessionStructureEncodedLen)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (publicKeyVerifySigPure_eq_modelPrims)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmBuild_eq_ok_new)
open LibsignalBinary.Proofs.Protocol.SessionBuild4b (unackEval)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeProto3U32 encodeProto3I32
  encodeProto3U64 encodeProto3Bytes encodeOptU32 encodeDelimited encodeChainKey encodeOptChainKey
  encodeMessageKey encodeMessageKeyList encodeChainRaw encodeOptChain encodeChainList
  encodePendingPreKey encodeOptPendingPreKey encodePendingKyber encodeOptPendingKyber
  encodeSessionStructure encodePrevSessions encodeRecordStructure encodeDelimited_length)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (SessionRecordSerializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP clearPending effectiveSessionVersion
  promoteMatch promoteMatchingLoop promotePrev sessionMatches encodeSessionStructure_length)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptEval pqxdhBobEval
  pqxdhDeriveKeys_eq_modelPrims)
open LibsignalBinary.Proofs.Protocol.Pqxdh1 (pqxdhBob_sound_acceptInput)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (createChainEval_eq_rootCreateChain)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (decodeIdentityKey_serialize
  otrExtract_ofSession otr_session_after_eq protoRemoteIkDecode protoRemoteIkDecode_optSerialize
  publicKey_deserialize_serialize)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  filterMap_protoReceiverChainDecode_ofReceiverChain protoOptSenderChainDecode trExtract
  trExtract_ofSession tr_session_after_eq)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a1 (ChainDeserBounded SessionDataDeserBounded
  poolDeserializeBounded_encodeRecordStructure sessDec_encodeRecordStructure)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (spqr_encodeVarint_eq)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (applyOtrProto_otrSessionAfter)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (applyTrProto_trSessionAfter_eq)
open LibsignalBinary.Proofs.Cli.Spec (SessMatchesPm noMatchRecordBytes pkVecTag? pqSessionOf)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (ReachablePqxdhSessionFor)
open LibsignalBinary.Proofs.Cli.MainDeps (concreteStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  reachPqFor_encodeRecord_le_1209331_of_eq SessionDataBounded sessionDataBounded_of_parts
  sessionDataParts_reachPqFor)
open LibsignalBinary.Proofs.Cli.MainBridge5 (CliProtocolFullLawsFor)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliSpqrInitB2A cliSpqrInitB2A_false_eq
  cliStoresSpqrOps)

/-! ## 1. Canonical Protobuf Encoding Bridges (`SessionEncode1` ↔ `StateXModel`) -/

private theorem ofU8_toU8 (bs : List (BitVec 8)) : ofU8 (toU8 bs) = bs := by
  simp [ofU8, toU8, List.map_map, Function.comp_def]
private theorem se_encodeProto3U32_eq (tag : Nat) (tb : BitVec 8)
    (ht : encodeKey tag .varint = [tb]) (v : BitVec 32) :
    uint32Field tag v = encodeProto3U32 tb v := by
  unfold uint32Field encodeProto3U32; rw [ht, spqr_encodeVarint_eq]; rfl
private theorem se_encodeProto3I32_eq (tag : Nat) (tb : BitVec 8)
    (ht : encodeKey tag .varint = [tb]) (v : BitVec 32) :
    int32FieldX tag v = encodeProto3I32 tb v := by
  unfold int32FieldX encodeProto3I32; rw [ht, spqr_encodeVarint_eq]; rfl
private theorem se_encodeProto3U64_eq (tag : Nat) (tb : BitVec 8)
    (ht : encodeKey tag .varint = [tb]) (v : BitVec 64) :
    uint64FieldX tag v = encodeProto3U64 tb v := by
  unfold uint64FieldX encodeProto3U64; rw [ht, spqr_encodeVarint_eq]; rfl
private theorem se_encodeOptU32_eq (tag : Nat) (tb : BitVec 8)
    (ht : encodeKey tag .varint = [tb]) (opt : Option (BitVec 32)) :
    optUint32FieldX tag opt = encodeOptU32 tb opt := by
  cases opt with
  | none => rfl
  | some v => dsimp only [optUint32FieldX, encodeOptU32]; rw [ht, spqr_encodeVarint_eq]
private theorem se_encodeProto3Bytes_eq (tag : Nat) (tb : BitVec 8)
    (ht : encodeKey tag .lengthDelimited = [tb]) (bs : List (BitVec 8)) :
    bytesField tag bs = encodeProto3Bytes tb bs := by
  cases bs <;> simp [bytesField, lenField, encodeProto3Bytes, ht, spqr_encodeVarint_eq]
private theorem se_encodeDelimited_eq (tag : Nat) (tb : BitVec 8)
    (ht : encodeKey tag .lengthDelimited = [tb]) (bs : List (BitVec 8)) :
    lenField tag bs = encodeDelimited tb bs := by
  simp [lenField, encodeDelimited, ht, spqr_encodeVarint_eq]
private theorem se_encodeChainKey_eq (ck : ChainKey) :
    encChainKey ck = encodeChainKey (.ofChainKey ck) := by
  unfold encChainKey encodeChainKey ProtoChainKeyData.ofChainKey
  rw [se_encodeProto3U32_eq 1 0x08#8 rfl, se_encodeProto3Bytes_eq 2 0x12#8 rfl]
private theorem se_encodeMessageKey_eq (mk : MessageKeyGenerator) :
    encMessageKey mk = encodeMessageKey (.ofGenerator mk) := by
  unfold encMessageKey encodeMessageKey ProtoMessageKeyData.ofGenerator
  rw [se_encodeProto3U32_eq 1 0x08#8 rfl, se_encodeProto3Bytes_eq 5 0x2a#8 rfl]
  simp [encodeProto3Bytes]
private theorem se_encodeMessageKeyList_eq (mks : List MessageKeyGenerator) :
    (mks.map fun mk => lenField 4 (encMessageKey mk)).flatten =
      encodeMessageKeyList (mks.map .ofGenerator) := by
  induction mks with
  | nil => rfl
  | cons mk mks ih =>
    dsimp only [List.map, List.flatten, encodeMessageKeyList]
    rw [se_encodeMessageKey_eq, se_encodeDelimited_eq 4 0x22#8 rfl, ih]; rfl
private theorem se_encodeSenderChain_eq (sc : Option SenderChain) :
    msgField 6 (sc.map encSenderChain) = encodeOptChain (sc.map .ofSenderChain) := by
  cases sc with
  | none => rfl
  | some c =>
    dsimp only [Option.map, msgField, encodeOptChain, encSenderChain,
      encodeChainRaw, ProtoChainData.ofSenderChain, encodeOptChainKey, encodeMessageKeyList]
    rw [se_encodeDelimited_eq 6 0x32#8 rfl, se_encodeProto3Bytes_eq 1 0x0a#8 rfl,
      se_encodeProto3Bytes_eq 2 0x12#8 rfl, se_encodeDelimited_eq 3 0x1a#8 rfl, se_encodeChainKey_eq]
    simp
private theorem se_encodeReceiverChains_eq (rcs : List ReceiverChain) :
    (rcs.map fun c => lenField 7 (encReceiverChain c)).flatten =
      encodeChainList (rcs.map .ofReceiverChain) := by
  induction rcs with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [List.map, List.flatten, encodeChainList]
    rw [← ih, se_encodeDelimited_eq 7 0x3a#8 rfl]; congr 2
    unfold encReceiverChain encodeChainRaw ProtoChainData.ofReceiverChain
    rw [se_encodeProto3Bytes_eq 1 0x0a#8 rfl, show encodeProto3Bytes 0x12#8 [] = [] from rfl,
      List.append_nil, ← se_encodeMessageKeyList_eq]
    cases c.chainKey with
    | none => rfl
    | some ck =>
      dsimp only [Option.map, msgField, encodeOptChainKey]
      rw [se_encodeDelimited_eq 3 0x1a#8 rfl, se_encodeChainKey_eq]
private theorem se_encodePendingPreKey_eq (p : PendingPreKey) :
    encPendingPreKeyX p = encodePendingPreKey (.ofModel p) := by
  unfold encPendingPreKeyX encodePendingPreKey ProtoPendingPreKeyData.ofModel
  rw [se_encodeOptU32_eq 1 0x08#8 rfl, se_encodeProto3Bytes_eq 2 0x12#8 rfl,
      se_encodeProto3I32_eq 3 0x18#8 rfl, se_encodeProto3U64_eq 4 0x20#8 rfl]
private theorem se_encodePendingKyber_eq (p : PendingKyberPreKey) :
    encPendingKyberX p = encodePendingKyber (.ofModel p) := by
  unfold encPendingKyberX encodePendingKyber ProtoPendingKyberData.ofModel
  rw [se_encodeProto3U32_eq 1 0x08#8 rfl, se_encodeProto3Bytes_eq 2 0x12#8 rfl]
private theorem se_encodeOptPendingPreKey_eq (b : Bool) (p : PendingPreKey) :
    msgField 9 (if b then some (encPendingPreKeyX p) else none) =
      encodeOptPendingPreKey ((if b then some p else none).map .ofModel) := by
  cases b with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Option.map, msgField, encodeOptPendingPreKey]
    rw [se_encodeDelimited_eq 9 0x4a#8 rfl, se_encodePendingPreKey_eq]
private theorem se_encodeOptPendingKyber_eq (b : Bool) (opt : Option PendingKyberPreKey) :
    msgField 14 (if b then opt.map encPendingKyberX else none) =
      encodeOptPendingKyber ((if b then opt else none).map .ofModel) := by
  cases b with
  | false => rfl
  | true =>
    cases opt with
    | none => rfl
    | some k =>
      simp only [↓reduceIte, Option.map, msgField, encodeOptPendingKyber]
      rw [se_encodeDelimited_eq 14 0x72#8 rfl, se_encodePendingKyber_eq]

private theorem encodeSessionStructure_pqSessionOf
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) :
    encodeSessionStructure (.ofSession (pqSessionOf x g)) = encStateUnderExtras x g.session := by
  unfold encStateUnderExtras encodeSessionStructure ProtoSessionData.ofSession pqSessionOf
  dsimp only
  rw [se_encodeProto3U32_eq 1 0x08#8 rfl, se_encodeProto3Bytes_eq 2 0x12#8 rfl,
      se_encodeProto3Bytes_eq 3 0x1a#8 rfl, se_encodeProto3Bytes_eq 4 0x22#8 rfl,
      se_encodeProto3U32_eq 5 0x28#8 rfl, se_encodeSenderChain_eq, se_encodeReceiverChains_eq,
      se_encodeOptPendingPreKey_eq, se_encodeProto3U32_eq 10 0x50#8 rfl,
      se_encodeProto3U32_eq 11 0x58#8 rfl, se_encodeProto3Bytes_eq 13 0x6a#8 rfl,
      se_encodeOptPendingKyber_eq, se_encodeProto3Bytes_eq 15 0x7a#8 rfl]

private theorem encodeSessionStructure_clearPending_pqSessionOf
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) :
    encodeSessionStructure (clearPending (.ofSession (pqSessionOf x g))) =
      encStateUnderExtras x { g.session with pendingPreKey := false } :=
  encodeSessionStructure_pqSessionOf x { g with session := { g.session with pendingPreKey := false } }

private theorem encodeRecordStructure_nil_pqSessionOf
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) :
    encodeRecordStructure [] (some (.ofSession (pqSessionOf x g))) =
      encodeRecordUnderExtras (fun _ => x) g := by
  unfold encodeRecordStructure encodePrevSessions encodeRecordUnderExtras msgField; dsimp only
  rw [List.append_nil, encodeSessionStructure_pqSessionOf, se_encodeDelimited_eq 1 0x0a#8 rfl]

private theorem encodeRecordStructure_singleton_pqSessionOf
    (x x' : RecordExtras) (g g' : GhostState (List (BitVec 8))) :
    encodeRecordStructure [encStateUnderExtras x { g.session with pendingPreKey := false }]
      (some (.ofSession (pqSessionOf x' g'))) = noMatchRecordBytes x g x' g' := by
  unfold noMatchRecordBytes
  rw [← encodeRecordStructure_nil_pqSessionOf x' g', se_encodeDelimited_eq 2 0x12#8 rfl]
  simp only [encodeRecordStructure, encodePrevSessions, List.append_nil]

/-! ## 2. Encoded-Length Bounds from `SessionDataBounded` -/

private theorem u32FieldLen_le_11 (v : BitVec 32) : u32Proto3FieldLen v ≤ 11 := by
  unfold u32Proto3FieldLen; have := (varintLen_bounds (v.zeroExtend 64)).2; split <;> omega
private theorem i32FieldLen_le_11 (v : BitVec 32) : i32Proto3FieldLen v ≤ 11 := by
  unfold i32Proto3FieldLen; have := (varintLen_bounds (v.signExtend 64)).2; split <;> omega
private theorem u64FieldLen_le_11 (v : BitVec 64) : u64Proto3FieldLen v ≤ 11 := by
  unfold u64Proto3FieldLen; have := (varintLen_bounds v).2; split <;> omega
private theorem optU32FieldLen_le_11 (opt : Option (BitVec 32)) : optU32FieldLen opt ≤ 11 := by
  cases opt with
  | none => exact Nat.zero_le _
  | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
private theorem bytesFieldLen_le (n : Nat) : bytesProto3FieldLen n ≤ n + 11 := by
  unfold bytesProto3FieldLen; have := (varintLen_bounds (BitVec.ofNat 64 n)).2; split <;> omega
private theorem nestedFieldLen_le (n : Nat) : nestedMsgFieldLen n ≤ n + 11 := by
  unfold nestedMsgFieldLen; have := (varintLen_bounds (BitVec.ofNat 64 n)).2; omega

private theorem mkListEncodedLen_le :
    ∀ mks : List ProtoMessageKeyData,
      (∀ mk ∈ mks, mk.cipherKey = [] ∧ mk.macKey = [] ∧ mk.iv = [] ∧ mk.seed.length ≤ 64) →
      protoMessageKeyListEncodedLen mks ≤ 97 * mks.length
  | [], _ => Nat.zero_le _
  | mk :: rest, h => by
    obtain ⟨hc, hm, hiv, hs⟩ := h mk (List.mem_cons_self ..)
    have ih := mkListEncodedLen_le rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hu := u32FieldLen_le_11 mk.index
    have hbs := bytesFieldLen_le mk.seed.length
    have hbody : protoMessageKeyEncodedLen mk ≤ 86 := by
      unfold protoMessageKeyEncodedLen
      rw [hc, hm, hiv]
      have h0 : bytesProto3FieldLen 0 = 0 := rfl
      simp only [List.length_nil, h0]
      omega
    have hnest := nestedFieldLen_le (protoMessageKeyEncodedLen mk)
    simp only [protoMessageKeyListEncodedLen, List.length_cons]
    omega

private theorem chainEncodedLen_le {ch : ProtoChainData}
    (hsrk : ch.senderRatchetKey.length ≤ 64)
    (hpriv : ch.senderRatchetKeyPrivate.length ≤ 64)
    (hck : ∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64)
    (hmks_len : ch.messageKeys.length ≤ 2000)
    (hmks : ∀ mk ∈ ch.messageKeys,
      mk.cipherKey = [] ∧ mk.macKey = [] ∧ mk.iv = [] ∧ mk.seed.length ≤ 64) :
    protoChainEncodedLen ch ≤ 194247 := by
  have h1 := bytesFieldLen_le ch.senderRatchetKey.length
  have h2 := bytesFieldLen_le ch.senderRatchetKeyPrivate.length
  have h3 : optChainKeyFieldLen ch.chainKey ≤ 97 := by
    cases hopt : ch.chainKey with
    | none => exact Nat.zero_le _
    | some ck =>
      have hk := hck ck hopt
      have hu := u32FieldLen_le_11 ck.index
      have hb := bytesFieldLen_le ck.key.length
      have hn := nestedFieldLen_le (protoChainKeyEncodedLen ck)
      dsimp only [optChainKeyFieldLen, protoChainKeyEncodedLen] at hn ⊢
      omega
  have h4 := mkListEncodedLen_le ch.messageKeys hmks
  unfold protoChainEncodedLen
  omega

private theorem chainListEncodedLen_le :
    ∀ chs : List ProtoChainData,
      (∀ ch ∈ chs,
        ch.senderRatchetKey.length ≤ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ 64 ∧
        (∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64) ∧ ch.messageKeys.length ≤ 2000 ∧
        ∀ mk ∈ ch.messageKeys,
          mk.cipherKey = [] ∧ mk.macKey = [] ∧ mk.iv = [] ∧ mk.seed.length ≤ 64) →
      protoChainListEncodedLen chs ≤ 194258 * chs.length
  | [], _ => Nat.zero_le _
  | ch :: rest, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h ch (List.mem_cons_self ..)
    have ih := chainListEncodedLen_le rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hc := chainEncodedLen_le h1 h2 h3 h4 h5
    have hn := nestedFieldLen_le (protoChainEncodedLen ch)
    simp only [protoChainListEncodedLen, List.length_cons]
    omega

private theorem sessionStructureEncodedLen_le_of_bounded {sd : ProtoSessionData}
    (hb : SessionDataBounded sd) :
    sessionStructureEncodedLen sd ≤ 1261000 := by
  rcases hb with ⟨_, _, _, hpq, hl1, hl2, hl3, hl4, hrc5, hrcs, hsc, hpp, hpk⟩
  have hv1 := u32FieldLen_le_11 sd.sessionVersion
  have hv2 := u32FieldLen_le_11 sd.previousCounter
  have hv3 := u32FieldLen_le_11 sd.remoteRegistrationId
  have hv4 := u32FieldLen_le_11 sd.localRegistrationId
  have hb1 := bytesFieldLen_le sd.localIdentityPublic.length
  have hb2 := bytesFieldLen_le sd.remoteIdentityPublic.length
  have hb3 := bytesFieldLen_le sd.rootKey.length
  have hb4 := bytesFieldLen_le sd.aliceBaseKey.length
  have hbpq := bytesFieldLen_le sd.pqRatchetState.length
  have hscs : optChainFieldLen sd.senderChain ≤ 258 := by
    cases hs : sd.senderChain with
    | none => exact Nat.zero_le _
    | some ch =>
      obtain ⟨c1, c2, c3, cmks⟩ := hsc ch hs
      have b1 := bytesFieldLen_le ch.senderRatchetKey.length
      have b2 := bytesFieldLen_le ch.senderRatchetKeyPrivate.length
      have b3 : optChainKeyFieldLen ch.chainKey ≤ 97 := by
        cases hopt : ch.chainKey with
        | none => exact Nat.zero_le _
        | some ck =>
          have hk := c3 ck hopt
          have hu := u32FieldLen_le_11 ck.index
          have hb := bytesFieldLen_le ck.key.length
          have hn := nestedFieldLen_le (protoChainKeyEncodedLen ck)
          dsimp only [optChainKeyFieldLen, protoChainKeyEncodedLen] at hn ⊢
          omega
      have hn := nestedFieldLen_le (protoChainEncodedLen ch)
      dsimp only [optChainFieldLen, protoChainEncodedLen] at hn ⊢
      rw [cmks] at hn ⊢
      have hm0 : protoMessageKeyListEncodedLen [] = 0 := rfl
      rw [hm0] at hn ⊢
      omega
  have hrcs_le := chainListEncodedLen_le sd.receiverChains hrcs
  have hpp_le : optPendingPreKeyFieldLen sd.pendingPreKey ≤ 119 := by
    cases hp : sd.pendingPreKey with
    | none => exact Nat.zero_le _
    | some p =>
      have hbk := hpp p hp
      have u1 := optU32FieldLen_le_11 p.preKeyId
      have b1 := bytesFieldLen_le p.baseKey.length
      have u2 := i32FieldLen_le_11 p.signedPreKeyId
      have u3 := u64FieldLen_le_11 p.timestamp
      have hn := nestedFieldLen_le (protoPendingPreKeyEncodedLen p)
      dsimp only [optPendingPreKeyFieldLen, protoPendingPreKeyEncodedLen] at hn ⊢
      omega
  have hpk_le : optPendingKyberFieldLen sd.pendingKyberPreKey ≤ 2081 := by
    cases hk : sd.pendingKyberPreKey with
    | none => exact Nat.zero_le _
    | some k =>
      have hct := hpk k hk
      have u1 := u32FieldLen_le_11 k.preKeyId
      have b1 := bytesFieldLen_le k.ciphertext.length
      have hn := nestedFieldLen_le (protoPendingKyberEncodedLen k)
      dsimp only [optPendingKyberFieldLen, protoPendingKyberEncodedLen] at hn ⊢
      omega
  unfold sessionStructureEncodedLen
  omega

private theorem sessionStructureEncodedLen_clearPending_le (sd : ProtoSessionData) :
    sessionStructureEncodedLen (clearPending sd) ≤ sessionStructureEncodedLen sd := by
  unfold sessionStructureEncodedLen clearPending
  dsimp only [optPendingPreKeyFieldLen, optPendingKyberFieldLen]
  omega

private theorem sessionDataDeserBounded_of_bounded {sd : ProtoSessionData}
    (hb : SessionDataBounded sd) : SessionDataDeserBounded sd := by
  rcases hb with ⟨_, _, _, hpq, hl1, hl2, hl3, hl4, hrc5, hrcs, hsc, hpp, hpk⟩
  refine ⟨hl1, hl2, hl3, hl4, by omega, hpp, hpk, by omega, fun ch hch => ?_⟩
  rcases hch with hmem | hsnd
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hrcs ch hmem
    refine ⟨c1, c2, c3, c4, fun mk hmk => ?_⟩
    obtain ⟨e1, e2, e3, h4⟩ := c5 mk hmk
    exact ⟨by simp [e1], by simp [e2], by simp [e3], h4⟩
  · obtain ⟨c1, c2, c3, cmks⟩ := hsc ch hsnd
    exact ⟨c1, c2, c3, by simp [cmks], fun _ hm => by rw [cmks] at hm; cases hm⟩

/-! ## 3. Individual `CliProtocolPureLaws` & `CliProtocolFullLaws` Discharges -/

private theorem cli_sessDec_record {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀) (hsess : g₀.session = g.session) :
    cliStoresSpqrOps.sessDec (encodeRecordUnderExtras (fun _ => x) g) =
      some ([], some (.ofSession (pqSessionOf x g))) := by
  dsimp only [cliStoresSpqrOps, concreteStoresSpqrOps]
  rw [← encodeRecordStructure_nil_pqSessionOf x g]
  have hlen : (encodeRecordStructure [] (some (.ofSession (pqSessionOf x g)))).length ≤ FILE_CAP := by
    rw [encodeRecordStructure_nil_pqSessionOf x g]
    have := reachPqFor_encodeRecord_le_1209331_of_eq hR hsess
    unfold FILE_CAP; omega
  have hb := sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess)
  exact sessDec_encodeRecordStructure [] (some (.ofSession (pqSessionOf x g)))
    (by simp) nofun hlen (fun _ h => by injection h with h'; subst h'; exact sessionDataDeserBounded_of_bounded hb)

private theorem cli_sessDeserBounded_record {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀) (hsess : g₀.session = g.session) :
    cliStoresSpqrOps.sessDeserBounded (encodeRecordUnderExtras (fun _ => x) g) := by
  dsimp only [cliStoresSpqrOps, concreteStoresSpqrOps]
  rw [← encodeRecordStructure_nil_pqSessionOf x g]
  have hlen : (encodeRecordStructure [] (some (.ofSession (pqSessionOf x g)))).length ≤ FILE_CAP := by
    rw [encodeRecordStructure_nil_pqSessionOf x g]
    have := reachPqFor_encodeRecord_le_1209331_of_eq hR hsess
    unfold FILE_CAP; omega
  have hb := sessionDataDeserBounded_of_bounded
    (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess))
  exact poolDeserializeBounded_encodeRecordStructure [] (some (.ofSession (pqSessionOf x g)))
    (by simp) nofun hlen (fun _ h => by
      injection h with h'; subst h'
      simpa only [SessionDataDeserBounded, ChainDeserBounded] using hb)

section
attribute [local irreducible] mallocPhysCost

section
attribute [local irreducible] MAX_MALLOC_REQ
private theorem protoChainCloneBounded_eq (ch : ProtoChainData) :
    LibsignalBinary.Proofs.Protocol.SessionClone0.ProtoChainCloneBounded ch =
      LibsignalBinary.Proofs.Cli.RatchetDefs.ProtoChainCloneBounded ch := by
  dsimp only [LibsignalBinary.Proofs.Protocol.SessionClone0.ProtoChainCloneBounded,
    LibsignalBinary.Proofs.Cli.RatchetDefs.ProtoChainCloneBounded,
    LibsignalBinary.Proofs.Protocol.SessionClone0.ProtoMessageKeyCloneBounded,
    LibsignalBinary.Proofs.Cli.RatchetDefs.ProtoMessageKeyCloneBounded]
  cases ch.chainKey <;> rfl
private theorem sessionCloneBounded_eq (sd : ProtoSessionData) :
    LibsignalBinary.Proofs.Protocol.SessionClone0.SessionStructureCloneBounded sd =
      LibsignalBinary.Proofs.Cli.RatchetDefs.SessionStructureCloneBounded sd := by
  simp only [LibsignalBinary.Proofs.Protocol.SessionClone0.SessionStructureCloneBounded,
    LibsignalBinary.Proofs.Cli.RatchetDefs.SessionStructureCloneBounded, protoChainCloneBounded_eq]
  cases sd.senderChain <;> cases sd.pendingPreKey <;> cases sd.pendingKyberPreKey <;> rfl
end

private theorem amortizedMkSlice_eq : ∀ mks,
    LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkSliceClonePhys mks =
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedMkSliceClonePhys mks
  | [] => rfl
  | _ :: mks => by
    dsimp only [LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkSliceClonePhys,
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedMkSliceClonePhys,
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedMkClonePhys,
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedMkClonePhys,
      LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecClonePhys,
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecClonePhys]
    rw [amortizedMkSlice_eq mks]
private theorem amortizedChain_eq (ch : ProtoChainData) :
    LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainClonePhys ch =
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedProtoChainClonePhys ch := by
  dsimp only [LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedProtoChainClonePhys,
    LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedProtoChainClonePhys,
    LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecMkClonePhys,
    LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkClonePhys,
    LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost,
    LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost]
  rw [amortizedMkSlice_eq]; cases ch.chainKey <;> rfl
private theorem amortizedChainSlice_eq : ∀ chs,
    LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedChainSliceClonePhys chs =
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys chs
  | [] => rfl
  | _ :: chs => by
    dsimp only [LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedChainSliceClonePhys,
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys]
    rw [amortizedChain_eq, amortizedChainSlice_eq chs]
private theorem amortizedSessionPhys_eq (sd : ProtoSessionData) :
    LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedSessionClonePhysCost sd =
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedSessionClonePhysCost sd := by
  have hs : LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedOptChainClonePhys sd.senderChain =
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedOptChainClonePhys sd.senderChain := by
    cases sd.senderChain <;> [rfl; exact amortizedChain_eq _]
  dsimp only [LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedSessionClonePhysCost,
    LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedSessionClonePhysCost,
    LibsignalBinary.Proofs.Protocol.PoolAlloc3a.amortizedVecChainClonePhys,
    LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecChainClonePhys,
    LibsignalBinary.Proofs.Protocol.SessionClone0.vecU8ClonePhysCost,
    LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost]
  rw [hs, amortizedChainSlice_eq]; cases sd.pendingPreKey <;> cases sd.pendingKyberPreKey <;> rfl

private theorem cli_sessSerBounded_of_bounded (prev : List (List (BitVec 8)))
    (sd : ProtoSessionData) (hplen : prev.length ≤ 1)
    (hpcap : ∀ v ∈ prev, v.length ≤ 2097152) (hb : SessionDataBounded sd) :
    cliStoresSpqrOps.sessSerBounded prev (some sd) := by
  dsimp only [cliStoresSpqrOps, concreteStoresSpqrOps]
  unfold PoolSerializeBounded SessionRecordSerializeBounded
  have hss_le := sessionStructureEncodedLen_le_of_bounded hb
  have hcurr_len : (encodeDelimited 0x0a#8 (encodeSessionStructure sd)).length ≤ 1261011 := by
    simp only [encodeDelimited_length, encodeSessionStructure_length]
    have := nestedFieldLen_le (sessionStructureEncodedLen sd)
    omega
  have hprev_len : (encodePrevSessions prev).length ≤ 2097163 := by
    cases prev with
    | nil => exact Nat.zero_le _
    | cons v rest =>
      have hrest : rest = [] := by simp at hplen; exact hplen
      subst hrest
      have hv := hpcap v (List.mem_cons_self ..)
      have hn := nestedFieldLen_le v.length
      simp only [encodePrevSessions, List.append_nil, encodeDelimited_length]
      omega
  have hrec_len : (encodeRecordStructure prev (some sd)).length ≤ 3358174 := by
    unfold encodeRecordStructure
    simp only [List.length_append]
    omega
  refine ⟨⟨by unfold MAX_MALLOC_REQ; omega,
    fun v hv => by have := hpcap v hv; unfold MAX_MALLOC_REQ; omega,
    fun _ h => by cases h; exact Eq.mp (sessionCloneBounded_eq sd).symm hb.1,
    by unfold MAX_MALLOC_REQ; omega⟩,
    by omega,
    fun v hv => hpcap v hv,
    by unfold FILE_CAP; omega,
    fun _ h => by cases h; have := amortizedSessionPhys_eq sd; have := hb.2.1; omega⟩
end

private theorem cli_unackEval_ofSession {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))}
    (_hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀) (_hsess : g₀.session = g.session) :
    cliProtocolOps.unackEval (.ofSession (pqSessionOf x g)) =
      if g.session.pendingPreKey then
        some (some (x.pending.preKeyId, x.kyber.map (·.preKeyId), x.pending.timestamp, 0#32,
          x.pending.baseKey, x.kyber.map (·.ciphertext), x.pending.signedPreKeyId))
      else some none := by
  dsimp only [cliProtocolOps, unackEval, ProtoSessionData.ofSession, pqSessionOf]
  cases g.session.pendingPreKey with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Option.map, ProtoPendingPreKeyData.ofModel,
      ProtoPendingKyberData.ofModel, publicKey_deserialize_serialize]
    cases x.kyber <;> rfl

private theorem cli_trExtract_ok (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    (selfS : Bool) (tr : TripleRatchet (List (BitVec 8)))
    (htr : cliProtocolOps.trExtract (.ofSession (pqSessionOf x g)) selfS = .ok tr) :
    g.session.remoteIdentity = some tr.remoteIdentityKey ∧
    tr.pqrState = g.session.pqRatchetState ∧
    tr.ratchet.receiverChains = g.session.receiverChains ∧
    (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000) := by
  dsimp only [cliProtocolOps, trExtract, ProtoSessionData.ofSession, pqSessionOf] at htr
  have hrk : ((keyToBytes32 g.session.rootKey).length == 32) = true := by simp [keyToBytes32]
  rw [hrk] at htr
  simp only [↓reduceIte] at htr
  cases hsc : protoOptSenderChainDecode (g.session.senderChain.map .ofSenderChain) with
  | error _ => rw [hsc] at htr; cases htr
  | ok optSc =>
    rw [hsc, decodeIdentityKey_serialize] at htr
    dsimp only at htr
    cases hrem : g.session.remoteIdentity with
    | none =>
      rw [hrem] at htr
      have hnone : protoRemoteIkDecode [] = .ok none := rfl
      dsimp only [Option.map, Option.getD] at htr
      rw [hnone] at htr; cases htr
    | some remIk =>
      rw [hrem] at htr
      have hsome := protoRemoteIkDecode_optSerialize (some remIk)
      dsimp only [Option.map, Option.getD] at hsome htr
      rw [hsome] at htr
      injection htr with heq; subst heq
      refine ⟨rfl, rfl, filterMap_protoReceiverChainDecode_ofReceiverChain _, fun hf => ?_⟩
      subst hf
      simp [LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trMaxForwardJumps,
        CryptoGames.LibsignalSession.maxForwardJumps]

private theorem cli_promoteMatch_ofSession {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))} (pm : PreKeySignalMessage)
    (_hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀) (_hsess : g₀.session = g.session) :
    cliProtocolOps.promoteMatch [] (some (.ofSession (pqSessionOf x g)))
        pm.messageVersion.toNat pm.baseKey.serialize =
      some (decide (SessMatchesPm (pqSessionOf x g) pm), [], some (.ofSession (pqSessionOf x g))) := by
  dsimp only [cliProtocolOps, promoteMatch, promoteMatchingLoop]
  have hsm : sessionMatches pm.messageVersion.toNat pm.baseKey.serialize (.ofSession (pqSessionOf x g)) =
      decide (SessMatchesPm (pqSessionOf x g) pm) := by
    unfold sessionMatches effectiveSessionVersion
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_iff_eq]
    unfold SessMatchesPm ProtoSessionData.ofSession pqSessionOf SessionState.version
    have hbv : BitVec.ofNat 32 pm.messageVersion.toNat = pm.messageVersion.zeroExtend 32 := by
      ext i _; simp
    rw [hbv]; rfl
  rw [hsm]
  cases decide (SessMatchesPm (pqSessionOf x g) pm) <;> rfl

private theorem ct_tag_check_err {α : Type} {ctBs : List (BitVec 8)}
    (htag : pkVecTag? 8#8 1568 ctBs = none) (okVal : List (BitVec 8) → α) :
    ∃ e : SignalProtocolError,
      (match ctBs with
       | [] => Except.error .noKeyTypeIdentifier
       | b0 :: ctRest =>
         if b0 != 8#8 then Except.error (.badKeyType b0)
         else if ctBs.length != 1569 then Except.error (.badKeyLength ctBs.length)
         else Except.ok (okVal ctRest)) = Except.error e := by
  cases ctBs with
  | nil => exact ⟨_, rfl⟩
  | cons b0 ctRest =>
    unfold pkVecTag? at htag; dsimp only at htag ⊢
    by_cases hb0 : b0 = 8#8
    · subst hb0
      have hne : ((8#8 :: ctRest).length != 1569) = true := by
        have hl : ctRest.length ≠ 1568 := fun h => by simp [h] at htag
        simp; omega
      have hb8 : ((8#8 : BitVec 8) != 8#8) = false := rfl
      rw [hb8, hne]; exact ⟨_, rfl⟩
    · rw [bne_iff_ne.mpr hb0]; exact ⟨_, rfl⟩

private theorem cli_bobEval_untyped_err
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfS : Bool) (ourRatchetKp : KeyPair)
    (htag : pkVecTag? 8#8 1568 ctBs = none) :
    ∃ e, cliProtocolOps.bobEval ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfS ourRatchetKp = .error e := by
  have hacc : ∃ e, pqxdhAcceptEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps
      ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp = .error e := by
    unfold pqxdhAcceptEval
    dsimp only
    split; · exact ⟨_, rfl⟩
    split; · exact ⟨_, rfl⟩
    split; · exact ⟨_, rfl⟩
    split; · exact ⟨_, rfl⟩
    cases ourOpkKp with
    | none => dsimp only; exact ct_tag_check_err htag _
    | some _ => dsimp only; split <;> [exact ⟨_, rfl⟩; exact ct_tag_check_err htag _]
  obtain ⟨e, he⟩ := hacc
  dsimp only [cliProtocolOps]
  unfold pqxdhBobEval
  rw [he]
  exact ⟨e, rfl⟩

private theorem cli_bobEval_typed_eq
    (X : UnreachedPqxdhPrimitives) (P : Party) (me : LocalIdentity)
    (k : ResponderPreKeySecrets) (m : PreKeyMessageFields)
    (_hspk : k.spkId = m.spkId) (_hkpk : k.kpkId = m.kpkId)
    (hopk_match : ∀ i sk j, k.opk = some (i, sk) → m.opkId = some j → i = j)
    (hopk_present : k.opk.isSome = m.opkId.isSome) :
    let ourIk : IdentityKey := ⟨(keyPairOf realCrypto me.idPriv).publicKey⟩
    let ourIdSk := (keyPairOf realCrypto me.idPriv).privateKey
    let ourSpk := keyPairOf realCrypto k.spkPriv
    let ourOpk := k.opk.map fun (_, sk) => keyPairOf realCrypto sk
    match SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams me k m) with
    | none =>
      ∃ e, cliProtocolOps.bobEval ourIk ourIdSk ourSpk ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩
        k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList) ourOpk false ourSpk = .error e
    | some dk =>
      ∃ bobSd0,
        cliProtocolOps.bobEval ourIk ourIdSk ourSpk ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩
          k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList) ourOpk false ourSpk = .ok bobSd0 ∧
        { bobSd0 with remoteRegistrationId := m.regId, localRegistrationId := me.regId } =
          .ofSession (pqSessionOf (responderRecordExtras me m)
            ⟨P, initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
                  (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
                  (bytesToKey32 (ofU8 dk.pqrKey)), 1, [1]⟩) := by
  have hsound := (pqxdhBob_sound_acceptInput X realPEParams CryptoGames.MLKEM.kyber1024Decaps
    cliSpqrInitB2A me k m rfl (fun _ _ => rfl)
    (fun pqrKey _ => cliSpqrInitB2A_false_eq pqrKey) hopk_match hopk_present).2
  dsimp only [cliProtocolOps, CryptoVerification.E2E.kyberKey] at hsound ⊢
  set bobRes := pqxdhBobEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A
    ⟨(keyPairOf realCrypto me.idPriv).publicKey⟩ (keyPairOf realCrypto me.idPriv).privateKey
    (keyPairOf realCrypto k.spkPriv) ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩
    k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList)
    (k.opk.map fun (_, sk) => keyPairOf realCrypto sk) false (keyPairOf realCrypto k.spkPriv)
  change match bobRes, SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams me k m) with
    | .ok sd, some dk => _
    | .error _, none => True
    | _, _ => False at hsound
  rcases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams me k m) with _ | dk
  · rw [hacc] at hsound; rcases hbob : bobRes with e | sd <;> [exact ⟨e, rfl⟩; (rw [hbob] at hsound; cases hsound)]
  · rw [hacc] at hsound; rcases hbob : bobRes with e | sd
    · rw [hbob] at hsound; cases hsound
    · rw [hbob] at hsound; dsimp only at hsound; subst hsound
      refine ⟨_, rfl, ?_⟩
      dsimp only [ProtoSessionData.ofSession, pqSessionOf, responderRecordExtras,
        initializeRecipientSession, SessionState.new, SessionState.setSenderChain, PublicKey.serialize, djbKey]
      rfl

/-! ## 4. Headline `cliProtocolFullLawsFor_holds` & `cliProtocolFullLaws_holds` -/

/-- Complete `0`-`sorry` proof of `CliProtocolFullLawsFor` for `(cliProtocolOps, cliStoresSpqrOps)`. -/
theorem cliProtocolFullLawsFor_holds : CliProtocolFullLawsFor cliProtocolOps cliStoresSpqrOps where
  allow_excuse := trivial
  allow_verify_mac := trivial
  dhRatchetEvict_eq := rfl
  commitSpqrState_eq := rfl
  allow_alloc_format := trivial
  allow_set_session_state := trivial
  allow_consume_mk := trivial
  allow_pksm_try_from := trivial
  allow_set_unack := trivial
  allow_ml_kem := trivial
  signalMsgTryFromDom_true := fun _ => trivial
  signalMsgTryFromEval_eq := rfl
  tryDecryptPred_true := fun _ _ _ _ _ _ _ _ => trivial
  consumeMkDom_true := fun _ _ _ _ _ => trivial
  bobPre_true := fun _ _ _ _ _ _ _ => trivial
  otrSendPre_true := fun _ _ _ _ => trivial
  consumeMkEval_eq := rfl
  verifyMacEval_eq := rfl
  otrEncryptEval_eq := rfl
  sessDec_record := cli_sessDec_record
  sessEnc_curr := fun _ _ => congrArg some (encodeRecordStructure_nil_pqSessionOf _ _)
  sessEnc_noMatch := fun _ _ _ _ => congrArg some (encodeRecordStructure_singleton_pqSessionOf _ _ _ _)
  otrExtract_ofSession := fun x g hcl => otrExtract_ofSession (pqSessionOf x g) hcl
  unackEval_ofSession := cli_unackEval_ofSession
  pksmBuild_eq := pksmBuild_eq_ok_new
  trExtract_false := fun x g hcl => trExtract_ofSession (pqSessionOf x g) hcl
  trExtract_ok := cli_trExtract_ok
  createChainEval_eq := createChainEval_eq_rootCreateChain realCrypto rfl
  trPqrValid_topStateTight := fun _ h => h
  otrPqrValid_topStateTight := fun _ h => h
  otrSessionAfter_apply := fun otr sd => applyOtrProto_otrSessionAfter (pops := cliProtocolOps) (otr_session_after_eq sd) otr
  trSessionAfter_apply := fun tr sd => applyTrProto_trSessionAfter_eq (pops := cliProtocolOps) tr sd (tr_session_after_eq sd)
  sessDeserBounded_record := cli_sessDeserBounded_record
  sessSerBounded_of_bounded := cli_sessSerBounded_of_bounded
  archiveCurrBounded_none := trivial
  archiveCurrBounded_of_bounded := fun sd hb =>
    Nat.le_trans (sessionStructureEncodedLen_clearPending_le sd)
      (Nat.le_trans (sessionStructureEncodedLen_le_of_bounded hb) (by omega))
  promoteMatchingBounded_nil := fun _ h => ⟨rfl, h⟩
  promotePrev_nil_none := rfl
  promotePrev_ofSession := fun x g => by
    dsimp only [cliProtocolOps, promotePrev, List.length_nil]
    simp [encodeSessionStructure_clearPending_pqSessionOf x g]
  promoteMatch_none := fun _ _ => rfl
  promoteMatch_ofSession := cli_promoteMatch_ofSession
  sigVerify_eq := fun X pk msg sig hlen => publicKeyVerifySigPure_eq_modelPrims X realPEParams rfl pk msg sig hlen
  kyberEncaps_eq := fun _ _ _ _ => by
    dsimp only [cliProtocolOps, realPqxdhPrims, CryptoGames.MLKEM.kyber1024EncapsVec, List.Vector.toList]
  deriveKeys_eq := fun X secretsBs => by
    have h := pqxdhDeriveKeys_eq_modelPrims X realPEParams (toU8 secretsBs); rw [ofU8_toU8] at h; exact h
  bobEval_untyped_err := cli_bobEval_untyped_err
  bobEval_typed_eq := cli_bobEval_typed_eq

end LibsignalBinary.Proofs.Cli.LinkPureLaws
