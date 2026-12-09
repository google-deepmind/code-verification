/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynOpk.PromotedFixture
public import BugInjection.Proofs.Computational.SynOpk.Ops
public import BugInjection.Proofs.Computational.SynOpk.MdpCommon
public import BugInjection.Proofs.Computational.SynOpk.Bug04Witness
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.Cli.MainBridge3

/-!
# Shared Image-Free Responder Fixture for `PrekeyReject` (`Bug05`, `Bug08`, `Bug14`)

Constructs a concrete valid responder `PqParty` (`prekeyStB`, `party = .B`,
`session = none`, `oneTime = []`, `kyberLastResort = [(1#32, bug04KlrRec, [])]`)
and an `opkId = none` `PreKeyMessageFields` template (`prekeyMsg`) with a valid
inner `SignalMessage` (`prekeySm`, `counter = 0`, `pqRatchet = spqrGtMsg`), plus
a generalized `pksmParse` lemma parameterized by the outer version byte `vb` and
raw `kyberCiphertext` byte list `kct`.

Using `opkId = none` and `oneTime = []` keeps every `PrekeyReject` proof minimal:
- `Natural/Bug05`: skips the 4th X25519 DH leg in `Pqxdh::accept`,
- `Natural/Bug08` & `Synthetic/Bug14`: skips both `get_pre_key` and
  `remove_pre_key` in `message_decrypt_prekey::{closure#0}`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.PrekeyReject.BaseFixture

open Arm64 (FS_SAFE_MAX_FILESIZE FsEntry FsPath)
open Arm64.Process (bytesOfString initFsState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator MessageKeys
  PublicKey RatchetState SessionState SignalMessage TripleRatchet aesCbcEncrypt
  currentVersion initializeRecipientSession preKyberVersion rootCreateChain
  versionByte
)
open CryptoGames.LibsignalSessionApi (
  PreKeySignalMessage ProtoPreKeySignalMessage
)
open CryptoGames.LibsignalSessionApi.Prost (bytesField uint32Field)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  aesCbcDecrypt_aesCbcEncrypt verifyMacWithAddresses_new
)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeKey_encodeKey encodeKey encodeVarint encodeVarint_ne_nil
  mergeBytes_encode mergeUint32_encode protoSignalCodec
)
open CryptoVerification.E2E (
  PreKeyMessageFields ResponderPreKeySecrets acceptInput djbKey
  encodeRecordUnderExtras keyPairOf kyberKey modelPrims ofU8
  pqxdhSessionParams pqxdhSpqrSession recvPrekeyState responderRecordExtras
  rootCreateChain_honest u8Vec vecU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs PqParty PqxdhPartyInSpecDomain cliProcessInputs decodeProto
  decodeProtoLoop emptyProto encodeDir fileCapBytes kyberOk kyberPayloadOf
  markKyberUsed mergeProtoField partyAddress pksmParse pqRecvInputs realCrypto
  realPEParams realPqxdhPrims stdinCapBytes
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (
  realX25519_canon_base
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (
  aes256Dec_aes256Enc
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty pqInputsFor
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  pqxdhSessionParamsFor reachablePqxdhSessionFor_partyAddress_iff
  serializeAddresses serializedAddressesFor_eq_serializeAddresses
  validAddressPair_partyAddress validCliAddress_partyAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  reachPqFor_encodeRecord_le_1209331_of_eq sessionDataBounded_of_parts
  sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  deserialize_djbKey mut_exec_bind mut_exec_liftE mut_exec_onRatchet
  prostKey_len_one prostVarint_eq_encodeVarint prostVarint_len_one
  varintAux_len_le
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  evalTryDecrypt_eq_tryDecryptFromRecord_for
)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.SynOpk.RecvRefute (dummyUnreachedPrims)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (
  spqrGtMsg spqrV1Init_ne_nil spqrV1Session_recvPanics_gt_init
  spqrV1Session_recv_gt_init
)
open BugInjection.Proofs.Computational.SynOpk.PromotedFixture (
  idAKey idBKey klrPub klrSec meA meB realCrypto_x25519_ne_zero spkPriv
)
open BugInjection.Proofs.Computational.SynOpk.Ops (
  aesCbcEncrypt_len_1 evalTryDecryptWithState_synOpk
  signalMessage_new_serialized_len_le signalMessage_tryFrom_new_short
  synOpkProtocolOps
)
open BugInjection.Proofs.Computational.SynOpk.Bug04Witness (
  bug04BasePriv bug04BasePub bug04EphPriv bug04EphPub bug04KlrRec
  bug04KlrSec_terminates bug04Pt bug04SpkRec
)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

/-! ## 1. Responder `PqParty` (`prekeyStB`, `oneTime = []`) & `PreKeyMessageFields` -/

/-- Responder secrets with `opk = none` (SPK `1#32` + last-resort Kyber `1#32`). -/
@[expose] def prekeyKSec : ResponderPreKeySecrets :=
  { spkId := 1#32
    spkPriv := spkPriv
    kpkId := 1#32
    kpkPub := klrPub
    kpkSec := klrSec
    opk := none }

/-- Responder `PqParty` (`party = .B`, `session = none`, `oneTime = []`,
`kyberLastResort = [(1#32, bug04KlrRec, [])]`). -/
@[expose] def prekeyStB : PqParty :=
  { party := .B
    me := meB
    peerId := none
    session := none
    signed := [(1#32, bug04SpkRec)]
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [(1#32, bug04KlrRec, [])] }

private theorem proto3Bytes_len_le (tag : Nat) (ht : 8 * tag + 2 < 128)
    (bs : List (BitVec 8)) (_h64 : bs.length < 2 ^ 64) :
    (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length ≤
      bs.length + 11 := by
  unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
  by_cases h0 : bs = []
  · simp [h0]
  · simp only [h0, ↓reduceIte,
      CryptoVerification.LibsignalProtoCodec.encodeBytesField,
      List.length_append]
    have hk :
        (CryptoVerification.LibsignalProtoCodec.encodeKey tag
          .lengthDelimited).length = 1 := by
      unfold CryptoVerification.LibsignalProtoCodec.encodeKey
      dsimp only [CryptoVerification.LibsignalProtoCodec.WireType.toNat]
      rw [← prostVarint_eq_encodeVarint (by omega)]
      exact prostVarint_len_one (by omega)
    have hv := varintAux_len_le 10 (BitVec.ofNat 64 bs.length)
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarint
    omega

/-- `prekeyStB` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem prekeyStB_in_domain : PqxdhPartyInSpecDomain realPEParams prekeyStB := by
  refine ⟨nofun, ?_, by decide, by decide, by decide, by decide⟩
  intro f hf
  simp only [encodeDir, prekeyStB, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hcap : fileCapBytes = 2097152 := rfl
  rcases hf with ((rfl | rfl | rfl) | rfl) | (rfl | rfl)
  · dsimp only
    have htb : CryptoVerification.SignalSession.textBytes (partyAddress .B).text =
        bytesOfString (partyAddress .B).text :=
      LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress
        (validCliAddress_partyAddress .B)
    have hlen : (bytesOfString (partyAddress .B).text).length ≤ 8184 := by
      rw [bytesOfString, List.length_map, String.length_toList]
      have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length
        (validCliAddress_partyAddress .B)).2
      omega
    rw [hcap, htb]; exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]
    have h1 := proto3Bytes_len_le 1 (by decide)
      (djbKey (keyPairOf realPEParams.C meB.idPriv).publicKey.bytes)
      (by simp [djbKey, List.Vector.toList_length])
    have h2 := proto3Bytes_len_le 2 (by decide) meB.idPriv.toList
      (by simp [List.Vector.toList_length])
    have hl1 :
        (djbKey (keyPairOf realPEParams.C meB.idPriv).publicKey.bytes).length = 33 := by
      simp [djbKey, List.Vector.toList_length]
    have hl2 : meB.idPriv.toList.length = 32 := List.Vector.toList_length _
    dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode]
    rw [List.length_append]
    exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
  · dsimp only; rw [hcap]
    unfold CryptoVerification.SignalSession.signedRecordBytes
      CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
    dsimp only [bug04SpkRec]
    have h2 := proto3Bytes_len_le 2 (by decide)
      (djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes)
      (by simp [djbKey, List.Vector.toList_length])
    have h3 := proto3Bytes_len_le 3 (by decide) spkPriv.toList (by simp)
    have h4 := proto3Bytes_len_le 4 (by decide)
      (List.Vector.replicate 64 0#8).toList (by simp)
    have hl2 :
        (djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes).length = 33 := by
      simp [djbKey]
    have hl3 : spkPriv.toList.length = 32 := List.Vector.toList_length _
    have hl4 : (List.Vector.replicate 64 (0#8 : BitVec 8)).toList.length = 64 :=
      List.Vector.toList_length _
    have h1 :
        (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length ≤ 16 := by
      decide
    have h5 :
        (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length ≤ 16 := by
      decide
    repeat rw [List.length_append]
    exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]
    unfold CryptoVerification.SignalSession.kyberRecordBytes
      CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
    dsimp only [bug04KlrRec]
    have h1 :
        (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length ≤ 16 := by
      decide
    have h2 := proto3Bytes_len_le 2 (by decide) (kyberKey klrPub)
      (by simp [kyberKey, List.Vector.toList_length])
    have h3 := proto3Bytes_len_le 3 (by decide) (0x08#8 :: klrSec.toList) (by simp)
    have h4 := proto3Bytes_len_le 4 (by decide)
      (List.Vector.replicate 64 0#8).toList (by simp)
    have h5 :
        (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length ≤ 16 := by
      decide
    have hl2 : (kyberKey klrPub).length = 1569 := by simp [kyberKey]
    have hl3 : (0x08#8 :: klrSec.toList).length = 3169 := by
      simp [List.Vector.toList_length]
    have hl4 : (List.Vector.replicate 64 (0#8 : BitVec 8)).toList.length = 64 :=
      List.Vector.toList_length _
    repeat rw [List.length_append]
    exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩

/-- Header-only `PreKeyMessageFields` template with `opkId = none`. -/
@[expose] noncomputable def prekeyMsgHdr : PreKeyMessageFields :=
  { regId := 1#32
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := List.Vector.replicate 1568 0#8
    baseKey := bug04BasePub.bytes
    idPub := idAKey.publicKey.bytes
    inner := [] }

private theorem acceptKeys_some_noOpk (P : SignalPqxdh.Primitives)
    (inp : SignalPqxdh.AcceptKeysInput) (ss : SignalPqxdh.Bytes)
    (h1 : inp.trustedPeer = true) (h2 : inp.replayOk = true)
    (h3 : (inp.hdr.ikAPk.length == 32) = true)
    (h4 : (inp.hdr.ekAPk.length == 32) = true)
    (h5 : P.isCanonical inp.hdr.ekAPk = true)
    (h6 : (P.x25519 inp.spkBSk inp.hdr.ikAPk != List.replicate 32 0) = true)
    (h7 : (P.x25519 inp.ikBSk inp.hdr.ekAPk != List.replicate 32 0) = true)
    (h8 : (P.x25519 inp.spkBSk inp.hdr.ekAPk != List.replicate 32 0) = true)
    (h9 : inp.hdr.opkId? = none) (h10 : inp.opkBSk? = none)
    (h12 : (inp.hdr.kemCt.length == SignalPqxdh.kyberCtLen) = true)
    (h13 : P.kemDecaps inp.pqspkBSk inp.hdr.kemCt = some ss) :
    ∃ dk, SignalPqxdh.Model.acceptKeys P inp = some dk := by
  unfold SignalPqxdh.Model.acceptKeys
  simp only [bind, Option.bind, guard, Pure.pure, SignalPqxdh.dhOptNonZero,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem prekey_acceptKeys_some :
    ∃ dk, SignalPqxdh.Model.acceptKeys (modelPrims dummyUnreachedPrims realPEParams)
      (acceptInput realPEParams meB prekeyKSec prekeyMsgHdr) = some dk := by
  set P := modelPrims dummyUnreachedPrims realPEParams
  set inp := acceptInput realPEParams meB prekeyKSec prekeyMsgHdr
  have hik : inp.hdr.ikAPk = vecU8 (realPEParams.C.pubKey (clampScalar meA.idPriv)) := rfl
  have hek : inp.hdr.ekAPk = vecU8 (realPEParams.C.pubKey (clampScalar bug04BasePriv)) := rfl
  have hCanon : P.isCanonical inp.hdr.ekAPk = true := by
    have h1 := realX25519_canon_base dummyUnreachedPrims (vecU8 bug04BasePriv)
      (CryptoVerification.E2E.vecU8_length _)
    have h2 : P.x25519Base (vecU8 bug04BasePriv) = inp.hdr.ekAPk := by
      rw [hek]
      dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    rw [← h2]; exact h1
  have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
      (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) !=
        List.replicate 32 0) = true := by
    intro a b
    apply bne_iff_ne.mpr
    intro h0
    have h1 : P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) =
        vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 a))
          (realPEParams.C.pubKey (clampScalar b))) := by
      dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    rw [h1] at h0
    have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
      have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) =
          List.replicate 32 0 := by decide
      rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
    have hv := congrArg (u8Vec 32) h0
    rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
    exact realCrypto_x25519_ne_zero (u8Vec 32 a) b hv
  have hdec : P.kemDecaps inp.pqspkBSk inp.hdr.kemCt =
      some (vecU8 (realPEParams.Q.decaps (u8Vec 3168 inp.pqspkBSk)
        (u8Vec SignalPqxdh.kyberCtLen inp.hdr.kemCt))) := by
    have hlc : inp.hdr.kemCt.length = SignalPqxdh.kyberCtLen :=
      CryptoVerification.E2E.vecU8_length _
    dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
    simp only [hlc, SignalPqxdh.kyberCtLen, beq_self_eq_true, ↓reduceIte]
  exact acceptKeys_some_noOpk P inp _ rfl rfl
    (by dsimp only [inp, acceptInput, prekeyMsgHdr]
        rw [CryptoVerification.E2E.vecU8_length]; rfl)
    (by dsimp only [inp, acceptInput, prekeyMsgHdr]
        rw [CryptoVerification.E2E.vecU8_length]; rfl)
    hCanon
    (by rw [hik]; exact hnz inp.spkBSk meA.idPriv)
    (by rw [hek]; exact hnz inp.ikBSk bug04BasePriv)
    (by rw [hek]; exact hnz inp.spkBSk bug04BasePriv)
    rfl rfl
    (by dsimp only [inp, acceptInput, prekeyMsgHdr]
        rw [CryptoVerification.E2E.vecU8_length]; rfl)
    hdec

noncomputable def prekeyDk : SignalPqxdh.DRKey :=
  Classical.choose prekey_acceptKeys_some

theorem prekey_acceptKeys_eq :
    SignalPqxdh.Model.acceptKeys (modelPrims dummyUnreachedPrims realPEParams)
      (acceptInput realPEParams meB prekeyKSec prekeyMsgHdr) = some prekeyDk :=
  Classical.choose_spec prekey_acceptKeys_some

@[expose] noncomputable def prekeyRk0 : BitVec 256 := bytesToKey32 (ofU8 prekeyDk.rootKey)
@[expose] noncomputable def prekeyCk0 : BitVec 256 := bytesToKey32 (ofU8 prekeyDk.chainKey)
@[expose] noncomputable def prekeyPqr0 : BitVec 256 := bytesToKey32 (ofU8 prekeyDk.pqrKey)

@[expose] noncomputable def prekeyRecvCk : ChainKey :=
  ⟨(CryptoGames.Ratchet.rootKdf realCrypto.F prekeyRk0
    (realCrypto.X (clampScalar spkPriv) bug04EphPub.bytes).toList).2, 0#32⟩

@[expose] noncomputable def prekeyMkg : MessageKeyGenerator :=
  prekeyRecvCk.messageKeys realCrypto.F

@[expose] noncomputable def prekeyMks : MessageKeys :=
  prekeyMkg.generateKeys realCrypto.F none

@[expose] noncomputable def prekeyAddrs : Option (List (BitVec 8)) :=
  (pqxdhSessionParams realPEParams).expectedAddrs .B

@[expose] noncomputable def prekeyCt : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E prekeyMks.cipherKey prekeyMks.iv bug04Pt

/-- Valid inner `SignalMessage` for Bob's fresh `opkId = none` PQXDH session. -/
@[expose] noncomputable def prekeySm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion prekeyMks.macKey
    prekeyAddrs bug04EphPub 0#32 0#32 prekeyCt idAKey idBKey spqrGtMsg

/-- Complete canonical `PreKeyMessageFields` with `opkId = none`. -/
@[expose] noncomputable def prekeyMsg : PreKeyMessageFields :=
  { prekeyMsgHdr with inner := prekeySm.serialized }

/-- Bob's initial `SessionState` produced by `initializeRecipientSession`. -/
@[expose] noncomputable def prekeyStB0 : SessionState (List (BitVec 8)) :=
  initializeRecipientSession (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realPEParams.C meB.idPriv).publicKey⟩ idAKey
    (keyPairOf realPEParams.C spkPriv) prekeyRk0 prekeyCk0 prekeyPqr0

/-- Responder `RecordExtras` for `prekeyMsg`. -/
@[expose] noncomputable def prekeyXB' : CryptoVerification.E2E.RecordExtras :=
  responderRecordExtras meB prekeyMsg

/-- Initial ghost state before decrypting `prekeySm`. -/
@[expose] noncomputable def prekeyGB0 : GhostState (List (BitVec 8)) :=
  ⟨.B, prekeyStB0, 1, [1]⟩

/-- Initial `ProtoSessionData` produced by `initialize_bob_session` + reg IDs. -/
@[expose] noncomputable def prekeyBobSd : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf prekeyXB' prekeyGB0)

theorem prekeyAddrs_eq :
    prekeyAddrs = some (serializeAddresses (partyAddress .A) (partyAddress .B)) :=
  serializedAddressesFor_eq_serializeAddresses
    (validCliAddress_partyAddress .A) (validCliAddress_partyAddress .B)

theorem prekeySm_tryFrom :
    SignalMessage.tryFrom protoSignalCodec prekeyMsg.inner = .ok prekeySm := by
  have haddr_lt : ∀ a, prekeyAddrs = some a →
      a.length < CryptoGames.LibsignalSession.rustLenBound := by
    intro a ha; rw [prekeyAddrs_eq, Option.some.injEq] at ha; subst ha; decide
  have hct_lt : prekeyCt.length < CryptoGames.LibsignalSession.rustLenBound := by
    unfold prekeyCt bug04Pt
    rw [aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8]; decide
  exact signalMessage_tryFrom_new_short realCrypto.F prekeyMks.macKey prekeyAddrs
    bug04EphPub 0#32 0#32 prekeyCt idAKey idBKey spqrGtMsg (by decide) haddr_lt hct_lt

theorem prekeySm_serialized_len_le : prekeySm.serialized.length ≤ 528 := by
  have hle : prekeySm.serialized.length ≤ 512 :=
    signalMessage_new_serialized_len_le
      (by unfold prekeyCt bug04Pt
          rw [aesCbcEncrypt_len_1 realCrypto.E _ _ 0x42#8]; decide)
      (by decide)
      (by intro a ha; rw [prekeyAddrs_eq, Option.some.injEq] at ha; subst ha; decide)
  omega

theorem prekeyMsg_inner_lt64 : prekeyMsg.inner.length < 2 ^ 64 := by
  have h := prekeySm_serialized_len_le
  dsimp only [prekeyMsg]
  omega

/-! ## 2. First-Message Decryption & Reachability for `prekeyStB0` -/

theorem prekey_st0_tryDecrypt_ok :
    ∃ s', SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      prekeyAddrs prekeySm .preKey 0#256 prekeyStB0 = (.ok bug04Pt, s') := by
  obtain ⟨st', hspqr_ok⟩ :=
    spqrV1Session_recv_gt_init realPEParams.C.F realPEParams.Q.K .b2a prekeyPqr0
  have hspqr_pan :=
    spqrV1Session_recvPanics_gt_init realPEParams.C.F realPEParams.Q.K .b2a prekeyPqr0
  set rs0 : RatchetState :=
    ⟨prekeyStB0.rootKey, prekeyStB0.senderChain, prekeyStB0.receiverChains,
      prekeyStB0.previousCounter, 25000⟩
  set tr0 : TripleRatchet (List (BitVec 8)) :=
    ⟨rs0, prekeyStB0.pqRatchetState, prekeyStB0.localIdentity, idAKey⟩
  have hfrom : CryptoGames.LibsignalSession.Mut.exec
      TripleRatchet.fromSessionState prekeyStB0 =
      (.ok tr0, { prekeyStB0 with receiverChains := [], pqRatchetState := [] }) := rfl
  have hcc1 : rootCreateChain realPEParams.C prekeyRk0 bug04EphPub
      (keyPairOf realPEParams.C spkPriv).privateKey =
      .ok (let p := CryptoGames.Ratchet.rootKdf realCrypto.F prekeyRk0
             (realCrypto.X (clampScalar spkPriv) bug04EphPub.bytes).toList
           (p.1, ⟨p.2, 0#32⟩)) := by
    have h1 := rootCreateChain_honest realCrypto realCrypto_x25519_ne_zero
      prekeyRk0 spkPriv bug04EphPriv
    simpa only [keyPairOf, bug04EphPub, realPEParams,
      CryptoGames.LibsignalSM.Proofs.Correctness.clampScalar_idem] using h1
  set p1 := CryptoGames.Ratchet.rootKdf realCrypto.F prekeyRk0
    (realCrypto.X (clampScalar spkPriv) bug04EphPub.bytes).toList
  have hcc2 : rootCreateChain realPEParams.C p1.1 bug04EphPub
      (KeyPair.generate realPEParams.C 0#256).privateKey =
      .ok (let p2 := CryptoGames.Ratchet.rootKdf realCrypto.F p1.1
             (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))
               bug04EphPub.bytes).toList
           (p2.1, ⟨p2.2, 0#32⟩)) := by
    have h2 := rootCreateChain_honest realCrypto realCrypto_x25519_ne_zero p1.1
      (CryptoGames.Ratchet.keyToBytesVec32 0#256) bug04EphPriv
    simpa only [KeyPair.generate, bug04EphPub, keyPairOf, realPEParams,
      CryptoGames.LibsignalSM.Proofs.Correctness.clampScalar_idem] using h2
  set p2 := CryptoGames.Ratchet.rootKdf realCrypto.F p1.1
    (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))
      bug04EphPub.bytes).toList
  have hget : ∀ {α : Type} (s : α),
      CryptoGames.LibsignalSession.Mut.exec
        (get : CryptoGames.LibsignalSession.Mut α α) s = (.ok s, s) := fun _ => rfl
  have hpure : ∀ {α β : Type} (x : β) (s : α),
      CryptoGames.LibsignalSession.Mut.exec
        (pure x : CryptoGames.LibsignalSession.Mut α β) s = (.ok x, s) := fun _ _ => rfl
  have hmod : ∀ {α : Type} (f : α → α) (s : α),
      CryptoGames.LibsignalSession.Mut.exec
        (modify f : CryptoGames.LibsignalSession.Mut α Unit) s = (.ok (), f s) :=
    fun _ _ => rfl
  have hset : ∀ {α : Type} (s' s : α),
      CryptoGames.LibsignalSession.Mut.exec
        (set s' : CryptoGames.LibsignalSession.Mut α Unit) s = (.ok (), s') :=
    fun _ _ => rfl
  have hdh_step : ∃ rs1,
      CryptoGames.LibsignalSession.Mut.exec
        (RatchetState.ensureReceiverChain realPEParams.C bug04EphPub 0#256) rs0 =
        (.ok prekeyRecvCk, rs1) ∧
      rs1.receiverChains = [⟨bug04EphPub, some prekeyRecvCk, []⟩] ∧
      rs1.maxForwardJumps = 25000 := by
    refine ⟨{ rootKey := p2.1,
              senderChain := some ⟨KeyPair.generate realCrypto 0#256, ⟨p2.2, 0#32⟩⟩,
              receiverChains := [⟨bug04EphPub, some prekeyRecvCk, []⟩],
              previousCounter := 0#32,
              maxForwardJumps := 25000 }, ?_, rfl, rfl⟩
    unfold RatchetState.ensureReceiverChain
    rw [mut_exec_bind, hget]; dsimp only
    have hfind : rs0.findReceiverChainKey bug04EphPub = .ok none := rfl
    rw [mut_exec_bind, mut_exec_liftE, hfind]; dsimp only
    unfold RatchetState.dhRatchetStep
    rw [mut_exec_bind, hget]
    dsimp only [rs0, prekeyStB0, initializeRecipientSession,
      SessionState.setSenderChain, SessionState.new]
    have htake : RatchetState.takeRootKey.exec
        { rootKey := prekeyRk0,
          senderChain := some ⟨keyPairOf realPEParams.C spkPriv, ⟨prekeyCk0, 0⟩⟩,
          receiverChains := [], previousCounter := 0, maxForwardJumps := 25000 } =
        (.ok prekeyRk0,
         { rootKey := 0#256,
           senderChain := some ⟨keyPairOf realPEParams.C spkPriv, ⟨prekeyCk0, 0⟩⟩,
           receiverChains := [], previousCounter := 0, maxForwardJumps := 25000 }) := rfl
    rw [mut_exec_bind, htake]; dsimp only
    rw [mut_exec_bind, mut_exec_liftE, hcc1]; dsimp only
    rw [mut_exec_bind, mut_exec_liftE, hcc2]; dsimp only
    rw [mut_exec_bind, hmod]; dsimp only
    rw [hpure]; rfl
  obtain ⟨rs1, hens_eq, hrs1_rc, hrs1_mfj⟩ := hdh_step
  have hnext : prekeyRecvCk.nextChainKey realCrypto.F =
      .ok ⟨bytesToKey32
        (CryptoGames.Ratchet.chainHmac realCrypto.F prekeyRecvCk.key
          CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := by
    unfold ChainKey.nextChainKey; dsimp only [prekeyRecvCk]; rfl
  have hcmk : ∃ rs2,
      CryptoGames.LibsignalSession.Mut.exec
        (RatchetState.consumeMessageKey realPEParams.C.F bug04EphPub prekeyRecvCk 0#32
          .preKey) rs1 =
        (.ok (prekeyRecvCk.messageKeys realPEParams.C.F), rs2) := by
    refine ⟨?_, ?_⟩
    swap
    unfold RatchetState.consumeMessageKey
    simp only [prekeyRecvCk, show ¬ ((0#32 : BitVec 32) < 0#32) by decide, ↓reduceIte]
    rw [mut_exec_bind, hget]; dsimp only
    have hzero : (0#32 - 0#32 : BitVec 32).toNat = 0 := by decide
    have hm : ¬ (rs1.maxForwardJumps < 0) := by rw [hrs1_mfj]; decide
    simp only [hzero, hm, ↓reduceIte, RatchetState.advanceChain, mut_exec_bind]
    rw [hpure]; dsimp only; rw [mut_exec_liftE]
    have hnext' : ({ key := p1.2, index := 0#32 } : ChainKey).nextChainKey
        realPEParams.C.F =
        .ok ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F p1.2
          CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := hnext
    rw [hnext']; dsimp only
    unfold RatchetState.setReceiverChainKey
    rw [mut_exec_bind, hget]; dsimp only
    have hidx : rs1.findReceiverChainIndex bug04EphPub = some 0 := by
      unfold RatchetState.findReceiverChainIndex; rw [hrs1_rc]; simp
    have hg0 : rs1.receiverChains[0]? = some ⟨bug04EphPub, some prekeyRecvCk, []⟩ := by
      rw [hrs1_rc]; rfl
    rw [hidx]; dsimp only; rw [hg0]; dsimp only; rw [hset]; dsimp only; rw [hpure]
  obtain ⟨rs2, hcmk_eq⟩ := hcmk
  have haddr_ok :
      CryptoGames.LibsignalAead.addressCheckPasses prekeyAddrs prekeyAddrs = true := by
    rw [prekeyAddrs_eq]; decide
  have hmac_ok : prekeySm.verifyMacWithAddresses realCrypto.F prekeyAddrs idAKey idBKey
      prekeyMks.macKey = true :=
    verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion
      prekeyMks.macKey prekeyAddrs prekeyAddrs bug04EphPub 0#32 0#32 prekeyCt
      idAKey idBKey spqrGtMsg haddr_ok
  have haes_ok : CryptoGames.LibsignalSession.aesCbcDecrypt realCrypto.D
      prekeyMks.cipherKey prekeyMks.iv prekeyCt = some bug04Pt :=
    aesCbcDecrypt_aesCbcEncrypt aes256Dec_aes256Enc prekeyMks.cipherKey
      prekeyMks.iv bug04Pt
  have hver_ok : ¬ (prekeyStB0.version.toNat ≠ prekeySm.messageVersion.toNat) := by
    have hv : prekeyStB0.version = currentVersion.zeroExtend 32 := rfl
    have hmv : prekeySm.messageVersion = currentVersion := rfl
    rw [hv, hmv]; decide
  have htr_dec : ∃ tr',
      CryptoGames.LibsignalSession.Mut.exec
        (TripleRatchet.decrypt realPEParams.C (pqxdhSpqrSession realPEParams)
          prekeyAddrs prekeySm .preKey 0#256) tr0 = (.ok bug04Pt, tr') := by
    refine ⟨?_, ?_⟩
    swap
    unfold TripleRatchet.decrypt
    rw [show prekeySm.senderRatchetKey = bug04EphPub from rfl,
      show prekeySm.counter = 0#32 from rfl,
      show prekeySm.pqRatchet = spqrGtMsg from rfl,
      mut_exec_bind, mut_exec_onRatchet, hens_eq]; dsimp only
    rw [mut_exec_bind, mut_exec_onRatchet, hcmk_eq]; dsimp only
    rw [mut_exec_bind, hget]; dsimp only
    have htr_pqr : tr0.pqrState = (pqxdhSpqrSession realPEParams).init .b2a prekeyPqr0 := rfl
    have htr_loc : tr0.localIdentityKey = idBKey := rfl
    rw [htr_pqr]
    have hspqr_pan' : (pqxdhSpqrSession realPEParams).recvPanics
        ((pqxdhSpqrSession realPEParams).init .b2a prekeyPqr0) spqrGtMsg = false := by
      rw [show (pqxdhSpqrSession realPEParams).init .b2a prekeyPqr0 =
        CryptoVerification.LibsignalSpqrV1.spqrV1Init realPEParams.C.F
          realPEParams.Q.K .b2a prekeyPqr0 from rfl]
      exact hspqr_pan
    have hspqr_ok' : (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .b2a prekeyPqr0) spqrGtMsg =
        .ok (st', none) := by
      rw [show (pqxdhSpqrSession realPEParams).init .b2a prekeyPqr0 =
        CryptoVerification.LibsignalSpqrV1.spqrV1Init realPEParams.C.F
          realPEParams.Q.K .b2a prekeyPqr0 from rfl]
      exact hspqr_ok
    simp only [hspqr_pan', Bool.false_eq_true, ↓reduceIte, hspqr_ok',
      mut_exec_bind, hpure]
    have hmkg_eq : (prekeyRecvCk.messageKeys realPEParams.C.F).generateKeys
        realPEParams.C.F none = prekeyMks := rfl
    have hmac_ok' : prekeySm.verifyMacWithAddresses realPEParams.C.F prekeyAddrs
        idAKey idBKey prekeyMks.macKey = true := hmac_ok
    have haes_ok' : CryptoGames.LibsignalSession.aesCbcDecrypt realPEParams.C.D
        prekeyMks.cipherKey prekeyMks.iv prekeyCt = some bug04Pt := haes_ok
    have htr_rem : tr0.remoteIdentityKey = idAKey := rfl
    rw [hmkg_eq, htr_loc, htr_rem]
    simp only [hmac_ok', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show prekeySm.ciphertext = prekeyCt from rfl, haes_ok']; dsimp only
    rw [mut_exec_bind, hmod]; dsimp only; rw [hpure]
  obtain ⟨tr', htr_dec_eq⟩ := htr_dec
  refine ⟨?_, ?_⟩
  swap
  unfold SessionState.tryDecryptFromRecord SessionState.tryDecryptWithState
  simp only [hver_ok, ↓reduceIte]
  rw [mut_exec_bind, hfrom]; dsimp only
  rw [mut_exec_bind, htr_dec_eq]; dsimp only
  rw [mut_exec_liftE]; dsimp only
  rw [mut_exec_bind, hmod]; dsimp only
  rw [hpure]

noncomputable def prekeyStB' : SessionState (List (BitVec 8)) :=
  Classical.choose prekey_st0_tryDecrypt_ok

theorem prekey_st0_tryDecrypt_eq :
    SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      prekeyAddrs prekeySm .preKey 0#256 prekeyStB0 = (.ok bug04Pt, prekeyStB') :=
  Classical.choose_spec prekey_st0_tryDecrypt_ok

@[expose] noncomputable def prekeyGB' : GhostState (List (BitVec 8)) :=
  ⟨.B, prekeyStB', 1, [1]⟩

@[expose] noncomputable def prekeySd'' : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf prekeyXB' prekeyGB')

theorem prekey_reachable_B' :
    ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      meB prekeyXB' prekeyGB' := by
  have hacc_inp : acceptInput realPEParams meB prekeyKSec prekeyMsg =
      acceptInput realPEParams meB prekeyKSec prekeyMsgHdr := rfl
  have hacc_pre : SignalPqxdh.Model.acceptKeys (modelPrims dummyUnreachedPrims realPEParams)
      (acceptInput realPEParams meB prekeyKSec prekeyMsg) = some prekeyDk := by
    rw [hacc_inp]; exact prekey_acceptKeys_eq
  have hrecv_st : recvPrekeyState dummyUnreachedPrims realPEParams .B meB prekeyKSec
      prekeyMsg 0#256 = some (some (prekeyXB', prekeyGB', bug04Pt)) := by
    unfold recvPrekeyState
    rw [prekeySm_tryFrom]; dsimp only
    simp only [show ¬ (prekeyMsg.spkId ≠ prekeyKSec.spkId ∨
      prekeyMsg.kpkId ≠ prekeyKSec.kpkId) by decide, ↓reduceIte]
    rw [hacc_pre]; dsimp only
    rw [show (pqxdhSessionParams realPEParams).expectedAddrs .B = prekeyAddrs from rfl,
      show (⟨⟨prekeyMsg.idPub⟩⟩ : IdentityKey) = idAKey from rfl,
      show prekeyKSec.spkPriv = spkPriv from rfl,
      show bytesToKey32 (ofU8 prekeyDk.rootKey) = prekeyRk0 from rfl,
      show bytesToKey32 (ofU8 prekeyDk.chainKey) = prekeyCk0 from rfl,
      show bytesToKey32 (ofU8 prekeyDk.pqrKey) = prekeyPqr0 from rfl]
    change (match SessionState.tryDecryptFromRecord realPEParams.C
        (pqxdhSpqrSession realPEParams) prekeyAddrs prekeySm .preKey 0#256 prekeyStB0 with
      | (Except.ok pt, st) =>
        some (some (prekeyXB',
          ({ party := .B, session := st, epoch := 1, chainEpochs := [1] } :
            GhostState (List (BitVec 8))), pt))
      | (Except.error .panic, _) => none
      | (Except.error _, _) => some none) = _
    rw [prekey_st0_tryDecrypt_eq]; rfl
  exact (reachablePqxdhSessionFor_partyAddress_iff).mpr
    (.recvPrekey dummyUnreachedPrims .B meB prekeyKSec prekeyMsg 0#256
      prekeyXB' prekeyGB' bug04Pt hrecv_st)

theorem prekey_evalTryDecrypt_ok :
    let rName := bytesOfString (partyAddress .A).name
    let rDev := BitVec.ofNat 8 (partyAddress .A).device
    let lName := bytesOfString (partyAddress .B).name
    let lDev := BitVec.ofNat 8 (partyAddress .B).device
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K synOpkProtocolOps
      prekeyBobSd prekeySm .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 0#256) = .ok (bug04Pt, prekeySd'') := by
  intro rName rDev lName lDev
  have hcl : LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped
      prekeyGB0.session.senderChain := by
    intro sc hsc
    simp only [prekeyGB0, prekeyStB0, initializeRecipientSession,
      SessionState.setSenderChain, SessionState.new, Option.some.injEq] at hsc
    subst hsc
    exact LibsignalBinary.Proofs.Protocol.BundlePure.privateKeyClamped_keyPairOf
      realCrypto spkPriv
  have hrem : prekeyGB0.session.remoteIdentity = some idAKey := rfl
  have hver : (if prekeyGB0.session.sessionVersion == 0#32 then 2#32
      else prekeyGB0.session.sessionVersion) = prekeySm.messageVersion.zeroExtend 32 := by
    have hv : prekeyGB0.session.sessionVersion = currentVersion.zeroExtend 32 := rfl
    have hmv : prekeySm.messageVersion = currentVersion := rfl
    rw [hv, hmv]; decide
  have hbr := (evalTryDecrypt_eq_tryDecryptFromRecord_for cliProtocolFullLawsFor_holds
    validAddressPair_partyAddress prekeyXB' prekeyGB0 hcl hrem
    prekeySm .preKey 0#256 hver).1
  have htd_for : SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams (partyAddress .A) (partyAddress .B)).expectedAddrs
        prekeyGB0.party) prekeySm .preKey 0#256 prekeyGB0.session =
      (.ok bug04Pt, prekeyStB') := prekey_st0_tryDecrypt_eq
  rw [htd_for] at hbr
  rw [evalTryDecryptWithState_synOpk]
  exact hbr

theorem prekey_freshBobCloneShape :
    BugInjection.Proofs.Computational.SynOpk.MdpCommon.FreshBobCloneShape prekeyBobSd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, rfl⟩, rfl, rfl, rfl⟩
  · intro h0; have := congrArg List.length h0
    simp [prekeyBobSd, prekeyGB0, prekeyStB0, ProtoSessionData.ofSession, pqSessionOf,
      initializeRecipientSession, SessionState.setSenderChain, SessionState.new,
      IdentityKey.serialize, PublicKey.serialize] at this
  · intro h0; have := congrArg List.length h0
    simp [prekeyBobSd, prekeyGB0, prekeyStB0, ProtoSessionData.ofSession, pqSessionOf,
      initializeRecipientSession, SessionState.setSenderChain, SessionState.new,
      IdentityKey.serialize, PublicKey.serialize] at this
  · intro h0; have := congrArg List.length h0
    simp [prekeyBobSd, prekeyGB0, prekeyStB0, ProtoSessionData.ofSession, pqSessionOf,
      initializeRecipientSession, SessionState.setSenderChain, SessionState.new,
      keyToBytes32] at this
  · intro h0; have := congrArg List.length h0
    simp [prekeyBobSd, prekeyXB', prekeyGB0, prekeyStB0, ProtoSessionData.ofSession,
      pqSessionOf, initializeRecipientSession, SessionState.setSenderChain,
      SessionState.new, responderRecordExtras, djbKey] at this
  · exact spqrV1Init_ne_nil realPEParams.C.F realPEParams.Q.K .b2a prekeyPqr0

theorem prekey_sessEnc_and_bounded :
    cliStoresSpqrOps.sessEnc [] (some prekeySd'') =
      some (encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB') ∧
    cliStoresSpqrOps.sessSerBounded [] (some prekeySd'') ∧
    (encodeRecordUnderExtras (fun _ => prekeyXB') prekeyGB').length ≤ 1209331 := by
  have hlaws := cliProtocolFullLawsFor_holds
  have hR := prekey_reachable_B'
  refine ⟨hlaws.sessEnc_curr hR rfl,
    hlaws.sessSerBounded_of_bounded [] prekeySd'' (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR rfl)),
    reachPqFor_encodeRecord_le_1209331_of_eq hR rfl⟩

theorem prekey_markKyberUsed_eq :
    markKyberUsed prekeyStB prekeyMsg =
      some { prekeyStB with
        kyberLastResort := [(1#32, bug04KlrRec, [(1#32, bug04BasePub.bytes)])] } := by
  unfold markKyberUsed
  have hkot : prekeyStB.kyberOneTime = [] := rfl
  have hklr : prekeyStB.kyberLastResort = [(1#32, bug04KlrRec, [])] := rfl
  have hkid : prekeyMsg.kpkId = 1#32 := rfl
  have hsid : prekeyMsg.spkId = 1#32 := rfl
  have hbk : prekeyMsg.baseKey = bug04BasePub.bytes := rfl
  rw [hkot, hklr, hkid, hsid, hbk]
  simp only [List.lookup, beq_self_eq_true, List.map, List.not_mem_nil, ↓reduceIte,
    List.nil_append]
  rfl

/-! ## 3. Generalized `pksmParse` for Arbitrary Version Byte `vb` & `kyberCiphertext` `kct` -/

/-- Protobuf payload of `prekeyMsg` with custom `kyberCiphertext` bytes `kct`. -/
@[expose] noncomputable def prekeyProtoWith (kct : List (BitVec 8)) :
    ProtoPreKeySignalMessage :=
  { registrationId := some prekeyMsg.regId
    preKeyId := none
    signedPreKeyId := some prekeyMsg.spkId
    kyberPreKeyId := some prekeyMsg.kpkId
    kyberCiphertext := some kct
    baseKey := some (djbKey prekeyMsg.baseKey)
    identityKey := some (djbKey prekeyMsg.idPub)
    message := some prekeyMsg.inner }

/-- Wire body `vb :: (prekeyProtoWith kct).encode`. -/
@[expose] noncomputable def prekeyBodyWith (vb : BitVec 8) (kct : List (BitVec 8)) :
    List (BitVec 8) :=
  vb :: (prekeyProtoWith kct).encode

/-- Parsed `PreKeySignalMessage` for `prekeyBodyWith vb kct`. -/
@[expose] noncomputable def prekeyPmWith (vb : BitVec 8) (kct : List (BitVec 8)) :
    PreKeySignalMessage :=
  { messageVersion := vb >>> 4
    registrationId := prekeyMsg.regId
    preKeyId := none
    signedPreKeyId := prekeyMsg.spkId
    kyberPayload := some ⟨prekeyMsg.kpkId, kct⟩
    baseKey := ⟨prekeyMsg.baseKey⟩
    identityKey := ⟨⟨prekeyMsg.idPub⟩⟩
    message := prekeySm
    serialized := prekeyBodyWith vb kct }

private def PksmLoopsTo (m0 : ProtoPreKeySignalMessage) (bs : List (BitVec 8))
    (r : ProtoPreKeySignalMessage) : Prop :=
  ∀ n, bs.length ≤ n → decodeProtoLoop n m0 bs = some r

private theorem pksmLoopsTo_field {m0 m1 r : ProtoPreKeySignalMessage}
    (t : Nat) (wt : WireType) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (body rest : List (BitVec 8))
    (hmerge : mergeProtoField m0 t wt (body ++ rest) = some (m1, rest))
    (h : PksmLoopsTo m1 rest r) :
    PksmLoopsTo m0 (encodeKey t wt ++ (body ++ rest)) r := by
  intro n hn
  cases hk_eq : encodeKey t wt with
  | nil => exact absurd hk_eq (encodeVarint_ne_nil _)
  | cons kb krest =>
    cases n with
    | zero => simp [hk_eq] at hn
    | succ fuel =>
      have hlen : rest.length ≤ fuel := by
        rw [hk_eq] at hn
        simp only [List.cons_append, List.length_cons, List.length_append] at hn
        omega
      rw [List.cons_append]
      simp only [decodeProtoLoop]
      rw [← List.cons_append, ← hk_eq, decodeKey_encodeKey t wt (body ++ rest) h1 h2]
      dsimp only
      rw [hmerge]
      exact h fuel hlen

private theorem prostKey_u32_eq (t : Nat) (h : 8 * t < 2 ^ 64) (v : BitVec 32) :
    uint32Field t (some v) = encodeKey t .varint ++ encodeVarint (v.zeroExtend 64) := by
  dsimp only [uint32Field, CryptoGames.LibsignalSessionApi.Prost.key, encodeKey]
  rw [Nat.add_zero, prostVarint_eq_encodeVarint h,
    prostVarint_eq_encodeVarint (by have := v.isLt; omega),
    show WireType.varint.toNat = 0 from rfl, Nat.add_zero, Nat.mul_comm 8 t]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp

private theorem prostKey_bytes_eq (t : Nat) (h : 8 * t + 2 < 2 ^ 64)
    {b : List (BitVec 8)} (hb : b.length < 2 ^ 64) :
    bytesField t (some b) =
      encodeKey t .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 b.length) ++ b) := by
  dsimp only [bytesField, CryptoGames.LibsignalSessionApi.Prost.key, encodeKey]
  rw [prostVarint_eq_encodeVarint h, prostVarint_eq_encodeVarint hb,
    show WireType.lengthDelimited.toNat = 2 from rfl, Nat.mul_comm 8 t, List.append_assoc]

theorem decodeProto_prekeyProtoWith (kct : List (BitVec 8)) (hkct : kct.length < 2 ^ 64) :
    decodeProto (prekeyProtoWith kct).encode = some (prekeyProtoWith kct) := by
  set pm0 := prekeyProtoWith kct
  suffices hloop : PksmLoopsTo emptyProto pm0.encode pm0 from hloop _ (Nat.le_refl _)
  dsimp only [pm0, prekeyProtoWith, ProtoPreKeySignalMessage.encode]
  have hdjb32 (v : List.Vector (BitVec 8) 32) : (djbKey v).length < 2 ^ 64 := by simp [djbKey]
  have hin : prekeyMsg.inner.length < 2 ^ 64 := prekeyMsg_inner_lt64
  rw [show uint32Field 1 none = [] from rfl, List.nil_append,
    prostKey_bytes_eq 2 (by omega) (hdjb32 prekeyMsg.baseKey),
    prostKey_bytes_eq 3 (by omega) (hdjb32 prekeyMsg.idPub),
    prostKey_bytes_eq 4 (by omega) hin,
    prostKey_u32_eq 5 (by omega) prekeyMsg.regId,
    prostKey_u32_eq 6 (by omega) prekeyMsg.spkId,
    prostKey_u32_eq 7 (by omega) prekeyMsg.kpkId,
    prostKey_bytes_eq 8 (by omega) hkct]
  let m2 : ProtoPreKeySignalMessage :=
    { emptyProto with baseKey := some (djbKey prekeyMsg.baseKey) }
  let m3 : ProtoPreKeySignalMessage := { m2 with identityKey := some (djbKey prekeyMsg.idPub) }
  let m4 : ProtoPreKeySignalMessage := { m3 with message := some prekeyMsg.inner }
  let m5 : ProtoPreKeySignalMessage := { m4 with registrationId := some prekeyMsg.regId }
  let m6 : ProtoPreKeySignalMessage := { m5 with signedPreKeyId := some prekeyMsg.spkId }
  let m7 : ProtoPreKeySignalMessage := { m6 with kyberPreKeyId := some prekeyMsg.kpkId }
  let b2 := encodeVarint (BitVec.ofNat 64 (djbKey prekeyMsg.baseKey).length) ++
    djbKey prekeyMsg.baseKey
  let b3 := encodeVarint (BitVec.ofNat 64 (djbKey prekeyMsg.idPub).length) ++
    djbKey prekeyMsg.idPub
  let b4 := encodeVarint (BitVec.ofNat 64 prekeyMsg.inner.length) ++ prekeyMsg.inner
  let b5 := encodeVarint (prekeyMsg.regId.zeroExtend 64)
  let b6 := encodeVarint (prekeyMsg.spkId.zeroExtend 64)
  let b7 := encodeVarint (prekeyMsg.kpkId.zeroExtend 64)
  let b8 := encodeVarint (BitVec.ofNat 64 kct.length) ++ kct
  have h8 : PksmLoopsTo m7 (encodeKey 8 .lengthDelimited ++ (b8 ++ [])) pm0 :=
    pksmLoopsTo_field (m0 := m7) (m1 := pm0) 8 .lengthDelimited (by decide) (by decide) b8 []
      (by dsimp only [b8, m7, m6, m5, m4, m3, m2, emptyProto, pm0, prekeyProtoWith,
            mergeProtoField]
          rw [List.append_assoc, mergeBytes_encode _ [] hkct]; rfl)
      (fun n _ => by cases n <;> rfl)
  rw [List.append_nil] at h8
  have h7 := pksmLoopsTo_field (m0 := m6) (m1 := m7) 7 .varint (by decide) (by decide) b7 _
    (by simp [b7, m7, mergeProtoField, mergeUint32_encode]) h8
  have h6 := pksmLoopsTo_field (m0 := m5) (m1 := m6) 6 .varint (by decide) (by decide) b6 _
    (by simp [b6, m6, mergeProtoField, mergeUint32_encode]) h7
  have h5 := pksmLoopsTo_field (m0 := m4) (m1 := m5) 5 .varint (by decide) (by decide) b5 _
    (by simp [b5, m5, mergeProtoField, mergeUint32_encode]) h6
  have h4 := pksmLoopsTo_field (m0 := m3) (m1 := m4) 4 .lengthDelimited (by decide)
    (by decide) b4 _ (by simp [b4, m4, mergeProtoField, List.append_assoc,
      mergeBytes_encode _ _ hin]) h5
  have h3 := pksmLoopsTo_field (m0 := m2) (m1 := m3) 3 .lengthDelimited (by decide)
    (by decide) b3 _ (by simp [b3, m3, mergeProtoField, List.append_assoc,
      mergeBytes_encode _ _ (hdjb32 prekeyMsg.idPub)]) h4
  have h2 := pksmLoopsTo_field (m0 := emptyProto) (m1 := m2) 2 .lengthDelimited (by decide)
    (by decide) b2 _ (by simp [b2, m2, mergeProtoField, List.append_assoc,
      mergeBytes_encode _ _ (hdjb32 prekeyMsg.baseKey)]) h3
  dsimp only [b2, b3, b4, b5, b6, b7, b8, pm0, prekeyProtoWith] at h2
  simpa only [List.append_assoc] using h2

theorem pksmParse_prekeyBodyWith (vb : BitVec 8) (kct : List (BitVec 8))
    (hver : ¬ ((vb >>> 4) < preKyberVersion ∨ currentVersion < (vb >>> 4)))
    (hkct : kct.length < 2 ^ 64) :
    pksmParse (prekeyBodyWith vb kct) = some (prekeyPmWith vb kct) := by
  have hd := decodeProto_prekeyProtoWith kct hkct
  have hkyb : kyberOk (vb >>> 4) (prekeyProtoWith kct) = true := rfl
  dsimp only [prekeyBodyWith, pksmParse]
  rw [ite_eq_right_iff.mpr fun h => absurd h hver, hd]
  change (if kyberOk (vb >>> 4) (prekeyProtoWith kct) = true then _ else none) = _
  rw [hkyb]; simp only [↓reduceIte]
  dsimp only [prekeyProtoWith]
  rw [deserialize_djbKey prekeyMsg.baseKey, deserialize_djbKey prekeyMsg.idPub,
    prekeySm_tryFrom]
  rfl

theorem prekeyBodyWith_stdin_cap (vb : BitVec 8) (kct : List (BitVec 8))
    (hkct : kct.length ≤ 2048) :
    (wirePrekey :: prekeyBodyWith vb kct).length ≤ stdinCapBytes := by
  have hcap : stdinCapBytes = 1048576 := rfl
  have hdjb (t : Nat) (ht : 8 * t + 2 < 128) (v : List.Vector (BitVec 8) 32) :
      (bytesField t (some (djbKey v))).length ≤ 53 := by
    unfold bytesField
    rw [List.length_append, List.length_append, prostKey_len_one ht,
      show (djbKey v).length = 33 by simp [djbKey], prostVarint_len_one (by omega)]
    omega
  have hu32 (t : Nat) (ht : 8 * t < 128) (v : BitVec 32) :
      (uint32Field t (some v)).length ≤ 11 := by
    unfold uint32Field
    rw [List.length_append, prostKey_len_one (by omega),
      prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
    have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat)
    unfold encodeVarint; omega
  have h2 := hdjb 2 (by omega) prekeyMsg.baseKey
  have h3 := hdjb 3 (by omega) prekeyMsg.idPub
  have hin : prekeyMsg.inner.length ≤ 528 := prekeySm_serialized_len_le
  have h4 : (bytesField 4 (some prekeyMsg.inner)).length ≤ prekeyMsg.inner.length + 11 := by
    unfold bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega),
      prostVarint_eq_encodeVarint (by omega)]
    have := varintAux_len_le 10 (BitVec.ofNat 64 prekeyMsg.inner.length)
    unfold encodeVarint; omega
  have h5 := hu32 5 (by omega) prekeyMsg.regId
  have h6 := hu32 6 (by omega) prekeyMsg.spkId
  have h7 := hu32 7 (by omega) prekeyMsg.kpkId
  have h8 : (bytesField 8 (some kct)).length ≤ kct.length + 11 := by
    unfold bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega),
      prostVarint_eq_encodeVarint (by omega)]
    have := varintAux_len_le 10 (BitVec.ofNat 64 kct.length)
    unfold encodeVarint; omega
  unfold prekeyBodyWith prekeyProtoWith ProtoPreKeySignalMessage.encode
  rw [show uint32Field 1 none = [] from rfl, List.nil_append]
  simp only [List.length_cons, List.length_append, hcap]
  omega

theorem curveKeyPairDecode_spkPriv :
    curveKeyPairDecode (djbKey (keyPairOf realCrypto spkPriv).publicKey.bytes)
      spkPriv.toList = .ok (keyPairOf realCrypto spkPriv) := by
  unfold curveKeyPairDecode
  rw [deserialize_djbKey]
  simp only [spkPriv.toList_length, ↓reduceDIte, Except.ok.injEq]
  unfold keyPairOf; dsimp only; congr 2

theorem kemKeyPairOpt_klr :
    kemKeyPairOpt (kyberKey klrPub) (0x08#8 :: klrSec.toList) =
      some (klrPub.toList, klrSec.toList) := by
  unfold kemKeyPairOpt kyberKey
  simp [klrPub.toList_length, klrSec.toList_length]

end BugInjection.Proofs.Computational.PrekeyReject.BaseFixture
