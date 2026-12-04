/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalPqxdh.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge3c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopSend
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-! # CLI Protocol Full Laws, Wire Bounds, Canonical PKSM, & SPQR Send Totality (`Cli.MainBridge5`)
Extends `CliProtocolPureLaws` to `CliProtocolFullLaws`, wire/canonical `pksmParse` round-trip, and
SPQR V1 send totality (`reachPq_spqr_send_some_or_panic`) in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge5

open Arm64
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32 toBEBytes)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519PubFromSecretRef x25519Pubkey)
open CryptoGames.Ratchet (clampScalar keyToBytesVec32)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey KeyPair MessageType Mut PrivateKey ProtoSignalMessage PublicKey
  RatchetState SessionState ShaCompress SignalMessage SignalProtocolError TripleRatchet
  currentVersion djbType initializeRecipientSession liftE macLength maxReceiverChains
  preKyberVersion rootCreateChain versionByte zoom
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (bytesField uint32Field)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeKey decodeKey_encodeKey decodeKey_length decodeLoop decodeVarint_length
  emptyProtoSignalMessage encodeKey encodeVarint encodeVarintAux encodeVarint_ne_nil mergeBytes
  mergeBytes_encode mergeField mergeUint32 mergeUint32_encode protoSignalCodec skip_length
)
open CryptoVerification.LibsignalTripleRatchetRepr (utf8 uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Bytes Direction EpochSecret KEY_GENERATION_SEED_SIZE MlKem SHARED_SECRET_SIZE
  States bytesToVector? encaps1 expectEncodeBytes generate hkdfToVecUnchecked hkdfToVec_of_le
  liftSpqrPanic sckaKeyInfoPrefix sendPanicsPureB spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
  spqrV1 toSpqrModel u64ToBeBytes
)
open CryptoVerification.SpqrV1Sync.InSync (St)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk chainOk_congr)
open CryptoVerification.SpqrV1Sync.TopSync (
  PartyTop chainCur chainCur_send_key epoch_sub_one_le_chainCur send_facts send_topBytes topBytes
  top_send
)
open CryptoVerification.SpqrV1Sync.SendTotal (
  BOk EncWF Encaps1Total st_bCodec st_encNew st_encNext tsnd_send_addEpoch
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (mlkem768Incremental_encaps1Total)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyMessageFields ReachablePqxdhSession RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput djbKey encStateUnderExtras
  encodeRecordUnderExtras keyPairOf kyberKey lenField modelPrims msgField ofU8 partyAddressName
  partyDeviceId pqxdhSessionParams pqxdhSpqrSession responderRecordExtras serializedPartyAddresses
  toU8
)
open CryptoVerification.SignalSession (
  Address Cmd PqParty PqSessionMatches PqxdhPartyInSpecDomain bundleDir cliProcessInputs pqInputs
  realCrypto realPEParams realPqxdhPrims
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  decodeProto decodeProtoLoop emptyProto kyberOk kyberPayloadOf mergeProtoField pksmParse
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (reachPq_topStateTight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight TopStateTightW
  TopWitness sendAfterStates_err_of_sendKey_err sendKey_err_of_ge topStateTightW_length_le)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (evalLoadSession)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw SessMatchesPm pkToE? pkVecTag? pqSessionOf)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair addrOfParty pqInputsFor
  pqxdhSessionParamsFor reachablePqxdhSessionFor_partyAddress_iff serializedAddressesFor
  utf8_validCliName
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (reachPqFor_topStateTight validCliAddress_of_pair)
open LibsignalBinary.Proofs.Cli.MainBridge2b (dirGetOpt_pqInputs dirGetOpt_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge3b (ext_dirGetOpt_nil)
open LibsignalBinary.Proofs.Cli.MainBridge3c (SessionDataBounded)
open LibsignalBinary.Proofs.Cli.MainBridge4 (
  CliProtocolPureLaws CliProtocolPureLawsFor prostVarint_eq_encodeVarint varintAux_len_le
)

/-! ## 1. `CliProtocolFullLaws` & Byte/Address/Store Helpers -/

/-- Full pure behavioral laws for `pops : CliProtocolModelOps` and `sops : CliStoresSpqrOps`. -/
structure CliProtocolFullLaws (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Prop extends
    CliProtocolPureLaws pops sops where
  otrPqrValid_topStateTight : ∀ bs, TopStateTight realCrypto.F realPqxdhPrims.K bs → sops.otrPqrValid bs
  otrSessionAfter_apply : ∀ otr sd, applyOtrProto otr (pops.otrSessionAfter sd) = applyOtrProto otr sd
  trSessionAfter_apply : ∀ tr sd, applyTrProto tr (pops.trSessionAfter sd) = applyTrProto tr sd
  sessDeserBounded_record : ∀ {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
    ReachablePqxdhSession realPEParams me x g₀ → g₀.session = g.session →
    sops.sessDeserBounded (encodeRecordUnderExtras (fun _ => x) g)
  sessSerBounded_of_bounded : ∀ prev sd,
    prev.length ≤ 1 → (∀ v ∈ prev, v.length ≤ 2097152) → SessionDataBounded sd →
    sops.sessSerBounded prev (some sd)
  archiveCurrBounded_none : pops.archiveCurrBounded none
  archiveCurrBounded_of_bounded : ∀ sd, SessionDataBounded sd → pops.archiveCurrBounded (some sd)
  promoteMatchingBounded_nil : ∀ curr, pops.archiveCurrBounded curr → pops.promoteMatchingBounded [] curr
  promotePrev_nil_none : pops.promotePrev [] none = []
  promotePrev_ofSession : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    pops.promotePrev [] (some (.ofSession (pqSessionOf x g))) =
      [encStateUnderExtras x { g.session with pendingPreKey := false }]
  promoteMatch_none : ∀ ver bk, pops.promoteMatch [] none ver bk = some (false, [], none)
  promoteMatch_ofSession :
    ∀ {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
      (pm : PreKeySignalMessage),
      ReachablePqxdhSession realPEParams me x g₀ → g₀.session = g.session →
      pops.promoteMatch [] (some (.ofSession (pqSessionOf x g)))
          pm.messageVersion.toNat pm.baseKey.serialize =
        some (decide (SessMatchesPm (pqSessionOf x g) pm), [], some (.ofSession (pqSessionOf x g)))
  sigVerify_eq : ∀ (X : UnreachedPqxdhPrimitives) (pk : PublicKey) (msg sig : List (BitVec 8)), 64 + msg.length < 2 ^ 61 →
    pops.sigVerify pk msg sig =
      (modelPrims X realPEParams).sigVerify (toU8 pk.bytes.toList) (toU8 msg) (toU8 sig)
  kyberEncaps_eq : ∀ (pkBs coinsBs : List (BitVec 8)) (hpk : pkBs.length = 1568) (hc : coinsBs.length = 32),
    pops.kyberEncaps pkBs coinsBs =
      let (ct, ss) := realPqxdhPrims.encaps ⟨pkBs, hpk⟩ ⟨coinsBs, hc⟩; (ct.toList, ss.toList)
  deriveKeys_eq : ∀ (X : UnreachedPqxdhPrimitives) (secretsBs : List (BitVec 8)),
    pops.deriveKeys secretsBs =
      let dk := (modelPrims X realPEParams).hkdfDerive96 (toU8 secretsBs)
      (ofU8 dk.rootKey, ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩, ofU8 dk.pqrKey)
  bobEval_untyped_err :
    ∀ ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfS ourRatchetKp,
      pkVecTag? 8#8 1568 ctBs = none →
      ∃ e, pops.bobEval ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfS ourRatchetKp = .error e
  bobEval_typed_eq :
    ∀ (X : UnreachedPqxdhPrimitives) (P : Party) (me : LocalIdentity)
      (k : ResponderPreKeySecrets) (m : PreKeyMessageFields),
      k.spkId = m.spkId → k.kpkId = m.kpkId →
      (∀ i sk j, k.opk = some (i, sk) → m.opkId = some j → i = j) → k.opk.isSome = m.opkId.isSome →
      let ourIk : IdentityKey := ⟨(keyPairOf realCrypto me.idPriv).publicKey⟩
      let ourIdSk := (keyPairOf realCrypto me.idPriv).privateKey
      let ourSpk := keyPairOf realCrypto k.spkPriv
      let ourOpk := k.opk.map fun (_, sk) => keyPairOf realCrypto sk
      match SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams me k m) with
      | none =>
        ∃ e, pops.bobEval ourIk ourIdSk ourSpk ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩
          k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList) ourOpk false ourSpk = .error e
      | some dk =>
        ∃ bobSd0,
          pops.bobEval ourIk ourIdSk ourSpk ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩
            k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList) ourOpk false ourSpk = .ok bobSd0 ∧
          { bobSd0 with remoteRegistrationId := m.regId, localRegistrationId := me.regId } =
            .ofSession (pqSessionOf (responderRecordExtras me m)
              ⟨P, initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
                    (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
                    (bytesToKey32 (ofU8 dk.pqrKey)), 1, [1]⟩)

/-- Address-parametric full pure behavioral laws for `pops : CliProtocolModelOps` and
`sops : CliStoresSpqrOps` over arbitrary `(aA, aB)` (`ReachablePqxdhSessionFor`). -/
structure CliProtocolFullLawsFor (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Prop extends
    CliProtocolPureLawsFor pops sops where
  otrPqrValid_topStateTight : ∀ bs, TopStateTight realCrypto.F realPqxdhPrims.K bs → sops.otrPqrValid bs
  otrSessionAfter_apply : ∀ otr sd, applyOtrProto otr (pops.otrSessionAfter sd) = applyOtrProto otr sd
  trSessionAfter_apply : ∀ tr sd, applyTrProto tr (pops.trSessionAfter sd) = applyTrProto tr sd
  sessDeserBounded_record :
    ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))},
      ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session →
      sops.sessDeserBounded (encodeRecordUnderExtras (fun _ => x) g)
  sessSerBounded_of_bounded : ∀ prev sd,
    prev.length ≤ 1 → (∀ v ∈ prev, v.length ≤ 2097152) → SessionDataBounded sd →
    sops.sessSerBounded prev (some sd)
  archiveCurrBounded_none : pops.archiveCurrBounded none
  archiveCurrBounded_of_bounded : ∀ sd, SessionDataBounded sd → pops.archiveCurrBounded (some sd)
  promoteMatchingBounded_nil : ∀ curr, pops.archiveCurrBounded curr → pops.promoteMatchingBounded [] curr
  promotePrev_nil_none : pops.promotePrev [] none = []
  promotePrev_ofSession : ∀ (x : RecordExtras) (g : GhostState (List (BitVec 8))),
    pops.promotePrev [] (some (.ofSession (pqSessionOf x g))) =
      [encStateUnderExtras x { g.session with pendingPreKey := false }]
  promoteMatch_none : ∀ ver bk, pops.promoteMatch [] none ver bk = some (false, [], none)
  promoteMatch_ofSession :
    ∀ {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
      (pm : PreKeySignalMessage),
      ReachablePqxdhSessionFor realPEParams aA aB me x g₀ → g₀.session = g.session →
      pops.promoteMatch [] (some (.ofSession (pqSessionOf x g)))
          pm.messageVersion.toNat pm.baseKey.serialize =
        some (decide (SessMatchesPm (pqSessionOf x g) pm), [], some (.ofSession (pqSessionOf x g)))
  sigVerify_eq : ∀ (X : UnreachedPqxdhPrimitives) (pk : PublicKey) (msg sig : List (BitVec 8)), 64 + msg.length < 2 ^ 61 →
    pops.sigVerify pk msg sig =
      (modelPrims X realPEParams).sigVerify (toU8 pk.bytes.toList) (toU8 msg) (toU8 sig)
  kyberEncaps_eq : ∀ (pkBs coinsBs : List (BitVec 8)) (hpk : pkBs.length = 1568) (hc : coinsBs.length = 32),
    pops.kyberEncaps pkBs coinsBs =
      let (ct, ss) := realPqxdhPrims.encaps ⟨pkBs, hpk⟩ ⟨coinsBs, hc⟩; (ct.toList, ss.toList)
  deriveKeys_eq : ∀ (X : UnreachedPqxdhPrimitives) (secretsBs : List (BitVec 8)),
    pops.deriveKeys secretsBs =
      let dk := (modelPrims X realPEParams).hkdfDerive96 (toU8 secretsBs)
      (ofU8 dk.rootKey, ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩, ofU8 dk.pqrKey)
  bobEval_untyped_err :
    ∀ ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfS ourRatchetKp,
      pkVecTag? 8#8 1568 ctBs = none →
      ∃ e, pops.bobEval ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfS ourRatchetKp = .error e
  bobEval_typed_eq :
    ∀ (X : UnreachedPqxdhPrimitives) (P : Party) (me : LocalIdentity)
      (k : ResponderPreKeySecrets) (m : PreKeyMessageFields),
      k.spkId = m.spkId → k.kpkId = m.kpkId →
      (∀ i sk j, k.opk = some (i, sk) → m.opkId = some j → i = j) → k.opk.isSome = m.opkId.isSome →
      let ourIk : IdentityKey := ⟨(keyPairOf realCrypto me.idPriv).publicKey⟩
      let ourIdSk := (keyPairOf realCrypto me.idPriv).privateKey
      let ourSpk := keyPairOf realCrypto k.spkPriv
      let ourOpk := k.opk.map fun (_, sk) => keyPairOf realCrypto sk
      match SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams me k m) with
      | none =>
        ∃ e, pops.bobEval ourIk ourIdSk ourSpk ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩
          k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList) ourOpk false ourSpk = .error e
      | some dk =>
        ∃ bobSd0,
          pops.bobEval ourIk ourIdSk ourSpk ⟨⟨m.idPub⟩⟩ ⟨m.baseKey⟩
            k.kpkPub.toList k.kpkSec.toList (8#8 :: m.kyberCt.toList) ourOpk false ourSpk = .ok bobSd0 ∧
          { bobSd0 with remoteRegistrationId := m.regId, localRegistrationId := me.regId } =
            .ofSession (pqSessionOf (responderRecordExtras me m)
              ⟨P, initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
                    (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
                    (bytesToKey32 (ofU8 dk.pqrKey)), 1, [1]⟩)

theorem CliProtocolFullLawsFor.toLegacy {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (h : CliProtocolFullLawsFor pops sops) : CliProtocolFullLaws pops sops where
  toCliProtocolPureLaws := h.toCliProtocolPureLawsFor.toLegacy
  otrPqrValid_topStateTight := h.otrPqrValid_topStateTight
  otrSessionAfter_apply := h.otrSessionAfter_apply
  trSessionAfter_apply := h.trSessionAfter_apply
  sessDeserBounded_record hR hs :=
    h.sessDeserBounded_record (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hs
  sessSerBounded_of_bounded := h.sessSerBounded_of_bounded
  archiveCurrBounded_none := h.archiveCurrBounded_none
  archiveCurrBounded_of_bounded := h.archiveCurrBounded_of_bounded
  promoteMatchingBounded_nil := h.promoteMatchingBounded_nil
  promotePrev_nil_none := h.promotePrev_nil_none
  promotePrev_ofSession := h.promotePrev_ofSession
  promoteMatch_none := h.promoteMatch_none
  promoteMatch_ofSession pm hR hs :=
    h.promoteMatch_ofSession pm (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hs
  sigVerify_eq := h.sigVerify_eq
  kyberEncaps_eq := h.kyberEncaps_eq
  deriveKeys_eq := h.deriveKeys_eq
  bobEval_untyped_err := h.bobEval_untyped_err
  bobEval_typed_eq := h.bobEval_typed_eq

private theorem getLsbD_bytesToKey32 (bs : List (BitVec 8)) :
    ∀ (j k : Nat), k < 8 → 8 * j + k < 256 →
      (bytesToKey32 bs).getLsbD (8 * j + k) = (bs[j]?.getD 0#8).getLsbD k := by
  have hstep (b : BitVec 8) (acc : BitVec 256) (m : Nat) (hm : m < 256) :
      ((acc <<< 8) ||| b.zeroExtend 256).getLsbD m = if m < 8 then b.getLsbD m else acc.getLsbD (m - 8) := by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h8 : m < 8 <;> [simp [h8, hm]; simp [h8, hm, show 8 ≤ m by omega]]
  induction bs with
  | nil => intro j k _ _; simp [bytesToKey32]
  | cons b tl ih =>
    intro j k hk hlt; change ((bytesToKey32 tl <<< 8) ||| b.zeroExtend 256).getLsbD (8 * j + k) = _
    rw [hstep b (bytesToKey32 tl) (8 * j + k) hlt]
    cases j with
    | zero => simp [hk]
    | succ j' => simp [show ¬ (8 * (j' + 1) + k < 8) by omega, show 8 * (j' + 1) + k - 8 = 8 * j' + k by omega, ih j' k hk (by omega)]

theorem bytesToKey32_keyToBytes32 (x : BitVec 256) : bytesToKey32 (keyToBytes32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  have hm8 : m / 8 < (keyToBytes32 x).length := by simp [keyToBytes32]; omega
  rw [show m = 8 * (m / 8) + m % 8 from (Nat.div_add_mod m 8).symm,
      getLsbD_bytesToKey32 (keyToBytes32 x) (m / 8) (m % 8) (by omega) (by omega),
      getElem?_pos (keyToBytes32 x) (m / 8) hm8, Option.getD_some]
  simp only [keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb']; simp [show m % 8 < 8 by omega]
theorem keyToBytes32_bytesToKey32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  apply List.ext_getElem (by simp [keyToBytes32, h])
  intro j hj1 hj2; simp only [keyToBytes32, List.getElem_ofFn]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', getLsbD_bytesToKey32 bs j k hk (by simp [keyToBytes32] at hj1; omega),
      getElem?_pos bs j hj2, Option.getD_some]; simp [hk]
theorem bytesToKey_keyToBytes32 (x : BitVec 256) : bytesToKey (keyToBytes32 x) = x := bytesToKey32_keyToBytes32 x
private theorem byteArray_loop_eq (arr : Array UInt8) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop ⟨arr⟩ i acc = acc.reverse ++ arr.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]; split
  · next hlt =>
    have hg : (⟨arr⟩ : ByteArray).get! i = arr.toList[i] := by show arr[i]! = arr.toList[i]; rw [getElem!_pos arr i hlt, Array.getElem_toList]
    rw [byteArray_loop_eq arr (i + 1), List.reverse_cons, List.append_assoc, List.singleton_append, hg, ← List.drop_eq_getElem_cons (hlt : i < arr.toList.length)]
  · next hge => simp [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)]
termination_by arr.size - i
decreasing_by exact Nat.sub_lt_sub_left ‹i < (⟨arr⟩ : ByteArray).size› (Nat.lt_succ_self i)
theorem utf8_partyAddressName (P : Party) : utf8 (partyAddressName P) = bytesOfString (partyAddressName P) := by
  have hba (b : ByteArray) : b.toList = b.data.toList := by cases b with | mk arr => rw [ByteArray.toList.eq_1, byteArray_loop_eq]; simp
  unfold utf8; rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode.eq_1, hba, List.toList_data_toByteArray, String.utf8EncodeChar_eq_utf8EncodeCharFast]
  cases P <;> decide
theorem serializeAddrs_send_party (W : PEParams) (P : Party) :
    serializeProtocolAddresses uuidTryParse (bytesOfString (partyAddressName P)) ((1#8 : BitVec 8).zeroExtend 32)
      (bytesOfString (partyAddressName P.other)) ((1#8 : BitVec 8).zeroExtend 32) = (pqxdhSessionParams W).sendAddrs P := by
  unfold serializeProtocolAddresses pqxdhSessionParams serializedPartyAddresses
  rw [show ((1#8 : BitVec 8).zeroExtend 32).truncate 8 = partyDeviceId from rfl, ← utf8_partyAddressName P, ← utf8_partyAddressName P.other]; cases P <;> rfl
theorem serializeAddrs_expected_party (W : PEParams) (P : Party) :
    serializeProtocolAddresses uuidTryParse (bytesOfString (partyAddressName P.other)) ((1#8 : BitVec 8).zeroExtend 32)
      (bytesOfString (partyAddressName P)) ((1#8 : BitVec 8).zeroExtend 32) = (pqxdhSessionParams W).expectedAddrs P := by
  unfold serializeProtocolAddresses pqxdhSessionParams serializedPartyAddresses
  rw [show ((1#8 : BitVec 8).zeroExtend 32).truncate 8 = partyDeviceId from rfl, ← utf8_partyAddressName P.other, ← utf8_partyAddressName P]; cases P <;> rfl

private theorem bv8_zeroExtend32_truncate8 (d : BitVec 8) : (d.zeroExtend 32).truncate 8 = d := by
  apply BitVec.eq_of_toNat_eq; simp

theorem serializeAddrs_send_for (W : PEParams) (aA aB : Address)
    (hpair : ValidAddressPair aA aB) (P : Party) :
    serializeProtocolAddresses uuidTryParse
      (bytesOfString (addrOfParty aA aB P).name)
      ((BitVec.ofNat 8 (addrOfParty aA aB P).device).zeroExtend 32)
      (bytesOfString (addrOfParty aA aB P.other).name)
      ((BitVec.ofNat 8 (addrOfParty aA aB P.other).device).zeroExtend 32) =
      (pqxdhSessionParamsFor W aA aB).sendAddrs P := by
  unfold serializeProtocolAddresses pqxdhSessionParamsFor serializedAddressesFor
  rw [bv8_zeroExtend32_truncate8, bv8_zeroExtend32_truncate8,
    ← utf8_validCliName (validCliAddress_of_pair hpair P),
    ← utf8_validCliName (validCliAddress_of_pair hpair P.other)]
  cases P <;> rfl

theorem serializeAddrs_expected_for (W : PEParams) (aA aB : Address)
    (hpair : ValidAddressPair aA aB) (P : Party) :
    serializeProtocolAddresses uuidTryParse
      (bytesOfString (addrOfParty aA aB P.other).name)
      ((BitVec.ofNat 8 (addrOfParty aA aB P.other).device).zeroExtend 32)
      (bytesOfString (addrOfParty aA aB P).name)
      ((BitVec.ofNat 8 (addrOfParty aA aB P).device).zeroExtend 32) =
      (pqxdhSessionParamsFor W aA aB).expectedAddrs P := by
  unfold serializeProtocolAddresses pqxdhSessionParamsFor serializedAddressesFor
  rw [bv8_zeroExtend32_truncate8, bv8_zeroExtend32_truncate8,
    ← utf8_validCliName (validCliAddress_of_pair hpair P.other),
    ← utf8_validCliName (validCliAddress_of_pair hpair P)]
  cases P <;> rfl
theorem encodeRecordUnderExtras_ne_nil (x : RecordExtras) (g : GhostState (List (BitVec 8))) :
    encodeRecordUnderExtras (fun _ => x) g ≠ [] := by
  unfold encodeRecordUnderExtras msgField lenField; rw [show encodeKey 1 .lengthDelimited = [0x0a#8] by decide]; simp

theorem evalLoadSession_pqInputs {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolPureLaws pops sops) {st : PqParty} (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {cmd : Cmd} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let entries := (initFsState (cliProcessInputs (pqInputs realPEParams st cmd extra coins stdin))).entries
    evalLoadSession sops.sessDec entries [] (bytesOfString (partyAddressName st.party.other)) 1#8 =
      some (st.session.map fun (x, g) => ([], some (.ofSession (pqSessionOf x g)))) := by
  intro entries
  have hget := (dirGetOpt_pqInputs (coins := coins) (stdin := stdin) hdom hextra_d hextra_f).2.2.2.2.1
  unfold evalLoadSession; rw [ext_dirGetOpt_nil]
  change (match StoresDefs.dirGetOpt entries StoresDefs.sessionsDirBytes [] _ with
    | none => none | some [] => some none | some bs => (sops.sessDec bs).map some) = _
  rw [hget]
  cases hs : st.session with
  | none => rfl
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
    cases hrec : encodeRecordUnderExtras (fun _ => x) g with
    | nil => exact absurd hrec (encodeRecordUnderExtras_ne_nil x g)
    | cons _ _ => dsimp only; rw [← hrec, hlaws.sessDec_record hR hsess]; rfl

theorem evalLoadSession_pqInputsFor {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolPureLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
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
  change (match StoresDefs.dirGetOpt entries StoresDefs.sessionsDirBytes [] _ with
    | none => none | some [] => some none | some bs => (sops.sessDec bs).map some) = _
  rw [hget]
  cases hs : st.session with
  | none => rfl
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
    cases hrec : encodeRecordUnderExtras (fun _ => x) g with
    | nil => exact absurd hrec (encodeRecordUnderExtras_ne_nil x g)
    | cons _ _ => dsimp only; rw [← hrec, hlaws.sessDec_record hR hsess]; rfl

/-! ## 2. Wire-Slice Bounds & Canonical `PreKeyMessageFields.bytes` ↔ `pksmParse` Round-Trip -/

theorem prostVarint_len_one {n : Nat} (hn : n < 128) :
    (CryptoGames.LibsignalSessionApi.Prost.varint n).length = 1 := by
  rw [prostVarint_eq_encodeVarint (by omega)]
  unfold encodeVarint encodeVarintAux
  have hlt : (BitVec.ofNat 64 n).toNat < 128 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn
  rw [ite_eq_left_iff.mpr fun h => absurd hlt h]; rfl

theorem prostKey_len_one {t w : Nat} (hw : 8 * t + w < 128) :
    (CryptoGames.LibsignalSessionApi.Prost.key t w).length = 1 :=
  prostVarint_len_one hw

private theorem mergeBytes_lt {wt : WireType} {bs v r : List (BitVec 8)}
    (h : mergeBytes wt bs = some (v, r)) : v.length < bs.length ∧ r.length ≤ bs.length := by
  unfold mergeBytes at h; split at h; · simp at h
  split at h; · simp at h
  rename_i len rest hv; split at h; · simp at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have := decodeVarint_length hv; simp only [List.length_take, List.length_drop]; omega

private theorem mergeUint32_le {wt : WireType} {bs r : List (BitVec 8)} {v : BitVec 32}
    (h : mergeUint32 wt bs = some (v, r)) : r.length ≤ bs.length := by
  unfold mergeUint32 at h; split at h; · simp at h
  split at h; · simp at h
  rename_i _ rest hv; simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact h.2 ▸ Nat.le_of_lt (decodeVarint_length hv)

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
    cases hk : decodeKey (b :: bs') with
    | none => simp [hk] at hd
    | some p =>
      obtain ⟨⟨tag, wt⟩, rest⟩ := p; simp only [hk] at hd
      have hrest := decodeKey_length hk
      cases hm : mergeField m0 tag wt rest with
      | none => simp [hm] at hd
      | some q =>
        obtain ⟨m', rest'⟩ := q; simp only [hm] at hd
        have hstep : ((∀ v, m'.ciphertext = some v → v.length ≤ n) ∧
            (∀ v, m'.pqRatchet = some v → v.length ≤ n)) ∧ rest'.length ≤ rest.length := by
          unfold mergeField at hm; split at hm <;> simp only [Option.map_eq_some_iff] at hm <;>
            rcases hm with ⟨p', hv, he⟩ <;> injection he with hm' hr' <;> subst hm' hr'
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
    cases hk : decodeKey (b :: bs') with
    | none => simp [hk] at hd
    | some p =>
      obtain ⟨⟨tag, wt⟩, rest⟩ := p; simp only [hk] at hd
      have hrest := decodeKey_length hk
      cases hm : mergeProtoField m0 tag wt rest with
      | none => simp [hm] at hd
      | some q =>
        obtain ⟨m', rest'⟩ := q; simp only [hm] at hd
        have hstep : ((∀ v, m'.message = some v → v.length < n) ∧
            (∀ v, m'.kyberCiphertext = some v → v.length < n)) ∧ rest'.length ≤ rest.length := by
          unfold mergeProtoField at hm; split at hm <;> simp only [Option.map_eq_some_iff] at hm <;>
            rcases hm with ⟨p', hv, he⟩ <;> injection he with hm' hr' <;> subst hm' hr'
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
    sm.serialized = body ∧ 9 ≤ sm.serialized.length ∧
    sm.ciphertext.length ≤ body.length ∧ sm.pqRatchet.length ≤ body.length := by
  unfold SignalMessage.tryFrom at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hmac : macLength = 8 := rfl
  split_ifs at h with hshort hv1 hv2
  cases hd : protoSignalCodec.decode ((body.take (body.length - macLength)).drop 1) with
  | none => rw [hd] at h; cases h
  | some p =>
    rw [hd] at h; dsimp only at h
    rcases hrk : p.ratchetKey with _ | rk; · rw [hrk] at h; cases h
    rw [hrk] at h; dsimp only at h
    rcases hpk : PublicKey.deserialize rk with _ | pk; · rw [hpk] at h; cases h
    rw [hpk] at h; dsimp only at h
    rcases hctr : p.counter with _ | ctr; · rw [hctr] at h; cases h
    rw [hctr] at h; dsimp only at h
    rcases hct : p.ciphertext with _ | ct; · rw [hct] at h; cases h
    rw [hct] at h; injection h with hsm; subst hsm
    have hslice_le : ((body.take (body.length - macLength)).drop 1).length ≤ body.length := by
      simp only [List.length_drop, List.length_take]; omega
    have ⟨hct_le, hpq_le⟩ := decodeLoop_signal_lengths _ body.length emptyProtoSignalMessage p _
      ⟨by simp [emptyProtoSignalMessage], by simp [emptyProtoSignalMessage]⟩ hslice_le hd
    dsimp only; refine ⟨rfl, by omega, hct_le ct hct, ?_⟩
    cases hpq : p.pqRatchet <;> [simp; exact hpq_le _ hpq]

theorem pksmParse_bounds {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (h : pksmParse body = some pm) :
    pm.serialized = body ∧
    (pm.messageVersion = 3#8 ∨ pm.messageVersion = 4#8) ∧
    (pm.messageVersion = 4#8 → ∃ kp, pm.kyberPayload = some kp) ∧
    9 ≤ pm.message.serialized.length ∧
    pm.message.serialized.length < body.length ∧
    pm.message.ciphertext.length < body.length ∧
    pm.message.pqRatchet.length < body.length ∧
    (∀ kp, pm.kyberPayload = some kp → kp.ciphertext.length < body.length) := by
  cases body with
  | nil => simp [pksmParse] at h
  | cons vb rest =>
    dsimp only [pksmParse] at h; split_ifs at h with hver
    cases hd : decodeProto rest with
    | none => rw [hd] at h; cases h
    | some m =>
      rw [hd] at h; dsimp only at h
      rcases hbk : m.baseKey with _ | bk; · rw [hbk] at h; cases h
      rcases hik : m.identityKey with _ | ik; · rw [hbk, hik] at h; cases h
      rcases hmsg : m.message with _ | msg; · rw [hbk, hik, hmsg] at h; cases h
      rcases hsid : m.signedPreKeyId with _ | sid; · rw [hbk, hik, hmsg, hsid] at h; cases h
      rw [hbk, hik, hmsg, hsid] at h; dsimp only at h
      split_ifs at h with hkyb
      rcases h1 : PublicKey.deserialize bk with _ | baseKey; · rw [h1] at h; cases h
      rcases h2 : PublicKey.deserialize ik with _ | idKey; · rw [h1, h2] at h; cases h
      rcases h3 : SignalMessage.tryFrom protoSignalCodec msg with _ | inner; · rw [h1, h2, h3] at h; cases h
      rw [h1, h2, h3] at h; injection h with hpm; subst hpm
      have hflt := decodeProtoLoop_pksm_lengths _ rest.length emptyProto m rest
        ⟨by simp [emptyProto], by simp [emptyProto]⟩ (Nat.le_refl _) hd
      have hmsg_lt : msg.length < (vb :: rest).length := Nat.lt_succ_of_lt (hflt.1 msg hmsg)
      obtain ⟨hser_in, h9, hct_le, hpq_le⟩ := signalMessage_tryFrom_bounds h3
      have hver34 : vb >>> 4 = 3#8 ∨ vb >>> 4 = 4#8 := by
        rw [show preKyberVersion = 3#8 from rfl, show currentVersion = 4#8 from rfl,
            not_or, BitVec.not_lt, BitVec.not_lt, BitVec.le_def, BitVec.le_def] at hver
        have h3n : (3#8 : BitVec 8).toNat = 3 := rfl
        have h4n : (4#8 : BitVec 8).toNat = 4 := rfl
        rcases (by omega : (vb >>> 4).toNat = 3 ∨ (vb >>> 4).toNat = 4) with h3' | h4'
        · exact .inl (BitVec.eq_of_toNat_eq (h3'.trans h3n.symm))
        · exact .inr (BitVec.eq_of_toNat_eq (h4'.trans h4n.symm))
      dsimp only
      refine ⟨rfl, hver34, ?_, h9, hser_in ▸ hmsg_lt, by omega, by omega, ?_⟩
      · intro hv4; rw [hv4] at hkyb
        simp only [kyberOk, show decide ((4#8 : BitVec 8) ≤ preKyberVersion) = false from rfl,
          Bool.and_false, Bool.or_false, Bool.and_eq_true, Option.isSome_iff_exists] at hkyb
        rcases hkyb with ⟨⟨kid, hkid⟩, ⟨kct, hkct⟩⟩; exact ⟨⟨kid, kct⟩, by simp [kyberPayloadOf, hkid, hkct]⟩
      · intro kp hkp
        cases hkid : m.kyberPreKeyId <;> cases hkct : m.kyberCiphertext <;> simp [kyberPayloadOf, hkid, hkct] at hkp
        subst hkp; exact Nat.lt_succ_of_lt (hflt.2 _ hkct)

private def PksmLoopsTo (m0 : ProtoPreKeySignalMessage) (bs : List (BitVec 8))
    (r : ProtoPreKeySignalMessage) : Prop :=
  ∀ n, bs.length ≤ n → decodeProtoLoop n m0 bs = some r

private theorem pksmLoopsTo_field {m0 m1 r : ProtoPreKeySignalMessage} (t : Nat) (wt : WireType)
    (h1 : 1 ≤ t) (h2 : t < 2 ^ 28) (body rest : List (BitVec 8))
    (hmerge : mergeProtoField m0 t wt (body ++ rest) = some (m1, rest))
    (h : PksmLoopsTo m1 rest r) : PksmLoopsTo m0 (encodeKey t wt ++ (body ++ rest)) r := by
  intro n hn
  cases hk_eq : encodeKey t wt with
  | nil => exact absurd hk_eq (encodeVarint_ne_nil _)
  | cons kb krest =>
    cases n with
    | zero => simp [hk_eq] at hn
    | succ fuel =>
      have hlen : rest.length ≤ fuel := by
        rw [hk_eq] at hn; simp only [List.cons_append, List.length_cons, List.length_append] at hn; omega
      rw [List.cons_append]; simp only [decodeProtoLoop]
      rw [← List.cons_append, ← hk_eq, decodeKey_encodeKey t wt (body ++ rest) h1 h2]
      dsimp only; rw [hmerge]; exact h fuel hlen

private theorem prostKey_u32_eq (t : Nat) (h : 8 * t < 2 ^ 64) (v : BitVec 32) :
    uint32Field t (some v) = encodeKey t .varint ++ encodeVarint (v.zeroExtend 64) := by
  dsimp only [uint32Field, CryptoGames.LibsignalSessionApi.Prost.key, encodeKey]
  rw [Nat.add_zero, prostVarint_eq_encodeVarint h, prostVarint_eq_encodeVarint (by have := v.isLt; omega),
      show WireType.varint.toNat = 0 from rfl, Nat.add_zero, Nat.mul_comm 8 t]
  congr 2; apply BitVec.eq_of_toNat_eq; simp

private theorem prostKey_bytes_eq (t : Nat) (h : 8 * t + 2 < 2 ^ 64) {b : List (BitVec 8)} (hb : b.length < 2 ^ 64) :
    bytesField t (some b) = encodeKey t .lengthDelimited ++ (encodeVarint (BitVec.ofNat 64 b.length) ++ b) := by
  dsimp only [bytesField, CryptoGames.LibsignalSessionApi.Prost.key, encodeKey]
  rw [prostVarint_eq_encodeVarint h, prostVarint_eq_encodeVarint hb,
      show WireType.lengthDelimited.toNat = 2 from rfl, Nat.mul_comm 8 t, List.append_assoc]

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
      prostKey_u32_eq 6 (by omega) m.spkId, prostKey_u32_eq 7 (by omega) m.kpkId,
      prostKey_bytes_eq 8 (by omega) (hkyb m.kyberCt)]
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
  let b5 := encodeVarint (m.regId.zeroExtend 64)
  let b6 := encodeVarint (m.spkId.zeroExtend 64)
  let b7 := encodeVarint (m.kpkId.zeroExtend 64)
  let b8 := encodeVarint (BitVec.ofNat 64 (kyberKey m.kyberCt).length) ++ kyberKey m.kyberCt
  have h8 : PksmLoopsTo m7 (encodeKey 8 .lengthDelimited ++ (b8 ++ [])) pm0 :=
    pksmLoopsTo_field (m0 := m7) (m1 := pm0) 8 .lengthDelimited (by decide) (by decide) b8 []
      (by dsimp only [b8, m7, m6, m5, m4, m3, m2, m1, emptyProto, pm0, mergeProtoField]; rw [List.append_assoc, mergeBytes_encode _ [] (hkyb m.kyberCt)]; rfl)
      (fun n _ => by cases n <;> rfl)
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
    rw [hm1] at h2; dsimp only [pm0] at h2 ⊢; rw [hopk] at h2
    simpa only [uint32Field, List.nil_append, List.append_assoc] using h2
  | some opk =>
    have hm1 : m1 = { emptyProto with preKeyId := some opk } := by dsimp [m1]; rw [hopk]
    rw [hm1] at h2; dsimp only [pm0] at h2 ⊢; rw [hopk] at h2
    rw [prostKey_u32_eq 1 (by omega) opk]; simp only [List.append_assoc]
    exact pksmLoopsTo_field (m0 := emptyProto) (m1 := { emptyProto with preKeyId := some opk }) 1 .varint
      (by decide) (by decide) (encodeVarint (opk.zeroExtend 64)) _ (by simp [mergeProtoField, mergeUint32_encode]) h2

theorem deserialize_djbKey (v : List.Vector (BitVec 8) 32) :
    PublicKey.deserialize (djbKey v) = .ok ⟨v⟩ := by
  unfold PublicKey.deserialize djbKey
  have hne : ¬ ((5#8 : BitVec 8) ≠ djbType) := by decide
  have h32 : 32 ≤ v.toList.length := by simp [List.Vector.toList_length]
  simp only [hne, ↓reduceIte, h32, ↓reduceDIte, Except.ok.injEq]
  congr 1; apply Subtype.ext; exact List.take_of_length_le (Nat.le_of_eq v.2)

theorem pksmParse_canonical_bytes (m : PreKeyMessageFields) (hin : m.inner.length < 2 ^ 64) :
    (∀ e, SignalMessage.tryFrom protoSignalCodec m.inner = .error e → pksmParse m.bytes = none) ∧
    (∀ inner, SignalMessage.tryFrom protoSignalCodec m.inner = .ok inner →
      ∃ pm, pksmParse m.bytes = some pm ∧ pkToE? pm = some m ∧ pm.message = inner ∧
        pm.serialized = m.bytes ∧ pm.messageVersion = 4#8 ∧
        pm.registrationId = m.regId ∧ pm.preKeyId = m.opkId ∧ pm.signedPreKeyId = m.spkId ∧
        pm.kyberPayload = some ⟨m.kpkId, kyberKey m.kyberCt⟩ ∧
        pm.baseKey = ⟨m.baseKey⟩ ∧ pm.identityKey = ⟨⟨m.idPub⟩⟩) := by
  have hd := decodeProto_canonical m hin
  have hv_ok : ¬ ((versionByte currentVersion >>> 4) < preKyberVersion ∨ currentVersion < (versionByte currentVersion >>> 4)) := by decide
  have hv4 : versionByte currentVersion >>> 4 = 4#8 := by decide
  have hkyb_ok : kyberOk (versionByte currentVersion >>> 4)
      { registrationId := some m.regId, preKeyId := m.opkId, signedPreKeyId := some m.spkId,
        kyberPreKeyId := some m.kpkId, kyberCiphertext := some (kyberKey m.kyberCt),
        baseKey := some (djbKey m.baseKey), identityKey := some (djbKey m.idPub), message := some m.inner } = true := rfl
  refine ⟨fun e he => ?_, fun inner hok => ?_⟩
  · dsimp only [PreKeyMessageFields.bytes, pksmParse]
    rw [ite_eq_right_iff.mpr fun h => absurd h hv_ok, hd]; dsimp only
    rw [ite_eq_left_iff.mpr fun h => absurd hkyb_ok h, deserialize_djbKey m.baseKey, deserialize_djbKey m.idPub, he]
  · refine ⟨{ messageVersion := versionByte currentVersion >>> 4, registrationId := m.regId, preKeyId := m.opkId,
              signedPreKeyId := m.spkId, kyberPayload := some ⟨m.kpkId, kyberKey m.kyberCt⟩,
              baseKey := ⟨m.baseKey⟩, identityKey := ⟨⟨m.idPub⟩⟩, message := inner, serialized := m.bytes },
            ?_, ?_, rfl, rfl, hv4, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [PreKeyMessageFields.bytes, pksmParse]
      rw [ite_eq_right_iff.mpr fun h => absurd h hv_ok, hd]; dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hkyb_ok h, deserialize_djbKey m.baseKey, deserialize_djbKey m.idPub, hok]; rfl
    · unfold pkToE? kyberKey pkVecTag?
      rw [hv4]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.Vector.toList_length, and_self, ↓reduceDIte, Option.some.injEq]
      rw [(signalMessage_tryFrom_bounds hok).1]; cases m; rfl

theorem sessMatchesPm_iff_pqSessionMatches (x : RecordExtras)
    (g : GhostState (List (BitVec 8))) {pm : PreKeySignalMessage} {m : PreKeyMessageFields}
    (hpk : pkToE? pm = some m) :
    SessMatchesPm (pqSessionOf x g) pm ↔ PqSessionMatches x g m := by
  unfold pkToE? at hpk; split_ifs at hpk with hv4
  have hmv : pm.messageVersion = 4#8 := Classical.not_not.mp hv4
  rcases hkp : pm.kyberPayload with _ | kp; · rw [hkp] at hpk; cases hpk
  rw [hkp] at hpk; dsimp only at hpk
  rcases hct : pkVecTag? 8#8 1568 kp.ciphertext with _ | ct; · rw [hct] at hpk; cases hpk
  rw [hct] at hpk; injection hpk with hm_eq; subst hm_eq
  unfold SessMatchesPm pqSessionOf PqSessionMatches SessionState.version; dsimp only
  rw [hmv, show (4#8 : BitVec 8).zeroExtend 32 = 4#32 from rfl,
      show pm.baseKey.serialize = djbKey pm.baseKey.bytes from rfl]
  exact ⟨fun ⟨hv, habk⟩ => ⟨habk, by split_ifs at hv <;> [cases hv; exact hv]⟩,
    fun ⟨habk, hsv⟩ => by rw [hsv]; exact ⟨rfl, habk⟩⟩

theorem canonical_bytes_length_le (m : PreKeyMessageFields) (hin : m.inner.length + 2048 < 2 ^ 32) :
    m.bytes.length < 2 ^ 32 := by
  have hp2 : (2 ^ 32 : Nat) = 4294967296 := rfl
  have hdjb (t : Nat) (ht : 8 * t + 2 < 128) (v : List.Vector (BitVec 8) 32) :
      (bytesField t (some (djbKey v))).length ≤ 53 := by
    unfold bytesField
    rw [List.length_append, List.length_append, prostKey_len_one ht,
        show (djbKey v).length = 33 by simp [djbKey], prostVarint_len_one (by omega)]; omega
  have hu32 (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
      (uint32Field t o).length ≤ 11 := by
    cases o with | none => simp [uint32Field] | some v =>
      unfold uint32Field
      rw [List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
      have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat); unfold encodeVarint; omega
  have h1 := hu32 1 (by omega) m.opkId
  have h2 := hdjb 2 (by omega) m.baseKey
  have h3 := hdjb 3 (by omega) m.idPub
  have h4 : (bytesField 4 (some m.inner)).length ≤ m.inner.length + 11 := by
    unfold bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by omega)]
    have := varintAux_len_le 10 (BitVec.ofNat 64 m.inner.length); unfold encodeVarint; omega
  have h5 := hu32 5 (by omega) (some m.regId)
  have h6 := hu32 6 (by omega) (some m.spkId)
  have h7 := hu32 7 (by omega) (some m.kpkId)
  have h8 : (bytesField 8 (some (kyberKey m.kyberCt))).length ≤ 1580 := by
    unfold bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega),
        show (kyberKey m.kyberCt).length = 1569 by rw [kyberKey, List.length_cons, List.Vector.toList_length],
        prostVarint_eq_encodeVarint (by decide), show (encodeVarint (BitVec.ofNat 64 1569)).length = 2 from rfl]
    omega
  unfold PreKeyMessageFields.bytes ProtoPreKeySignalMessage.encode; dsimp only
  rw [List.length_cons]; repeat rw [List.length_append]
  omega

/-! ## 3. `Mut` Helpers, `evalDhRatchetStep_eq`, & SPQR V1 Send Totality -/

theorem mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  cases h : m s with | mk r s' =>
    cases r <;> (simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind,
      ExceptT.bindCont, StateT.run, ExceptT.run]; try rfl)

theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl

theorem mut_exec_onRatchet {PQ α : Type} (m : Mut RatchetState α) (tr : TripleRatchet PQ) :
    Mut.exec (TripleRatchet.onRatchet m) tr =
      let p := Mut.exec m tr.ratchet; (p.1, { tr with ratchet := p.2 }) := by
  unfold TripleRatchet.onRatchet zoom; rw [mut_exec_bind]
  have hg : Mut.exec (get : Mut (TripleRatchet PQ) _) tr = (.ok tr, tr) := rfl
  rw [hg]; dsimp only; rcases hm : Mut.exec m tr.ratchet with ⟨_ | a, rs'⟩ <;> rfl

private theorem dite_true {α : Sort _} {P : Prop} [inst : Decidable P] (h : P) (t : P → α) (e : ¬ P → α) :
    (if hp : P then t hp else e hp) = t h := by
  cases inst with | isFalse hn => exact absurd h hn | isTrue _ => rfl

theorem evalDhRatchetStep_eq {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolPureLaws pops sops) (rs : RatchetState) (theirEk : PublicKey)
    (rc : BitVec 256) :
    HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk (keyToBytes32 rc) =
      (Mut.exec (RatchetState.dhRatchetStep realCrypto theirEk rc) rs).1.toOption.map
        (fun ck => ((Mut.exec (RatchetState.dhRatchetStep realCrypto theirEk rc) rs).2, ck)) ∧
    RatchetDefs.evalDhRatchetStep pops rs theirEk (keyToBytes32 rc) =
      HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk (keyToBytes32 rc) := by
  refine ⟨?_, rfl⟩
  unfold HandshakeTryDecrypt0.evalDhRatchetStep RatchetState.dhRatchetStep
  rw [mut_exec_bind]; have hg : Mut.exec (get : Mut RatchetState _) rs = (.ok rs, rs) := rfl
  rw [hg]; dsimp only
  cases hsc : rs.senderChain with
  | none => rfl
  | some oldSc =>
    dsimp only; rw [mut_exec_bind]
    have htk : Mut.exec RatchetState.takeRootKey rs = (.ok rs.rootKey, { rs with rootKey := 0 }) := rfl
    rw [htk]; dsimp only; rw [hlaws.createChainEval_eq, mut_exec_bind, mut_exec_liftE]
    cases hcc1 : rootCreateChain realCrypto rs.rootKey theirEk oldSc.ratchetKey.privateKey with
    | error _ => rfl
    | ok pair1 =>
      rcases pair1 with ⟨rk1, recvCk⟩; dsimp only [Except.map]
      have hlen32 : (keyToBytes32 rc).length = 32 := by simp [keyToBytes32]
      have h32 : ((keyToBytes32 rc).take 32).length = 32 := by simp [hlen32]
      rw [dite_true h32]
      have hvec : (⟨(keyToBytes32 rc).take 32, h32⟩ : List.Vector (BitVec 8) 32) = keyToBytesVec32 rc := by
        apply Subtype.ext; simp [keyToBytesVec32, List.take_of_length_le (Nat.le_of_eq hlen32)]
      have hkp : (⟨⟨⟨x25519Pubkey (clampScalar ⟨(keyToBytes32 rc).take 32, h32⟩).toList,
          HandshakeTryDecrypt0.hs_x25519Pubkey_len _⟩⟩, ⟨clampScalar ⟨(keyToBytes32 rc).take 32, h32⟩⟩⟩ : KeyPair) =
          KeyPair.generate realCrypto rc := by
        unfold KeyPair.generate realCrypto x25519PubFromSecretRef; dsimp only; rw [hvec]
      have hpriv : (⟨clampScalar ⟨(keyToBytes32 rc).take 32, h32⟩⟩ : PrivateKey) =
          (KeyPair.generate realCrypto rc).privateKey := by rw [← hkp]
      rw [hlaws.createChainEval_eq, mut_exec_bind, mut_exec_liftE]
      conv_lhs => rw [hkp]; rw [hpriv]
      cases rootCreateChain realCrypto rk1 theirEk (KeyPair.generate realCrypto rc).privateKey with
      | error _ => rfl
      | ok pair2 =>
        rcases pair2 with ⟨rk2, sendCk⟩; dsimp only [Except.map]
        rw [bytesToKey32_keyToBytes32, mut_exec_bind]
        change some _ = (Except.toOption (.ok recvCk)).map _
        dsimp only [Except.toOption, Option.map]; congr 2
        cases rs; dsimp only [RatchetState.evictReceiverChains, show maxReceiverChains = 5 from rfl]
        congr 1; by_cases hi : oldSc.chainKey.index = 0#32 <;> simp [hi]

theorem decodeIdentityKey_serialize (ik : IdentityKey) :
    decodeIdentityKey ik.serialize = .ok ik := by
  cases ik with | mk pk => cases pk with | mk v =>
    exact congrArg (Except.map IdentityKey.mk) (deserialize_djbKey v)

private theorem braid_send_ok (F : ShaCompress) (K : MlKem) (hK : Encaps1Total K)
    (st : St F) (tape : Bytes) (hbok : BOk st) (htape : 64 ≤ tape.length) :
    ∃ v tape', st.send K tape = .ok (v, tape') := by
  have hnc_ok {len : Nat} {e} (hwf : EncWF len e) (hle : len ≤ 2 ^ 20) :
      ∃ e' c, spqrPolyApi.next_chunk e = .ok (e', c) :=
    let ⟨e', c, hnc, _⟩ := st_encNext len e hwf hle; ⟨e', c, by simp [spqrPolyApi, hnc, Except.mapError]⟩
  have hexp_ok (site : String) {msg : Bytes} (hev : msg.length % 2 = 0) (hle : msg.length ≤ 2 ^ 20) :
      ∃ e, expectEncodeBytes spqrPolyApi site msg = .ok e ∧ EncWF msg.length e :=
    let ⟨e, henc, hwf⟩ := st_encNew msg hev hle
    ⟨e, by simp [expectEncodeBytes, spqrPolyApi, henc, Except.mapError, Bind.bind, Except.bind,
      liftM, monadLift, MonadLift.monadLift, liftSpqrPanic], hwf⟩
  cases st with
  | ekSentCt1Received _ | noHeaderReceived _ | ct1Acknowledged _ => exact ⟨_, _, rfl⟩
  | keysSampled _ =>
    obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | headerSent _ =>
    obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2.1 (by decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.send_ek_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct1Received _ =>
    obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.send_ek_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct1Sampled _ =>
    obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2.1 (by decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.send_ct1_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ekReceivedCt1Sampled _ =>
    obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct2Sampled _ =>
    obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2 (by decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.send_ct2_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | keysUnsampled s =>
    have htake64 : (tape.take KEY_GENERATION_SEED_SIZE).length = KEY_GENERATION_SEED_SIZE := by simp [KEY_GENERATION_SEED_SIZE]; omega
    let seed : List.Vector (BitVec 8) KEY_GENERATION_SEED_SIZE := ⟨tape.take KEY_GENERATION_SEED_SIZE, htake64⟩
    let ktr := K.fromSeed seed
    have hgen : generate K tape =
        .ok ({ ek := ktr.2.1.toList, dk := ktr.2.2.toList, hdr := ktr.1.toList }, tape.drop KEY_GENERATION_SEED_SIZE) := by
      simp [generate, bytesToVector?, htake64, seed, ktr]
    have hhdr64 : ktr.1.toList.length = 64 := ktr.1.2
    have hmac : (spqrAuthApi F).mac_hdr s.uc.auth s.uc.epoch ktr.1.toList =
        .ok (Authenticator.macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList) :=
      Authenticator.macHdr_of_lt F s.uc.auth s.uc.epoch ktr.1.toList (by have := hbok.2; omega) (by
        rw [List.length_append, List.length_append, show Authenticator.hdrLabel.length = 33 by decide,
            show (toBEBytes 8 s.uc.epoch).length = 8 by simp [toBEBytes], hhdr64]; decide)
    have hmac_len : (Authenticator.macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList).length = 32 :=
      Authenticator.length_macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList
    have hfull_len : (ktr.1.toList ++ Authenticator.macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList).length = 96 := by
      rw [List.length_append, hhdr64, hmac_len]
    obtain ⟨e0, henc, hwf0⟩ := hexp_ok "v1/chunked/send_ek.rs:63" (by rw [hfull_len]) (by rw [hfull_len]; decide)
    obtain ⟨_, _, hnc⟩ := hnc_ok hwf0 (by rw [hfull_len]; decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header]
    rw [hgen]; dsimp only [Bind.bind, Except.bind]; rw [hmac]
    dsimp only [Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic]
    rw [henc]; dsimp only [Bind.bind, Except.bind]; rw [hnc]; exact ⟨_, _, rfl⟩
  | headerReceived s =>
    have htake32 : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE := by simp [SHARED_SECRET_SIZE]; omega
    let rand : List.Vector (BitVec 8) SHARED_SECRET_SIZE := ⟨tape.take SHARED_SECRET_SIZE, htake32⟩
    obtain ⟨⟨ct1V, esV, ssV⟩, henc1⟩ := Option.isSome_iff_exists.mp (hK s.uc.hdr rand hbok.2.1)
    have hencaps : encaps1 K s.uc.hdr tape =
        .ok ((ct1V.toList, esV.toList, ssV.toList), tape.drop SHARED_SECRET_SIZE) := by
      simp [encaps1, bytesToVector?, htake32, rand, henc1]
    have hhkdf : (spqrAuthApi F).hkdf_to_vec (List.replicate 32 0#8) ssV.toList
        (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) 32 =
        .ok (hkdfToVecUnchecked F (List.replicate 32 0#8) ssV.toList (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) 32) :=
      hkdfToVec_of_le F (List.replicate 32 0#8) ssV.toList (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) (okmLen := 32) (by decide)
    obtain ⟨e0, henc, hwf0⟩ := hexp_ok "v1/chunked/send_ct.rs:131" (msg := ct1V.toList)
      (by rw [List.Vector.toList_length]) (by rw [List.Vector.toList_length]; decide)
    obtain ⟨_, _, hnc⟩ := hnc_ok hwf0 (by rw [List.Vector.toList_length]; decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1]
    rw [hencaps]; dsimp only [Bind.bind, Except.bind]; rw [hhkdf]
    dsimp only [Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic, spqrAuthApi]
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
  let secret' : Nat → Bytes := match key with
    | none => w.secret | some es => Function.update w.secret (chainCur w.st + 1) es.secret
  have hok' : ChainOk F w.authKey w.dir secret' w.sendCtr w.recvSet w.chE :=
    chainOk_congr F w.authKey w.dir w.secret secret' w.sendCtr w.recvSet w.chE hw.htop.hok
      (fun e _ he => by have := hw.htop.hcur; cases key with | none => rfl | some _ => exact Function.update_of_ne (by omega) _ _)
  have hsec : ∀ es, key = some es → es.secret = secret' es.epoch.toNat := by
    intro es hk; subst hk
    obtain ⟨hes_ep, -⟩ := chainCur_send_key F K w.st st' tape tape' m es hep_pos hsendB
    change es.secret = Function.update w.secret (chainCur w.st + 1) es.secret es.epoch.toNat
    rw [hes_ep, Function.update_self]
  obtain ⟨chain1, hadd, hok1, _, hsend1, hle1⟩ :=
    tsnd_send_addEpoch F K w.authKey w.dir secret' w.st st' w.sendCtr w.recvSet
      w.chE hok' hw.htop.hcur hep_pos tape tape' m key hsendB hsec
  have he_ne0 : (m.epoch == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h0; have : m.epoch.toNat = 0 := congrArg BitVec.toNat h0; rw [hm_ep] at this; omega
  have hebv_nat : (m.epoch - 1#64).toNat = w.st.epoch.toNat - 1 := by
    rw [hm_ep, BitVec.toNat_sub_of_le]
    · rfl
    · show 1 ≤ w.st.epoch.toNat; exact hep_pos
  by_cases hctr_lt : w.sendCtr (w.st.epoch.toNat - 1) + 1 < 2 ^ 32
  · have hpt' : PartyTop F K w.authKey w.dir secret' w.st w.sendEp w.sendCtr w.recvSet bytes :=
      ⟨w.vn?, w.ch?, w.chE, { hw.htop with hok := hok' }⟩
    obtain ⟨_, hsendTop, _⟩ := top_send F K w.authKey w.dir secret'
      w.st st' w.sendEp w.sendCtr w.recvSet bytes hpt' hsize hcodec tape tape' m key hsendB hsec hctr_lt
    rw [hsendTop]; rfl
  · exfalso
    have herr := sendKey_err_of_ge F w.authKey w.dir secret' w.sendCtr w.recvSet chain1 hok1
      (m.epoch - 1#64) (by rw [hsend1, hw.htop.hsendEp, hebv_nat]; have := hw.htop.hsendLe; omega)
      (by rw [hebv_nat]; exact (epoch_sub_one_le_chainCur w.st).trans hle1) (by rw [hebv_nat]; exact hctr_lt)
    have hafter := sendAfterStates_err_of_sendKey_err F K w.authKey w.dir secret'
      w.st st' w.sendCtr w.recvSet w.vn? w.ch? w.chE chain1 hw.htop.hch hok' m key hadd he_ne0 herr
    unfold sendPanicsPureB at hnp; rw [hw.htop.hbytes, htop, hafter] at hnp; cases hnp

theorem reachPq_spqr_send_some_or_panic {me : LocalIdentity} {x : RecordExtras}
    {g₀ : GhostState (List (BitVec 8))} (hR : ReachablePqxdhSession realPEParams me x g₀)
    {tape : List (BitVec 8)} (h64 : 64 ≤ tape.length)
    (hnp : (pqxdhSpqrSession realPEParams).sendPanics g₀.session.pqRatchetState tape = false) :
    ((pqxdhSpqrSession realPEParams).send g₀.session.pqRatchetState tape).isSome = true := by
  obtain ⟨w, hw⟩ := reachPq_topStateTight hR
  exact spqr_send_some_of_tightW realCrypto.F realPqxdhPrims.K mlkem768Incremental_encaps1Total hw h64 hnp

theorem reachPqFor_spqr_send_some_or_panic {aA aB : Address} {me : LocalIdentity} {x : RecordExtras}
    {g₀ : GhostState (List (BitVec 8))} (hR : ReachablePqxdhSessionFor realPEParams aA aB me x g₀)
    {tape : List (BitVec 8)} (h64 : 64 ≤ tape.length)
    (hnp : (pqxdhSpqrSession realPEParams).sendPanics g₀.session.pqRatchetState tape = false) :
    ((pqxdhSpqrSession realPEParams).send g₀.session.pqRatchetState tape).isSome = true := by
  obtain ⟨w, hw⟩ := reachPqFor_topStateTight hR
  exact spqr_send_some_of_tightW realCrypto.F realPqxdhPrims.K mlkem768Incremental_encaps1Total hw h64 hnp

end LibsignalBinary.Proofs.Cli.MainBridge5
