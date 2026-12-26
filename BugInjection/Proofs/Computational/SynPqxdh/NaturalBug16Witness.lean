/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.Tier1b.Bug01Witness
public import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
public import BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk
public import BugInjection.Proofs.Computational.SynPqxdh.Sha256Fast
public import BugInjection.Proofs.Computational.SynPqxdh.Aes256Fast
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Defs
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# Image-Free Computational Witness for `Natural/Bug16` (`natural-16-spqr-message-key-salt-omitted`)

Constructs a concrete post-`init` initiator state `synStA1` (built directly from `CommonWitness`
with certified `synSecretsCleanLit` and `synDh3Lit`) and reuses `Tier1b.Bug01Witness.bug01SendSeed`,
proving:
1. `pqxdhSpqr_send_firstSalt`: any succeeding first `spqr::send` from `init .a2b pqr0` yields
   `salt1 = spqrFirstSalt W.C.F pqr0`.
2. `firstMessageBody_eq_imp_ciphertext_eq`: wire-format list cancellation reducing equality of two
   `firstMessageBody` payloads with matching 16-byte ciphertexts and identical header fields to
   equality of their AES-256-CBC ciphertexts.
3. `natBug16_ct_ne_clean`: certifies via `Sha256Fast` + `rfl_kernel` that omitting `salt1` in
   `MessageKeyGenerator::generate_keys` yields a strictly different 16-byte ciphertext.
4. `natBug16_send_exec_of_ops`: proves `cliExecPre` and `cliExecEval ≠ pqxdhExpectedOutcome` for
   any `CliStoresSpqrOps` whose `otrEncryptEval` matches `natBug16OtrEncryptPure` (`natBug16MkgGen`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.HMAC (keyToBytes32 toBEBytes)
open CryptoGames.HKDF (Salt bytesToKey32 hkdf)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Ref x25519PubFromSecretRef)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair Mut OutgoingTripleRatchet PublicKey
  SessionState ShaCompress SignalMessage SignalProtocolError aesCbcEncrypt currentVersion
  initializeInitiatorSession rootCreateChain
)
open CryptoVerification.LibsignalProtoCodec (encode encodeBytesField protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives
  djbKey firstMessageBody initiateInput initiateKemCoins initiateState
  initiatorRecordExtras keyPairOf modelPrims ofU8 pqxdhSpqrSession serializedPartyAddresses
  toU8 u8Vec vecU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain cliProcessInputs fileCapBytes
  partyAddress pqSendInputs pqSendModel pqxdhExpectedOutcome realCrypto realPEParams
  realPqxdhPrims
)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_firstMessage_send_recv spqrPq_sendPanics_false_of_send_some
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_length_le topStateTight_send
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhDeriveKeys pqxdhDeriveKeys_eq_modelPrims pqxdhInfoBytes hkdfExpand_96_length
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetEncDom ratchetEncEval ratchetEncFinish
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cmSerializedLen encodeSendWire)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  reachPqFor_session_clone_bounds sessionDataBounded_of_parts
  sessionDataParts_applyOtrProto sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  prostKey_len_one prostVarint_eq_encodeVarint prostVarint_len_one
  sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64 storesEval_pqInputsFor
  varintAux_len_le
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdToCallVal
  concreteHrmModelOps defaultHrmModelOps reachPqFor_senderChainClamped
  sessDeserBounded_pqInputsFor signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty
  pqSendInputsFor pqSendInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.Tier1b.Bug01Witness (
  bug01Plaintext bug01SendSeed bug01_spqr_send_terminates
)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synMeA synMeB synSpkPriv synEkAPriv synKB synTInit synX synBundleB
  synBundleB_signaturesVerify synKyberPkVec synKyberE0Vec synKyberCt0Vec synKyberSs0Vec
  synKyber_encaps_eq synDh1Lit synDh2Lit synDh3Lit synDh1_eq synDh2_eq synDh3_eq
  synSecretsCleanLit synTInit_ekASk synTInit_kemCoins synTInit_coinsA
)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk (
  spqrFirstMsgKey spqrFirstMsgKey_length spqrFirstSalt
)
open BugInjection.Proofs.Computational.SynPqxdh.Sha256Fast (
  hkdfBlocksLoop hkdfFast hkdfFast_eq hmacWithFast hmacWithFast_eq
  withForcedBytes withForcedBytes_eq withForcedBV128 withForcedBV128_eq
  withForcedBV256 withForcedBV256_eq
)
open BugInjection.Proofs.Computational.SynPqxdh.Aes256Fast (aes256EncFast aes256EncFast_eq)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Defs (natBug16MkgGen)

/-! ## 1. First `spqr::send` Salt Extraction (`pqxdhSpqr_send_firstSalt`) -/

private theorem synDh1_ne_zero : (synDh1Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh2_ne_zero : (synDh2Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh3_ne_zero : (synDh3Lit == List.replicate 32 0#8) = false := by rfl_kernel

private def initPbA (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    versionNegotiation := some {
      authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    chain := none }

private theorem isEmpty_false_32 {bs : Bytes} (h : bs.length = 32) : bs.isEmpty = false := by
  cases bs with | nil => contradiction | cons _ _ => rfl

private theorem encodeBytesField_32 {tag : BitVec 32} {bs : Bytes} (h : bs.length = 32) :
    Proto.encodeBytesField tag bs =
      Proto.encodeKey tag .lengthDelimited ++ [0x20#8] ++ bs := by
  simp only [Proto.encodeBytesField, isEmpty_false_32 h, Bool.false_eq_true, ↓reduceIte,
    Proto.encodeBytesUncond, h]
  rfl

private theorem takeExact_append :
    ∀ (xs ys : Bytes), Proto.takeExact xs.length (xs ++ ys) = .ok (xs, ys)
  | [], _ => rfl
  | _ :: xs, ys => by
    simp [Proto.takeExact, takeExact_append xs ys, Bind.bind, Except.bind]

private theorem mergeBytes_32 {bs : Bytes} (h : bs.length = 32) (after : Bytes) :
    Proto.mergeBytes .lengthDelimited (0x20#8 :: (bs ++ after)) = .ok (bs, after) := by
  unfold Proto.mergeBytes Proto.checkWireType
  have hvar : Proto.decodeVarint (0x20#8 :: (bs ++ after)) = .ok (0x20#64, bs ++ after) := rfl
  rw [hvar]; dsimp only [Bind.bind, Except.bind]
  rw [show (0x20#64 : BitVec 64).toNat = bs.length from h.symm]
  exact takeExact_append bs after

private theorem decodeVarint_lt128 (b : BitVec 8) (rest : Bytes) (hb : b < 0x80#8) :
    Proto.decodeVarint (b :: rest) = .ok (b.zeroExtend 64, rest) := by
  have hacc : (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0)) = b.zeroExtend 64 := by
    revert b hb; decide
  change (if b < 0x80#8 then
      Except.ok (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0), rest) else _) = _
  simp only [hb, ↓reduceIte, hacc]

private theorem toNat_zext64_8 (b : BitVec 8) : (b.zeroExtend 64).toNat = b.toNat := by
  revert b; decide

private theorem mergeMsg_lt128 {M : Type}
    (mf : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (m m' : M) (b : BitVec 8) (sub after : Bytes) (d d' : Nat) (hd : d = d' + 1)
    (hb : b < 0x80#8) (hlen : sub.length = b.toNat)
    (hloop : Proto.mergeFieldsLoop mf b.toNat m sub d' = .ok m') :
    Proto.mergeMessage mf .lengthDelimited m (b :: (sub ++ after)) d = .ok (m', after) := by
  subst hd; unfold Proto.mergeMessage Proto.checkWireType
  have hwt : (Proto.WireType.lengthDelimited != Proto.WireType.lengthDelimited) = false := rfl
  simp only [hwt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [decodeVarint_lt128 b (sub ++ after) hb]; dsimp only
  rw [(toNat_zext64_8 b).trans hlen.symm, takeExact_append sub after]; dsimp only
  rw [hlen, hloop]

private theorem decode_encode_auth {rk mk : Bytes} (hrk : rk.length = 32) (hmk : mk.length = 32) :
    let raw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
    ProtoAuthenticator.encodeRaw { rootKey := rk, macKey := mk } = raw ∧
      raw.length = 68 ∧
      Proto.mergeFieldsLoop ProtoAuthenticator.mergeField 68 default raw 96 =
        .ok { rootKey := rk, macKey := mk } := by
  intro raw; refine ⟨?_, by simp [raw, hrk, hmk], ?_⟩
  · have hk1 : Proto.encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
    have hk2 : Proto.encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
    simp [ProtoAuthenticator.encodeRaw, encodeBytesField_32 hrk, encodeBytesField_32 hmk,
      hk1, hk2, raw]
  · dsimp only [raw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey (0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hrk]
    unfold Proto.mergeFieldsLoop
    have hk2 : Proto.decodeKey (0x12#8 :: 0x20#8 :: mk) =
        .ok ((2#32, .lengthDelimited), 0x20#8 :: (mk ++ [])) := by simp [List.append_nil]; rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte,
      mergeBytes_32 hmk]; rfl

private theorem decode_encode_vnA {ak : Bytes} (hak : ak.length = 32) :
    let vn : VersionNegotiationPB :=
      { authKey := ak, direction := 0#32, minVersion := 1#32,
        chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    let raw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])
    VersionNegotiationPB.encodeRaw vn = raw ∧
      raw.length = 38 ∧
      Proto.mergeFieldsLoop VersionNegotiationPB.mergeField 38 default raw 99 = .ok vn := by
  intro vn raw; refine ⟨?_, by simp [raw, hak], ?_⟩
  · have hk1 : Proto.encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
    have hdir : Proto.encodeInt32Field 2#32 0#32 = [] := rfl
    have htail : Proto.encodeInt32Field 3#32 1#32 ++
        Proto.encodeOptMessage CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw 4#32
          (some { maxJump := 0#32, maxOooKeys := 0#32 }) = [0x18#8, 0x01#8, 0x22#8, 0x00#8] := rfl
    simp [VersionNegotiationPB.encodeRaw, encodeBytesField_32 hak, hk1, hdir, htail, vn, raw]
  · dsimp only [raw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey (0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) =
        .ok ((1#32, .lengthDelimited),
          0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hak]
    rfl

private theorem decodeState_encodeState_initPbA (F : ShaCompress) (K : MlKem)
    (ak rk mk : Bytes) (hak : ak.length = 32) (hrk : rk.length = 32) (hmk : mk.length = 32) :
    decodeState (spqrDeps F K) ((spqrDeps F K).encodeState (initPbA ak rk mk)) =
      .ok (initPbA ak rk mk) := by
  obtain ⟨hAuthEnc, hAuthLen, hAuthLoop⟩ := decode_encode_auth hrk hmk
  obtain ⟨hVnEnc, hVnLen, hVnLoop⟩ := decode_encode_vnA hak
  let authRaw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
  let ucRaw := 0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])
  have hUcEnc : V1State.Unchunked.KeysUnsampled.encodeRaw
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } = ucRaw := by
    simp [V1State.Unchunked.KeysUnsampled.encodeRaw, Proto.encodeOptMessage,
      Proto.encodeMessage, hAuthEnc, hAuthLen, ucRaw, authRaw]; rfl
  have hUcLen : ucRaw.length = 72 := by simp [ucRaw, authRaw, hrk, hmk]
  have hUcLoop : Proto.mergeFieldsLoop V1State.Unchunked.KeysUnsampled.mergeField
      72 default ucRaw 97 = .ok { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } := by
    dsimp only [ucRaw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey (0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((1#32, .varint), 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    have hm1 : V1State.Unchunked.KeysUnsampled.mergeField default 1#32 .varint
        (0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) 97 =
        .ok ({ epoch := 1#64, auth := none }, 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind]; rw [hm1]; dsimp only [Bind.bind, Except.bind]
    unfold Proto.mergeFieldsLoop
    have hk2 : Proto.decodeKey (0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((2#32, .lengthDelimited), 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Unchunked.KeysUnsampled.mergeField,
      Proto.mergeOptMessage, Option.getD]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 ProtoAuthenticator.mergeField default { rootKey := rk, macKey := mk }
      0x44#8 authRaw [] 97 96 rfl (by decide) hAuthLen hAuthLoop]; rfl
  let chkRaw := 0x0a#8 :: 0x48#8 :: (ucRaw ++ [])
  have hChkEnc : V1State.Chunked.KeysUnsampled.encodeRaw
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } = chkRaw := by
    simp [V1State.Chunked.KeysUnsampled.encodeRaw, Proto.encodeOptMessage,
      Proto.encodeMessage, hUcEnc, hUcLen, chkRaw]; rfl
  have hChkLen : chkRaw.length = 74 := by simp [chkRaw, hUcLen]
  have hChkLoop : Proto.mergeFieldsLoop V1State.Chunked.KeysUnsampled.mergeField
      74 default chkRaw 98 =
      .ok { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } := by
    dsimp only [chkRaw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey (0x0a#8 :: 0x48#8 :: (ucRaw ++ [])) =
        .ok ((1#32, .lengthDelimited), 0x48#8 :: (ucRaw ++ [])) := rfl
    have hdu : (default : V1State.Chunked.KeysUnsampled).uc = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.KeysUnsampled.mergeField,
      Proto.mergeOptMessage, Option.getD]
    simp only [hdu, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Unchunked.KeysUnsampled.mergeField default
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } 0x48#8 ucRaw []
      98 97 rfl (by decide) hUcLen hUcLoop]; rfl
  let v1Raw := 0x0a#8 :: 0x4a#8 :: (chkRaw ++ [])
  have hV1Enc : V1State.encodeRaw
      { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } =
      v1Raw := by
    simp [V1State.encodeRaw, V1State.InnerState.encode, Proto.encodeMessage,
      hChkEnc, hChkLen, v1Raw]; rfl
  have hV1Len : v1Raw.length = 76 := by simp [v1Raw, hChkLen]
  have hV1Loop : Proto.mergeFieldsLoop V1State.mergeField 76 default v1Raw 99 =
      .ok { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } := by
    dsimp only [v1Raw]; unfold Proto.mergeFieldsLoop
    have hk1 : Proto.decodeKey (0x0a#8 :: 0x4a#8 :: (chkRaw ++ [])) =
        .ok ((1#32, .lengthDelimited), 0x4a#8 :: (chkRaw ++ [])) := rfl
    have hdi : (default : V1State).innerState = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.mergeField, V1State.InnerState.merge]
    simp only [hdi, show ((1#32 : BitVec 32) ≥ 1#32 && (1#32 : BitVec 32) ≤ 11#32) = true from rfl,
      show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Chunked.KeysUnsampled.mergeField default
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }
      0x4a#8 chkRaw [] 99 98 rfl (by decide) hChkLen hChkLoop]; rfl
  let vnRaw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])
  let topRaw := 0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))
  have hTopEnc : (spqrDeps F K).encodeState (initPbA ak rk mk) = topRaw := by
    simp [spqrDeps, pbToPqRatchetState, initPbA, Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, Proto.encodeOptMessage, PqRatchetState.Inner.encode,
      Proto.encodeMessage, hVnEnc, hVnLen, hV1Enc, hV1Len, topRaw, vnRaw]; rfl
  have hTopLen : topRaw.length = 118 := by simp [topRaw, vnRaw, hak, hV1Len]
  rw [hTopEnc]
  dsimp only [decodeState, spqrDeps, Proto.decodeState, PqRatchetState.decode,
    Proto.decodeTopLevelMessage, Proto.mergeTopLevelMessage, Proto.RECURSION_LIMIT]
  rw [show topRaw.isEmpty = false from rfl, hTopLen]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [topRaw]; unfold Proto.mergeFieldsLoop
  have hk1 : Proto.decodeKey
      (0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))) =
      .ok ((1#32, .lengthDelimited), 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))) := rfl
  have hdv : (default : PqRatchetState).versionNegotiation = none := rfl
  have hdi : (default : PqRatchetState).inner = none := rfl
  rw [hk1]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    Proto.mergeOptMessage, Option.getD]
  simp only [hdv, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
  rw [mergeMsg_lt128 VersionNegotiationPB.mergeField default
    { authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    0x26#8 vnRaw (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])) 100 99 rfl (by decide) hVnLen hVnLoop]
  dsimp only; unfold Proto.mergeFieldsLoop
  have hk2 : Proto.decodeKey (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])) =
      .ok ((3#32, .lengthDelimited), 0x4c#8 :: (v1Raw ++ [])) := rfl
  rw [hk2]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    PqRatchetState.Inner.merge]
  simp only [hdi, show (3#32 == (1#32 : BitVec 32)) = false from rfl,
    show (3#32 == (2#32 : BitVec 32)) = false from rfl,
    show (3#32 == (3#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [mergeMsg_lt128 V1State.mergeField default
    { innerState := some (.keysUnsampled
        { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    0x4c#8 v1Raw [] 100 99 rfl (by decide) hV1Len hV1Loop]; rfl

private theorem send_v1_of
    (D : CryptoVerification.LibsignalSpqrV1.SpqrApiDeps)
    (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn) (state tape : Bytes)
    (statePb : CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB D.V1StatePB)
    (v1Pb : D.V1StatePB) (st0 : D.States)
    (hdec : decodeState D state = .ok statePb)
    (hinner : statePb.inner = some v1Pb)
    (hfrom : D.statesFromPb v1Pb = .ok st0) :
    CryptoVerification.LibsignalSpqrV1.send D hkdf state tape =
      match D.statesSend st0 tape with
      | (.error e, tape') => (.error e, tape')
      | (.ok (msg, key, st1), tape') =>
        (sendAfterStates D hkdf statePb msg key st1, tape') := by
  unfold CryptoVerification.LibsignalSpqrV1.send
  rw [hdec]; dsimp only
  rw [hinner]; dsimp only
  rw [hfrom]; dsimp only
  rcases h : D.statesSend st0 tape with ⟨e | ⟨msg, key, st1⟩, tape'⟩ <;> simp [h]

private theorem sendAfterStates_first_key
    (D : CryptoVerification.LibsignalSpqrV1.SpqrApiDeps)
    (hkdf : CryptoVerification.LibsignalSpqrV1.HkdfFn)
    (statePb : CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB D.V1StatePB)
    (msg : D.MessageV1) (state : D.States)
    (vn : VersionNegotiationPB) (chain0 chain2 : Chain) (idx : BitVec 32) (mk : Bytes)
    {out : CryptoVerification.LibsignalSpqrV1.Send}
    (hch : statePb.chain = none) (hvn : statePb.versionNegotiation = some vn)
    (hmin : BitVec.slt Version.v0.toI32 vn.minVersion = true)
    (hcf : chainFromVersionNegotiation hkdf vn = .ok chain0)
    (hep : D.msgEpoch msg = 1#64)
    (hsk : chain0.sendKey hkdf (1#64 - 1#64) = .ok (chain2, (idx, mk)))
    (hne : mk.isEmpty = false)
    (hres : sendAfterStates D hkdf statePb msg none state = .ok out) :
    out.key = some mk := by
  unfold sendAfterStates at hres
  rw [hch, hvn] at hres; dsimp only at hres
  rw [hmin] at hres
  dsimp only [↓reduceIte, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at hres
  rw [hcf] at hres; dsimp only at hres
  rw [hep] at hres
  simp only [show ((1#64 : BitVec 64) == 0#64) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, hsk] at hres
  cases hser : D.msgSerialize msg idx with
  | nil => rw [hser] at hres; cases hres
  | cons b0 rest =>
    rw [hser] at hres
    by_cases hb : (b0 != Version.v1.toU8) = true
    · simp only [hb, ↓reduceIte] at hres; cases hres
    · simp only [hb, ↓reduceIte, hne, Bool.false_eq_true] at hres
      injection hres with hEq
      exact congrArg CryptoVerification.LibsignalSpqrV1.Send.key hEq.symm

/-- Any succeeding first `LibsignalSpqrV1.send` on a fresh `.a2b` SPQR state produces
`spqrFirstMsgKey`. -/
private theorem spqrSend_firstMsgKey (F : ShaCompress) (K : MlKem) (pqr0 : BitVec 256) (rs : Bytes)
    {out : CryptoVerification.LibsignalSpqrV1.Send}
    (hSend : (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F)
        (spqrV1Init F K .a2b pqr0) rs).1 = .ok out) :
    out.key = some (spqrFirstMsgKey F pqr0) := by
  let ak := keyToBytes32 pqr0
  have hak : ak.length = 32 := rfl
  let auth0 := Authenticator.new F ak 1#64
  have hrk : auth0.rootKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hmk : auth0.macKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hInitA : spqrV1Init F K .a2b pqr0 =
      (spqrDeps F K).encodeState (initPbA ak auth0.rootKey auth0.macKey) := by
    obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq F K .a2b pqr0
    rw [hinit]
    dsimp only [initialState, libsignalSpqrParams, libsignalChainParams,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic, Direction.ofSpqrDirection,
      Bind.bind, Except.bind] at hok
    have hInnerA : initInner (spqrDeps F K) .v1 .a2b ak =
        .ok (some { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64,
                         auth := some { rootKey := auth0.rootKey, macKey := auth0.macKey } } }) }) :=
      rfl
    rw [hInnerA] at hok
    dsimp only [Direction.toI32, Version.toI32, ChainParams.intoPb] at hok
    exact (Except.ok.inj hok).symm
  have hDecA := decodeState_encodeState_initPbA F K ak auth0.rootKey auth0.macKey hak hrk hmk
  let auth0A : (spqrAuthApi F).Authenticator := auth0
  let stA0 : (spqrDeps F K).States := States.keysUnsampled { uc := { epoch := 1#64, auth := auth0A } }
  have hFromPbA : (spqrDeps F K).statesFromPb
      { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64,
                         auth := some { rootKey := auth0.rootKey, macKey := auth0.macKey } } }) } =
      .ok stA0 := rfl
  rw [hInitA] at hSend
  rw [send_v1_of (spqrDeps F K) (spqrHkdfWith F)
    ((spqrDeps F K).encodeState (initPbA ak auth0.rootKey auth0.macKey)) rs
    (initPbA ak auth0.rootKey auth0.macKey) _ stA0 hDecA rfl hFromPbA] at hSend
  rcases hchk : ({ uc := { epoch := 1#64, auth := auth0A } } :
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F)).send_hdr_chunk
        K CryptoVerification.LibsignalSpqrV1.spqrPolyApi rs with e | ⟨state', chunk, tape'⟩
  · have hStSend : (spqrDeps F K).statesSend stA0 rs = (.error (.panic .v1), rs) := by
      dsimp -zeta only [spqrDeps, stA0, States.send,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind]
      rw [hchk]
    rw [hStSend] at hSend; cases hSend
  · have hStSend : (spqrDeps F K).statesSend stA0 rs =
        (.ok ({ epoch := 1#64, payload := .hdr chunk }, none, .keysSampled state'), tape') := by
      dsimp -zeta only [spqrDeps, stA0, States.send,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind]
      rw [hchk]; rfl
    rw [hStSend] at hSend; dsimp -zeta only at hSend
    have hEp : (spqrDeps F K).msgEpoch { epoch := 1#64, payload := .hdr chunk } = 1#64 := rfl
    let genr8r0 := spqrHkdfWith F (List.replicate 32 0#8) ak
      CryptoVerification.LibsignalSpqrV1.chainStartInfo 96
    let next0 := (genr8r0.drop 32).take 32
    have hnext0_len : next0.length = 32 := by simp [next0, genr8r0]
    have hNextKey : ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) next0 0#32 =
        .ok (let g := spqrHkdfWith F (List.replicate 32 0#8) next0
                        (toBEBytes 4 1#32 ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64
             (g.take 32, 1#32, (1#32, (g.drop 32).take 32))) := by
      simp [ChainEpochDirection.nextKeyInternal, hnext0_len]
    let gNext := spqrHkdfWith F (List.replicate 32 0#8) next0
      (toBEBytes 4 1#32 ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64
    let ced1 : ChainEpochDirection :=
      { ctr := 1#32, next := gNext.take 32, prev := { data := [] } }
    have hCedNextKey : (Chain.cedForDirection genr8r0 .a2b).nextKey (spqrHkdfWith F) =
        .ok (ced1, (1#32, spqrFirstMsgKey F pqr0)) := by
      dsimp only [Chain.cedForDirection, ChainEpochDirection.new, ChainEpochDirection.nextKey,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [hNextKey]; rfl
    let chain0A : Chain :=
      { dir := .a2b, currentEpoch := 0#64, sendEpoch := 0#64,
        links := [{ send := Chain.cedForDirection genr8r0 .a2b
                    recv := Chain.cedForDirection genr8r0 .b2a }],
        nextRoot := genr8r0.take 32, params := {} }
    have hChainFromA : chainFromVersionNegotiation (spqrHkdfWith F)
        { authKey := ak, direction := 0#32, minVersion := 1#32, chainParams := some {} } =
        .ok chain0A := rfl
    have hChainSendKey : chain0A.sendKey (spqrHkdfWith F) (1#64 - 1#64) =
        .ok ({ chain0A with links := [{ send := ced1
                                        recv := Chain.cedForDirection genr8r0 .b2a }] },
             (1#32, spqrFirstMsgKey F pqr0)) := by
      have hep : chain0A.epochIdx (1#64 - 1#64) = .ok 0 := by
        dsimp only [Chain.epochIdx, chain0A, List.length_cons, List.length_nil]
        simp only [show ¬ ((1#64 - 1#64 : BitVec 64) > 0#64) by decide,
          show ¬ (BitVec.toNat (0#64 - (1#64 - 1#64 : BitVec 64)) ≥ 0 + 1) by decide, ↓reduceIte]
        rfl
      dsimp only [Chain.sendKey]; rw [hep]
      dsimp only [chain0A, CryptoVerification.LibsignalSpqrV1.ChainResult.ofError,
        CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      simp only [show ¬ ((1#64 - 1#64 : BitVec 64) < 0#64) by decide,
        show ((0#64 : BitVec 64) != 1#64 - 1#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero]
      rw [hCedNextKey]; rfl
    have hmk_ne : (spqrFirstMsgKey F pqr0).isEmpty = false := by
      have hlen := spqrFirstMsgKey_length F pqr0
      cases h : spqrFirstMsgKey F pqr0 with
      | nil => simp [h] at hlen
      | cons _ _ => rfl
    exact sendAfterStates_first_key (spqrDeps F K) (spqrHkdfWith F)
      (initPbA ak auth0.rootKey auth0.macKey) { epoch := 1#64, payload := .hdr chunk }
      (.keysSampled state')
      { authKey := ak, direction := 0#32, minVersion := 1#32, chainParams := some {} }
      chain0A _ 1#32 (spqrFirstMsgKey F pqr0) rfl rfl
      (show BitVec.slt Version.v0.toI32 1#32 = true from rfl) hChainFromA hEp hChainSendKey
      hmk_ne hSend

/-- Any succeeding first `spqr::send` on a fresh `.a2b` SPQR state produces `spqrFirstSalt`. -/
theorem pqxdhSpqr_send_firstSalt (W : PEParams) (pqr0 : BitVec 256) (rs : Bytes)
    {stA1 pqMsg1 : Bytes} {salt1 : Salt}
    (hSend : (pqxdhSpqrSession W).send ((pqxdhSpqrSession W).init .a2b pqr0) rs =
      some (stA1, salt1, pqMsg1)) :
    salt1 = spqrFirstSalt W.C.F pqr0 := by
  unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith at hSend
  dsimp only at hSend
  rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq] at hSend
  dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel] at hSend
  cases hs : (CryptoVerification.LibsignalSpqrV1.send (spqrDeps W.C.F W.Q.K)
      (spqrHkdfWith W.C.F) (spqrV1Init W.C.F W.Q.K .a2b pqr0) rs).1 with
  | error e => rw [hs] at hSend; cases hSend
  | ok out =>
    rw [hs] at hSend; dsimp only at hSend
    have hkey := spqrSend_firstMsgKey W.C.F W.Q.K pqr0 rs hs
    have hSalt : messageKeyToSalt? (some (spqrFirstMsgKey W.C.F pqr0)) =
        some (spqrFirstSalt W.C.F pqr0) := by
      simp [messageKeyToSalt?, spqrFirstSalt, spqrFirstMsgKey_length]
    rw [hkey, hSalt] at hSend
    simp only [Option.some.injEq, Prod.mk.injEq] at hSend
    exact hSend.2.1.symm

/-! ## 2. Wire-Format Cancellation for Same-Length Ciphertexts -/

private theorem computeMac_length (F : ShaCompress) (sIk rIk : IdentityKey)
    (macKey : BitVec 256) (c : List (BitVec 8)) :
    (CryptoGames.LibsignalSession.computeMac F sIk rIk macKey c).length = 8 := by
  unfold CryptoGames.LibsignalSession.computeMac CryptoGames.HMAC.hmacSha256Trunc8
  have hfull : (CryptoGames.HMAC.hmacWith F (keyToBytes32 macKey)
      ((CryptoGames.LibsignalSession.macIds sIk rIk).toList ++ c)).length = 32 := by
    unfold CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
    have hmap : ∀ l : List (BitVec 32),
        (l.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have h4 : (CryptoGames.HMAC.toBEBytes 4 x).length = 4 := by
          simp [CryptoGames.HMAC.toBEBytes]
        omega
    rw [hmap, List.Vector.toList_length]
  rw [List.length_take, hfull]; decide

private theorem encodeBytesField_4_len16 (ct : List (BitVec 8)) (h : ct.length = 16) :
    encodeBytesField 4 (some ct) = [0x22#8, 0x10#8] ++ ct := by
  unfold encodeBytesField; dsimp only; rw [h]; rfl

/-- If two `PreKeySignalMessage` wire payloads (`firstMessageBody`) built from identical outer
headers and inner header fields (`ver, addrs, srk, ctr, pctr, sIk, rIk, pq`) with 16-byte
ciphertexts are equal, then their 16-byte ciphertexts are equal. -/
theorem firstMessageBody_eq_imp_ciphertext_eq
    (F : ShaCompress) (x : RecordExtras) (s : SessionState (List (BitVec 8)))
    (ver : BitVec 8) (macKey1 macKey2 : BitVec 256)
    (addrs : Option (List (BitVec 8))) (srk : PublicKey) (ctr pctr : BitVec 32)
    (ct1 ct2 : List (BitVec 8)) (hct1 : ct1.length = 16) (hct2 : ct2.length = 16)
    (sIk rIk : IdentityKey) (pq : List (BitVec 8)) :
    let sm1 := SignalMessage.new F protoSignalCodec ver macKey1 addrs srk ctr pctr ct1 sIk rIk pq
    let sm2 := SignalMessage.new F protoSignalCodec ver macKey2 addrs srk ctr pctr ct2 sIk rIk pq
    firstMessageBody x s sm1 = firstMessageBody x s sm2 → ct1 = ct2 := by
  intro sm1 sm2 hEq
  have hc1_len : (CryptoGames.LibsignalSession.serializeContent protoSignalCodec ver srk ctr pctr
      ct1 pq addrs).length =
      (CryptoGames.LibsignalSession.serializeContent protoSignalCodec ver srk ctr pctr
      ct2 pq addrs).length := by
    unfold CryptoGames.LibsignalSession.serializeContent protoSignalCodec
    dsimp only; unfold encode
    rw [encodeBytesField_4_len16 ct1 hct1, encodeBytesField_4_len16 ct2 hct2]
    simp only [List.length_cons, List.length_append, hct1, hct2]
  have hsm_len : sm1.serialized.length = sm2.serialized.length := by
    dsimp only [sm1, sm2, SignalMessage.new]
    rw [List.length_append, List.length_append, hc1_len,
      computeMac_length, computeMac_length]
  have hsm_eq : sm1.serialized = sm2.serialized := by
    unfold firstMessageBody CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
      CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
      CryptoGames.LibsignalSessionApi.Prost.bytesField at hEq
    dsimp only at hEq
    injection hEq with _ hEq1
    simp only [List.append_assoc, hsm_len, List.append_cancel_left_eq] at hEq1
    simp only [← List.append_assoc, List.append_cancel_right_eq] at hEq1
    exact hEq1
  dsimp only [sm1, sm2, SignalMessage.new] at hsm_eq
  have hcontent_eq : CryptoGames.LibsignalSession.serializeContent protoSignalCodec ver srk ctr
      pctr ct1 pq addrs =
      CryptoGames.LibsignalSession.serializeContent protoSignalCodec ver srk ctr
      pctr ct2 pq addrs :=
    (List.append_inj hsm_eq hc1_len).1
  unfold CryptoGames.LibsignalSession.serializeContent protoSignalCodec at hcontent_eq
  dsimp only at hcontent_eq
  injection hcontent_eq with _ hEnc
  unfold encode at hEnc
  rw [encodeBytesField_4_len16 ct1 hct1, encodeBytesField_4_len16 ct2 hct2] at hEnc
  simp only [List.append_assoc, List.append_cancel_left_eq] at hEnc
  simp only [← List.append_assoc, List.append_cancel_right_eq] at hEnc
  exact hEnc

/-! ## 3. Concrete Post-`init` State `synStA1` & Certified Ciphertext Separation -/

/-- Mutated `OutgoingTripleRatchet::encrypt` pure function for `Natural/Bug16`
(`rfl`-identical to `otrEncryptPureWith` with `mkgGen := natBug16MkgGen F`). -/
@[expose] def natBug16OtrEncryptPure (F : ShaCompress) (K : MlKem)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (paddedTape : List (BitVec 8)) :
    Except SignalProtocolError
      (SignalMessage × OutgoingTripleRatchet (List (BitVec 8))) :=
  match (spqrV1 F K).send otr.pqrState paddedTape with
  | Option.none => .error .invalidState
  | Option.some (newPqrState, pqrKey, pqrMsg) =>
    let mks := natBug16MkgGen F (otr.senderChainKey.messageKeys F) pqrKey
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
      otr.localIdentityKey otr.remoteIdentityKey pqrMsg
    let nextCk : ChainKey :=
      ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac F otr.senderChainKey.key
        CryptoGames.Ratchet.chainKeySeed), otr.senderChainKey.index + 1⟩
    .ok (sm, { otr with senderChainKey := nextCk, pqrState := newPqrState })

/-- `CliProtocolModelOps` for `Natural/Bug16` (only `send` is exercised). -/
@[expose] noncomputable def natBug16ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False
    allowSetSessionState := False
    allowConsumeMk := False
    bobPre := fun _ _ _ _ _ _ _ => False }

/-- Clean PQXDH handshake keys derived from `synSecretsCleanLit`. -/
@[expose] def synCleanDk : List (BitVec 8) × ChainKey × List (BitVec 8) :=
  pqxdhDeriveKeys realCrypto.F synSecretsCleanLit

/-- First DH ratchet step `(sendRk, sendCk)` from `synCleanDk.1` and `synDh3Lit`. -/
@[expose] def synPA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  CryptoGames.Ratchet.rootKdf realCrypto.F (bytesToKey32 synCleanDk.1) synDh3Lit

/-- Ephemeral/initial sender ratchet keypair (`keyPairOf realCrypto synEkAPriv`). -/
@[expose] noncomputable def synEphA : KeyPair :=
  keyPairOf realCrypto synEkAPriv

/-- Concrete post-`init` `RecordExtras` for `synStA1`. -/
@[expose] noncomputable def synXA : RecordExtras :=
  initiatorRecordExtras synMeA synBundleB synEphA.publicKey synKyberCt0Vec

/-- Concrete post-`init` `GhostState` for `synStA1`. -/
@[expose] noncomputable def synGA : GhostState Bytes :=
  let idA_key : IdentityKey := ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
  let idB_key : IdentityKey := ⟨⟨synBundleB.idPub⟩⟩
  let sA0 := (((SessionState.new currentVersion idA_key idB_key synPA.1
    ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 synCleanDk.2.2))).addReceiverChain
    ⟨synBundleB.spkPub⟩ synCleanDk.2.1).setSenderChain
    synEphA ⟨synPA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  ⟨.A, sA0, 0, [0]⟩

/-- Concrete post-`init` initiator `PqParty` for `Natural/Bug16`. -/
@[expose] noncomputable def synStA1 : PqParty :=
  { party := .A
    me := synMeA
    peerId := some ⟨⟨synBundleB.idPub⟩⟩
    session := some (synXA, synGA)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- Concrete `send` CLI input for `Natural/Bug16`. -/
@[expose] noncomputable def natBug16SendInp : Inputs :=
  pqSendInputs realPEParams synStA1 bug01Plaintext bug01SendSeed

theorem natBug16SendInp_argv : natBug16SendInp.argv = (Cmd.send (partyAddress .B)).argv := by
  dsimp only [natBug16SendInp, pqSendInputs, CryptoVerification.SignalSession.pqInputs, synStA1]
  rfl

private theorem initiateKeys_of (P : SignalPqxdh.Primitives) (inp : SignalPqxdh.InitiateKeysInput)
    (ekAPk ss ct dh1 dh2 dh3 : List UInt8)
    (htr : inp.trustedPeer = true)
    (hsv1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB) inp.bundle.spkSig = true)
    (hsv2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true)
    (hkem : P.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, ct))
    (hdh1 : P.x25519 inp.ikASk inp.bundle.spkB = dh1)
    (hdh2 : P.x25519 inp.ekASk inp.bundle.ikB = dh2)
    (hdh3 : P.x25519 inp.ekASk inp.bundle.spkB = dh3)
    (hek : P.x25519Base inp.ekASk = ekAPk)
    (hopk : inp.bundle.opkB? = none)
    (hne1 : dh1 ≠ List.replicate 32 0)
    (hne2 : dh2 ≠ List.replicate 32 0)
    (hne3 : dh3 ≠ List.replicate 32 0) :
    SignalPqxdh.Model.initiateKeys P inp =
      some (P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss),
        { ikAPk := inp.ikAPk, ekAPk := ekAPk, spkId := inp.bundle.spkId,
          opkId? := none, pqspkId := inp.bundle.pqspkId, kemCt := ct }) := by
  dsimp only [List.replicate] at hne1 hne2 hne3
  simp [SignalPqxdh.Model.initiateKeys, htr, hsv1, hsv2, hkem, hdh1, hdh2, hdh3, hek, hopk,
    hne1, hne2, hne3, SignalPqxdh.dhOptNonZero, guard, bind, pure]

private theorem initializeInitiatorSession_of (C : CryptoGames.LibsignalSession.Crypto)
    (spqr : CryptoGames.LibsignalSession.Spqr (List (BitVec 8)) (List (BitVec 8)))
    (ourIk theirIk : IdentityKey) (theirSpk : PublicKey)
    (rk ck pqr coins : BitVec 256) (sendKp : KeyPair) (sendRk : BitVec 256) (sendCk : ChainKey)
    (hgen : KeyPair.generate C coins = sendKp)
    (hcc : rootCreateChain C rk theirSpk sendKp.privateKey = .ok (sendRk, sendCk)) :
    initializeInitiatorSession C spqr ourIk theirIk theirSpk rk ck pqr coins =
      .ok (((SessionState.new currentVersion ourIk theirIk sendRk (spqr.init .a2b pqr)).addReceiverChain
        theirSpk ⟨ck, 0⟩).setSenderChain sendKp sendCk) := by
  unfold initializeInitiatorSession
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  rw [hgen, hcc]

private theorem initiateState_of_keys {X W P me b t dk hdr st}
    (hK : SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W me b t) = some (dk, hdr))
    (hS : initializeInitiatorSession W.C (pqxdhSpqrSession W)
        ⟨(keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
        (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
        (bytesToKey32 (ofU8 dk.pqrKey)) (bytesToKey32 ((t.toList.drop 160).take 32)) = .ok st) :
    initiateState X W P me b t =
      some (initiatorRecordExtras me b ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt),
        ⟨P, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩) := by
  unfold initiateState; rw [hK]; dsimp only; rw [hS]

private theorem pqxdhDeriveKeys_chainKey_eta (F : ShaCompress) (sec : List (BitVec 8)) :
    (⟨(pqxdhDeriveKeys F sec).2.1.key, 0⟩ : ChainKey) = (pqxdhDeriveKeys F sec).2.1 := rfl

theorem synStA1_initiateState_eq :
    initiateState synX realPEParams .A synMeA synBundleB synTInit = some (synXA, synGA) := by
  have hclamp_idA : clampScalar synMeA.idPriv = synMeA.idPriv := by
    apply List.Vector.eq; rfl_kernel
  have hclamp_idB : clampScalar synMeB.idPriv = synMeB.idPriv := by
    apply List.Vector.eq; rfl_kernel
  have hclamp_spk : clampScalar synSpkPriv = synSpkPriv := by
    apply List.Vector.eq; rfl_kernel
  have hclamp_ek : clampScalar synEkAPriv = synEkAPriv := by
    apply List.Vector.eq; rfl_kernel
  set idA := keyPairOf realCrypto synMeA.idPriv
  have hspk_pub : synBundleB.spkPub = x25519PubFromSecretRef synSpkPriv := by
    dsimp only [synBundleB, CryptoVerification.E2E.honestBundle, synKB, keyPairOf]
    change x25519PubFromSecretRef (clampScalar synSpkPriv) = _
    rw [hclamp_spk]
  have hikB_pub : synBundleB.idPub = x25519PubFromSecretRef synMeB.idPriv := by
    dsimp only [synBundleB, CryptoVerification.E2E.honestBundle, keyPairOf]
    change x25519PubFromSecretRef (clampScalar synMeB.idPriv) = _
    rw [hclamp_idB]
  have hu32 : ∀ v : List.Vector (BitVec 8) 32, u8Vec 32 (vecU8 v) = v := fun v => by
    apply List.Vector.eq
    simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8, List.map_map, Function.comp_def]
  have hu_ek : u8Vec 32 (toU8 (synTInit.toList.take 32)) = List.Vector.replicate 32 0#8 := by
    apply List.Vector.eq; rw [synTInit_ekASk]
    simp [u8Vec, CryptoVerification.E2E.fitVec, ofU8, toU8]
  have hcl_rep0 : clampScalar (List.Vector.replicate 32 0#8) = synEkAPriv := by
    apply List.Vector.eq; rfl_kernel
  have hx_idA : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synMeA.idPriv).privateKey.bytes)
      (vecU8 synBundleB.spkPub) = toU8 synDh1Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = x25519Ref from rfl, hclamp_idA, hclamp_idA, hspk_pub]
    exact congrArg toU8 synDh1_eq
  have hx_base_ik : (modelPrims synX realPEParams).x25519 (toU8 (synTInit.toList.take 32))
      (vecU8 synBundleB.idPub) = toU8 synDh2Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [hu_ek, hu32, show realPEParams.C.X = x25519Ref from rfl, hcl_rep0, hikB_pub]
    exact congrArg toU8 synDh2_eq
  have hx_base_spk : (modelPrims synX realPEParams).x25519 (toU8 (synTInit.toList.take 32))
      (vecU8 synBundleB.spkPub) = toU8 synDh3Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [hu_ek, hu32, show realPEParams.C.X = x25519Ref from rfl, hcl_rep0, hspk_pub]
    exact congrArg toU8 synDh3_eq
  have hx_base_pub : (modelPrims synX realPEParams).x25519Base (toU8 (synTInit.toList.take 32)) =
      vecU8 synEphA.publicKey.bytes := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, synEphA, keyPairOf]
    change vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (toU8 (synTInit.toList.take 32))))) =
      vecU8 (x25519PubFromSecretRef (clampScalar synEkAPriv))
    rw [hu_ek, hcl_rep0, hclamp_ek]
  have hkem_m : (modelPrims synX realPEParams).kemEncaps (vecU8 synBundleB.kpkPub)
      (vecU8 (initiateKemCoins synTInit)) = some (vecU8 synKyberSs0Vec, vecU8 synKyberCt0Vec) := by
    have hlen_ok : ((vecU8 synBundleB.kpkPub).length == SignalPqxdh.kyberPkLen) = true := by
      simp [vecU8, synBundleB.kpkPub.toList_length, SignalPqxdh.kyberPkLen]
    have hu1 : u8Vec SignalPqxdh.kyberPkLen (vecU8 synBundleB.kpkPub) = synKyberPkVec := by
      apply List.Vector.eq
      dsimp only [synBundleB, CryptoVerification.E2E.honestBundle, synKB, SignalPqxdh.kyberPkLen]
      simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8,
        List.map_map, Function.comp_def]
    have hu2 : u8Vec 32 (vecU8 (initiateKemCoins synTInit)) = synKyberE0Vec := by
      rw [synTInit_kemCoins]; exact hu32 _
    have hstep : ∀ (pk r : List UInt8), (pk.length == SignalPqxdh.kyberPkLen) = true →
        (modelPrims synX realPEParams).kemEncaps pk r =
        (let (ct, ss) := realPEParams.Q.encaps (u8Vec SignalPqxdh.kyberPkLen pk) (u8Vec 32 r)
         some (vecU8 ss, vecU8 ct)) := fun pk r h => by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]; simp only [h, ↓reduceIte]
    rw [hstep _ _ hlen_ok, hu1, hu2, synKyber_encaps_eq]
  have hsec_m : SignalPqxdh.buildSecrets (toU8 synDh1Lit) (toU8 synDh2Lit) (toU8 synDh3Lit)
      none (vecU8 synKyberSs0Vec) = toU8 synSecretsCleanLit := by
    unfold SignalPqxdh.buildSecrets SignalPqxdh.F_X25519 synSecretsCleanLit
    simp [toU8, vecU8, synKyberSs0Vec]
  have hsend_m : KeyPair.generate realCrypto (bytesToKey32 ((synTInit.toList.drop 160).take 32)) =
      synEphA := by
    rw [synTInit_coinsA]
    have h0 : CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 (List.replicate 32 0#8)) =
        List.Vector.replicate 32 0#8 :=
      Subtype.ext (keyToBytes32_bytesToKey32 (by decide))
    dsimp only [KeyPair.generate, synEphA, keyPairOf]
    change KeyPair.mk
        ⟨x25519PubFromSecretRef (clampScalar
          (CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 (List.replicate 32 0#8))))⟩
        ⟨clampScalar
          (CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 (List.replicate 32 0#8)))⟩ =
      KeyPair.mk ⟨x25519PubFromSecretRef (clampScalar synEkAPriv)⟩ ⟨clampScalar synEkAPriv⟩
    rw [h0, hcl_rep0, hclamp_ek]
  have hdk_eq :
      let dk := (modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit)
      ofU8 dk.rootKey = synCleanDk.1 ∧
      bytesToKey32 (ofU8 dk.chainKey) = synCleanDk.2.1.key ∧
      ofU8 dk.pqrKey = synCleanDk.2.2 := by
    have h := pqxdhDeriveKeys_eq_modelPrims synX realPEParams (toU8 synSecretsCleanLit)
    have hof : ofU8 (toU8 synSecretsCleanLit) = synSecretsCleanLit := by
      simp [ofU8, toU8, List.map_map, Function.comp_def]
    rw [hof, show realPEParams.C.F = realCrypto.F from rfl] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg (fun p => p.2.1.key) h).symm,
      (congrArg (fun p => p.2.2) h).symm⟩
  have hrc : rootCreateChain realCrypto (bytesToKey32 synCleanDk.1) ⟨synBundleB.spkPub⟩
      synEphA.privateKey = .ok (synPA.1, ⟨synPA.2, 0#32⟩) := by
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    dsimp only [realCrypto, synPA, synEphA, keyPairOf]
    rw [hclamp_ek, hclamp_ek, hspk_pub, synDh3_eq]
    have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
    simp only [hne, ↓reduceIte]; rfl
  have hne_u8 : ∀ xs : List (BitVec 8), (xs == List.replicate 32 0#8) = false →
      toU8 xs ≠ List.replicate 32 (0 : UInt8) := fun xs h heq => by
    apply ne_of_beq_false h
    have := congrArg ofU8 heq
    simpa [ofU8, toU8, List.map_map, Function.comp_def] using this
  have hsv_both := synBundleB_signaturesVerify
  unfold CryptoVerification.E2E.PreKeyBundleFields.signaturesVerify at hsv_both
  dsimp only [initiateInput] at hsv_both
  rw [Bool.and_eq_true] at hsv_both
  have hK : SignalPqxdh.Model.initiateKeys (modelPrims synX realPEParams)
      (initiateInput realPEParams synMeA synBundleB synTInit) =
      some ((modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit),
        { ikAPk := (initiateInput realPEParams synMeA synBundleB synTInit).ikAPk
          ekAPk := vecU8 synEphA.publicKey.bytes
          spkId := (initiateInput realPEParams synMeA synBundleB synTInit).bundle.spkId
          opkId? := none
          pqspkId := (initiateInput realPEParams synMeA synBundleB synTInit).bundle.pqspkId
          kemCt := vecU8 synKyberCt0Vec }) := by
    have hK0 := initiateKeys_of (modelPrims synX realPEParams)
      (initiateInput realPEParams synMeA synBundleB synTInit)
      (vecU8 synEphA.publicKey.bytes) (vecU8 synKyberSs0Vec) (vecU8 synKyberCt0Vec)
      (toU8 synDh1Lit) (toU8 synDh2Lit) (toU8 synDh3Lit)
      rfl hsv_both.1 hsv_both.2 hkem_m hx_idA hx_base_ik hx_base_spk hx_base_pub
      (by dsimp only [initiateInput]; rw [show synBundleB.opk = none from rfl]; rfl)
      (hne_u8 _ synDh1_ne_zero) (hne_u8 _ synDh2_ne_zero) (hne_u8 _ synDh3_ne_zero)
    rwa [hsec_m] at hK0
  have hS := initializeInitiatorSession_of realPEParams.C (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ ⟨⟨synBundleB.idPub⟩⟩ ⟨synBundleB.spkPub⟩
    (bytesToKey32 synCleanDk.1) synCleanDk.2.1.key (bytesToKey32 synCleanDk.2.2)
    (bytesToKey32 ((synTInit.toList.drop 160).take 32))
    synEphA synPA.1 ⟨synPA.2, 0#32⟩ hsend_m hrc
  rw [← hdk_eq.1, ← hdk_eq.2.1, ← hdk_eq.2.2] at hS
  have hRes := initiateState_of_keys (X := synX) (W := realPEParams) (P := .A)
    (me := synMeA) (b := synBundleB) (t := synTInit) hK hS
  have hu_ek2 : (⟨u8Vec 32 (vecU8 synEphA.publicKey.bytes)⟩ : PublicKey) = synEphA.publicKey := by
    rw [hu32]
  have hu_ct : u8Vec 1568 (vecU8 synKyberCt0Vec) = synKyberCt0Vec := by
    apply List.Vector.eq
    simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8, List.map_map, Function.comp_def]
  rw [hu_ek2, hu_ct, hdk_eq.2.1, hdk_eq.2.2,
    show (⟨synCleanDk.2.1.key, 0⟩ : ChainKey) = synCleanDk.2.1 from
      pqxdhDeriveKeys_chainKey_eta realCrypto.F synSecretsCleanLit] at hRes
  exact hRes

/-- `synStA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem synStA1_in_domain : PqxdhPartyInSpecDomain realPEParams synStA1 := by
  have hR : CryptoVerification.E2E.ReachablePqxdhSession realPEParams synMeA synXA synGA :=
    .initiate synX .A synMeA synBundleB synTInit synXA synGA synStA1_initiateState_eq
  have hRfor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR
  have hrec_le : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => synXA) synGA).length ≤
      1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq hRfor rfl
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g hEq
    simp only [synStA1, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨synGA, hR, rfl, rfl⟩, rfl, by omega⟩
  · intro f hf
    simp only [CryptoVerification.SignalSession.encodeDir, synStA1, List.map_nil,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    have hcap : fileCapBytes = 2097152 := rfl
    rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
    · dsimp only
      have htb : CryptoVerification.SignalSession.textBytes (partyAddress .A).text =
          bytesOfString (partyAddress .A).text :=
        LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
      have hlen : (bytesOfString (partyAddress .A).text).length ≤ 8184 := by
        rw [bytesOfString, List.length_map, String.length_toList]
        have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)).2
        omega
      rw [hcap, htb]; exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]
      have hl : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C synMeA.idPriv).publicKey.bytes,
           synMeA.idPriv.toList⟩).length < 256 := by
        have hlen1 : (djbKey (keyPairOf realPEParams.C synMeA.idPriv).publicKey.bytes).length = 33 := by
          simp [djbKey, List.Vector.toList_length]
        have hlen2 : synMeA.idPriv.toList.length = 32 := List.Vector.toList_length _
        have hne1 : djbKey (keyPairOf realPEParams.C synMeA.idPriv).publicKey.bytes ≠ [] := by
          intro h0; simp [h0] at hlen1
        have hne2 : synMeA.idPriv.toList ≠ [] := by intro h0; simp [h0] at hlen2
        dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
          CryptoVerification.RecordCodecs.encodeProto3BytesField]
        simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
          List.length_append, hlen1, hlen2]
        decide
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
    · dsimp only; rw [hcap]
      have hl : (⟨⟨synBundleB.idPub⟩⟩ : IdentityKey).serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩

private def hkdfBytesFast (saltBs ikm info : List (BitVec 8)) (L : Nat) : List (BitVec 8) :=
  withForcedBytes (hmacWithFast saltBs ikm) fun prk =>
    ((hkdfBlocksLoop prk info ((L + 31) / 32) 1 [] []).flatten).take L

private theorem hkdfBytesFast_none (ikm info : List (BitVec 8)) (L : Nat) :
    hkdfBytesFast (List.replicate 32 0#8) ikm info L = hkdf realCrypto.F none ikm info L :=
  hkdfFast_eq none ikm info L

private theorem hkdfBytesFast_eq_some (bs ikm info : List (BitVec 8)) (L : Nat)
    (hbs : bs.length = 32) :
    hkdfBytesFast bs ikm info L = hkdf realCrypto.F (some ⟨bs, hbs⟩) ikm info L :=
  hkdfFast_eq (some ⟨bs, hbs⟩) ikm info L

private def natBug16CtCheck : Bool :=
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) synSecretsCleanLit pqxdhInfoBytes 96)
    fun okm0 =>
  withForcedBytes (hkdfBytesFast (okm0.take 32) synDh3Lit
      CryptoGames.Ratchet.whisperRatchetInfo 64) fun okmR =>
  withForcedBytes (hmacWithFast ((okmR.drop 32).take 32)
      [CryptoGames.Ratchet.messageKeySeed]) fun mkgSeed =>
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) ((okm0.drop 64).take 32)
      chainStartInfo 96) fun genr8r0 =>
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) ((genr8r0.drop 32).take 32)
      (toBEBytes 4 1#32 ++ chainNextInfo) 64) fun gNext =>
  withForcedBytes ((gNext.drop 32).take 32) fun salt1 =>
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) mkgSeed
      CryptoGames.HKDF.whisperMessageKeys 80) fun okmBug =>
  withForcedBytes (hkdfBytesFast salt1 mkgSeed
      CryptoGames.HKDF.whisperMessageKeys 80) fun okmClean =>
  withForcedBV256 (bytesToKey32 (okmBug.take 32)) fun ckBug =>
  withForcedBV128 (CryptoGames.CBC.bytesToBlock ((okmBug.drop 64).take 16)) fun ivBug =>
  withForcedBV256 (bytesToKey32 (okmClean.take 32)) fun ckClean =>
  withForcedBV128 (CryptoGames.CBC.bytesToBlock ((okmClean.drop 64).take 16)) fun ivClean =>
  aesCbcEncrypt aes256EncFast ckBug ivBug bug01Plaintext ==
    aesCbcEncrypt aes256EncFast ckClean ivClean bug01Plaintext

private theorem natBug16_ct_fast_ne : natBug16CtCheck = false := by
  rfl_kernel

private theorem natBug16CtCheck_eq :
    natBug16CtCheck =
      let mkg := (ChainKey.mk synPA.2 0#32).messageKeys realCrypto.F
      let salt1 := spqrFirstSalt realCrypto.F (bytesToKey32 synCleanDk.2.2)
      let mkBug := natBug16MkgGen realCrypto.F mkg salt1
      let mkClean := mkg.generateKeys realCrypto.F salt1
      (aesCbcEncrypt realCrypto.E mkBug.cipherKey mkBug.iv bug01Plaintext ==
        aesCbcEncrypt realCrypto.E mkClean.cipherKey mkClean.iv bug01Plaintext) := by
  unfold natBug16CtCheck
  simp only [withForcedBytes_eq, withForcedBV256_eq, withForcedBV128_eq]
  rw [hkdfBytesFast_none synSecretsCleanLit pqxdhInfoBytes 96]
  have hokm0_len : (hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 96).length = 96 :=
    hkdfExpand_96_length _ _ _
  have hdk1_len : ((hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 96).take 32).length =
      32 := by simp [hokm0_len]
  have hdk3_len : (((hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 96).drop 64).take 32).length =
      32 := by simp [hokm0_len]
  rw [show (hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 96).take 32 =
        keyToBytes32 (bytesToKey32 synCleanDk.1) from (keyToBytes32_bytesToKey32 hdk1_len).symm,
      hkdfBytesFast_eq_some (keyToBytes32 (bytesToKey32 synCleanDk.1)) _ _ _ (by simp [keyToBytes32])]
  have hokmR_len : (hkdf realCrypto.F (CryptoGames.Ratchet.rootSalt (bytesToKey32 synCleanDk.1))
      synDh3Lit CryptoGames.Ratchet.whisperRatchetInfo 64).length = 64 := by
    simp [hkdf]
  have hckR_len : (((hkdf realCrypto.F (CryptoGames.Ratchet.rootSalt (bytesToKey32 synCleanDk.1))
      synDh3Lit CryptoGames.Ratchet.whisperRatchetInfo 64).drop 32).take 32).length = 32 := by
    simp [hokmR_len]
  rw [hmacWithFast_eq,
      show ((hkdf realCrypto.F (some ⟨keyToBytes32 (bytesToKey32 synCleanDk.1),
          by simp [keyToBytes32]⟩) synDh3Lit CryptoGames.Ratchet.whisperRatchetInfo 64).drop 32).take 32 =
        keyToBytes32 synPA.2 from (keyToBytes32_bytesToKey32 hckR_len).symm,
      show ((hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 96).drop 64).take 32 =
        keyToBytes32 (bytesToKey32 synCleanDk.2.2) from (keyToBytes32_bytesToKey32 hdk3_len).symm,
      hkdfBytesFast_none (keyToBytes32 (bytesToKey32 synCleanDk.2.2)) chainStartInfo 96,
      hkdfBytesFast_none _ (toBEBytes 4 1#32 ++ chainNextInfo) 64]
  have hspqr_eq : ((hkdf realCrypto.F none
      (((hkdf realCrypto.F none (keyToBytes32 (bytesToKey32 synCleanDk.2.2)) chainStartInfo 96).drop 32).take 32)
      (toBEBytes 4 1#32 ++ chainNextInfo) 64).drop 32).take 32 =
      spqrFirstMsgKey realCrypto.F (bytesToKey32 synCleanDk.2.2) := rfl
  rw [hspqr_eq,
      hkdfBytesFast_none _ CryptoGames.HKDF.whisperMessageKeys 80,
      hkdfBytesFast_eq_some (spqrFirstMsgKey realCrypto.F (bytesToKey32 synCleanDk.2.2)) _ _ _
        (spqrFirstMsgKey_length realCrypto.F _),
      aes256EncFast_eq]
  rfl

/-- Certified AES-256-CBC ciphertext divergence under `Natural/Bug16` vs clean `generate_keys`. -/
theorem natBug16_ct_ne_clean :
    let mkg := (ChainKey.mk synPA.2 0#32).messageKeys realCrypto.F
    let salt1 := spqrFirstSalt realCrypto.F (bytesToKey32 synCleanDk.2.2)
    let mkBug := natBug16MkgGen realCrypto.F mkg salt1
    let mkClean := mkg.generateKeys realCrypto.F salt1
    aesCbcEncrypt realCrypto.E mkBug.cipherKey mkBug.iv bug01Plaintext ≠
      aesCbcEncrypt realCrypto.E mkClean.cipherKey mkClean.iv bug01Plaintext := by
  exact ne_of_beq_false (natBug16CtCheck_eq.symm.trans natBug16_ct_fast_ne)

/-! ## 4. Parametric Send Witness (`natBug16_send_exec_of_ops`) -/

private theorem aesCbcEncrypt_1_length (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block →
    CryptoGames.CBC.Block) (k : CryptoGames.CBC.AesKey) (iv : CryptoGames.CBC.Block)
    (b : BitVec 8) : (aesCbcEncrypt E k iv [b]).length = 16 := by
  unfold aesCbcEncrypt CryptoGames.CBC.cbcPkcs7EncryptOnly CryptoGames.CBC.cbcScheme
    CryptoGames.CBC.cbcEncrypt CryptoGames.CBC.pkcs7Blocks
  simp [CryptoGames.CBC.blockToBytesLE, CryptoGames.CBC.nBlocks]

private theorem firstMessage_encrypt_ok_local (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr Bytes Bytes)
    (idA_key idB_key : IdentityKey) (spkPub : PublicKey)
    (ck0 : ChainKey)
    (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
    (ephA : KeyPair) (stA_pq0 stA_pq1 : Bytes) (salt1 : Salt)
    (pqMsg1 m rSend : Bytes) (addrs : Option Bytes)
    (hSpqrSend : spqr.send stA_pq0 rSend = some (stA_pq1, salt1, pqMsg1))
    (hSpqrSendPan : spqr.sendPanics stA_pq0 rSend = false) :
    let sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ck0).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
    let mk := ((⟨pA.2, 0#32⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt1
    let ctext := aesCbcEncrypt C.E mk.cipherKey mk.iv m
    let msg := SignalMessage.new C.F codec currentVersion mk.macKey addrs
      ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
    let sA1 := { (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ck0).setSenderChain
      ephA ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac C.F pA.2
        CryptoGames.Ratchet.chainKeySeed), 1#32⟩).setUnacknowledgedPreKeyMessage
      with pqRatchetState := stA_pq1 }
    SessionState.messageEncrypt C codec spqr addrs m rSend sA0 = (.ok msg, sA1) := by
  intro sA0 mk ctext msg sA1
  have hFrom : Mut.exec OutgoingTripleRatchet.fromSessionState sA0 =
      (.ok ⟨ephA, ⟨pA.2, 0#32⟩, 0, stA_pq0, currentVersion, idA_key, idB_key⟩,
       { sA0 with pqRatchetState := [] }) := rfl
  unfold SessionState.messageEncrypt; rw [hFrom]
  dsimp only [OutgoingTripleRatchet.encrypt, Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM, ExceptT.lift, Functor.map,
    StateT.map, bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, Pure.pure,
    ExceptT.pure, StateT.bind, StateT.pure, get, getThe, MonadStateOf.get, StateT.get]
  simp only [hSpqrSendPan, Bool.false_eq_true, ↓reduceIte]
  rw [hSpqrSend]; rfl

private theorem defaultHrmModelOps_encDom (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (h : Nat) :
    (defaultHrmModelOps pops sops h).encDom =
      ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops := rfl

private theorem defaultHrmModelOps_encEval (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (h : Nat) :
    (defaultHrmModelOps pops sops h).encEval =
      ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops := rfl

private theorem cliRunDom_send_of (hops : CliHrmModelOps)
    (tree : Arm64.FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (inp tape : List (BitVec 8))
    (hdvr : LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead tree [] []
      LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes)
    (hown : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? tree.entries [] = some (lName, lDev))
    (hdom : hops.encDom tree inp rName rDev lName lDev [] [] [] tape)
    (hlen : ∀ cm c1 c2 c3,
      hops.encEval tree.entries inp rName rDev lName lDev [] [] [] tape = .ok (cm, c1, c2, c3) →
      cmSerializedLen cm ≤ inp.length + 65536) :
    cliRunDom hops tree (.send rName rDev) {} inp tape := by
  unfold cliRunDom
  refine ⟨hdvr, ?_⟩
  dsimp only
  rw [hown]
  exact ⟨hdom, hlen⟩

private theorem cliRunEval_send_eq (hops : CliHrmModelOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (inp tape : List (BitVec 8))
    (cm : LibsignalBinary.Proofs.Cli.ExtDepsTypes.CiphertextMessageVal)
    (cOwn cPeers cSess : List (List (BitVec 8) × List (BitVec 8)))
    (hown : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] = some (lName, lDev))
    (hev : hops.encEval entries inp rName rDev lName lDev [] [] [] tape =
      .ok (cm, cOwn, cPeers, cSess)) :
    cliRunEval hops entries (.send rName rDev) {} inp tape =
      .ok ({ identityOwn := cOwn, identityPeers := cPeers, sessions := cSess },
        encodeSendWire cm) := by
  unfold cliRunEval
  dsimp only
  rw [hown]; dsimp only
  rw [hev]

private theorem pqSendModel_of_enc (W : PEParams) (st : PqParty) (m r : List (BitVec 8))
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (msg : SignalMessage)
    (s : SessionState (List (BitVec 8))) (k : IdentityKey)
    (hsess : st.session = some (x, g))
    (henc : SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
        ((CryptoVerification.E2E.pqxdhSessionParams W).sendAddrs g.party) m r g.session = (.ok msg, s))
    (hrem : g.session.remoteIdentity = some k)
    (htr : st.trusts k = true)
    (hpend : g.session.pendingPreKey = true) :
    pqSendModel W st m r =
      some (some ({ st with peerId := some k, session := some (x, { g with session := s }) },
        wirePrekey :: firstMessageBody x g.session msg)) := by
  unfold pqSendModel
  rw [hsess]; dsimp only
  rw [henc]; dsimp only
  rw [hrem]; dsimp only
  simp [htr, hpend]

set_option maxHeartbeats 600000 in
/-- Main image-free send witness theorem for `Natural/Bug16`, parameterized over any
`CliStoresSpqrOps` whose `otrEncryptEval` evaluates `natBug16OtrEncryptPure` (`natBug16MkgGen`). -/
theorem natBug16_send_exec_of_ops (sops : CliStoresSpqrOps)
    (hdec : sops.sessDec = sessDec)
    (henc : sops.sessEnc = sessEnc)
    (hdb : sops.sessDeserBounded = PoolDeserializeBounded)
    (hsb : sops.sessSerBounded = PoolSerializeBounded)
    (hotr : sops.otrEncryptEval = natBug16OtrEncryptPure)
    (hotrV : sops.otrPqrValid = LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps.otrPqrValid)
    (hsendT : sops.spqrSendTerminates =
      LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps.spqrSendTerminates)
    (hotrPre : sops.otrSendPre = fun _ _ _ _ => True) :
    let hops := defaultHrmModelOps natBug16ProtocolOps sops
      (hrmStackMax natBug16ProtocolOps sops)
    let fs0 := initFsState (cliProcessInputs natBug16SendInp)
    let cmd := Cmd.send (partyAddress .B)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.tree
      bug01SendSeed.toList bug01Plaintext ∧
    cliExecEval (cliRunEval hops) cmd fs0 bug01SendSeed.toList bug01Plaintext ≠
      pqxdhExpectedOutcome realPEParams natBug16SendInp
        (pqSendModel realPEParams synStA1 bug01Plaintext bug01SendSeed.toList) := by
  intro hops fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) synStA1 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  set pqr0 := bytesToKey32 synCleanDk.2.2
  obtain ⟨stA_pq1, salt1, pqMsg1, _, hSpqrSend, hpqLen, _⟩ :=
    spqrPq_firstMessage_send_recv realPEParams pqr0 bug01SendSeed
  have hSalt1 : salt1 = spqrFirstSalt realCrypto.F pqr0 :=
    pqxdhSpqr_send_firstSalt realPEParams pqr0 bug01SendSeed.toList hSpqrSend
  have hSpqrSendPan := spqrPq_sendPanics_false_of_send_some realPEParams
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug01SendSeed.toList hSpqrSend
  have h64 : 64 ≤ bug01SendSeed.toList.length := by decide
  have hpad : (spqrV1 realCrypto.F realPqxdhPrims.K).send
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) (coinsTapePad bug01SendSeed.toList) =
      some (stA_pq1, salt1, pqMsg1) := by
    have hEq := send_fst_coinsTapePad_64 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug01SendSeed.toList h64
    generalize ((pqxdhSpqrSession realPEParams).init .a2b pqr0) = st0 at hEq hSpqrSend ⊢
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel]
    rw [hEq]
    dsimp only [pqxdhSpqrSession, CryptoVerification.LibsignalSpqrV1.spqrV1Session,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith, realPEParams] at hSpqrSend
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq] at hSpqrSend
    exact hSpqrSend
  have hpan_b : CryptoVerification.LibsignalSpqrV1.sendPanicsB
      (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)
      (coinsTapePad bug01SendSeed.toList) = false := by
    have hEq := send_fst_coinsTapePad_64 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug01SendSeed.toList h64
    generalize ((pqxdhSpqrSession realPEParams).init .a2b pqr0) = st0 at hEq hSpqrSendPan ⊢
    rw [sendPanicsB_eq_sendPanicsPureB]
    unfold CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
    rw [hEq]
    dsimp only [pqxdhSpqrSession, CryptoVerification.LibsignalSpqrV1.spqrV1Session,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith, realPEParams] at hSpqrSendPan
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq] at hSpqrSendPan
    exact hSpqrSendPan
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStA1)
    (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList) (stdin := bug01Plaintext)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList) (stdin := bug01Plaintext)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList) (stdin := bug01Plaintext)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own := hstores.1
  have hpeer := hstores.2.2.2.1
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr
      (.initiate synX .A synMeA synBundleB synTInit synXA synGA synStA1_initiateState_eq)
  have hb := reachPqFor_session_clone_bounds hR rfl
  have hparts := sessionDataParts_reachPqFor hR rfl
  have hotr_extr := hlaws.otrExtract_ofSession synXA synGA (reachPqFor_senderChainClamped hR)
  set idA_key : IdentityKey := ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨synBundleB.idPub⟩⟩
  set otr0 : OutgoingTripleRatchet (List (BitVec 8)) :=
    ⟨synEphA, ⟨synPA.2, 0#32⟩, 0, (pqxdhSpqrSession realPEParams).init .a2b pqr0,
      currentVersion, idA_key, idB_key⟩
  have hotr_eq : natBug16ProtocolOps.otrExtract (.ofSession (pqSessionOf synXA synGA)) =
      .ok otr0 := by
    dsimp only [natBug16ProtocolOps]; exact hotr_extr
  set mkg0 := (ChainKey.mk synPA.2 0#32).messageKeys realCrypto.F
  set mkClean := mkg0.generateKeys realCrypto.F salt1
  set mkBug := natBug16MkgGen realCrypto.F mkg0 salt1
  set ctClean := aesCbcEncrypt realCrypto.E mkClean.cipherKey mkClean.iv bug01Plaintext
  set ctBug := aesCbcEncrypt realCrypto.E mkBug.cipherKey mkBug.iv bug01Plaintext
  set addrsClean := serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
  set smClean := SignalMessage.new realCrypto.F protoSignalCodec currentVersion mkClean.macKey
    addrsClean synEphA.publicKey 0#32 0#32 ctClean idA_key idB_key pqMsg1
  set smBug := fun serAddrs =>
    SignalMessage.new realCrypto.F protoSignalCodec currentVersion mkBug.macKey
      serAddrs synEphA.publicKey 0#32 0#32 ctBug idA_key idB_key pqMsg1
  set otr1 : OutgoingTripleRatchet (List (BitVec 8)) :=
    { otr0 with
      senderChainKey := ⟨bytesToKey32
        (CryptoGames.Ratchet.chainHmac realCrypto.F synPA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
      pqrState := stA_pq1 }
  have hotr_eval_any : ∀ serAddrs,
      sops.otrEncryptEval realCrypto.F realPqxdhPrims.K otr0
        bug01Plaintext serAddrs (coinsTapePad bug01SendSeed.toList) = .ok (smBug serAddrs, otr1) := by
    intro serAddrs; rw [hotr]; unfold natBug16OtrEncryptPure
    dsimp only [otr0]; rw [hpad]; rfl
  have hnew_le : otr1.pqrState.length ≤ 286196 :=
    topStateTight_length_le _ _ (topStateTight_send _ _ (reachPqFor_topStateTight hR) hpad)
  have hser_sd : PoolSerializeBounded []
      (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr1
        (.ofSession (pqSessionOf synXA synGA)))) :=
    hlaws.sessSerBounded_of_bounded [] _ (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hnew_le))
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hfs0_tree_eq : fs0.tree = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) synStA1 cmd []
        bug01SendSeed.toList bug01Plaintext))).tree := by
    dsimp only [fs0, natBug16SendInp, cmd]
    rw [← pqSendInputsFor_partyAddress]; rfl
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) synStA1 cmd []
        bug01SendSeed.toList bug01Plaintext))).entries :=
    congrArg Arm64.FsTree.entries hfs0_tree_eq
  have hres_own' : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hres_own
  have hpeer' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity fs0.entries [] rName =
      some (some idB_key) := by rw [hfs0_eq]; exact hpeer
  have hload' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev =
      some (some ([], some (.ofSession (pqSessionOf synXA synGA)))) := by
    rw [hfs0_eq]; exact hload
  have hserAddrs_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse lName (lDev.zeroExtend 32)
      rName (rDev.zeroExtend 32) = addrsClean := by
    have h := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_send_for realPEParams
      (partyAddress .A) (partyAddress .B) hpair .A
    rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress] at h
    exact h
  have hsmBug_len : ∀ serAddrs, (∀ a, serAddrs = some a → a.length ≤ 64) →
      (smBug serAddrs).serialized.length ≤ bug01Plaintext.length + 512 := fun serAddrs ha =>
    signalMessage_new_len_le (by omega : pqMsg1.length ≤ 64) ha
  have hp_len (Q : Party) :
      (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    cases Q <;> decide
  have hdom_enc : ratchetEncDom realCrypto.F realPqxdhPrims.K natBug16ProtocolOps sops
      fs0.tree bug01Plaintext rName rDev lName lDev [] [] [] bug01SendSeed.toList := by
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, fun bs hg hne => by
        rw [hdb]; rw [hfs0_tree_eq] at hg
        exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList)
          (stdin := bug01Plaintext) hlaws hpair hdom (by intro _ h; cases h)
          (by intro _ h; cases h) hg hne, ?_⟩
    intro prev curr hls
    rw [hdec, show fs0.tree.entries = fs0.entries from rfl, hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    refine ⟨by dsimp -zeta only [ProtoSessionData.ofSession, pqSessionOf, synGA,
                 SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
                 SessionState.setUnacknowledgedPreKeyMessage, Option.map, Option.getD,
                 IdentityKey.serialize, PublicKey.serialize]; simp,
      fun p hp0 => ?_, fun otr hotr' => ?_, ?_⟩
    · dsimp -zeta only [ProtoSessionData.ofSession, pqSessionOf, synGA,
        SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage] at hp0
      simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hp0
      subst hp0
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]
      rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
    · rw [hotr_eq] at hotr'; injection hotr' with hotr''; subst hotr''
      refine ⟨hb.2.2.2.2.2.2.1, ?_, fun _ => by rw [hotrPre]; trivial,
        fun _ => by rw [hotrPre]; trivial, fun serAddrs sm otr' henc' => ?_⟩
      · have hle := hb.2.2.2.1
        dsimp only [ProtoSessionData.ofSession, pqSessionOf, synGA] at hle
        exact Nat.le_trans hle (by decide)
      · rw [hotr_eval_any serAddrs] at henc'
        injection henc' with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
        refine ⟨by rw [hsb]; dsimp only [natBug16ProtocolOps]
                   rw [hlaws.otrSessionAfter_apply]; exact hser_sd,
          by rw [hsb]; exact hser_sd, fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun ha => ?_⟩
        unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.PksmNewBounded
          LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.optKyberLen
        dsimp only [natBug16ProtocolOps] at hun
        rw [hlaws.unackEval_ofSession hR rfl] at hun
        simp only [show synGA.session.pendingPreKey = true from rfl, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hun
        rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
        have hopt_le : (match kpkId, kyberCtOpt with
            | some _, some bs => 16 + bs.length | _, _ => 0) ≤ 1600 := by
          rw [← hkpk, ← hkyb]
          dsimp only [synXA, initiatorRecordExtras, Option.map, CryptoVerification.E2E.kyberKey]
          simp [synKyberCt0Vec.toList_length]
        have hsm_le := hsmBug_len serAddrs (fun a hEq => by have := ha a hEq; omega)
        have hpt1 : bug01Plaintext.length = 1 := rfl
        cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
    · intro opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
      dsimp only [natBug16ProtocolOps] at hun
      rw [hlaws.unackEval_ofSession hR rfl] at hun
      simp only [show synGA.session.pendingPreKey = true from rfl, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hun
      rcases hun with ⟨_, _, htvS, htvN, _, hkyb, _⟩
      refine ⟨by rw [← htvS, hb.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [← htvS, hb.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [← htvN]; decide,
        by rw [← hkyb]; intro bs hbs
           dsimp only [synXA, initiatorRecordExtras, Option.map, CryptoVerification.E2E.kyberKey] at hbs
           injection hbs with hbs'; subst hbs'
           simp [synKyberCt0Vec.toList_length]⟩
  have hfull_dom : ratchetEncFullDom realCrypto.F realPqxdhPrims.K natBug16ProtocolOps sops
      fs0.tree bug01Plaintext rName rDev lName lDev [] [] [] bug01SendSeed.toList := by
    refine ⟨hdom_enc, fun prev sd otr hls hotr' => ?_⟩
    rw [hdec, show fs0.tree.entries = fs0.entries from rfl, hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨_, rfl⟩
    rw [hotr_eq] at hotr'; injection hotr' with hotr''; subst hotr''
    refine ⟨hotrV.symm ▸ hlaws.otrPqrValid_topStateTight _ (reachPqFor_topStateTight hR),
      fun h => by dsimp only [otr0] at h; exact absurd h (by decide),
      Or.inr (hsendT.symm ▸ bug01_spqr_send_terminates pqr0)⟩
  set sA1 := { synGA.session with
    senderChain := some ⟨synEphA, ⟨bytesToKey32
      (CryptoGames.Ratchet.chainHmac realCrypto.F synPA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩⟩
    pqRatchetState := stA_pq1 }
  have hga1_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr1
      (.ofSession (pqSessionOf synXA synGA)) =
      .ofSession (pqSessionOf synXA { synGA with session := sA1 }) := by
    simp [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrChain,
      ProtoSessionData.ofSession, pqSessionOf,
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain,
      SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
      SessionState.setUnacknowledgedPreKeyMessage,
      synGA, sA1, otr1]
  set smBugA := smBug addrsClean
  let kybPay : Option CryptoGames.LibsignalSessionApi.KyberPayload :=
    synXA.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩
  set pksmBug := CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
    synXA.localRegistrationId synXA.pending.preKeyId synXA.pending.signedPreKeyId
    kybPay synXA.pending.baseKey idA_key smBugA
  have hsA1_eq : { (((SessionState.new currentVersion idA_key idB_key synPA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨synBundleB.spkPub⟩ synCleanDk.2.1).setSenderChain
      synEphA ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F synPA.2
        CryptoGames.Ratchet.chainKeySeed), 1#32⟩).setUnacknowledgedPreKeyMessage
      with pqRatchetState := stA_pq1 } = sA1 := by
    have hgen : ∀ (ver : BitVec 8) (iA iB : IdentityKey) (rk : BitVec 256)
        (pq0 pq1 : Bytes) (spk : PublicKey) (rck : ChainKey) (eph : KeyPair)
        (sck0 sck1 : ChainKey),
        { (((SessionState.new ver iA iB rk pq0).addReceiverChain spk rck).setSenderChain
            eph sck1).setUnacknowledgedPreKeyMessage with pqRatchetState := pq1 } =
        { (((SessionState.new ver iA iB rk pq0).addReceiverChain spk rck).setSenderChain
            eph sck0).setUnacknowledgedPreKeyMessage with
          senderChain := some ⟨eph, sck1⟩, pqRatchetState := pq1 } := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
    exact hgen currentVersion idA_key idB_key synPA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 ⟨synBundleB.spkPub⟩
      synCleanDk.2.1 synEphA ⟨synPA.2, 0#32⟩ _
  have hR1 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA { synGA with session := sA1, epoch := 1 } := by
    have hsend := ReachablePqxdhSessionFor.send bug01Plaintext bug01SendSeed.toList hR
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq hR rfl; omega)
    have hmod_step : ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
        realPEParams (partyAddress .A) (partyAddress .B)).send synGA bug01Plaintext
        bug01SendSeed.toList).1 = { synGA with session := sA1, epoch := 1 } := by
      have hEnc := firstMessage_encrypt_ok_local realCrypto protoSignalCodec
        (pqxdhSpqrSession realPEParams) idA_key idB_key ⟨synBundleB.spkPub⟩ synCleanDk.2.1
        synPA synEphA ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1
        bug01Plaintext bug01SendSeed.toList addrsClean hSpqrSend hSpqrSendPan
      rw [hsA1_eq] at hEnc
      unfold CryptoGames.LibsignalSession.Params.send
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress]
      dsimp -zeta only [CryptoVerification.E2E.pqxdhSessionParams,
        CryptoGames.LibsignalSession.Params.sendAddrs, synGA]
      rw [show realPEParams.C = realCrypto from rfl, hEnc]
      rfl
    rwa [hmod_step] at hsend
  have henc_val : ratchetEncEval realCrypto.F realPqxdhPrims.K natBug16ProtocolOps sops
      fs0.entries bug01Plaintext rName rDev lName lDev [] [] [] bug01SendSeed.toList =
      .ok (.preKey pksmBug smBugA.addresses, [], [(rName, idB_key.publicKey.serialize)],
        [(addressTextBytes rName rDev,
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => synXA)
            { synGA with session := sA1 })]) := by
    unfold ratchetEncEval
    rw [hdec, hload']; dsimp -zeta only
    rw [hotr_eq]; dsimp -zeta only
    have hrem_ne : (ProtoSessionData.ofSession (pqSessionOf synXA synGA)).remoteIdentityPublic.isEmpty =
        false := by
      dsimp -zeta only [ProtoSessionData.ofSession, pqSessionOf, synGA,
        SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, Option.map, Option.getD,
        IdentityKey.serialize, PublicKey.serialize]
      rfl
    have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        (ProtoSessionData.ofSession (pqSessionOf synXA synGA)).remoteIdentityPublic =
        .ok idB_key := by
      dsimp -zeta only [ProtoSessionData.ofSession, pqSessionOf, synGA,
        SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, Option.map, Option.getD,
        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey,
        IdentityKey.serialize, PublicKey.serialize, PublicKey.deserialize]
      simp only [CryptoGames.LibsignalSession.djbType, ne_eq, Except.map]
      exact congrArg Except.ok (congrArg IdentityKey.mk (congrArg PublicKey.mk
        (Subtype.ext (by dsimp only [List.Vector.toList]; rw [List.take_of_length_le (by simp)]))))
    simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_dec, Except.map]
    have hunack : natBug16ProtocolOps.unackEval (.ofSession (pqSessionOf synXA synGA)) =
        some (some (synXA.pending.preKeyId, synXA.kyber.map (·.preKeyId),
          0#64, 0#32, synXA.pending.baseKey, synXA.kyber.map (·.ciphertext),
          synXA.pending.signedPreKeyId)) := by
      dsimp only [natBug16ProtocolOps]
      rw [hlaws.unackEval_ofSession hR rfl, hb.2.2.2.2.2.2.2.2.2.1]; rfl
    rw [hunack]; dsimp -zeta only
    have htv_ok : ((0#64 + 2592000#64 : BitVec 64).slt 0#64) = false := by decide
    simp only [htv_ok, show (otr0.senderChainKey.index == BitVec.allOnes 32) = false from rfl,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [show otr0.pqrState = (pqxdhSpqrSession realPEParams).init .a2b pqr0 from rfl, hpan_b]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hserAddrs_eq, hotr_eval_any]; dsimp -zeta only
    have hpksm_ok : ∀ ky, natBug16ProtocolOps.pksmBuild otr1.sessionVersion
        (ProtoSessionData.ofSession (pqSessionOf synXA synGA)).localRegistrationId
        synXA.pending.preKeyId synXA.pending.signedPreKeyId ky
        synXA.pending.baseKey otr1.localIdentityKey smBugA =
        .ok (CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
          synXA.localRegistrationId synXA.pending.preKeyId synXA.pending.signedPreKeyId
          ky synXA.pending.baseKey idA_key smBugA) := fun ky => by
      dsimp only [natBug16ProtocolOps]; rw [hlaws.pksmBuild_eq]; rfl
    rw [hpksm_ok]; dsimp only
    unfold ratchetEncFinish
    rw [hpeer']; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hser_eq : sops.sessEnc []
        (some (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr1
          (.ofSession (pqSessionOf synXA synGA)))) =
        some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => synXA)
          { synGA with session := sA1 }) := by
      rw [henc, hga1_eq]; exact hlaws.sessEnc_curr hR1 rfl
    rw [hser_eq]
    rfl
  have hsmBugA_len : smBugA.serialized.length ≤ bug01Plaintext.length + 512 :=
    hsmBug_len addrsClean (by
      intro a ha
      have h1 := LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .B)
      rw [show addrsClean = some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
          (partyAddress .A) (partyAddress .B)) from h1] at ha
      injection ha with ha'; subst ha'; decide)
  have hcm_len : ∀ cm c1 c2 c3,
      ratchetEncEval realCrypto.F realPqxdhPrims.K natBug16ProtocolOps sops
        fs0.entries bug01Plaintext rName rDev lName lDev [] [] [] bug01SendSeed.toList =
        .ok (cm, c1, c2, c3) →
      cmSerializedLen cm ≤ bug01Plaintext.length + 65536 := by
    intro cm c1 c2 c3 hok
    rw [henc_val] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
    dsimp only [cmSerializedLen, pksmBug]
    unfold CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
      CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode IdentityKey.serialize
    dsimp only; simp only [List.length_cons, List.length_append]
    have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
        (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤ 11 := by
      cases o with
      | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
      | some v =>
        unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
        rw [List.length_append, prostKey_len_one (by omega),
          prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
        have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat)
        unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
    have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (pk : PublicKey) :
        (CryptoGames.LibsignalSessionApi.Prost.bytesField t (some pk.serialize)).length ≤ 45 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append, prostKey_len_one ht,
        show pk.serialize.length = 33 by simp [PublicKey.serialize], prostVarint_len_one (by omega)]
      omega
    have hf4 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some smBugA.serialized)).length ≤
        smBugA.serialized.length + 11 := by
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append, prostKey_len_one (by omega),
        prostVarint_eq_encodeVarint (by simp [bug01Plaintext] at hsmBugA_len; omega)]
      have := varintAux_len_le 10 (BitVec.ofNat 64 smBugA.serialized.length)
      unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
    have hf78 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (kybPay.map (·.preKeyId))).length +
        (CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (kybPay.map (·.ciphertext))).length ≤ 1600 := by
      dsimp only [kybPay, synXA, initiatorRecordExtras, Option.map, CryptoVerification.E2E.kyberKey]
      have := hu 7 (by omega) (some synBundleB.kpkId)
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append, prostKey_len_one (by omega),
        show (8#8 :: synKyberCt0Vec.toList).length = 1569 by simp [synKyberCt0Vec.toList_length],
        prostVarint_eq_encodeVarint (by decide),
        show (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length = 2
          from rfl]
      omega
    have hu1 := hu 1 (by omega) synXA.pending.preKeyId
    have hb2 := hb33 2 (by omega) synXA.pending.baseKey
    have hb3 := hb33 3 (by omega) idA_key.publicKey
    have hu5 := hu 5 (by omega) (some synXA.localRegistrationId)
    have hu6 := hu 6 (by omega) (some synXA.pending.signedPreKeyId)
    omega
  have henc_dom_eq : hops.encDom =
      ratchetEncFullDom realCrypto.F realPqxdhPrims.K natBug16ProtocolOps sops :=
    defaultHrmModelOps_encDom natBug16ProtocolOps sops (hrmStackMax natBug16ProtocolOps sops)
  have henc_eval_eq : hops.encEval =
      ratchetEncEval realCrypto.F realPqxdhPrims.K natBug16ProtocolOps sops :=
    defaultHrmModelOps_encEval natBug16ProtocolOps sops (hrmStackMax natBug16ProtocolOps sops)
  have hrun_eval : cliRunEval hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd bug01Plaintext) bug01SendSeed.toList =
      .ok ({ identityPeers := [(rName, idB_key.publicKey.serialize)],
             sessions := [(addressTextBytes rName rDev,
               CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => synXA)
                 { synGA with session := sA1 })] },
        encodeSendWire (.preKey pksmBug smBugA.addresses)) :=
    cliRunEval_send_eq hops fs0.entries rName rDev lName lDev bug01Plaintext bug01SendSeed.toList
      (.preKey pksmBug smBugA.addresses) [] [(rName, idB_key.publicKey.serialize)]
      [(addressTextBytes rName rDev,
        CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => synXA)
          { synGA with session := sA1 })]
      hres_own' (henc_eval_eq.symm ▸ henc_val)
  have hrun_dom : cliRunDom hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd bug01Plaintext) bug01SendSeed.toList :=
    cliRunDom_send_of hops fs0.tree rName rDev lName lDev bug01Plaintext bug01SendSeed.toList
      (by rw [hfs0_tree_eq]; exact hdvr.1 [] nofun) hres_own'
      (henc_dom_eq.symm ▸ hfull_dom) (henc_eval_eq.symm ▸ hcm_len)
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (partyAddress .B) fs0 bug01SendSeed.toList bug01Plaintext
    (validCliAddress_of_pair hpair .B) rfl (by decide) (by decide) (by decide)
    hrun_dom
    (by
      intro st' out hok
      rw [hrun_eval] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
      rw [hfs0_tree_eq]
      exact (commit_peer_session_fsView_for (W := realPEParams)
        (aA := partyAddress .A) (aB := partyAddress .B) (st := synStA1)
        (cmd := cmd) (extra := []) (coins := bug01SendSeed.toList) (stdin := bug01Plaintext) hpair
        (by intro _ h; cases h) (by intro _ h; cases h) idB_key synXA
        { synGA with session := sA1 }
        (by have := reachPqFor_encodeRecord_le_1209331_of_eq (g := { synGA with session := sA1 })
              hR1 rfl
            unfold Arm64.FS_SAFE_MAX_FILESIZE; omega)).1)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_eval]; dsimp -zeta only
  let stA2 : PqParty :=
    { synStA1 with peerId := some idB_key, session := some (synXA, { synGA with session := sA1 }) }
  have hSendMod : pqSendModel realPEParams synStA1 bug01Plaintext bug01SendSeed.toList =
      some (some (stA2, wirePrekey :: firstMessageBody synXA synGA.session smClean)) := by
    have hEnc := firstMessage_encrypt_ok_local realCrypto protoSignalCodec
      (pqxdhSpqrSession realPEParams) idA_key idB_key ⟨synBundleB.spkPub⟩ synCleanDk.2.1
      synPA synEphA ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1
      bug01Plaintext bug01SendSeed.toList addrsClean hSpqrSend hSpqrSendPan
    rw [hsA1_eq] at hEnc
    exact pqSendModel_of_enc realPEParams synStA1 bug01Plaintext bug01SendSeed.toList
      synXA synGA smClean sA1 idB_key rfl
      (by rw [show realPEParams.C = realCrypto from rfl]; exact hEnc) rfl
      (by simp [synStA1, PqParty.trusts, idB_key]) rfl
  rw [hSendMod]
  unfold pqxdhExpectedOutcome CryptoVerification.SignalSession.observe
  dsimp -zeta only [Option.map]
  intro hEq
  injection hEq with _ hStdout _
  have hBugWire : encodeSendWire (.preKey pksmBug smBugA.addresses) =
      wirePrekey :: firstMessageBody synXA synGA.session smBugA := rfl
  rw [hBugWire] at hStdout
  injection hStdout with _ hBody
  have hCtEq : ctBug = ctClean :=
    firstMessageBody_eq_imp_ciphertext_eq realCrypto.F synXA synGA.session currentVersion
      mkBug.macKey mkClean.macKey addrsClean synEphA.publicKey 0#32 0#32 ctBug ctClean
      (aesCbcEncrypt_1_length realCrypto.E _ _ _) (aesCbcEncrypt_1_length realCrypto.E _ _ _)
      idA_key idB_key pqMsg1 hBody
  dsimp only [ctBug, ctClean, mkBug, mkClean, mkg0] at hCtEq
  rw [hSalt1] at hCtEq
  exact natBug16_ct_ne_clean hCtEq

/-- Concrete `CliStoresSpqrOps` for `Natural/Bug16` using `natBug16MkgGen`. -/
@[expose] noncomputable def natBug16StoresSpqrOps : CliStoresSpqrOps :=
  LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps sessDec sessEnc
    PoolDeserializeBounded PoolSerializeBounded
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliSpqrSendBudgets
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliSessCodecPhys
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliSessCodecSlots
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliKeyCodecPhys
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliKeyCodecSlots
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliDecodeMaxPhys
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliDecodeMaxSlots
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliAddEpochMaxPhys
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliAddEpochMaxSlots
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliCallocStack
    LibsignalBinary.Proofs.Cli.LinkBudgets.cliHookStack
    (mkgGen := natBug16MkgGen)

/-- Closed HRM stack bound for `Natural/Bug16`. -/
@[expose] noncomputable def natBug16HrmStack : Nat :=
  hrmStackMax natBug16ProtocolOps natBug16StoresSpqrOps

/-- `CliHrmModelOps` for `Natural/Bug16` (`defaultHrmModelOps` at `natBug16ProtocolOps` /
`natBug16StoresSpqrOps`). -/
@[expose] noncomputable def natBug16Hops : CliHrmModelOps :=
  defaultHrmModelOps natBug16ProtocolOps natBug16StoresSpqrOps natBug16HrmStack

/-- Concrete send witness theorem for `Natural/Bug16` at `natBug16Hops`. -/
theorem natBug16_send_exec :
    let fs0 := initFsState (cliProcessInputs natBug16SendInp)
    let cmd := Cmd.send (partyAddress .B)
    cliExecPre (cliRunDom natBug16Hops) (cliRunEval natBug16Hops) cmd fs0.tree
      bug01SendSeed.toList bug01Plaintext ∧
    cliExecEval (cliRunEval natBug16Hops) cmd fs0 bug01SendSeed.toList bug01Plaintext ≠
      pqxdhExpectedOutcome realPEParams natBug16SendInp
        (pqSendModel realPEParams synStA1 bug01Plaintext bug01SendSeed.toList) :=
  natBug16_send_exec_of_ops natBug16StoresSpqrOps rfl rfl rfl rfl rfl rfl rfl rfl

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Witness
