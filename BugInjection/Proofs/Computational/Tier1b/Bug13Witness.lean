/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
public import BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts

/-!
# Image-Free Computational Witness for `Synthetic/Bug13` (`synthetic-signal-msg-canonical-mac`)

Constructs a concrete valid post-`init` initiator `PqParty` (`bug13StA1`) and a non-canonical
whisper `SignalMessage` (`bug13WireBody`, identical to a valid canonical message `bug13SmCanon`
except that the leading version byte `0x44` is changed to `0x4f` while keeping the original
8-byte MAC tag), proving:
1. `bug13_stA1_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug13StA1`.
2. `spqrStateNoEkSentCt1_initA`: fresh `.a2b` `spqrV1Init` states decode to `.keysUnsampled`,
   discharging `spqr::recv` without `SampleNttExcuseCtx` on `bug13PqMsg = [0x02, 0x01, 0x00]`.
3. `bug13_tryFrom_clean` / `bug13_tryFrom_mutant`: clean `SignalMessage.tryFrom` retains the
   raw `0x4f` wire bytes whereas `bug13SignalMessageTryFrom` canonicalizes `0x4f` back to `0x44`.
4. `bug13_clean_model_none`: clean `pqRecvWhisperModel` rejects `bug13WireBody` (`some none`,
   `exit 1`) because the 8-byte truncated SHA-256 HMAC under `0x4f` differs from `0x44`
   (certified via `RealCryptoCerts` + `rfl_kernel` with zero `Symbolic.*` imports).
5. `bug13_ratchetDecSignal_ok`: mutant `ratchetDecSignalDom` holds and `ratchetDecSignalEval`
   accepts `bug13SmCanon`, returning plaintext `[0x42#8]` (`exit 0 ≠ exit 1`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug13Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT x25519PubFromSecretRef x25519Ref)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageType PrivateKey PublicKey
  RatchetState SessionState ShaCompress SignalMessage SignalProtocolError TripleRatchet
  aesCbcDecrypt aesCbcEncrypt computeMac currentVersion initializeInitiatorSession
  macLength preKyberVersion serializeContent versionByte
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator ChainParams Direction PqRatchetState PqRatchetStatePB
  ProtoAuthenticator States V1State Version VersionNegotiationPB
  decodeState initInner pbToPqRatchetState recv spqrAuthApi spqrDeps spqrHkdfWith
  spqrPolyApi spqrV1 spqrV1Init spqrV1Init_eq
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives addrsOk_refl aesCbcDecrypt_aesCbcEncrypt'
  djbKey honestBundle initiateInput initiateKemCoins initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 pqxdhSessionParams
  pqxdhSpqrSession realUnreachedPrims rootCreateChain_honest serializedPartyAddresses
  toU8 u8Vec vecU8 wireWhisper
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain
  cliProcessInputs encodeDir fileCapBytes filesOf fsView
  maxPlaintextBytes observe partyAddress pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey computeMac_length dh_base_ne_zero encT_injective
  tryFrom_new verifyMacWithAddresses_new
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_length_le topStateTight_recv
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (spqrStateNoEkSentCt1)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDomWith cliRunEvalWith)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  evalTryDecryptWithState ratchetDecSignalDom ratchetDecSignalEval ratchetIsSelfSend
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  chainsOk_of_ratEvalDhRatchetStep dirValidRead_pqInputsFor
  reachPqFor_encodeRecord_le_1209331_of_eq reachPqFor_session_clone_bounds
  sessionDataBounded_of_parts sessionDataParts_ratTryDecrypt sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  keyToBytes32_bytesToKey32 storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre defaultHrmModelOps reachPqFor_senderChainClamped
  sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty pqRecvInputsFor
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts (
  certSk1 certSk3 certSk4 certSk6 certSk6Bytes certPk1 certPk3 certPk4
  certDh14 certDh36 certDh46
  certSk1_clamped certSk3_clamped certSk4_clamped certSk6_clamped
  certPk1_eq_ref certPk3_eq_ref certPk4_eq_ref
  certDh14_eq_ref certDh63_eq_ref certDh64_eq_ref
  certKyberEncaps_e0
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (
  compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length
  compKyberSs0 compKyberSs0_length
)

/-! ## 1. Mutated `SignalMessage::try_from` Model (`Synthetic/Bug13`) -/

/-- Exact pure model of `Bug13`'s patched `SignalMessage::try_from`: after protobuf decoding,
re-encodes `(((v & 0xF) << 4) | 4) :: encode(proto) ++ mac` into `serialized`. -/
@[expose] def bug13SignalMessageTryFrom (value : List (BitVec 8)) :
    Except SignalProtocolError SignalMessage := do
  if value.length < macLength + 1 then throw (.ciphertextMessageTooShort value.length)
  let v := (value.headD 0) >>> 4
  if v < preKyberVersion then throw (.legacyCiphertextVersion v)
  if currentVersion < v then throw (.unrecognizedCiphertextVersion v)
  let some p := protoSignalCodec.decode ((value.take (value.length - macLength)).drop 1)
    | throw .invalidProtobufEncoding
  let canonical : List (BitVec 8) :=
    (((v &&& 0x0f#8) <<< 4) ||| currentVersion) ::
      protoSignalCodec.encode p ++ value.drop (value.length - macLength)
  let some rk := p.ratchetKey | throw .invalidProtobufEncoding
  let senderRatchetKey ← PublicKey.deserialize rk
  let some counter := p.counter | throw .invalidProtobufEncoding
  let some ciphertext := p.ciphertext | throw .invalidProtobufEncoding
  return { messageVersion := v, senderRatchetKey, counter,
           previousCounter := p.previousCounter.getD 0, ciphertext,
           pqRatchet := p.pqRatchet.getD [], addresses := p.addresses,
           serialized := canonical }

/-- Mutated `CliProtocolModelOps` SPQR recv termination predicate for `Bug13`
(no `SampleNTT` excuse, `spqrStateNoEkSentCt1` SPQR recv termination, non-panicking `spqr::recv`). -/
@[expose] def bug13SpqrRecvTerminates (stBs msgBs : List (BitVec 8)) : Prop :=
  spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K stBs ∧
  (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic =
    false

/-! ## 2. `decodeState` & `spqrStateNoEkSentCt1` for Fresh `.a2b` `spqrV1Init` -/

private def initPbA (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    versionNegotiation := some {
      authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    chain := none }

private theorem isEmpty_false_32 {bs : Bytes} (h : bs.length = 32) : bs.isEmpty = false := by
  cases bs with | nil => contradiction | cons _ _ => rfl

private theorem encBytes32 (tag : BitVec 32) {bs : Bytes} (h : bs.length = 32) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField tag bs =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited ++ [0x20#8] ++ bs := by
  simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField, isEmpty_false_32 h,
    Bool.false_eq_true, ↓reduceIte, CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesUncond, h]
  rfl

private theorem takeExact_app :
    ∀ (xs ys : Bytes), CryptoVerification.LibsignalSpqrV1.Proto.takeExact xs.length (xs ++ ys) =
      .ok (xs, ys)
  | [], _ => rfl
  | _ :: xs, ys => by
    simp [CryptoVerification.LibsignalSpqrV1.Proto.takeExact, takeExact_app xs ys,
      Bind.bind, Except.bind]

private theorem mergeBytes32 {bs : Bytes} (h : bs.length = 32) (after : Bytes) :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes .lengthDelimited (0x20#8 :: (bs ++ after)) =
      .ok (bs, after) := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType
  have hv : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint (0x20#8 :: (bs ++ after)) =
      .ok (0x20#64, bs ++ after) := rfl
  rw [hv]; dsimp only [Bind.bind, Except.bind]
  rw [show (0x20#64 : BitVec 64).toNat = bs.length from h.symm]
  exact takeExact_app bs after

private theorem mergeMsg_lt128 {M : Type}
    (mf : M → BitVec 32 → CryptoVerification.LibsignalSpqrV1.Proto.WireType → Bytes → Nat →
      Except CryptoVerification.LibsignalSpqrV1.Proto.DecodeErr (M × Bytes))
    (m m' : M) (b : BitVec 8) (sub after : Bytes) (d d' : Nat) (hd : d = d' + 1)
    (hb : b < 0x80#8) (hlen : sub.length = b.toNat)
    (hloop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop mf b.toNat m sub d' = .ok m') :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage mf .lengthDelimited m (b :: (sub ++ after))
      d = .ok (m', after) := by
  subst hd
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType
  have hwt : (CryptoVerification.LibsignalSpqrV1.Proto.WireType.lengthDelimited !=
      CryptoVerification.LibsignalSpqrV1.Proto.WireType.lengthDelimited) = false := rfl
  have hvar : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint (b :: (sub ++ after)) =
      .ok (b.zeroExtend 64, sub ++ after) := by
    have hacc : (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0)) = b.zeroExtend 64 := by
      have hall : ∀ x : BitVec 8, x < 0x80#8 →
          (0#64 ||| ((x &&& 0x7f#8).zeroExtend 64 <<< 0)) = x.zeroExtend 64 := by decide
      exact hall b hb
    change (if b < 0x80#8 then
      Except.ok (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0), sub ++ after) else _) = _
    simp only [hb, ↓reduceIte, hacc]
  have hze : (b.zeroExtend 64).toNat = b.toNat := by
    have hall : ∀ x : BitVec 8, (x.zeroExtend 64).toNat = x.toNat := by decide
    exact hall b
  rw [hwt, hvar]; dsimp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [hze, ← hlen, takeExact_app]; dsimp only; rw [hlen, hloop]; rfl

private theorem decodeState_initA (pqr0 : BitVec 256) :
    let ak := keyToBytes32 pqr0
    let auth0 := Authenticator.new realCrypto.F ak 1#64
    decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) =
    .ok (initPbA ak auth0.rootKey auth0.macKey) := by
  intro ak auth0
  have hak : ak.length = 32 := by simp [ak, keyToBytes32]
  have hkdf64 (ikm info : Bytes) :
      (CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked realCrypto.F
        (List.replicate 32 0) ikm info 64).length = 64 := by
    unfold CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked CryptoGames.HKDF.hkdfExpand
    rw [show (64 + 31) / 32 = 2 by decide, List.length_take,
      LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdfBlocks_flatten_length]
    decide
  have hrk : auth0.rootKey.length = 32 := by
    dsimp only [auth0, Authenticator.new, Authenticator.update]
    rw [List.length_take, hkdf64]; decide
  have hmk : auth0.macKey.length = 32 := by
    dsimp only [auth0, Authenticator.new, Authenticator.update]
    rw [List.length_drop, hkdf64]
  have hInitEq : (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
      (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
        (initPbA ak auth0.rootKey auth0.macKey) := by
    obtain ⟨st, hok, heq, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b pqr0
    have hspqr : (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
        spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0 := rfl
    rw [hspqr, heq]
    have hdir : CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection .a2b = .a2b := rfl
    have hinit : CryptoVerification.LibsignalSpqrV1.initialState
        (spqrDeps realCrypto.F realPqxdhPrims.K)
        (CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams false .a2b pqr0) =
        .ok ((spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
          (initPbA ak auth0.rootKey auth0.macKey)) := by
      unfold CryptoVerification.LibsignalSpqrV1.initialState
        CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams
        initInner CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic
      rw [hdir]; rfl
    rw [hinit] at hok; injection hok with hst; exact hst.symm
  rw [hInitEq]
  set rk := auth0.rootKey
  set mk := auth0.macKey
  let authRaw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
  have hAuthEnc : ProtoAuthenticator.encodeRaw { rootKey := rk, macKey := mk } = authRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 2#32 .lengthDelimited =
        [0x12#8] := rfl
    simp [ProtoAuthenticator.encodeRaw, encBytes32 1#32 hrk, encBytes32 2#32 hmk,
      hk1, hk2, authRaw]
  have hAuthLen : authRaw.length = 68 := by simp [authRaw, hrk, hmk]
  have hAuthLoop :
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop ProtoAuthenticator.mergeField
        68 default authRaw 96 = .ok { rootKey := rk, macKey := mk } := by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    dsimp only [authRaw]
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes32 hrk]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x12#8 :: 0x20#8 :: mk) =
        .ok ((2#32, .lengthDelimited), 0x20#8 :: (mk ++ [])) := by simp [List.append_nil]; rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte,
      mergeBytes32 hmk]
    rfl
  let ucRaw := 0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: authRaw
  have hUcEnc : V1State.Unchunked.KeysUnsampled.encodeRaw
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } = ucRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeUint64Field 1#32 1#64 =
        [0x08#8, 0x01#8] := rfl
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 2#32 .lengthDelimited =
        [0x12#8] := rfl
    simp [V1State.Unchunked.KeysUnsampled.encodeRaw, hk1,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hk2, hAuthEnc, hAuthLen, ucRaw]
    rfl
  have hUcLen : ucRaw.length = 72 := by simp [ucRaw, hAuthLen]
  have hUcLoop :
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
        V1State.Unchunked.KeysUnsampled.mergeField 72 default ucRaw 97 =
        .ok { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } := by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    dsimp only [ucRaw]
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: authRaw) =
        .ok ((1#32, .varint), 0x01#8 :: 0x12#8 :: 0x44#8 :: authRaw) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.Unchunked.KeysUnsampled.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    have hv1 : CryptoVerification.LibsignalSpqrV1.Proto.mergeUint64 .varint
        (0x01#8 :: 0x12#8 :: 0x44#8 :: authRaw) =
        .ok (1#64, 0x12#8 :: 0x44#8 :: authRaw) := rfl
    rw [hv1]; dsimp only
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x12#8 :: 0x44#8 :: authRaw) =
        .ok ((2#32, .lengthDelimited), 0x44#8 :: (authRaw ++ [])) := by simp [List.append_nil]; rfl
    have hda : (default : V1State.Unchunked.KeysUnsampled).auth = none := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Unchunked.KeysUnsampled.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hda]
    rw [mergeMsg_lt128 ProtoAuthenticator.mergeField default { rootKey := rk, macKey := mk }
      0x44#8 authRaw [] 97 96 rfl (by decide) hAuthLen hAuthLoop]
    rfl
  let kuRaw := 0x0a#8 :: 0x48#8 :: ucRaw
  have hKuEnc : V1State.Chunked.KeysUnsampled.encodeRaw
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } = kuRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    simp [V1State.Chunked.KeysUnsampled.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hk1, hUcEnc, hUcLen, kuRaw]
    rfl
  have hKuLen : kuRaw.length = 74 := by simp [kuRaw, hUcLen]
  have hKuLoop :
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
        V1State.Chunked.KeysUnsampled.mergeField 74 default kuRaw 98 =
        .ok { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } := by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    dsimp only [kuRaw]
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x48#8 :: ucRaw) =
        .ok ((1#32, .lengthDelimited), 0x48#8 :: (ucRaw ++ [])) := by simp [List.append_nil]; rfl
    have hdu : (default : V1State.Chunked.KeysUnsampled).uc = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.KeysUnsampled.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [hdu]
    rw [mergeMsg_lt128 V1State.Unchunked.KeysUnsampled.mergeField default
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } }
      0x48#8 ucRaw [] 98 97 rfl (by decide) hUcLen hUcLoop]
    rfl
  let v1Raw := 0x0a#8 :: 0x4a#8 :: kuRaw
  have hV1Enc : V1State.encodeRaw { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } = v1Raw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    simp [V1State.encodeRaw, V1State.InnerState.encode,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hk1, hKuEnc, hKuLen, v1Raw]
    rfl
  have hV1Len : v1Raw.length = 76 := by simp [v1Raw, hKuLen]
  have hV1Loop :
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop V1State.mergeField 76 default
        v1Raw 99 = .ok { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } := by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    dsimp only [v1Raw]
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x4a#8 :: kuRaw) =
        .ok ((1#32, .lengthDelimited), 0x4a#8 :: (kuRaw ++ [])) := by simp [List.append_nil]; rfl
    have hdi : (default : V1State).innerState = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.mergeField, V1State.InnerState.merge]
    rw [hdi]; simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Chunked.KeysUnsampled.mergeField default
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }
      0x4a#8 kuRaw [] 99 98 rfl (by decide) hKuLen hKuLoop]
    rfl
  let vn : VersionNegotiationPB :=
    { authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
  let vnRaw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])
  have hVnEnc : VersionNegotiationPB.encodeRaw vn = vnRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hdir : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 2#32 0#32 = [] := rfl
    have htail : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 3#32 1#32 ++
        CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
          CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw 4#32
          (some { maxJump := 0#32, maxOooKeys := 0#32 }) = [0x18#8, 0x01#8, 0x22#8, 0x00#8] := rfl
    simp [VersionNegotiationPB.encodeRaw, encBytes32 1#32 hak, hk1, hdir, htail, vn, vnRaw]
  have hVnLen : vnRaw.length = 38 := by simp [vnRaw, hak]
  have hVnLoop :
      CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop VersionNegotiationPB.mergeField
        38 default vnRaw 99 = .ok vn := by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    dsimp only [vnRaw]
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes32 hak]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey [0x18#8, 0x01#8, 0x22#8, 0x00#8] =
        .ok ((3#32, .varint), [0x01#8, 0x22#8, 0x00#8]) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField]
    simp only [show (3#32 == (1#32 : BitVec 32)) = false from rfl,
      show (3#32 == (2#32 : BitVec 32)) = false from rfl,
      show (3#32 == (3#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    have hv3 : CryptoVerification.LibsignalSpqrV1.Proto.mergeInt32 .varint [0x01#8, 0x22#8, 0x00#8] =
        .ok (1#32, [0x22#8, 0x00#8]) := rfl
    rw [hv3]; dsimp only
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk4 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey [0x22#8, 0x00#8] =
        .ok ((4#32, .lengthDelimited), [0x00#8]) := rfl
    rw [hk4]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [show (4#32 == (1#32 : BitVec 32)) = false from rfl,
      show (4#32 == (2#32 : BitVec 32)) = false from rfl,
      show (4#32 == (3#32 : BitVec 32)) = false from rfl,
      show (4#32 == (4#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    have hdcp : (default : VersionNegotiationPB).chainParams = none := rfl
    rw [hdcp]
    have hcp : CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage
        CryptoVerification.LibsignalSpqrV1.ChainParamsPB.mergeField .lengthDelimited default
        [0x00#8] 99 = .ok ({ maxJump := 0#32, maxOooKeys := 0#32 }, []) := rfl
    rw [hcp]; rfl
  let topRaw := 0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: v1Raw))
  have hTopEnc : (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState (initPbA ak rk mk) = topRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hk3 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 3#32 .lengthDelimited =
        [0x1a#8] := rfl
    simp [spqrDeps, pbToPqRatchetState, initPbA,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      PqRatchetState.Inner.encode, CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hk1, hk3, hVnEnc, hVnLen, hV1Enc, hV1Len, topRaw, vn]
    rfl
  have hTopLen : topRaw.length = 118 := by simp [topRaw, vnRaw, hak, hV1Len]
  rw [hTopEnc]
  dsimp only [decodeState, spqrDeps, CryptoVerification.LibsignalSpqrV1.Proto.decodeState,
    PqRatchetState.decode, CryptoVerification.LibsignalSpqrV1.Proto.decodeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.RECURSION_LIMIT]
  rw [show topRaw.isEmpty = false from rfl, hTopLen]
  dsimp only [Bool.false_eq_true, ↓reduceIte, topRaw]
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: v1Raw))) =
      .ok ((1#32, .lengthDelimited), 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: v1Raw))) := rfl
  have hdef_vn : (default : PqRatchetState).versionNegotiation = none := rfl
  have hdef_in : (default : PqRatchetState).inner = none := rfl
  rw [hk1]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
  simp only [hdef_vn, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
  rw [mergeMsg_lt128 VersionNegotiationPB.mergeField default vn
    0x26#8 vnRaw (0x1a#8 :: 0x4c#8 :: v1Raw) 100 99 rfl (by decide) hVnLen hVnLoop]
  dsimp only; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x1a#8 :: 0x4c#8 :: v1Raw) =
      .ok ((3#32, .lengthDelimited), 0x4c#8 :: (v1Raw ++ [])) := by simp [List.append_nil]; rfl
  rw [hk2]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    PqRatchetState.Inner.merge]
  simp only [hdef_in, show (3#32 == (1#32 : BitVec 32)) = false from rfl,
    show (3#32 == (2#32 : BitVec 32)) = false from rfl,
    show (3#32 == (3#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [mergeMsg_lt128 V1State.mergeField default
    { innerState := some (.keysUnsampled
        { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    0x4c#8 v1Raw [] 100 99 rfl (by decide) hV1Len hV1Loop]
  rfl

/-- Fresh `.a2b` `spqrV1Init` states decode to `.keysUnsampled`, so `spqrStateNoEkSentCt1` holds. -/
theorem spqrStateNoEkSentCt1_initA (pqr0 : BitVec 256) :
    spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) := by
  intro statePb pb st0 hdec hinner hfrom s hs
  rw [decodeState_initA pqr0] at hdec
  injection hdec with hstPb; subst hstPb
  dsimp only [initPbA] at hinner
  injection hinner with hpb; subst hpb
  subst hs
  unfold States.from_pb at hfrom
  dsimp only [States.from_pb] at hfrom
  cases hfrom

/-- 3-byte SPQR v2 preamble (`version = 2 > 1, epoch = 1, index = 0`): triggers the
`msg.version > currentVersion` branch of `spqr::recv`, returning `key = some []` (`salt = none`)
with zero ML-KEM calls. -/
@[expose] def bug13PqMsg : List (BitVec 8) := [0x02#8, 0x01#8, 0x00#8]

theorem bug13_spqr_recv_ok (pqr0 : BitVec 256) :
    ∃ st1 : List (BitVec 8),
      recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg =
      .ok { state := st1, key := some [] } := by
  have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble bug13PqMsg =
      .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
  unfold recv
  rw [hpre]; dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    Bind.bind, Except.bind]
  rw [decodeState_initA pqr0]
  dsimp only [initPbA, CryptoVerification.LibsignalSpqrV1.stateVersion,
    CryptoVerification.LibsignalSpqrV1.Version.toU8,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind]
  have hgt : ((2#8 : BitVec 8) > 1#8) = true := by decide
  have hlt : ((2#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8) = false := by decide
  have hne : ((2#8 : BitVec 8) != 1#8 && !true) = false := by decide
  have hz : ((1#8 : BitVec 8) == 0#8) = false := by decide
  simp only [hlt, hne, hz, hgt, Bool.false_eq_true, ↓reduceIte]
  unfold CryptoVerification.LibsignalSpqrV1.chainFrom
    CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
    CryptoVerification.LibsignalSpqrV1.Chain.new
  dsimp only [CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [beq_self_eq_true, ↓reduceIte,
    CryptoVerification.LibsignalSpqrV1.Chain.recvKey]
  exact ⟨_, rfl⟩

/-! ## 3. Concrete Post-`init` Alice `bug13StA1` & Non-Canonical Whisper Witness -/

private theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := bytesToKey32 (clampScalar a).toList
  let kB := bytesToKey32 b.toList
  have hkv (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (keyToBytes32_bytesToKey32 v.2)
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ :
      PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a) (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 (v : List.Vector (BitVec 8) 32) :
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      dsimp only [kA]
      rw [keyToBytes32_bytesToKey32 (List.Vector.toList_length (clampScalar a))]
      exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32 (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    realScalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, hlen]

private theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (CryptoGames.XEdDSA.realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

@[expose] def bug13MeA : LocalIdentity :=
  { idPriv := certSk1, regId := 1#32 }

@[expose] def bug13MeB : LocalIdentity :=
  { idPriv := certSk3, regId := 2#32 }

@[expose] def bug13SpkPriv : List.Vector (BitVec 8) 32 :=
  certSk4

private def bug13KlrPub : List.Vector (BitVec 8) 1568 :=
  ⟨compKyberPk, compKyberPk_length⟩

private def bug13KlrSec : List.Vector (BitVec 8) 3168 :=
  List.Vector.replicate 3168 0#8

private def bug13KB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := bug13SpkPriv, kpkId := 1#32,
    kpkPub := bug13KlrPub, kpkSec := bug13KlrSec, opk := none }

private def bug13TInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.ofFn fun j : Fin initiateTapeLen =>
    if j.val < 32 then
      certSk6Bytes.getD j.val 0#8
    else if 32 ≤ j.val ∧ j.val < 160 ∧ (j.val - 32) % 4 = 0 then
      compKyberE0.getD ((j.val - 32) / 4) 0#8
    else 0#8

private theorem bug13TInit_kemCoins :
    (initiateKemCoins bug13TInit).toList = compKyberE0 := by
  rfl_kernel

private theorem bug13TInit_ekASk :
    bug13TInit.toList.take 32 = certSk6Bytes := by
  rfl_kernel

private noncomputable def bug13X : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

private noncomputable def bug13SpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec bug13MeB.idPriv
    (djbKey (keyPairOf realPEParams.C bug13SpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

private noncomputable def bug13KlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec bug13MeB.idPriv
    (kyberKey bug13KlrPub) (List.Vector.replicate 64 0#8)

private noncomputable def bug13BundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C bug13MeB bug13KB bug13SpkSig bug13KlrSig

/-- Fast computable counterpart of Alice's `idA`, `idB`, `spkB`, and `ck0` using certified
`RealCryptoCerts` literals (`certPk1/3/4`, `certDh14/36/46`, `compKyberSs0`). -/
@[expose] def bug13IdAPubFast : List.Vector (BitVec 8) 32 := certPk1

@[expose] def bug13IdBPubFast : List.Vector (BitVec 8) 32 := certPk3

@[expose] def bug13SpkPubFast : List.Vector (BitVec 8) 32 := certPk4

@[expose] def bug13EkASk : List.Vector (BitVec 8) 32 := certSk6

@[expose] def bug13ShaPrims : SignalPqxdh.Primitives :=
  { x25519 := fun _ _ => []
    x25519Base := fun _ => []
    isCanonical := fun _ => false
    sigPkGen := fun _ => []
    sigSign := fun _ _ _ => []
    sigVerify := fun _ _ _ => false
    sha512 := fun _ => []
    scalarMul := fun _ _ => []
    scalarAdd := fun _ _ => []
    scalarFromBytesModOrder := fun _ => []
    scalarFromWide := fun _ => []
    montToEd := fun _ _ => none
    isTorsionFree := fun _ => false
    edNeg := fun p => p
    doubleScalarMulBasepoint := fun _ p _ => p
    compress := fun _ => []
    kemKeyGen := fun _ => ([], [])
    kemEncaps := fun _ _ => none
    kemDecaps := fun _ _ => none
    hkdfDerive96 := fun _ => ⟨[], [], []⟩
    rootCreateChain := fun _ _ => ([], [])
    chainKdfSeed := fun _ => []
    chainKdfNext := fun _ => []
    spqrInitSend := fun _ _ => none
    spqrInitRecv := fun _ _ => none
    deriveMsgKeys := fun _ _ => ⟨[], [], []⟩
    aeadEnc := fun _ _ _ => []
    aeadDec := fun _ _ _ => none
    pow8 := fun _ => []
    isValidDhTriple := fun _ _ _ => false
    sha256Compress := fun st blk =>
      CryptoVerification.E2E.sha256StateBytes
        (realCrypto.F (CryptoVerification.E2E.sha256StateOf st) (ofU8 blk))
    sha512Compress := fun _ _ => []
    aesEncBlock := fun _ _ => []
    aesDecBlock := fun _ _ => [] }

@[expose] def bug13DrKeyFast : SignalPqxdh.DRKey :=
  let dh1 := vecU8 certDh14
  let dh2 := vecU8 certDh36
  let dh3 := vecU8 certDh46
  let ss := toU8 compKyberSs0
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss
  SignalPqxdh.hkdfDerive96Ref bug13ShaPrims secrets

@[expose] def bug13Ck0Fast : BitVec 256 :=
  bytesToKey32 (ofU8 bug13DrKeyFast.chainKey)

private theorem bug13_idA_eq_fast :
    (keyPairOf realPEParams.C bug13MeA.idPriv).publicKey.bytes = bug13IdAPubFast := by
  change x25519PubFromSecretRef (clampScalar certSk1) = certPk1
  rw [certSk1_clamped, certPk1_eq_ref]

private theorem bug13_idA_pk_eq_fast :
    (keyPairOf realPEParams.C bug13MeA.idPriv).publicKey = ⟨bug13IdAPubFast⟩ :=
  congrArg PublicKey.mk bug13_idA_eq_fast

private theorem bug13_idB_eq_fast :
    bug13BundleB.idPub = bug13IdBPubFast := by
  change x25519PubFromSecretRef (clampScalar certSk3) = certPk3
  rw [certSk3_clamped, certPk3_eq_ref]

private theorem bug13_spk_eq_fast :
    bug13BundleB.spkPub = bug13SpkPubFast := by
  change x25519PubFromSecretRef (clampScalar certSk4) = certPk4
  rw [certSk4_clamped, certPk4_eq_ref]

private theorem bug13_kemEncaps_fast :
    realPEParams.Q.encaps bug13KlrPub (initiateKemCoins bug13TInit) =
      (⟨compKyberCt0, compKyberCt0_length⟩, ⟨compKyberSs0, compKyberSs0_length⟩) :=
  certKyberEncaps_e0 (initiateKemCoins bug13TInit) bug13TInit_kemCoins

private theorem bug13_bundleB_sigs :
    bug13BundleB.signaturesVerify bug13X realPEParams = true := by
  have hik_pk : vecU8 (keyPairOf realPEParams.C bug13MeB.idPriv).publicKey.bytes =
      bug13X.sigPkGen (vecU8 bug13MeB.idPriv) := by
    change vecU8 (x25519PubFromSecretRef (clampScalar bug13MeB.idPriv)) =
      vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 bug13MeB.idPriv))))
    rw [CryptoVerification.E2E.u8Vec_vecU8]
  unfold PreKeyBundleFields.signaturesVerify
  rw [Bool.and_eq_true]
  dsimp only [bug13BundleB, honestBundle, bug13KB, bug13SpkSig, bug13KlrSig, initiateInput]
  rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
  have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C bug13SpkPriv).publicKey.bytes) =
      toU8 (djbKey (keyPairOf realPEParams.C bug13SpkPriv).publicKey.bytes) := rfl
  have hkem : SignalPqxdh.encodeKEM (vecU8 bug13KlrPub) = toU8 (kyberKey bug13KlrPub) := rfl
  rw [hec, hkem]
  exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩

private theorem bug13_initiateKeys_eq :
    ∃ hdr, SignalPqxdh.Model.initiateKeys (modelPrims bug13X realPEParams)
      (initiateInput realPEParams bug13MeA bug13BundleB bug13TInit) = some (bug13DrKeyFast, hdr) := by
  have hsigs := bug13_bundleB_sigs
  set P := modelPrims bug13X realPEParams
  set inp := initiateInput realPEParams bug13MeA bug13BundleB bug13TInit
  have hsigs' : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
      inp.bundle.spkSig = true ∧
      P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
      inp.bundle.pqspkSig = true := by
    unfold PreKeyBundleFields.signaturesVerify at hsigs
    exact (Bool.and_eq_true _ _).mp hsigs
  have hsig1 := hsigs'.1
  have hsig2 := hsigs'.2
  have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
      some (toU8 compKyberSs0, toU8 compKyberCt0) := by
    dsimp only [P, inp, initiateInput, bug13BundleB, honestBundle, bug13KB, modelPrims,
      CryptoVerification.E2E.blockLevelPrims]
    simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
      beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
    change some (vecU8 (realPEParams.Q.encaps bug13KlrPub (initiateKemCoins bug13TInit)).2,
      vecU8 (realPEParams.Q.encaps bug13KlrPub (initiateKemCoins bug13TInit)).1) = _
    rw [bug13_kemEncaps_fast]; rfl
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
      have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) = List.replicate 32 0 := by
        decide
      rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
    have hv := congrArg (u8Vec 32) h0
    rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
    exact realCrypto_x25519_ne_zero (u8Vec 32 a) b hv
  have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true :=
    hnz inp.ikASk bug13SpkPriv
  have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
    hnz inp.ekASk bug13MeB.idPriv
  have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
    hnz inp.ekASk bug13SpkPriv
  have hek_vec : u8Vec 32 inp.ekASk = bug13EkASk := by
    apply List.Vector.eq
    change List.take 32 (ofU8 (toU8 (bug13TInit.toList.take 32)) ++ List.replicate 32 0#8) =
      bug13EkASk.toList
    have hof : ofU8 (toU8 (bug13TInit.toList.take 32)) = bug13TInit.toList.take 32 := by
      simp [ofU8, toU8, Function.comp_def]
    rw [hof, bug13TInit_ekASk]
    have hlen6 : certSk6Bytes.length = 32 := certSk6.2
    rw [List.take_append_of_le_length (by rw [hlen6])]
    rw [List.take_of_length_le (by rw [hlen6])]; rfl
  have hdh1_eq : P.x25519 inp.ikASk inp.bundle.spkB = vecU8 certDh14 := by
    dsimp only [P, inp, initiateInput, modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [CryptoVerification.E2E.u8Vec_vecU8, CryptoVerification.E2E.u8Vec_vecU8]
    change vecU8 (x25519Ref (clampScalar (clampScalar certSk1)) bug13BundleB.spkPub) = _
    rw [certSk1_clamped, certSk1_clamped, bug13_spk_eq_fast]
    exact congrArg vecU8 certDh14_eq_ref
  have hdh2_eq : P.x25519 inp.ekASk inp.bundle.ikB = vecU8 certDh36 := by
    dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [hek_vec]
    dsimp only [inp, initiateInput]
    rw [CryptoVerification.E2E.u8Vec_vecU8]
    change vecU8 (x25519Ref (clampScalar certSk6) bug13BundleB.idPub) = _
    rw [certSk6_clamped, bug13_idB_eq_fast]
    exact congrArg vecU8 certDh63_eq_ref
  have hdh3_eq : P.x25519 inp.ekASk inp.bundle.spkB = vecU8 certDh46 := by
    dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [hek_vec]
    dsimp only [inp, initiateInput]
    rw [CryptoVerification.E2E.u8Vec_vecU8]
    change vecU8 (x25519Ref (clampScalar certSk6) bug13BundleB.spkPub) = _
    rw [certSk6_clamped, bug13_spk_eq_fast]
    exact congrArg vecU8 certDh64_eq_ref
  have hhkdf_eq : ∀ secrets, P.hkdfDerive96 secrets =
      SignalPqxdh.hkdfDerive96Ref bug13ShaPrims secrets := fun _ => rfl
  unfold SignalPqxdh.Model.initiateKeys
  simp only [bind, Option.bind, guard, Pure.pure, hsig1, hsig2, henc, hdh1, hdh2, hdh3,
    ↓reduceIte, show inp.trustedPeer = true from rfl,
    show SignalPqxdh.dhOptNonZero (Option.map (fun x => P.x25519 inp.ekASk x.2)
      inp.bundle.opkB?) = true from rfl]
  have hopk : Option.map (fun x => P.x25519 inp.ekASk x.2) inp.bundle.opkB? = none := rfl
  exact ⟨_, by rw [hhkdf_eq, hdh1_eq, hdh2_eq, hdh3_eq, hopk]; rfl⟩

private theorem bug13_initiateState_some :
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState bug13X realPEParams .A bug13MeA bug13BundleB bug13TInit = some (xA, gA) ∧
      gA.party = .A ∧
      gA.epoch = 0 ∧
      gA.chainEpochs = [0] ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C bug13MeA.idPriv).publicKey⟩
            ⟨⟨bug13BundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bug13BundleB.spkPub⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  obtain ⟨hdr, hIK⟩ := bug13_initiateKeys_eq
  set rk0 := bytesToKey32 (ofU8 bug13DrKeyFast.rootKey)
  set pqr0 := bytesToKey32 (ofU8 bug13DrKeyFast.pqrKey)
  set coinsA := bytesToKey32 ((bug13TInit.toList.drop 160).take 32)
  set ephA := KeyPair.generate realPEParams.C coinsA
  set pA := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (realPEParams.C.pubKey (clampScalar bug13SpkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C bug13MeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bug13BundleB.idPub⟩⟩
  set sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
    ⟨bug13BundleB.spkPub⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain
    ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  let xA := initiatorRecordExtras bug13MeA bug13BundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  let gA : GhostState Bytes := ⟨.A, sA0, 0, [0]⟩
  refine ⟨xA, gA, pA, pqr0, ephA, ?_, rfl, rfl, rfl, rfl⟩
  unfold initiateState; rw [hIK]; dsimp only
  have hInitSess :
      initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams) idA_key idB_key
        ⟨bug13BundleB.spkPub⟩ rk0 (bytesToKey32 (ofU8 bug13DrKeyFast.chainKey)) pqr0 coinsA =
      .ok (((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨bug13BundleB.spkPub⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
    unfold initializeInitiatorSession
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hrc := rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0
      (CryptoGames.Ratchet.keyToBytesVec32 coinsA) bug13SpkPriv
    have hpk : (⟨bug13BundleB.spkPub⟩ : PublicKey) = ⟨realPEParams.C.pubKey (clampScalar bug13SpkPriv)⟩ := rfl
    have hsk : (KeyPair.generate realPEParams.C coinsA).privateKey =
        ⟨clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA)⟩ := rfl
    rw [hpk, hsk, hrc, ← hpk]
    rfl
  rw [hInitSess]

/-- Concrete `RecordExtras` for Alice's post-`init` session in `Bug13`. -/
private noncomputable def bug13XA : RecordExtras :=
  Classical.choose bug13_initiateState_some

/-- Concrete `GhostState` for Alice's post-`init` session in `Bug13`. -/
private noncomputable def bug13GA : GhostState Bytes :=
  Classical.choose (Classical.choose_spec bug13_initiateState_some)

private theorem bug13_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState bug13X realPEParams .A bug13MeA bug13BundleB bug13TInit =
        some (bug13XA, bug13GA) ∧
      bug13GA.party = .A ∧
      bug13GA.epoch = 0 ∧
      bug13GA.chainEpochs = [0] ∧
      bug13GA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C bug13MeA.idPriv).publicKey⟩
            ⟨⟨bug13BundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bug13BundleB.spkPub⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  Classical.choose_spec (Classical.choose_spec bug13_initiateState_some)

/-- Concrete post-`init` initiator `PqParty` for `Synthetic/Bug13`. -/
noncomputable def bug13StA1 : PqParty :=
  { party := .A
    me := bug13MeA
    peerId := some ⟨⟨bug13BundleB.idPub⟩⟩
    session := some (bug13XA, bug13GA)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- `bug13StA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug13_stA1_in_domain : PqxdhPartyInSpecDomain realPEParams bug13StA1 := by
  obtain ⟨pA, pqr0, ephA, hinit, hparty, _, _, _⟩ := bug13_init_spec
  have hR : CryptoVerification.E2E.ReachablePqxdhSession realPEParams bug13MeA bug13XA bug13GA :=
    .initiate bug13X .A bug13MeA bug13BundleB bug13TInit bug13XA bug13GA hinit
  have hRfor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug13MeA bug13XA bug13GA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr hR
  have hrec_le : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug13XA) bug13GA).length ≤
      1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq hRfor rfl
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g hEq
    simp only [bug13StA1, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨bug13GA, hR, rfl, rfl⟩, hparty, by omega⟩
  · intro f hf
    simp only [encodeDir, bug13StA1, List.cons_append, List.nil_append, List.append_nil,
      List.map_nil, List.flatten_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    have hcap : fileCapBytes = 2097152 := rfl
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · have hvA : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress (partyAddress .A) :=
        validCliAddress_of_pair validAddressPair_partyAddress .A
      have haddr_len : (CryptoVerification.SignalSession.textBytes (partyAddress .A).text).length ≤ 40 := by
        rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress hvA]
        have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length hvA).2
        simp only [bytesOfString, List.length_map, String.length_toList]; omega
      dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩
    · have hlen : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C bug13MeA.idPriv).publicKey.bytes,
           bug13MeA.idPriv.toList⟩).length ≤ 1000 := by
        have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
          CryptoVerification.E2E.encodeVarint_length_le v
        have hkey (t : Nat) (wt : CryptoVerification.LibsignalProtoCodec.WireType) :
            (CryptoVerification.LibsignalProtoCodec.encodeKey t wt).length ≤ 10 := by
          unfold CryptoVerification.LibsignalProtoCodec.encodeKey
          exact hvl _
        have hbf (t : Nat) (bs : List (BitVec 8)) :
            (CryptoVerification.RecordCodecs.encodeProto3BytesField t bs).length ≤ bs.length + 20 := by
          unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
          split
          · simp
          · unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
            have hk := hkey t .lengthDelimited
            have hv := hvl (BitVec.ofNat 64 bs.length)
            simp only [List.length_append]; omega
        unfold CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        simp only [List.length_append]
        have hd1 : (djbKey (keyPairOf realPEParams.C bug13MeA.idPriv).publicKey.bytes).length = 33 := by
          simp [djbKey]
        have hd2 : bug13MeA.idPriv.toList.length = 32 := List.Vector.toList_length _
        have h1 := hbf 1 (djbKey (keyPairOf realPEParams.C bug13MeA.idPriv).publicKey.bytes)
        have h2 := hbf 2 bug13MeA.idPriv.toList
        omega
      dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
    · dsimp only; rw [hcap]
      have hl : (⟨⟨bug13BundleB.idPub⟩⟩ : IdentityKey).serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩

/-- Concrete 1-byte plaintext (`"B"`). -/
@[expose] def bug13Plaintext : List (BitVec 8) := [0x42#8]

/-- Concrete message keys derived from Alice's initial receiver chain key `bug13Ck0Fast`
with empty SPQR salt (`none`). -/
@[expose] def bug13Mk : CryptoGames.LibsignalSession.MessageKeys :=
  ((⟨bug13Ck0Fast, 0#32⟩ : ChainKey).messageKeys realCrypto.F).generateKeys realCrypto.F none

/-- Concrete AES-256-CBC ciphertext encrypting `bug13Plaintext`. -/
@[expose] def bug13Ctext : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E bug13Mk.cipherKey bug13Mk.iv bug13Plaintext

/-- Concrete serialized party addresses `(Bob, Alice)` expected by Alice on receive. -/
@[expose] def bug13Addrs : Option (List (BitVec 8)) :=
  serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A

/-- Concrete 36-byte serialized party addresses `(Bob, Alice)` (no `String` ops, kernel-reducible). -/
@[expose] def bug13AddrsLit : List (BitVec 8) :=
  [0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8,
   0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8,
   0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8,
   0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8]

private theorem bug13Addrs_eq_lit : bug13Addrs = some bug13AddrsLit := by
  unfold bug13Addrs serializedPartyAddresses
  have hA : CryptoVerification.LibsignalTripleRatchetRepr.utf8
      (CryptoVerification.E2E.partyAddressName .A) = bytesOfString (partyAddress .A).name :=
    LibsignalBinary.Proofs.Cli.AddressParamDefs.utf8_validCliName
      (validCliAddress_of_pair validAddressPair_partyAddress .A)
  have hB : CryptoVerification.LibsignalTripleRatchetRepr.utf8
      (CryptoVerification.E2E.partyAddressName .B) = bytesOfString (partyAddress .B).name :=
    LibsignalBinary.Proofs.Cli.AddressParamDefs.utf8_validCliName
      (validCliAddress_of_pair validAddressPair_partyAddress .B)
  rw [hA, hB]
  unfold CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
  rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
  decide

/-- Concrete canonical whisper `SignalMessage` (version byte `0x44`, valid 8-byte MAC). -/
@[expose] def bug13SmCanon : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion bug13Mk.macKey bug13Addrs
    ⟨bug13SpkPubFast⟩ 0#32 0#32 bug13Ctext
    ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13PqMsg

/-- Non-canonical whisper wire body: identical to `bug13SmCanon.serialized` except that byte `0`
is changed from `0x44` to `0x4f` while keeping the original MAC tag unchanged. -/
@[expose] def bug13WireBody : List (BitVec 8) :=
  0x4f#8 :: bug13SmCanon.serialized.tail

/-- Concrete `recv` CLI input for `Synthetic/Bug13` (`2 ‖ bug13WireBody`, coins `0^32`). -/
@[expose] noncomputable def bug13RecvInp : Inputs :=
  pqRecvInputs realPEParams bug13StA1 (wireWhisper :: bug13WireBody) 0#256

/-- `bug13RecvInp.argv` matches `Cmd.recv (partyAddress .B)`. -/
theorem bug13RecvInp_argv : bug13RecvInp.argv = (Cmd.recv (partyAddress .B)).argv := by
  simp [bug13RecvInp, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, bug13StA1]

private theorem bug13Ctext_length : bug13Ctext.length = 16 := by
  dsimp only [bug13Ctext, aesCbcEncrypt, bug13Plaintext]
  have h1 : ∀ b : CryptoGames.CBC.Block, (CryptoGames.CBC.blockToBytesLE b).length = 16 := fun _ => by
    simp [CryptoGames.CBC.blockToBytesLE]
  have h2 := ((CryptoGames.CBC.cbcPkcs7EncryptOnly realCrypto.E 1).enc
    (bug13Mk.cipherKey, bug13Mk.iv) ⟨[0x42#8], rfl⟩).toList_length
  rw [List.length_flatMap]
  have hmap : (((CryptoGames.CBC.cbcPkcs7EncryptOnly realCrypto.E 1).enc
      (bug13Mk.cipherKey, bug13Mk.iv) ⟨[0x42#8], rfl⟩).toList.map
      fun b => (CryptoGames.CBC.blockToBytesLE b).length) = [16] := by
    cases hxs : ((CryptoGames.CBC.cbcPkcs7EncryptOnly realCrypto.E 1).enc
        (bug13Mk.cipherKey, bug13Mk.iv) ⟨[0x42#8], rfl⟩).toList with
    | nil => rw [hxs] at h2; cases h2
    | cons a tl =>
      rw [hxs] at h2
      cases tl with
      | nil => simp [h1]
      | cons _ _ => simp [CryptoGames.CBC.nBlocks] at h2
  rw [hmap]; rfl

private theorem bug13_proto_roundtrip :
    protoSignalCodec.decode
      (protoSignalCodec.encode
        { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
          counter := some 0#32
          previousCounter := some 0#32
          ciphertext := some bug13Ctext
          pqRatchet := some bug13PqMsg
          addresses := bug13Addrs }) =
      some
        { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
          counter := some 0#32
          previousCounter := some 0#32
          ciphertext := some bug13Ctext
          pqRatchet := some bug13PqMsg
          addresses := bug13Addrs } := by
  apply CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip
  intro v hv
  rcases hv with hv | hv | hv | hv
  · simp only [Option.some.injEq] at hv; subst hv
    rw [CryptoVerification.LibsignalSession.publicKey_serialize_length]; norm_num
  · simp only [Option.some.injEq] at hv; subst hv
    rw [bug13Ctext_length]; omega
  · simp only [Option.some.injEq] at hv; subst hv; decide
  · rw [bug13Addrs_eq_lit] at hv; simp only [Option.some.injEq] at hv; subst hv; decide

/-- Clean `SignalMessage.tryFrom` parses `bug13WireBody` while preserving the raw `0x4f` wire bytes
in `.serialized`. -/
theorem bug13_tryFrom_clean :
    SignalMessage.tryFrom protoSignalCodec bug13WireBody =
      .ok { bug13SmCanon with serialized := bug13WireBody } := by
  set protoBs := protoSignalCodec.encode
    { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
      counter := some 0#32
      previousCounter := some 0#32
      ciphertext := some bug13Ctext
      pqRatchet := some bug13PqMsg
      addresses := bug13Addrs }
  set macBs := computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
    (serializeContent protoSignalCodec currentVersion ⟨bug13SpkPubFast⟩ 0#32 0#32
      bug13Ctext bug13PqMsg bug13Addrs)
  have hml : macBs.length = macLength := computeMac_length _ _ _ _ _
  have hwb : bug13WireBody = 0x4f#8 :: (protoBs ++ macBs) := rfl
  have hlen : bug13WireBody.length - macLength = protoBs.length + 1 := by
    rw [hwb, List.length_cons, List.length_append, hml]; omega
  have hProtoEq : (bug13WireBody.take (bug13WireBody.length - macLength)).drop 1 = protoBs := by
    rw [hlen, hwb, List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_left]
  have hDec : protoSignalCodec.decode
      ((bug13WireBody.take (bug13WireBody.length - macLength)).drop 1) =
      some { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
             counter := some 0#32
             previousCounter := some 0#32
             ciphertext := some bug13Ctext
             pqRatchet := some bug13PqMsg
             addresses := bug13Addrs } := by
    rw [hProtoEq]; exact bug13_proto_roundtrip
  have hLenGe : ¬ (bug13WireBody.length < macLength + 1) := by
    rw [hwb, List.length_cons, List.length_append, hml]; omega
  have hPkDeser : PublicKey.deserialize (⟨bug13SpkPubFast⟩ : PublicKey).serialize =
      .ok ⟨bug13SpkPubFast⟩ :=
    CryptoVerification.LibsignalSession.publicKey_deserialize_serialize ⟨bug13SpkPubFast⟩
  have hhead : (bug13WireBody.headD 0 >>> 4 : BitVec 8) = currentVersion := rfl
  have hlt1 : ¬ (currentVersion < preKyberVersion) := by decide
  have hlt2 : ¬ (currentVersion < currentVersion) := by decide
  unfold SignalMessage.tryFrom
  simp only [hLenGe, ↓reduceIte, hhead, hlt1, hlt2, hDec, hPkDeser]
  rfl

/-- Mutated `bug13SignalMessageTryFrom` canonicalizes `0x4f` back to `0x44` and returns the
exact canonical message `bug13SmCanon`. -/
theorem bug13_tryFrom_mutant :
    bug13SignalMessageTryFrom bug13WireBody = .ok bug13SmCanon := by
  set protoBs := protoSignalCodec.encode
    { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
      counter := some 0#32
      previousCounter := some 0#32
      ciphertext := some bug13Ctext
      pqRatchet := some bug13PqMsg
      addresses := bug13Addrs }
  set macBs := computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
    (serializeContent protoSignalCodec currentVersion ⟨bug13SpkPubFast⟩ 0#32 0#32
      bug13Ctext bug13PqMsg bug13Addrs)
  have hml : macBs.length = macLength := computeMac_length _ _ _ _ _
  have hwb : bug13WireBody = 0x4f#8 :: (protoBs ++ macBs) := rfl
  have hlen : bug13WireBody.length - macLength = protoBs.length + 1 := by
    rw [hwb, List.length_cons, List.length_append, hml]; omega
  have hProtoEq : (bug13WireBody.take (bug13WireBody.length - macLength)).drop 1 = protoBs := by
    rw [hlen, hwb, List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_left]
  have hMacEq : bug13WireBody.drop (bug13WireBody.length - macLength) = macBs := by
    rw [hlen, hwb, List.drop_succ_cons, List.drop_left]
  have hDec : protoSignalCodec.decode
      ((bug13WireBody.take (bug13WireBody.length - macLength)).drop 1) =
      some { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
             counter := some 0#32
             previousCounter := some 0#32
             ciphertext := some bug13Ctext
             pqRatchet := some bug13PqMsg
             addresses := bug13Addrs } := by
    rw [hProtoEq]; exact bug13_proto_roundtrip
  have hLenGe : ¬ (bug13WireBody.length < macLength + 1) := by
    rw [hwb, List.length_cons, List.length_append, hml]; omega
  have hPkDeser : PublicKey.deserialize (⟨bug13SpkPubFast⟩ : PublicKey).serialize =
      .ok ⟨bug13SpkPubFast⟩ :=
    CryptoVerification.LibsignalSession.publicKey_deserialize_serialize ⟨bug13SpkPubFast⟩
  have hhead : (bug13WireBody.headD 0 >>> 4 : BitVec 8) = currentVersion := rfl
  have hlt1 : ¬ (currentVersion < preKyberVersion) := by decide
  have hlt2 : ¬ (currentVersion < currentVersion) := by decide
  unfold bug13SignalMessageTryFrom
  simp only [hLenGe, ↓reduceIte, hhead, hlt1, hlt2, hDec, hPkDeser, hMacEq]
  rfl

@[expose] noncomputable def bug13ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    spqrRecvTerminates := bug13SpqrRecvTerminates
    allowSampleNttExcuse := False
    signalMsgTryFromDom := fun bs => bs = bug13WireBody
    signalMsgTryFromEval := bug13SignalMessageTryFrom
    signalMsgTryFrom_ser_len := by
      intro bs sm hdom hok
      subst hdom
      rw [bug13_tryFrom_mutant] at hok
      injection hok with hsm; subst hsm
      rfl
    allowPksmTryFrom := False }

@[expose] noncomputable def bug13StoresSpqrOps : CliStoresSpqrOps :=
  { cliStoresSpqrOps with otrSendPre := fun _ _ _ _ => False }

@[expose] noncomputable def bug13HrmStack : Nat :=
  hrmStackMax bug13ProtocolOps bug13StoresSpqrOps

@[expose] noncomputable def bug13Hops : CliHrmModelOps :=
  { defaultHrmModelOps bug13ProtocolOps bug13StoresSpqrOps bug13HrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False }

private def withForcedBV32 {α : Type} (x : BitVec 32) (k : BitVec 32 → α) : α :=
  match x.toNat with
  | 0 => k 0#32
  | n + 1 => k (BitVec.ofNat 32 (n + 1))

private theorem withForcedBV32_eq {α : Type} (x : BitVec 32) (k : BitVec 32 → α) :
    withForcedBV32 x k = k x := by
  unfold withForcedBV32
  cases hx : x.toNat with
  | zero => exact congrArg k (BitVec.eq_of_toNat_eq (by simp [hx]))
  | succ n =>
    exact congrArg k (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, ← hx, Nat.mod_eq_of_lt x.isLt]))

private def sha256ScheduleFast (w16 : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 48).foldl (fun ws i =>
    let w16_back := ws.getD i 0#32
    let w15_back := ws.getD (i + 1) 0#32
    let w7_back  := ws.getD (i + 9) 0#32
    let w2_back  := ws.getD (i + 14) 0#32
    withForcedBV32
      (w16_back +
        LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256SmallSigma0 w15_back +
        w7_back +
        LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256SmallSigma1 w2_back)
      fun next => ws ++ [next]) (w16.take 16)

private theorem sha256ScheduleFast_eq (w16 : List (BitVec 32)) :
    sha256ScheduleFast w16 =
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Schedule w16 := by
  unfold sha256ScheduleFast
    LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Schedule
  simp only [withForcedBV32_eq]

private def sha256RoundFast (st : List (BitVec 32)) (k w : BitVec 32) : List (BitVec 32) :=
  let a := st.getD 0 0#32
  let b := st.getD 1 0#32
  let c := st.getD 2 0#32
  let d := st.getD 3 0#32
  let e := st.getD 4 0#32
  let f := st.getD 5 0#32
  let g := st.getD 6 0#32
  let h := st.getD 7 0#32
  withForcedBV32
    (h + LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256BigSigma1 e +
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Ch e f g + k + w)
    fun t1 =>
  withForcedBV32
    (LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256BigSigma0 a +
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Maj a b c) fun t2 =>
  withForcedBV32 (t1 + t2) fun a' =>
  withForcedBV32 (d + t1) fun e' =>
  [a', a, b, c, e', e, f, g]

private theorem sha256RoundFast_eq (st : List (BitVec 32)) (k w : BitVec 32) :
    sha256RoundFast st k w =
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Round st k w := by
  unfold sha256RoundFast LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Round
  simp only [withForcedBV32_eq]

private def sha256CompressBlockFast (st : List (BitVec 32)) (block : List (BitVec 8)) :
    List (BitVec 32) :=
  let w16 := (List.range 16).map fun i =>
    LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.beU32OfBytes
      ((block.drop (4 * i)).take 4)
  let ws := sha256ScheduleFast w16
  let st' := (List.range 64).foldl (fun cur i =>
    sha256RoundFast cur
      (LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256K.getD i 0#32)
      (ws.getD i 0#32)) st
  (List.range 8).map fun i => withForcedBV32 (st.getD i 0#32 + st'.getD i 0#32) id

private theorem sha256CompressBlockFast_eq (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256CompressBlockFast st block =
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256CompressBlock st block := by
  unfold sha256CompressBlockFast
    LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256CompressBlock
  simp only [sha256ScheduleFast_eq, sha256RoundFast_eq, withForcedBV32_eq, id]

private def sha256CompressFast (st : CryptoGames.HMAC.ShaState) (block : List (BitVec 8)) :
    CryptoGames.HMAC.ShaState :=
  ⟨sha256CompressBlockFast st.toList block, by simp [sha256CompressBlockFast]⟩

private theorem realCrypto_F_eq_fast : realCrypto.F = sha256CompressFast := by
  funext st blk
  change CryptoVerification.LibsignalSpqrV1.sha256Compress st blk = sha256CompressFast st blk
  rw [← LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress]
  apply List.Vector.eq
  exact (sha256CompressBlockFast_eq st.toList blk).symm

private def bug13Ck0Lit : BitVec 256 :=
  0x581d20107aae6767563bbd6c30ffcb2308ac037dd0a787dfe01266f23b56aac3#256

private def bug13MkLit : CryptoGames.LibsignalSession.MessageKeys :=
  ⟨0x84697d74eb51b10b47454e6847f0d63f26d3a0b712ee7f50edfb6122acb54cb1#256,
   0xf087f7552cb105023ca304608c2cddf7b0c6eddceaf162b1e340167dcfcb7b12#256,
   0x948b950681c5de09f992a9ecf98a0a50#128,
   0#32⟩

private def bug13CtextLit : List (BitVec 8) :=
  [0x12#8, 0xd3#8, 0xdc#8, 0xfb#8, 0xa8#8, 0x39#8, 0xb3#8, 0x9f#8,
   0x40#8, 0xb7#8, 0x6b#8, 0xa6#8, 0x82#8, 0xb2#8, 0x5a#8, 0xd3#8]

private theorem byteArray_toList_loop_eq (data : Array UInt8) (i : Nat) (acc : List UInt8)
    (_hi : i ≤ data.size) :
    ByteArray.toList.loop ⟨data⟩ i acc = acc.reverse ++ data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hlt : i < data.size
  · have hlt' : i < (⟨data⟩ : ByteArray).size := hlt
    simp only [hlt', ↓reduceIte]
    rw [byteArray_toList_loop_eq data (i + 1) _ (by omega)]
    have hget : (⟨data⟩ : ByteArray).get! i = data.toList[i]'(by simpa using hlt) := by
      change data[i]! = data.toList[i]'(by simpa using hlt)
      simp [getElem!_pos data i hlt]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
      ← List.drop_eq_getElem_cons (by simpa using hlt)]
  · have hlt' : ¬ i < (⟨data⟩ : ByteArray).size := hlt
    simp only [hlt', ↓reduceIte]
    have hdrop : data.toList.drop i = [] :=
      List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hlt)
    rw [hdrop, List.append_nil]
termination_by data.size - i

private theorem toUTF8_toList_eq_flatMap (s : String) :
    s.toUTF8.toList = s.toList.flatMap String.utf8EncodeChar := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have h1 : (s.toList.flatMap String.utf8EncodeChar).toByteArray =
      ⟨(s.toList.flatMap String.utf8EncodeChar).toArray⟩ := by
    ext1; exact List.data_toByteArray
  rw [h1, ByteArray.toList.eq_1, byteArray_toList_loop_eq _ 0 [] (Nat.zero_le _)]
  simp

private def infoPqxdhAscii : List UInt8 :=
  "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toList.map fun c => UInt8.ofNat c.toNat

private theorem infoPqxdh_eq_ascii : SignalPqxdh.INFO_PQXDH = infoPqxdhAscii := by
  unfold SignalPqxdh.INFO_PQXDH infoPqxdhAscii
  rw [toUTF8_toList_eq_flatMap]
  decide

private theorem bug13Ck0Fast_eq_lit : bug13Ck0Fast = bug13Ck0Lit := by
  dsimp only [bug13Ck0Fast, bug13DrKeyFast, bug13ShaPrims]
  unfold SignalPqxdh.hkdfDerive96Ref
  rw [infoPqxdh_eq_ascii, realCrypto_F_eq_fast]
  rfl_kernel

private theorem bug13Mk_eq_lit : bug13Mk = bug13MkLit := by
  dsimp only [bug13Mk]
  rw [bug13Ck0Fast_eq_lit, realCrypto_F_eq_fast]
  rfl_kernel

private theorem bug13Ctext_eq_lit : bug13Ctext = bug13CtextLit := by
  dsimp only [bug13Ctext]
  rw [bug13Mk_eq_lit]
  rfl_kernel

/-- Concrete `rfl_kernel` check: changing byte `0` from `0x44` to `0x4f` breaks the 8-byte
truncated SHA-256 HMAC tag. -/
theorem bug13_clean_verifyMac_false :
    ({ bug13SmCanon with serialized := bug13WireBody }).verifyMacWithAddresses realCrypto.F
      bug13Addrs ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = false := by
  unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
  set protoBs := protoSignalCodec.encode
    { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
      counter := some 0#32
      previousCounter := some 0#32
      ciphertext := some bug13Ctext
      pqRatchet := some bug13PqMsg
      addresses := bug13Addrs }
  set macBs := computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
    (0x44#8 :: protoBs)
  have hml : macBs.length = macLength := computeMac_length _ _ _ _ _
  have hwb : bug13WireBody = 0x4f#8 :: (protoBs ++ macBs) := rfl
  have hlen : bug13WireBody.length - macLength = protoBs.length + 1 := by
    rw [hwb, List.length_cons, List.length_append, hml]; omega
  have hTake : bug13WireBody.take (bug13WireBody.length - macLength) = 0x4f#8 :: protoBs := by
    rw [hlen, hwb, List.take_succ_cons, List.take_left]
  have hDrop : bug13WireBody.drop (bug13WireBody.length - macLength) = macBs := by
    rw [hlen, hwb, List.drop_succ_cons, List.drop_left]
  dsimp only
  rw [hTake, hDrop]
  suffices h : (computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
      (0x4f#8 :: protoBs) == macBs) = false by
    rw [h]; rfl
  dsimp only [macBs, protoBs]
  rw [bug13Addrs_eq_lit, bug13Mk_eq_lit, bug13Ctext_eq_lit, realCrypto_F_eq_fast]
  rfl_kernel

private theorem mut_exec_bind {σ α β : Type}
    (m : CryptoGames.LibsignalSession.Mut σ α) (f : α → CryptoGames.LibsignalSession.Mut σ β)
    (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (m >>= f) s =
      match CryptoGames.LibsignalSession.Mut.exec m s with
      | (.ok a, s') => CryptoGames.LibsignalSession.Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases (m.run).run s with ⟨r, s'⟩
  cases r <;> rfl

private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (pure a : CryptoGames.LibsignalSession.Mut σ α) s =
      (.ok a, s) := rfl

private theorem mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (throw e : CryptoGames.LibsignalSession.Mut σ α) s =
      (.error e, s) := rfl

private theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.liftE r :
      CryptoGames.LibsignalSession.Mut σ α) s = (r, s) := by
  cases r <;> rfl

private theorem mut_exec_get {σ : Type} (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (get : CryptoGames.LibsignalSession.Mut σ σ) s =
      (.ok s, s) := rfl

private theorem mut_exec_set {σ : Type} (s' s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (set s' : CryptoGames.LibsignalSession.Mut σ Unit) s =
      (.ok (), s') := rfl

private theorem mut_exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (modify f : CryptoGames.LibsignalSession.Mut σ Unit) s =
      (.ok (), f s) := rfl

private theorem mut_exec_fromSessionState {PQ : Type} [Inhabited PQ] (s : SessionState PQ) :
    CryptoGames.LibsignalSession.Mut.exec TripleRatchet.fromSessionState s =
      match s.remoteIdentity with
      | none =>
        (.error (.invalidSessionStructure .missingRemoteIdentity),
          { s with receiverChains := [], pqRatchetState := default })
      | some remote =>
        (.ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
              CryptoGames.LibsignalSession.maxForwardJumps⟩,
            s.pqRatchetState, s.localIdentity, remote⟩,
          { s with receiverChains := [], pqRatchetState := default }) := by
  unfold TripleRatchet.fromSessionState
  simp only [mut_exec_bind, mut_exec_get]
  have h1 : CryptoGames.LibsignalSession.Mut.exec SessionState.takeRatchetState s =
      (.ok ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
          CryptoGames.LibsignalSession.maxForwardJumps⟩,
        { s with receiverChains := [] }) := rfl
  have h2 : ∀ s' : SessionState PQ,
      CryptoGames.LibsignalSession.Mut.exec SessionState.takePqRatchetState s' =
        (.ok s'.pqRatchetState, { s' with pqRatchetState := default }) := fun _ => rfl
  rw [h1]; dsimp only; rw [h2]; dsimp only
  cases s.remoteIdentity <;> rfl

private theorem mut_exec_onRatchet {PQ α : Type}
    (m : CryptoGames.LibsignalSession.Mut RatchetState α) (t : TripleRatchet PQ) :
    CryptoGames.LibsignalSession.Mut.exec (TripleRatchet.onRatchet m) t =
      match CryptoGames.LibsignalSession.Mut.exec m t.ratchet with
      | (.ok a, r') => (.ok a, { t with ratchet := r' })
      | (.error e, r') => (.error e, { t with ratchet := r' }) := by
  unfold TripleRatchet.onRatchet CryptoGames.LibsignalSession.zoom
  simp only [mut_exec_bind, mut_exec_get, mut_exec_set, mut_exec_liftE]
  rcases CryptoGames.LibsignalSession.Mut.exec m t.ratchet with ⟨res, r'⟩
  cases res <;> rfl

private theorem mut_exec_ensure0 (C : Crypto) (pk : PublicKey) (ck0 : BitVec 256)
    (rk : CryptoGames.Ratchet.RootKey) (sc : Option CryptoGames.LibsignalSession.SenderChain)
    (pc : BitVec 32) (coins : BitVec 256) :
    CryptoGames.LibsignalSession.Mut.exec (RatchetState.ensureReceiverChain C pk coins)
      ⟨rk, sc, [⟨pk, some ⟨ck0, 0#32⟩, []⟩], pc, CryptoGames.LibsignalSession.maxForwardJumps⟩ =
    (.ok ⟨ck0, 0#32⟩,
      ⟨rk, sc, [⟨pk, some ⟨ck0, 0#32⟩, []⟩], pc, CryptoGames.LibsignalSession.maxForwardJumps⟩) := by
  unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
    RatchetState.findReceiverChainIndex
  simp only [mut_exec_bind, mut_exec_get, mut_exec_liftE, mut_exec_pure,
    List.findIdx?, List.findIdx?.go, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]

private theorem mut_exec_consume0 (F : ShaCompress) (pk : PublicKey) (ck0 : BitVec 256)
    (rk : CryptoGames.Ratchet.RootKey) (sc : Option CryptoGames.LibsignalSession.SenderChain)
    (pc : BitVec 32) :
    CryptoGames.LibsignalSession.Mut.exec
      (RatchetState.consumeMessageKey F pk ⟨ck0, 0#32⟩ 0#32 .whisper)
      ⟨rk, sc, [⟨pk, some ⟨ck0, 0#32⟩, []⟩], pc, CryptoGames.LibsignalSession.maxForwardJumps⟩ =
    (.ok (ChainKey.messageKeys F ⟨ck0, 0#32⟩),
      ⟨rk, sc, [⟨pk, some ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac F ck0
        CryptoGames.Ratchet.chainKeySeed), 1#32⟩, []⟩], pc,
        CryptoGames.LibsignalSession.maxForwardJumps⟩) := by
  unfold RatchetState.consumeMessageKey RatchetState.setReceiverChainKey
    RatchetState.findReceiverChainIndex ChainKey.nextChainKey
  simp only [mut_exec_bind, mut_exec_get, mut_exec_set, mut_exec_pure, mut_exec_liftE,
    show ¬ ((0#32 : BitVec 32) < 0#32) from by decide,
    show ((0#32 : BitVec 32) - 0#32).toNat = 0 from rfl,
    show ¬ (CryptoGames.LibsignalSession.maxForwardJumps < 0) from by decide,
    show ¬ ((0#32 : BitVec 32) = BitVec.allOnes 32) from by decide,
    RatchetState.advanceChain, List.findIdx?, List.findIdx?.go, beq_self_eq_true, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_zero]
  rfl

/-- Clean `pqRecvWhisperModel` rejects `bug13WireBody` (`some none`, i.e., `exit 1`). -/
theorem bug13_clean_model_none :
    pqRecvWhisperModel realPEParams bug13StA1 bug13WireBody 0#256 = some none := by
  obtain ⟨pA, pqr0, ephA, _, hparty, _, _, hsess⟩ := bug13_init_spec
  obtain ⟨st1, hspqr⟩ := bug13_spqr_recv_ok pqr0
  have hSpqrModel : (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg = .ok (st1, none) := by
    set st0 := (pqxdhSpqrSession realPEParams).init .a2b pqr0
    unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.spqrV1Assembled,
      CryptoVerification.LibsignalSpqrV1.toSpqrModel,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
    have hF : realPEParams.C.F = realCrypto.F := rfl
    have hK : realPEParams.Q.K = realPqxdhPrims.K := rfl
    rw [hF, hK, hspqr]; rfl
  have hSpqrPan : (pqxdhSpqrSession realPEParams).recvPanics
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg = false := by
    set st0 := (pqxdhSpqrSession realPEParams).init .a2b pqr0
    unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.spqrV1Assembled,
      CryptoVerification.LibsignalSpqrV1.toSpqrModel,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith,
      CryptoVerification.LibsignalSpqrV1.recvPanicsB]
    have hF : realPEParams.C.F = realCrypto.F := rfl
    have hK : realPEParams.Q.K = realPqxdhPrims.K := rfl
    rw [hF, hK, hspqr]
  unfold pqRecvWhisperModel
  rw [bug13_tryFrom_clean]; dsimp only [bug13StA1]
  unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel
  rw [show (pqxdhSessionParams realPEParams).expectedAddrs bug13GA.party = bug13Addrs by
    rw [hparty]; rfl]
  rw [hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast]
  unfold SessionState.tryDecryptFromRecord
  have hver : ¬ ((((SessionState.new currentVersion ⟨⟨bug13IdAPubFast⟩⟩ ⟨⟨bug13IdBPubFast⟩⟩ pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨bug13SpkPubFast⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage.version.toNat ≠
      ({ bug13SmCanon with serialized := bug13WireBody }).messageVersion.toNat) := fun h => h rfl
  simp only [hver, ↓reduceIte]
  unfold SessionState.tryDecryptWithState TripleRatchet.decrypt
  have hsk : bug13SmCanon.senderRatchetKey = ⟨bug13SpkPubFast⟩ := rfl
  have hctr : bug13SmCanon.counter = 0#32 := rfl
  have hpq : bug13SmCanon.pqRatchet = bug13PqMsg := rfl
  simp only [mut_exec_bind, mut_exec_fromSessionState, mut_exec_onRatchet, mut_exec_get,
    mut_exec_pure, mut_exec_liftE,
    SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
    SessionState.setUnacknowledgedPreKeyMessage, List.nil_append, List.length_singleton,
    show ¬ (CryptoGames.LibsignalSession.maxReceiverChains < 1) from by decide,
    hsk, hctr, hpq,
    mut_exec_ensure0, mut_exec_consume0, hSpqrPan, hSpqrModel, Bool.false_eq_true, ↓reduceIte]
  have hmk_eq : (ChainKey.messageKeys realPEParams.C.F ⟨bug13Ck0Fast, 0#32⟩).generateKeys
      realPEParams.C.F none = bug13Mk := rfl
  have hvm : SignalMessage.verifyMacWithAddresses realPEParams.C.F
      { messageVersion := bug13SmCanon.messageVersion
        senderRatchetKey := ⟨bug13SpkPubFast⟩
        counter := 0#32
        previousCounter := bug13SmCanon.previousCounter
        ciphertext := bug13SmCanon.ciphertext
        pqRatchet := bug13PqMsg
        addresses := bug13SmCanon.addresses
        serialized := bug13WireBody }
      bug13Addrs ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = false :=
    bug13_clean_verifyMac_false
  rw [hmk_eq, hvm]
  simp only [Bool.not_false, ↓reduceIte, mut_exec_throw, mut_exec_bind]
  rfl

/-- Mutated `ratchetDecSignalDom` and `ratchetDecSignalEval` on `bug13SmCanon`: domain holds with
`allowSampleNttExcuse := False` and evaluator returns `.ok (bug13Plaintext, ...)` (`exit 0`). -/
theorem bug13_ratchetDecSignal_dom_and_eval :
    let fs0 := initFsState (cliProcessInputs bug13RecvInp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let lName := bytesOfString (partyAddress .A).name
    let lDev := BitVec.ofNat 8 (partyAddress .A).device
    let coinsBs := keyToBytes32 0#256
    ratchetDecSignalDom realCrypto.F realPqxdhPrims.K bug13ProtocolOps bug13StoresSpqrOps
      fs0.entries bug13SmCanon rName rDev lName lDev [] [] [] coinsBs ∧
    ∃ chPeers' chSess',
      ratchetDecSignalEval realCrypto.F realPqxdhPrims.K bug13ProtocolOps bug13StoresSpqrOps
        fs0.entries bug13SmCanon rName rDev lName lDev [] [] [] coinsBs =
        .ok (bug13Plaintext, [], chPeers', chSess') ∧
      LibsignalBinary.Proofs.Cli.MainExecDefs.CommitStoresValid fs0.entries
        { identityOwn := [], identityPeers := chPeers', signed := [], kyberOneTime := [],
          kyberLastResort := [], oneTime := [], sessions := chSess', pubDir := [] } := by
  intro fs0 rName rDev lName lDev coinsBs
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug13StA1 :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr bug13_stA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, pqr0, ephA, hinit, hparty, hepoch, hce, hsess⟩ := bug13_init_spec
  obtain ⟨st1, hspqr⟩ := bug13_spqr_recv_ok pqr0
  have hSpqrModel : (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg = .ok (st1, none) := by
    set st0 := (pqxdhSpqrSession realPEParams).init .a2b pqr0
    unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.spqrV1Assembled,
      CryptoVerification.LibsignalSpqrV1.toSpqrModel,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
    have hF : realPEParams.C.F = realCrypto.F := rfl
    have hK : realPEParams.Q.K = realPqxdhPrims.K := rfl
    rw [hF, hK, hspqr]; rfl
  have hSpqrPan : (pqxdhSpqrSession realPEParams).recvPanics
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg = false := by
    set st0 := (pqxdhSpqrSession realPEParams).init .a2b pqr0
    unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.spqrV1Assembled,
      CryptoVerification.LibsignalSpqrV1.toSpqrModel,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith,
      CryptoVerification.LibsignalSpqrV1.recvPanicsB]
    have hF : realPEParams.C.F = realCrypto.F := rfl
    have hK : realPEParams.Q.K = realPqxdhPrims.K := rfl
    rw [hF, hK, hspqr]
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug13MeA bug13XA bug13GA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate bug13X .A bug13MeA bug13BundleB bug13TInit bug13XA bug13GA hinit)
  have hb := reachPqFor_session_clone_bounds hR rfl
  have hparts := sessionDataParts_reachPqFor hR rfl
  set cmd := Cmd.recv (partyAddress .B)
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug13StA1 cmd []
        coinsBs (wireWhisper :: bug13WireBody)))).entries := by
    dsimp only [fs0, bug13RecvInp, cmd, coinsBs]
    rw [← pqRecvInputsFor_partyAddress]; rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug13StA1)
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := wireWhisper :: bug13WireBody)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := wireWhisper :: bug13WireBody)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := wireWhisper :: bug13WireBody)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hpeer' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity fs0.entries [] rName =
      some (some ⟨⟨bug13IdBPubFast⟩⟩) := by
    rw [hfs0_eq, ← bug13_idB_eq_fast]; exact hstores.2.2.2.1
  have hload' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev =
      some (some ([], some (.ofSession (pqSessionOf bug13XA bug13GA)))) := by
    rw [hfs0_eq]; exact hload
  set sd0 : ProtoSessionData := .ofSession (pqSessionOf bug13XA bug13GA)
  have htr_false := hlaws.trExtract_false bug13XA bug13GA (reachPqFor_senderChainClamped hR)
  have htr_ok := hlaws.trExtract_ok bug13XA bug13GA
  have hself_false : ratchetIsSelfSend sd0 lName rName = false := by
    have hloc : sd0.localIdentityPublic = (⟨⟨bug13IdAPubFast⟩⟩ : IdentityKey).serialize := by
      dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]
      rw [hsess, bug13_idA_pk_eq_fast]; rfl
    have hrem : sd0.remoteIdentityPublic = (⟨⟨bug13IdBPubFast⟩⟩ : IdentityKey).serialize := by
      dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]
      rw [hsess, bug13_idB_eq_fast]; rfl
    unfold ratchetIsSelfSend
    rw [hloc, hrem]
    have hbeq : ((⟨⟨bug13IdAPubFast⟩⟩ : IdentityKey) == ⟨⟨bug13IdBPubFast⟩⟩) = false := by rfl_kernel
    have hdl : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        (⟨⟨bug13IdAPubFast⟩⟩ : IdentityKey).serialize = .ok ⟨⟨bug13IdAPubFast⟩⟩ := by
      unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey IdentityKey.serialize
      rw [CryptoVerification.LibsignalSession.publicKey_deserialize_serialize]; rfl
    have hdr : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        (⟨⟨bug13IdBPubFast⟩⟩ : IdentityKey).serialize = .ok ⟨⟨bug13IdBPubFast⟩⟩ := by
      unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey IdentityKey.serialize
      rw [CryptoVerification.LibsignalSession.publicKey_deserialize_serialize]; rfl
    have hne_rem : (⟨⟨bug13IdBPubFast⟩⟩ : IdentityKey).serialize.isEmpty = false := rfl
    rw [hdl, hne_rem, hdr]
    simp only [Bool.false_eq_true, ↓reduceIte,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool, hbeq]
    rfl
  have hvm_true : bug13SmCanon.verifyMacWithAddresses realCrypto.F
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
        rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32))
      ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = true := by
    have hser_eq :
        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) = bug13Addrs := by
      rw [bug13Addrs_eq_lit]
      unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
      rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
      rfl_kernel
    rw [hser_eq]
    exact verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion bug13Mk.macKey
      bug13Addrs bug13Addrs ⟨bug13SpkPubFast⟩ 0#32 0#32 bug13Ctext ⟨⟨bug13IdBPubFast⟩⟩
      ⟨⟨bug13IdAPubFast⟩⟩ bug13PqMsg (addrsOk_refl _)
  have haes_raw :
      CryptoGames.LibsignalSession.aesCbcDecrypt realCrypto.D bug13Mk.cipherKey bug13Mk.iv
        bug13Ctext = some bug13Plaintext :=
    aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc bug13Mk.cipherKey bug13Mk.iv bug13Plaintext
  have haes_ok :
      CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
        (CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 bug13Mk.cipherKey))
        (CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE bug13Mk.iv))
        bug13Ctext = some bug13Plaintext := by
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32,
      CryptoGames.CBC.bytesToBlock_blockToBytesLE]
    exact haes_raw
  set ck1 : ChainKey :=
    ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F bug13Ck0Fast
      CryptoGames.Ratchet.chainKeySeed), 1#32⟩
  set tr0 : TripleRatchet (List (BitVec 8)) :=
    { ratchet :=
        { rootKey := pA.1
          senderChain := some ⟨ephA, ⟨pA.2, 0#32⟩⟩
          receiverChains := [⟨⟨bug13SpkPubFast⟩, some ⟨bug13Ck0Fast, 0#32⟩, []⟩]
          previousCounter := 0#32
          maxForwardJumps := CryptoGames.LibsignalSession.maxForwardJumps }
      pqrState := (pqxdhSpqrSession realPEParams).init .a2b pqr0
      localIdentityKey := ⟨⟨bug13IdAPubFast⟩⟩
      remoteIdentityKey := ⟨⟨bug13IdBPubFast⟩⟩ }
  set rs2 : RatchetState :=
    { tr0.ratchet with receiverChains := [⟨⟨bug13SpkPubFast⟩, some ck1, []⟩] }
  set tr1 : TripleRatchet (List (BitVec 8)) :=
    { tr0 with ratchet := rs2, pqrState := st1 }
  set sd1 : ProtoSessionData :=
    { LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr1 sd0 with
      pendingPreKey := none
      pendingKyberPreKey := none }
  have htr_eq_false : bug13ProtocolOps.trExtract sd0 false = .ok tr0 := by
    dsimp only [bug13ProtocolOps]
    rw [htr_false, hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast]
    rfl
  have htry_val :
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K bug13ProtocolOps sd0 bug13SmCanon
        rName rDev lName lDev coinsBs = .ok (bug13Plaintext, sd1, ⟨⟨bug13IdBPubFast⟩⟩) := by
    have hloc : sd0.localIdentityPublic = (⟨⟨bug13IdAPubFast⟩⟩ : IdentityKey).serialize := by
      dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]
      rw [hsess, bug13_idA_pk_eq_fast]; rfl
    have hrem : sd0.remoteIdentityPublic = (⟨⟨bug13IdBPubFast⟩⟩ : IdentityKey).serialize := by
      dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]
      rw [hsess, bug13_idB_eq_fast]; rfl
    have hdl : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        sd0.localIdentityPublic = .ok ⟨⟨bug13IdAPubFast⟩⟩ := by
      rw [hloc]; unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        IdentityKey.serialize
      rw [CryptoVerification.LibsignalSession.publicKey_deserialize_serialize]; rfl
    have hdr : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        sd0.remoteIdentityPublic = .ok ⟨⟨bug13IdBPubFast⟩⟩ := by
      rw [hrem]; unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
        IdentityKey.serialize
      rw [CryptoVerification.LibsignalSession.publicKey_deserialize_serialize]; rfl
    have hrem_ne : sd0.remoteIdentityPublic.isEmpty = false := by rw [hrem]; rfl
    have hsame_false : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
        ⟨⟨bug13IdAPubFast⟩⟩ lName ⟨⟨bug13IdBPubFast⟩⟩ rName = false := by
      unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      have hbeq : ((⟨⟨bug13IdAPubFast⟩⟩ : IdentityKey) == ⟨⟨bug13IdBPubFast⟩⟩) = false := by
        rfl_kernel
      rw [hbeq]; rfl
    have hsk : bug13SmCanon.senderRatchetKey = ⟨bug13SpkPubFast⟩ := rfl
    have hctr : bug13SmCanon.counter = 0#32 := rfl
    have hpq : bug13SmCanon.pqRatchet = bug13PqMsg := rfl
    have hct : bug13SmCanon.ciphertext = bug13Ctext := rfl
    unfold evalTryDecryptWithState
    dsimp only
    rw [hdl, hrem_ne, hdr]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.map]
    have hcmk : bug13ProtocolOps.consumeMkEval =
        (fun F their ck counter msgType r =>
          CryptoGames.LibsignalSession.Mut.exec
            (RatchetState.consumeMessageKey F their ck counter msgType) r) := rfl
    rw [hsame_false, htr_eq_false]
    dsimp only [tr0]
    simp only [hcmk, hsk, hctr, hpq, hct, RatchetState.findReceiverChainKey,
      RatchetState.findReceiverChainIndex, List.findIdx?, List.findIdx?.go, beq_self_eq_true,
      ↓reduceIte, List.getElem?_cons_zero, Except.toOption, mut_exec_consume0]
    rw [hspqr]
    have hmk_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
        (.seed (ChainKey.messageKeys realCrypto.F ⟨bug13Ck0Fast, 0#32⟩)) none = bug13Mk := rfl
    dsimp only [bug13ProtocolOps, cliProtocolOps]
    simp only [CryptoVerification.LibsignalSpqrV1.recvKeyToSalt?, hmk_eq,
      hvm_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haes_ok]
    rfl
  have htight0 : TopStateTight realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) := by
    have ht := reachPqFor_topStateTight hR; rw [hsess] at ht; exact ht
  have hser_sd1 : PoolSerializeBounded [] (some sd1) := by
    have htr_inv : ∀ selfS tr, bug13ProtocolOps.trExtract sd0 selfS = .ok tr →
        LibsignalBinary.Proofs.Cli.MainBridge3.RcsSeedInv tr.ratchet.receiverChains ∧
        TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState := by
      intro selfS tr htr
      obtain ⟨_, hpqr_eq, hrcs_eq, _⟩ := htr_ok selfS tr htr
      refine ⟨⟨by rw [hrcs_eq, hsess]; simp [SessionState.setUnacknowledgedPreKeyMessage,
          SessionState.setSenderChain, SessionState.addReceiverChain, SessionState.new,
          CryptoGames.LibsignalSession.maxReceiverChains], fun rc hrc => ?_⟩,
        by rw [hpqr_eq, hsess]; exact htight0⟩
      rw [hrcs_eq, hsess] at hrc
      simp only [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
        SessionState.addReceiverChain, SessionState.new, List.nil_append,
        CryptoGames.LibsignalSession.maxReceiverChains, List.length_singleton,
        show ¬ (5 < 1) from by decide, ↓reduceIte, List.mem_singleton] at hrc
      subst hrc; exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    have hparts2 := sessionDataParts_ratTryDecrypt hparts htr_inv rfl htry_val
    exact hlaws.sessSerBounded_of_bounded [] sd1 (by simp) nofun
      (sessionDataBounded_of_parts hparts2)
  set sA1 : SessionState Bytes :=
    { bug13GA.session with
      receiverChains := [⟨⟨bug13SpkPubFast⟩, some ck1, []⟩]
      pqRatchetState := st1
      pendingPreKey := false }
  have hsd1_eq : sd1 = .ofSession (pqSessionOf bug13XA { bug13GA with session := sA1 }) := by
    dsimp only [sd1, sd0, tr1, rs2, tr0, sA1, ProtoSessionData.ofSession, pqSessionOf,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto]
    rw [hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast]; rfl
  have hR1 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug13MeA bug13XA { bug13GA with session := sA1 } := by
    have htf_canon : SignalMessage.tryFrom protoSignalCodec bug13SmCanon.serialized = .ok bug13SmCanon := by
      set protoBs := protoSignalCodec.encode
        { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
          counter := some 0#32
          previousCounter := some 0#32
          ciphertext := some bug13Ctext
          pqRatchet := some bug13PqMsg
          addresses := bug13Addrs }
      set macBs := computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
        (serializeContent protoSignalCodec currentVersion ⟨bug13SpkPubFast⟩ 0#32 0#32
          bug13Ctext bug13PqMsg bug13Addrs)
      have hml : macBs.length = macLength := computeMac_length _ _ _ _ _
      have hwb : bug13SmCanon.serialized = 0x44#8 :: (protoBs ++ macBs) := rfl
      have hlen : bug13SmCanon.serialized.length - macLength = protoBs.length + 1 := by
        rw [hwb, List.length_cons, List.length_append, hml]; omega
      have hProtoEq : (bug13SmCanon.serialized.take (bug13SmCanon.serialized.length - macLength)).drop 1 =
          protoBs := by
        rw [hlen, hwb, List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_left]
      have hDec : protoSignalCodec.decode
          ((bug13SmCanon.serialized.take (bug13SmCanon.serialized.length - macLength)).drop 1) =
          some { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
                 counter := some 0#32
                 previousCounter := some 0#32
                 ciphertext := some bug13Ctext
                 pqRatchet := some bug13PqMsg
                 addresses := bug13Addrs } := by
        rw [hProtoEq]; exact bug13_proto_roundtrip
      have hLenGe : ¬ (bug13SmCanon.serialized.length < macLength + 1) := by
        rw [hwb, List.length_cons, List.length_append, hml]; omega
      have hPkDeser : PublicKey.deserialize (⟨bug13SpkPubFast⟩ : PublicKey).serialize =
          .ok ⟨bug13SpkPubFast⟩ :=
        CryptoVerification.LibsignalSession.publicKey_deserialize_serialize ⟨bug13SpkPubFast⟩
      have hhead : (bug13SmCanon.serialized.headD 0 >>> 4 : BitVec 8) = currentVersion := rfl
      have hlt1 : ¬ (currentVersion < preKyberVersion) := by decide
      have hlt2 : ¬ (currentVersion < currentVersion) := by decide
      unfold SignalMessage.tryFrom
      simp only [hLenGe, ↓reduceIte, hhead, hlt1, hlt2, hDec, hPkDeser]
      rfl
    have hrec_eq :
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
          realPEParams (partyAddress .A) (partyAddress .B)).receive bug13GA
          bug13SmCanon.serialized 0#256 =
        some ({ bug13GA with session := sA1 }, 0, 1, bug13Plaintext) := by
      unfold CryptoGames.LibsignalSession.Params.receive
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress]
      rw [show (pqxdhSessionParams realPEParams).codec = protoSignalCodec from rfl, htf_canon]
      rw [show (pqxdhSessionParams realPEParams).expectedAddrs bug13GA.party = bug13Addrs by
        rw [hparty]; rfl]
      dsimp only [pqxdhSessionParams]
      have hdec_step :
          SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
            bug13Addrs bug13SmCanon .whisper 0#256 bug13GA.session = (.ok bug13Plaintext, sA1) := by
        rw [hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast]
        unfold SessionState.tryDecryptFromRecord
        have hver2 : ¬ ((((SessionState.new currentVersion ⟨⟨bug13IdAPubFast⟩⟩ ⟨⟨bug13IdBPubFast⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
            ⟨bug13SpkPubFast⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain
            ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage.version.toNat ≠
            bug13SmCanon.messageVersion.toNat) := fun h => h rfl
        simp only [hver2, ↓reduceIte]
        unfold SessionState.tryDecryptWithState TripleRatchet.decrypt
        have hsk2 : bug13SmCanon.senderRatchetKey = ⟨bug13SpkPubFast⟩ := rfl
        have hctr2 : bug13SmCanon.counter = 0#32 := rfl
        have hpq2 : bug13SmCanon.pqRatchet = bug13PqMsg := rfl
        have hct2 : bug13SmCanon.ciphertext = bug13Ctext := rfl
        simp only [mut_exec_bind, mut_exec_fromSessionState, mut_exec_onRatchet, mut_exec_get,
          mut_exec_pure, mut_exec_liftE, mut_exec_modify,
          SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
          SessionState.setUnacknowledgedPreKeyMessage, SessionState.clearUnacknowledgedPreKeyMessage,
          TripleRatchet.applyToSessionState, List.nil_append, List.length_singleton,
          show ¬ (CryptoGames.LibsignalSession.maxReceiverChains < 1) from by decide,
          hsk2, hctr2, hpq2, hct2,
          mut_exec_ensure0, mut_exec_consume0, hSpqrPan, hSpqrModel, Bool.false_eq_true, ↓reduceIte]
        have hmk_eq2 : (ChainKey.messageKeys realCrypto.F ⟨bug13Ck0Fast, 0#32⟩).generateKeys
            realCrypto.F none = bug13Mk := rfl
        have hvm2 : bug13SmCanon.verifyMacWithAddresses realCrypto.F bug13Addrs
            ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = true :=
          verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion bug13Mk.macKey
            bug13Addrs bug13Addrs ⟨bug13SpkPubFast⟩ 0#32 0#32 bug13Ctext ⟨⟨bug13IdBPubFast⟩⟩
            ⟨⟨bug13IdAPubFast⟩⟩ bug13PqMsg (addrsOk_refl _)
        rw [hmk_eq2, hvm2]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, haes_raw, mut_exec_modify,
          mut_exec_pure, mut_exec_bind]
        dsimp only [sA1]
        rw [hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast]
        rfl
      rw [show realPEParams.C = realCrypto from rfl, hdec_step]
      have hidx : bug13GA.session.receiverChains.findIdx?
          (·.senderRatchetKey == bug13SmCanon.senderRatchetKey) = some 0 := by
        have hsk2 : bug13SmCanon.senderRatchetKey = ⟨bug13SpkPubFast⟩ := rfl
        rw [hsess, bug13_spk_eq_fast, hsk2]
        simp [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
          SessionState.addReceiverChain, SessionState.new,
          CryptoGames.LibsignalSession.maxReceiverChains]
      have hctr2 : bug13SmCanon.counter = 0#32 := rfl
      rw [hidx, hctr2]
      dsimp only [sA1]
      simp [hce]
    exact ReachablePqxdhSessionFor.recv hR
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq hR rfl; omega) hrec_eq
  have hp_len (Q : Party) :
      (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    cases Q <;> decide
  have hsm_ser_len : 8 ≤ bug13SmCanon.serialized.length ∧ bug13SmCanon.serialized.length < 2 ^ 58 := by
    dsimp only [bug13SmCanon, SignalMessage.new, serializeContent]
    set pm : CryptoGames.LibsignalSession.ProtoSignalMessage :=
      { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
        counter := some 0#32
        previousCounter := some 0#32
        ciphertext := some bug13Ctext
        pqRatchet := some bug13PqMsg
        addresses := bug13Addrs }
    have hml : (computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
        (0x44#8 :: protoSignalCodec.encode pm)).length = 8 := computeMac_length _ _ _ _ _
    have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
      CryptoVerification.E2E.encodeVarint_length_le v
    have hbf (t : Nat) (bs : List (BitVec 8)) :
        (CryptoVerification.LibsignalProtoCodec.encodeBytesField t (some bs)).length ≤
          bs.length + 20 := by
      unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
        CryptoVerification.LibsignalProtoCodec.encodeKey
      have h1 := hvl (BitVec.ofNat 64 (t * 8 +
        CryptoVerification.LibsignalProtoCodec.WireType.lengthDelimited.toNat))
      have h2 := hvl (BitVec.ofNat 64 bs.length)
      simp only [List.length_append]; omega
    have hpl : (protoSignalCodec.encode pm).length < 2 ^ 50 := by
      dsimp only [pm]
      rw [bug13Addrs_eq_lit]
      unfold protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
      simp only [List.length_append]
      have h1 := hbf 1 (⟨bug13SpkPubFast⟩ : PublicKey).serialize
      have h1l : (⟨bug13SpkPubFast⟩ : PublicKey).serialize.length = 33 :=
        CryptoVerification.LibsignalSession.publicKey_serialize_length _
      have h2 : (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 2 (some 0#32)).length = 2 := rfl
      have h3 : (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 3 (some 0#32)).length = 2 := rfl
      have h4 := hbf 4 bug13Ctext
      have h4l : bug13Ctext.length = 16 := bug13Ctext_length
      have h5 := hbf 5 bug13PqMsg
      have h5l : bug13PqMsg.length = 3 := rfl
      have h6 := hbf 6 bug13AddrsLit
      have h6l : bug13AddrsLit.length = 36 := rfl
      omega
    change 8 ≤ (0x44#8 :: protoSignalCodec.encode pm ++
        computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
          (0x44#8 :: protoSignalCodec.encode pm)).length ∧
      (0x44#8 :: protoSignalCodec.encode pm ++
        computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
          (0x44#8 :: protoSignalCodec.encode pm)).length < 2 ^ 58
    simp only [List.length_cons, List.length_append, hml]; omega
  have hct_len : bug13SmCanon.ciphertext.length = 16 := bug13Ctext_length
  have hsm_pq : bug13SmCanon.pqRatchet = bug13PqMsg := rfl
  have hdom_dec : ratchetDecSignalDom realCrypto.F realPqxdhPrims.K bug13ProtocolOps
      bug13StoresSpqrOps fs0.entries bug13SmCanon rName rDev lName lDev [] [] [] coinsBs := by
    have hd_pq : bug13SmCanon.pqRatchet.length ≤ 2097152 := by rw [hsm_pq]; decide
    have hd_ct1 : bug13SmCanon.ciphertext.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
      rw [hct_len]; decide
    have hd_ct2 : bug13SmCanon.ciphertext.length ≤ bug13SmCanon.serialized.length + 4096 := by
      rw [hct_len]; omega
    have hd_dvr1 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DirValidRead fs0.entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
        (addressTextBytes rName rDev) := by
      rw [hfs0_eq]
      exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun
    have hd_dvr2 : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.DirValidRead fs0.entries
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.identitiesDirBytes [] rName := by
      rw [hfs0_eq]
      exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun
    have hd_deser : ∀ bs,
        LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.dirGetOpt fs0.entries
          LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.sessionsDirBytes []
          (addressTextBytes rName rDev) = some bs →
        bs ≠ [] → bug13StoresSpqrOps.sessDeserBounded bs := by
      intro bs hg hne
      rw [hfs0_eq] at hg
      exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := coinsBs)
        (stdin := wireWhisper :: bug13WireBody) hlaws hpair hdom (by intro _ h; cases h)
        (by intro _ h; cases h) hg hne
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      hsm_ser_len.1, hsm_ser_len.2, hd_pq, hd_ct1, hd_ct2, hd_dvr1, hd_dvr2,
      by decide, by decide, hd_deser, ?_⟩
    intro prev curr hls
    change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev = some (some (prev, curr)) at hls
    rw [hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    refine ⟨hb.1, hb.2.1, hb.2.2.1, trivial, trivial, ?_, ?_⟩
    · intro pt sd'' rik hok
      rw [htry_val] at hok
      injection hok with hp'; rcases Prod.mk.inj hp' with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      exact hser_sd1
    · intro selfS tr htr
      obtain ⟨hrem_eq, hpqr_eq, hrcs_eq, hmfj⟩ := htr_ok selfS tr htr
      have hrem_tr : tr.remoteIdentityKey = ⟨⟨bug13IdBPubFast⟩⟩ := by
        rw [hsess, bug13_idB_eq_fast] at hrem_eq
        simp only [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
          SessionState.addReceiverChain, SessionState.new, Option.some.injEq] at hrem_eq
        exact hrem_eq.symm
      have hrem_ser : sd0.remoteIdentityPublic = (⟨⟨bug13IdBPubFast⟩⟩ : IdentityKey).serialize := by
        dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]
        rw [hsess, bug13_idB_eq_fast]
        simp [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
          SessionState.addReceiverChain, SessionState.new]
      have hrem_ne : ¬ sd0.remoteIdentityPublic.isEmpty := by
        rw [hrem_ser]; simp [IdentityKey.serialize, PublicKey.serialize]
      have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
          sd0.remoteIdentityPublic = .ok tr.remoteIdentityKey := by
        rw [hrem_tr, hrem_ser]
        unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
          IdentityKey.serialize
        rw [CryptoVerification.LibsignalSession.publicKey_deserialize_serialize]; rfl
      have hrcs_val : tr.ratchet.receiverChains =
          [⟨⟨bug13SpkPubFast⟩, some ⟨bug13Ck0Fast, 0#32⟩, []⟩] := by
        rw [hrcs_eq, hsess, bug13_spk_eq_fast]
        simp [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
          SessionState.addReceiverChain, SessionState.new,
          CryptoGames.LibsignalSession.maxReceiverChains]
      have hchains : CryptoVerification.SessionModel.ChainsOk tr.ratchet := by
        intro rc hrc
        rw [hrcs_val, List.mem_singleton] at hrc
        subst hrc
        exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
      have hpqr_val : tr.pqrState = (pqxdhSpqrSession realPEParams).init .a2b pqr0 := by
        rw [hpqr_eq, hsess]; rfl
      have hi_rcs_map : ∃ rcs : List CryptoGames.LibsignalSession.ReceiverChain,
          sd0.receiverChains = rcs.map .ofReceiverChain := by
        refine ⟨[⟨⟨bug13SpkPubFast⟩, some ⟨bug13Ck0Fast, 0#32⟩, []⟩], ?_⟩
        dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]
        rw [hsess, bug13_spk_eq_fast]
        simp [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
          SessionState.addReceiverChain, SessionState.new,
          CryptoGames.LibsignalSession.maxReceiverChains]
      have hi_pqr_len : tr.pqrState.length ≤ 300000 := by
        rw [hpqr_val]; have hle := topStateTight_length_le _ _ htight0; omega
      have hi_pqr_val : bug13ProtocolOps.trPqrValid tr.pqrState := by
        rw [hpqr_val]; exact htight0
      have hi_rcs_len : tr.ratchet.receiverChains.length ≤ 999 := by
        rw [hrcs_val]; simp
      have hi_mk_len : ∀ rc ∈ tr.ratchet.receiverChains,
          ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61 := by
        intro rc hrc; rw [hrcs_val, List.mem_singleton] at hrc; subst hrc; intro g hg; cases hg
      have hi_tape : (tr.ratchet.findReceiverChainKey bug13SmCanon.senderRatchetKey).toOption =
          some none → 32 ≤ coinsBs.length :=
        fun _ => by simp [coinsBs, keyToBytes32]
      have hi_term : bug13ProtocolOps.allowSampleNttExcuse ∨
          bug13ProtocolOps.spqrRecvTerminates tr.pqrState bug13SmCanon.pqRatchet :=
        Or.inr ⟨by rw [hpqr_val]; exact spqrStateNoEkSentCt1_initA pqr0,
          by rw [hpqr_val, hsm_pq, hspqr]; rfl⟩
      exact ⟨hrem_ne, hrem_dec, hi_rcs_map, hchains,
        fun hs => hmfj (by rw [hself_false] at hs; exact hs),
        fun rs1 ck hdh => (chainsOk_of_ratEvalDhRatchetStep hchains hdh).2,
        hi_pqr_len, hi_pqr_val, hi_rcs_len, hi_mk_len, hi_tape, hi_term,
        trivial, trivial, trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  refine ⟨hdom_dec, [(rName, (⟨⟨bug13IdBPubFast⟩⟩ : IdentityKey).publicKey.serialize)],
    [(addressTextBytes rName rDev,
      CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug13XA)
        { bug13GA with session := sA1 })], ?_, ?_⟩
  · unfold ratchetDecSignalEval
    have hload_b : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
        bug13StoresSpqrOps.sessDec fs0.entries [] rName rDev =
        some (some ([], some sd0)) := hload'
    rw [hload_b]; dsimp only
    have hver_ok : ((if sd0.sessionVersion == 0#32 then 2#32 else sd0.sessionVersion) !=
        bug13SmCanon.messageVersion.zeroExtend 32) = false := by
      have hmv : bug13SmCanon.messageVersion = currentVersion := rfl
      have hsv : sd0.sessionVersion = currentVersion.zeroExtend 32 := by
        dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl
      rw [hsv, hmv]; rfl
    rw [hver_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htry_val]; dsimp only
    rw [hpeer']; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hser_eq : bug13StoresSpqrOps.sessEnc [] (some sd1) =
        some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug13XA)
          { bug13GA with session := sA1 }) := by
      dsimp only [bug13StoresSpqrOps, cliStoresSpqrOps]
      rw [hsd1_eq]
      exact hlaws.sessEnc_curr hR1 rfl
    rw [hser_eq]; rfl
  · rw [hfs0_eq]
    exact (commit_peer_session_fsView_for (W := realPEParams)
      (aA := partyAddress .A) (aB := partyAddress .B) (st := bug13StA1)
      (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := wireWhisper :: bug13WireBody) hpair
      (by intro _ h; cases h) (by intro _ h; cases h) ⟨⟨bug13IdBPubFast⟩⟩ bug13XA
      { bug13GA with session := sA1 }
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq (g := { bug13GA with session := sA1 }) hR1 rfl
          unfold Arm64.FS_SAFE_MAX_FILESIZE; omega)).1

/-- Exit-code contradiction (`0 ≠ 1`) separating any mutant `exit 0` outcome from clean
`pqxdhExpectedOutcome` on `bug13RecvInp`. -/
theorem bug13_outcome_ne_clean (outBytes : List (BitVec 8))
    (fsOut : String → Option (List (BitVec 8))) :
    Outcome.exited 0 outBytes fsOut ≠
      pqxdhExpectedOutcome realPEParams bug13RecvInp
        (pqRecvWhisperModel realPEParams bug13StA1 bug13WireBody 0#256) := by
  rw [bug13_clean_model_none]
  unfold pqxdhExpectedOutcome observe
  intro h; cases h

/-- `wireWhisper :: bug13WireBody` fits comfortably inside `stdinCapBytes`. -/
theorem bug13_stdin_len_le : (wireWhisper :: bug13WireBody).length ≤ stdinCapBytes := by
  have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
    CryptoVerification.E2E.encodeVarint_length_le v
  have hbf (t : Nat) (bs : List (BitVec 8)) :
      (CryptoVerification.LibsignalProtoCodec.encodeBytesField t (some bs)).length ≤
        bs.length + 20 := by
    unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
      CryptoVerification.LibsignalProtoCodec.encodeKey
    have ha := hvl (BitVec.ofNat 64 (t * 8 +
      CryptoVerification.LibsignalProtoCodec.WireType.lengthDelimited.toNat))
    have hb := hvl (BitVec.ofNat 64 bs.length)
    simp only [List.length_append]; omega
  set pm : CryptoGames.LibsignalSession.ProtoSignalMessage :=
    { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
      counter := some 0#32
      previousCounter := some 0#32
      ciphertext := some bug13Ctext
      pqRatchet := some bug13PqMsg
      addresses := bug13Addrs }
  have hpl : (protoSignalCodec.encode pm).length ≤ 1000 := by
    dsimp only [pm]; rw [bug13Addrs_eq_lit]
    unfold protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
    simp only [List.length_append]
    have ha := hbf 1 (⟨bug13SpkPubFast⟩ : PublicKey).serialize
    have hal : (⟨bug13SpkPubFast⟩ : PublicKey).serialize.length = 33 :=
      CryptoVerification.LibsignalSession.publicKey_serialize_length _
    have hb : (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 2 (some 0#32)).length = 2 := rfl
    have hc : (CryptoVerification.LibsignalProtoCodec.encodeUint32Field 3 (some 0#32)).length = 2 := rfl
    have hd := hbf 4 bug13Ctext
    have hdl : bug13Ctext.length = 16 := bug13Ctext_length
    have he := hbf 5 bug13PqMsg
    have hel : bug13PqMsg.length = 3 := rfl
    have hf := hbf 6 bug13AddrsLit
    have hfl : bug13AddrsLit.length = 36 := rfl
    omega
  have hml : (computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
      (0x44#8 :: protoSignalCodec.encode pm)).length = macLength :=
    computeMac_length _ _ _ _ _
  change (wireWhisper :: 0x4f#8 :: (protoSignalCodec.encode pm ++
      computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
        (0x44#8 :: protoSignalCodec.encode pm))).length ≤ stdinCapBytes
  simp only [List.length_cons, List.length_append, hml]
  have hcap : stdinCapBytes = 1048576 := rfl
  have hm8 : macLength = 8 := rfl
  omega

/-- Complete `cliExecPre` + exit-code separation (`0 ≠ 1`) for `Bug13` under
`cliRunDomWith bug13ProtocolOps bug13Hops` / `cliRunEvalWith bug13ProtocolOps bug13Hops`. -/
theorem bug13_recv_exec_and_ne :
    let cmd : Cmd := .recv (partyAddress .B)
    let stdinBs : List (BitVec 8) := wireWhisper :: bug13WireBody
    let coinsBs : List (BitVec 8) := keyToBytes32 0#256
    let fs0 := initFsState (cliProcessInputs bug13RecvInp)
    cliExecPre (cliRunDomWith bug13ProtocolOps bug13Hops)
      (cliRunEvalWith bug13ProtocolOps bug13Hops) cmd fs0.entries coinsBs stdinBs ∧
    cliExecEval (cliRunEvalWith bug13ProtocolOps bug13Hops) cmd fs0 coinsBs stdinBs ≠
      pqxdhExpectedOutcome realPEParams bug13RecvInp
        (pqRecvWhisperModel realPEParams bug13StA1 bug13WireBody 0#256) := by
  intro cmd stdinBs coinsBs fs0
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug13StA1 :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr bug13_stA1_in_domain
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug13StA1 cmd [] coinsBs stdinBs))).entries := by
    dsimp only [fs0, bug13RecvInp, cmd, coinsBs, stdinBs]
    rw [← pqRecvInputsFor_partyAddress]; rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug13StA1)
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := stdinBs)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := stdinBs)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (bytesOfString (partyAddress .A).name, BitVec.ofNat 8 (partyAddress .A).device) := by
    rw [hfs0_eq]; exact hstores.1
  obtain ⟨hdom_dec, chPeers', chSess', heval_dec, hcommit_ok⟩ := bug13_ratchetDecSignal_dom_and_eval
  have hwin : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
    dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
    exact decide_eq_true bug13_stdin_len_le
  have hns : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
      maxPlaintextBytes < stdinBs.length) := fun h => Bool.noConfusion h.1
  have hrun_dom :
      cliRunDomWith bug13ProtocolOps bug13Hops fs0.entries
        (LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal cmd
          (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device))
        {} (LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput cmd stdinBs) coinsBs := by
    dsimp only [cliRunDomWith, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cmd, stdinBs]
    rw [hres_own]
    refine ⟨by rw [hfs0_eq]; exact hdvr.1 [] nofun, rfl, ?_⟩
    intro sm hsm
    dsimp only [bug13ProtocolOps] at hsm
    rw [bug13_tryFrom_mutant] at hsm
    injection hsm with hsm'; subst hsm'
    exact hdom_dec
  have hrun_eval :
      cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries
        (LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal cmd
          (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device))
        {} (LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput cmd stdinBs) coinsBs =
      .ok ({ identityOwn := [], identityPeers := chPeers', signed := [], kyberOneTime := [],
             kyberLastResort := [], oneTime := [], sessions := chSess', pubDir := [] },
           bug13Plaintext) := by
    dsimp only [cliRunEvalWith, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cmd, stdinBs, wireWhisper,
      bug13Hops, defaultHrmModelOps, LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
    rw [hres_own]
    have htf : bug13ProtocolOps.signalMsgTryFromEval bug13WireBody = .ok bug13SmCanon :=
      bug13_tryFrom_mutant
    simp only [htf, fs0, coinsBs, heval_dec]
  obtain ⟨hpre, heval⟩ := LibsignalBinary.Proofs.Cli.MainBridge8.cliExec_valid_of_run
    (rd := cliRunDomWith bug13ProtocolOps bug13Hops)
    (re := cliRunEvalWith bug13ProtocolOps bug13Hops)
    cmd (partyAddress .B) fs0 coinsBs stdinBs
    (validCliAddress_of_pair hpair .B) rfl (by decide) hwin hns hrun_dom
    (fun st' out hok => by
      rw [hrun_eval] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
      exact hcommit_ok)
  refine ⟨hpre, ?_⟩
  rw [heval, hrun_eval]
  exact bug13_outcome_ne_clean _ _

end BugInjection.Proofs.Computational.Tier1b.Bug13Witness
