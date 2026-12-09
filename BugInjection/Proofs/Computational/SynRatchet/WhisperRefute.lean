/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a1
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionEncode5a
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a

/-!
# Image-Free Whisper `recv` Computational Witness for Synthetic Ratchet-State Mutants

Provides the shared zero-ML-KEM whisper `recv` refutation infrastructure for
`Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`),
`Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`), and
`Synthetic/Bug03` (`synthetic-recv-chain-priv-retained`):
1. `binaryRefinementRefuted_of_recv_whisper_ne`: single-call Tier 1a refutation carrier
   from clause 3 of `CliSpecPqxdhOrExcusedAbort` (zero `SampleNTT` hypotheses).
2. `synSpqrRecv_greater_ok`: evaluates `spqr::recv` on fresh `.a2b` initial SPQR state
   with `synPqMsg = [2#8, 1#8, 0#8]`, taking the `Ordering::Greater` branch with zero
   ML-KEM calls and returning `key = some []` (`salt = none`).
3. Concrete valid post-`init` initiator `PqParty` (`synStA1`), fresh peer ratchet key
   `synPeerRk ≠ spkPub` (triggering `dh_ratchet_step`), fresh receive coins `synRc`
   whose generated sender key differs from `ephA.publicKey`, and valid algebraic
   `SignalMessage` (`synSm`).
4. Unified happy-path `CliHrmModelOps` constructors and separation theorems
   (`bug12_recv_exec_and_ne`, `bug11_recv_exec_and_ne`, `bug03_recv_exec_and_ne`)
   separating persisted session files via `PoolAlloc5a1.sessDec_encodeRecordStructure`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynRatchet.WhisperRefute

open Arm64 (FS_SAFE_MAX_FILESIZE FsPath FsEntry)
open Arm64.Process (ElfImage bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames (Party)
open CryptoGames.AES256 (aes256Dec aes256Enc)
open CryptoGames.CBC (blockToBytesLE bytesToBlock bytesToBlock_blockToBytesLE)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (chainHmac chainKeySeed clampScalar createChain rootKdf)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT x25519Pubkey)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageKeyGenerator MessageType
  Mut PrivateKey PublicKey RatchetState ReceiverChain SessionState ShaCompress
  SignalMessage TripleRatchet aesCbcDecrypt aesCbcEncrypt currentVersion
  initializeInitiatorSession rootCreateChain
)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chain ChainParamsPB Direction MlKem PqRatchetState PqRatchetStatePB
  ProtoAuthenticator V1State VersionNegotiationPB chainFrom decodeState initInner
  pbToPqRatchetState pqRatchetStateToPb_pbToPqRatchetState recv recvKeyToSalt?
  spqrDeps spqrHkdfWith spqrV1 spqrV1Init spqrV1Init_eq toSpqrModel
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives addrsE_length addrsOk_refl
  aesCbcEncrypt_length_le djbKey encodeRecordUnderExtras honestBundle
  initiateInput initiateKemCoins initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 pqxdhSpqrSession
  realUnreachedPrims rootCreateChain_honest serializedPartyAddresses
  signalWireShort_firstMsg toU8 u8Vec vecU8 wireWhisper
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain cliProcessInputs cliRun
  fileCapBytes filesOf fsView fsView_initFsState observe partyAddress
  pqRecvInputs pqRecvWhisperModel pqxdhExpectedOutcome realCrypto realPEParams
  realPqxdhPrims sessionFile stdinCapBytes
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalSession (
  publicKey_deserialize_serialize signalRoundTripShort_proto
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey dh_base_ne_zero encT_injective
  tryFrom_new verifyMacWithAddresses_new
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_base_fiber_card x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (
  aesCbcDecrypt_aes256Enc
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_init topStateTight_length_le topStateTight_recv
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a1 (
  ChainDeserBounded SessionDataDeserBounded sessDec_encodeRecordStructure
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeChainKey encodeChainList encodeChainRaw encodeDelimited encodeOptChain
  encodeOptChainKey encodePrevSessions encodeProto3Bytes encodeProto3U32
  encodeRecordStructure encodeSessionStructure sessEnc
)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (encodeRecordStructure_length)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP sessDec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyTrProto evalMkgGenerateKeys)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead dirGetOpt dirUpsert evalLoadSession evalPeerIdentity
  identitiesDirBytes sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState addressTextBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  SessionStructureCloneBounded amortizedSessionClonePhysCost
  amortizedSessionCloneSlotsCost evalDhRatchetStep evalTryDecryptWithState
  ratchetIsSelfSend ratchetPhys ratchetSlots x25519Pubkey_len
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitPhys handshakeInitSlots
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainExecDefs (CommitStoresValid commitStoresEntries)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  StoresCommitBounded commitStoresValid_and_fsView filesOf_eq_of_flat
  flatTwoTierFiles_append revLookup revLookup_append
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  flatTwoTierFiles_pqInputsFor reachPqFor_topStateTight
  serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  SessionDataBounded SessionDataParts dirValidRead_pqInputsFor
  reachPqFor_encodeRecord_le_1209331_of_eq reachPqFor_session_clone_bounds
  sessionDataBounded_of_parts sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  bytesToKey_keyToBytes32 evalDhRatchetStep_eq evalLoadSession_pqInputsFor
  ext_dirValidRead_nil keyToBytes32_bytesToKey32 serializeAddrs_expected_for
  signalMessage_tryFrom_bounds storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput
  cmdToCallVal evalTryDecrypt_eq_tryDecryptFromRecord_for
  reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
  signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty encodeDirFor
  pqInputsFor pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqRecvWhisperModelFor pqRecvWhisperModelFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)

/-! ## 1. Tier 1a Single-Call Whisper `recv` Refutation Carrier -/

/-- A single whisper `recv` execution on a domain-valid `PqParty` with
`(wireWhisper :: c).length ≤ stdinCapBytes` whose `cliRun elf` outcome differs from
`pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recv_whisper_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hc : (wireWhisper :: c).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [],
      scalarMul := fun _ _ => [], scalarAdd := fun _ _ => [],
      kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hSpec := (hCorr dummyX).1
  have hcLt : c.length < 2 ^ 32 := by
    have hcap : stdinCapBytes < 2 ^ 32 := by decide
    simp only [List.length_cons] at hc
    omega
  have hRecv := (hSpec st hDom).2.2.1 c rc hcLt
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wireWhisper :: c).length > stdinCapBytes := Nat.not_lt.mpr hc
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

/-! ## 2. Zero-ML-KEM `Ordering::Greater` SPQR `recv` Evaluation -/

/-- 3-byte SPQR wire message (`version = 2`, `epoch = 1`, `index = 0`, `remaining = []`)
triggering `spqr::recv`'s `Ordering::Greater` branch with zero ML-KEM operations. -/
@[expose] def synPqMsg : List (BitVec 8) := [2#8, 1#8, 0#8]

/-- Predicate restricting `spqr::recv` to fresh `.a2b` initial states with `synPqMsg`. -/
@[expose] def synSpqrRecvGreater (stBs msgBs : List (BitVec 8)) : Prop :=
  ∃ pqr0 : BitVec 256,
    stBs = (pqxdhSpqrSession realPEParams).init .a2b pqr0 ∧
    msgBs = synPqMsg

@[expose] def initVnA (ak : Bytes) : VersionNegotiationPB :=
  { authKey := ak, direction := 0#32, minVersion := 1#32,
    chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }

@[expose] def initPbA (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    versionNegotiation := some (initVnA ak)
    chain := none }

private theorem isEmpty_false_32 {bs : Bytes} (h : bs.length = 32) : bs.isEmpty = false := by
  cases bs with | nil => contradiction | cons _ _ => rfl

private theorem encodeBytesField_32 {tag : BitVec 32} {bs : Bytes} (h : bs.length = 32) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField tag bs =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited ++ [0x20#8] ++ bs := by
  simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField, isEmpty_false_32 h,
    Bool.false_eq_true, ↓reduceIte,
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesUncond, h]
  rfl

private theorem takeExact_app :
    ∀ (xs ys : Bytes),
      CryptoVerification.LibsignalSpqrV1.Proto.takeExact xs.length (xs ++ ys) = .ok (xs, ys)
  | [], _ => rfl
  | _ :: xs, ys => by
    simp [CryptoVerification.LibsignalSpqrV1.Proto.takeExact, takeExact_app xs ys,
      Bind.bind, Except.bind]

private theorem mergeBytes_32 {bs : Bytes} (h : bs.length = 32) (after : Bytes) :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes .lengthDelimited
      (0x20#8 :: (bs ++ after)) = .ok (bs, after) := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType
  have hvar : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint (0x20#8 :: (bs ++ after)) =
      .ok (0x20#64, bs ++ after) := rfl
  rw [hvar]; dsimp only [Bind.bind, Except.bind]
  rw [show (0x20#64 : BitVec 64).toNat = bs.length from h.symm]
  exact takeExact_app bs after

private theorem decodeVarint_lt128 (b : BitVec 8) (rest : Bytes) (hb : b < 0x80#8) :
    CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint (b :: rest) =
      .ok (b.zeroExtend 64, rest) := by
  have hacc : (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0)) = b.zeroExtend 64 := by
    revert b hb; decide
  change (if b < 0x80#8 then
      Except.ok (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0), rest) else _) = _
  simp only [hb, ↓reduceIte, hacc]

private theorem toNat_zext64_8 (b : BitVec 8) : (b.zeroExtend 64).toNat = b.toNat := by
  revert b; decide

private theorem mergeMsg_lt128 {M : Type}
    (mf : M → BitVec 32 → CryptoVerification.LibsignalSpqrV1.Proto.WireType → Bytes → Nat →
      Except CryptoVerification.LibsignalSpqrV1.Proto.DecodeErr (M × Bytes))
    (m m' : M) (b : BitVec 8) (sub after : Bytes) (d d' : Nat) (hd : d = d' + 1)
    (hb : b < 0x80#8) (hlen : sub.length = b.toNat)
    (hloop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop mf b.toNat m sub d' = .ok m') :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage mf .lengthDelimited m
      (b :: (sub ++ after)) d = .ok (m', after) := by
  subst hd
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType
  have hwt : (CryptoVerification.LibsignalSpqrV1.Proto.WireType.lengthDelimited !=
      CryptoVerification.LibsignalSpqrV1.Proto.WireType.lengthDelimited) = false := rfl
  simp only [hwt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [decodeVarint_lt128 b (sub ++ after) hb]; dsimp only
  rw [(toNat_zext64_8 b).trans hlen.symm, takeExact_app sub after]; dsimp only
  rw [hlen, hloop]

private theorem spqrDecodeState_initA (pqr0 : BitVec 256) :
    let ak := keyToBytes32 pqr0
    let auth0 := Authenticator.new realCrypto.F ak 1#64
    CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) =
      .ok (pbToPqRatchetState (initPbA ak auth0.rootKey auth0.macKey)) := by
  intro ak auth0
  have hak : ak.length = 32 := rfl
  have hrk : auth0.rootKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hmk : auth0.macKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hInitA : (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
      (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
        (initPbA ak auth0.rootKey auth0.macKey) := by
    obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b pqr0
    change spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0 = _
    rw [hinit]
    dsimp only [CryptoVerification.LibsignalSpqrV1.initialState,
      CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
      CryptoVerification.LibsignalSpqrV1.libsignalChainParams,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic,
      Direction.ofSpqrDirection, Bind.bind, Except.bind] at hok
    have hInnerA : initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v1 .a2b
        (keyToBytes32 pqr0) =
        .ok (some { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64,
                         auth := some { rootKey := auth0.rootKey,
                                        macKey := auth0.macKey } } }) }) := rfl
    rw [hInnerA] at hok
    exact (Except.ok.inj hok).symm
  rw [hInitA]
  set rk := auth0.rootKey
  set mk := auth0.macKey
  let authRaw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
  have hAuthEnc : ProtoAuthenticator.encodeRaw { rootKey := rk, macKey := mk } = authRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 2#32 .lengthDelimited =
        [0x12#8] := rfl
    simp [ProtoAuthenticator.encodeRaw, encodeBytesField_32 hrk, encodeBytesField_32 hmk,
      hk1, hk2, authRaw]
  have hAuthLen : authRaw.length = 68 := by simp [authRaw, hrk, hmk]
  have hAuthLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      ProtoAuthenticator.mergeField 68 default authRaw 96 =
      .ok { rootKey := rk, macKey := mk } := by
    dsimp only [authRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hrk]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x12#8 :: 0x20#8 :: mk) =
        .ok ((2#32, .lengthDelimited), 0x20#8 :: (mk ++ [])) := by simp [List.append_nil]; rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte,
      mergeBytes_32 hmk]
    rfl
  let vn := initVnA ak
  let vnRaw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])
  have hVnEnc : VersionNegotiationPB.encodeRaw vn = vnRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hdir : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 2#32 0#32 = [] := rfl
    have htail : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 3#32 1#32 ++
        CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
          CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw 4#32
          (some { maxJump := 0#32, maxOooKeys := 0#32 }) = [0x18#8, 0x01#8, 0x22#8, 0x00#8] := rfl
    simp [VersionNegotiationPB.encodeRaw, encodeBytesField_32 hak, hk1, hdir, htail,
      vn, initVnA, vnRaw]
  have hVnLen : vnRaw.length = 38 := by simp [vnRaw, hak]
  have hVnLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      VersionNegotiationPB.mergeField 38 default vnRaw 99 = .ok vn := by
    dsimp only [vnRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte, mergeBytes_32 hak]
    rfl
  let ucRaw := 0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])
  have hUcEnc : V1State.Unchunked.KeysUnsampled.encodeRaw
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } = ucRaw := by
    simp [V1State.Unchunked.KeysUnsampled.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hAuthEnc, hAuthLen, ucRaw, authRaw]
    rfl
  have hUcLen : ucRaw.length = 72 := by simp [ucRaw, hAuthLen]
  have hUcLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.Unchunked.KeysUnsampled.mergeField 72 default ucRaw 97 =
      .ok { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } := by
    dsimp only [ucRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((1#32, .varint), 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    have hm1 : V1State.Unchunked.KeysUnsampled.mergeField default 1#32 .varint
        (0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) 97 =
        .ok ({ epoch := 1#64, auth := none }, 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind]; rw [hm1]; dsimp only [Bind.bind, Except.bind]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((2#32, .lengthDelimited), 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Unchunked.KeysUnsampled.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 ProtoAuthenticator.mergeField default { rootKey := rk, macKey := mk }
      0x44#8 authRaw [] 97 96 rfl (by decide) hAuthLen hAuthLoop]
    rfl
  let chkRaw := 0x0a#8 :: 0x48#8 :: (ucRaw ++ [])
  have hChkEnc : V1State.Chunked.KeysUnsampled.encodeRaw
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } = chkRaw := by
    simp [V1State.Chunked.KeysUnsampled.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hUcEnc, hUcLen, chkRaw]
    rfl
  have hChkLen : chkRaw.length = 74 := by simp [chkRaw, hUcLen]
  have hChkLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.Chunked.KeysUnsampled.mergeField 74 default chkRaw 98 =
      .ok { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } := by
    dsimp only [chkRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x48#8 :: (ucRaw ++ [])) =
        .ok ((1#32, .lengthDelimited), 0x48#8 :: (ucRaw ++ [])) := rfl
    have hdef : (default : V1State.Chunked.KeysUnsampled).uc = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.KeysUnsampled.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [hdef, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Unchunked.KeysUnsampled.mergeField default
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } 0x48#8 ucRaw [] 98 97 rfl
      (by decide) hUcLen hUcLoop]
    rfl
  let v1Raw := 0x0a#8 :: 0x4a#8 :: (chkRaw ++ [])
  have hV1Enc : V1State.encodeRaw
      { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } =
      v1Raw := by
    simp [V1State.encodeRaw, V1State.InnerState.encode,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hChkEnc, hChkLen, v1Raw]
    rfl
  have hV1Len : v1Raw.length = 76 := by simp [v1Raw, hChkLen]
  have hV1Loop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.mergeField 76 default v1Raw 99 =
      .ok { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } := by
    dsimp only [v1Raw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x4a#8 :: (chkRaw ++ [])) =
        .ok ((1#32, .lengthDelimited), 0x4a#8 :: (chkRaw ++ [])) := rfl
    have hdef : (default : V1State).innerState = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.mergeField, V1State.InnerState.merge]
    simp only [hdef,
      show ((1#32 : BitVec 32) ≥ 1#32 && (1#32 : BitVec 32) ≤ 11#32) = true from rfl,
      show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Chunked.KeysUnsampled.mergeField default
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }
      0x4a#8 chkRaw [] 99 98 rfl (by decide) hChkLen hChkLoop]
    rfl
  let topRaw := 0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))
  have hTopEnc : (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState (initPbA ak rk mk) =
      topRaw := by
    simp [spqrDeps, pbToPqRatchetState, initPbA,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      PqRatchetState.Inner.encode, CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hV1Enc, hV1Len, topRaw, vnRaw, initVnA]
    rfl
  have hTopLen : topRaw.length = 118 := by simp [topRaw, vnRaw, hak, hV1Len]
  rw [hTopEnc]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState,
    PqRatchetState.decode, CryptoVerification.LibsignalSpqrV1.Proto.decodeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.RECURSION_LIMIT]
  rw [show topRaw.isEmpty = false from rfl, hTopLen]
  dsimp only [Bool.false_eq_true, ↓reduceIte, topRaw]
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))) =
      .ok ((1#32, .lengthDelimited), 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))) := rfl
  have hdef_vn : (default : PqRatchetState).versionNegotiation = none := rfl
  have hdef_in : (default : PqRatchetState).inner = none := rfl
  rw [hk1]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
  simp only [hdef_vn, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
  rw [mergeMsg_lt128 VersionNegotiationPB.mergeField default vn
    0x26#8 vnRaw (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])) 100 99 rfl (by decide) hVnLen hVnLoop]
  dsimp only; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])) =
      .ok ((3#32, .lengthDelimited), 0x4c#8 :: (v1Raw ++ [])) := rfl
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

/-- Resulting serialized SPQR state after receiving `synPqMsg` on fresh `.a2b` state `pqr0`. -/
@[expose] noncomputable def synSpqrAfterState (pqr0 : BitVec 256) : Bytes :=
  let ak := keyToBytes32 pqr0
  let auth0 := Authenticator.new realCrypto.F ak 1#64
  let pb0 := initPbA ak auth0.rootKey auth0.macKey
  let hkdf := spqrHkdfWith realCrypto.F
  let genr8r := hkdf (List.replicate 32 0#8) ak
    CryptoVerification.LibsignalSpqrV1.chainStartInfo 96
  let ch0 : Chain :=
    { dir := .a2b
      currentEpoch := 0#64
      sendEpoch := 0#64
      links := [{ send := Chain.cedForDirection genr8r .a2b
                  recv := Chain.cedForDirection genr8r .b2a }]
      nextRoot := genr8r.take 32
      params := { maxJump := 0#32, maxOooKeys := 0#32 } }
  (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
    { chain := some ch0.intoPb
      versionNegotiation := pb0.versionNegotiation
      inner := pb0.inner }

/-- Exact zero-ML-KEM evaluation of `spqr::recv` on fresh `.a2b` initial state with `synPqMsg`. -/
theorem synSpqrRecv_greater_ok (pqr0 : BitVec 256) :
    recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) synPqMsg =
      .ok { key := some [], state := synSpqrAfterState pqr0 } := by
  set st0 := (pqxdhSpqrSession realPEParams).init .a2b pqr0
  have hdecRaw : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState st0 =
      .ok (pbToPqRatchetState (initPbA (keyToBytes32 pqr0)
        (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).rootKey
        (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).macKey)) :=
    spqrDecodeState_initA pqr0
  have hne : st0.isEmpty = false := by
    cases h : st0 with
    | nil =>
      rw [h] at hdecRaw
      dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState,
        PqRatchetState.decode, CryptoVerification.LibsignalSpqrV1.Proto.decodeTopLevelMessage]
        at hdecRaw
      injection hdecRaw with heq
      have hvn := congrArg PqRatchetState.versionNegotiation heq
      cases hvn
    | cons _ _ => rfl
  have hdecProto : CryptoVerification.LibsignalSpqrV1.Proto.decodeState st0 =
      .ok (pbToPqRatchetState (initPbA (keyToBytes32 pqr0)
        (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).rootKey
        (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).macKey)) := by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState at hdecRaw
    rw [hne] at hdecRaw
    simp only [Bool.false_eq_true, ↓reduceIte] at hdecRaw
    unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeState
    cases h : PqRatchetState.decode st0 with
    | error _ => rw [h] at hdecRaw; cases hdecRaw
    | ok st => rw [h] at hdecRaw; exact congrArg Except.ok (Except.ok.inj hdecRaw)
  have hdec : decodeState (spqrDeps realCrypto.F realPqxdhPrims.K) st0 =
      .ok (initPbA (keyToBytes32 pqr0)
        (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).rootKey
        (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).macKey) := by
    unfold decodeState
    rw [hne]
    dsimp only [Bool.false_eq_true, ↓reduceIte, spqrDeps]
    rw [hdecProto]
    exact congrArg Except.ok (pqRatchetStateToPb_pbToPqRatchetState _)
  have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble synPqMsg =
      .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
  unfold recv
  simp only [Bind.bind, Except.bind, hpre, CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    hdec]
  have hch : chainFrom (spqrHkdfWith realCrypto.F) none (some (initVnA (keyToBytes32 pqr0))) =
      Chain.new (spqrHkdfWith realCrypto.F) (keyToBytes32 pqr0) .a2b
        { maxJump := 0#32, maxOooKeys := 0#32 } := by
    unfold chainFrom CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation initVnA
    have hdir : Direction.fromI32? 0#32 = some .a2b := rfl
    simp only [hdir]
    rfl
  dsimp only [initPbA, CryptoVerification.LibsignalSpqrV1.stateVersion,
    CryptoVerification.LibsignalSpqrV1.Version.toU8, initVnA]
  simp only [show (2#8 != (1#8 : BitVec 8)) = true from rfl,
    show (1#8 == (0#8 : BitVec 8)) = false from rfl,
    show ((2#8 : BitVec 8) > 1#8) from by decide,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  change (match CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError
      (chainFrom (spqrHkdfWith realCrypto.F) none (some (initVnA (keyToBytes32 pqr0)))) with
    | Except.ok chain0 => _
    | Except.error e => Except.error e) = _
  rw [hch]
  rfl

/-- Fresh `.a2b` initial SPQR state is non-empty. -/
private theorem synSpqrInitA_len_ne_zero (pqr0 : BitVec 256) :
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0).length ≠ 0 := by
  have hdecRaw := spqrDecodeState_initA pqr0
  intro hlen
  have hnil : (pqxdhSpqrSession realPEParams).init .a2b pqr0 = [] :=
    List.eq_nil_of_length_eq_zero hlen
  rw [hnil] at hdecRaw
  dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState,
    PqRatchetState.decode, CryptoVerification.LibsignalSpqrV1.Proto.decodeTopLevelMessage]
    at hdecRaw
  injection hdecRaw with heq
  have hvn := congrArg PqRatchetState.versionNegotiation heq
  cases hvn

/-- `synSpqrRecvGreater` implies `recv` never panics. -/
theorem synSpqrRecvGreater_not_panic {stBs msgBs : Bytes}
    (h : synSpqrRecvGreater stBs msgBs) :
    (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic =
      false := by
  rcases h with ⟨pqr0, rfl, rfl⟩
  rw [synSpqrRecv_greater_ok pqr0]
  rfl

/-- `synSpqrAfterState pqr0` satisfies `TopStateTight` and has length `≤ 286196`. -/
theorem synSpqrAfterState_len_le (pqr0 : BitVec 256)
    (ht0 : TopStateTight realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)) :
    (synSpqrAfterState pqr0).length ≤ 286196 := by
  have hrv : (spqrV1 realCrypto.F realPqxdhPrims.K).recv
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) synPqMsg =
      .ok (synSpqrAfterState pqr0, none) := by
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    unfold toSpqrModel
    dsimp only
    rw [synSpqrRecv_greater_ok pqr0]
    rfl
  exact topStateTight_length_le _ _ (topStateTight_recv realCrypto.F realPqxdhPrims.K ht0 hrv)

/-! ## 3. Shared Post-`init` Initiator State & Algebraic Whisper Witness -/

private theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := bytesToKey32 (clampScalar a).toList
  let kB := bytesToKey32 b.toList
  have hkb_rt : ∀ bs : List (BitVec 8), bs.length = 32 →
      keyToBytes32 (bytesToKey32 bs) = bs :=
    fun _ hbs => keyToBytes32_bytesToKey32 hbs
  have hkv (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (hkb_rt v.toList v.2)
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey
      (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ : PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a)
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 (v : List.Vector (BitVec 8) 32) :
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      rw [hkb_rt (clampScalar a).toList (clampScalar a).2]; exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32
        (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

/-- For every target `pk`, there exists a 256-bit seed whose generated X25519 public key differs
from `pk` (each X25519 base-point fiber has cardinality `≤ 64 < 2^256`). -/
theorem exists_keyPair_pub_ne (pk : PublicKey) :
    ∃ w : BitVec 256, (KeyPair.generate realCrypto w).publicKey ≠ pk := by
  by_cases hex : ∃ w0 : BitVec 256, (KeyPair.generate realCrypto w0).publicKey = pk
  · obtain ⟨w0, hw0⟩ := hex
    set Q := x25519Dh.dh w0 x25519Dh.base
    have hpkQ : pk = x25519EncT Q := by
      rw [← hw0]
      exact KeyPair_generate_publicKey x25519RealizesDh_realCrypto w0
    set S := Finset.univ.filter (fun w : BitVec 256 => x25519Dh.dh w x25519Dh.base = Q)
    have hcard_le : S.card ≤ 64 := x25519Dh_base_fiber_card Q
    have huniv : (Finset.univ : Finset (BitVec 256)).card = 2 ^ 256 := Fintype.card_bitVec 256
    have hlt : S.card < (Finset.univ : Finset (BitVec 256)).card := by
      rw [huniv]; have : 64 < 2 ^ 256 := by decide
      omega
    have hne_univ : S ≠ Finset.univ := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
    have hex_not : ∃ w : BitVec 256, w ∉ S := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨w, hw⟩ := hex_not
    refine ⟨w, fun heq => hw ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    have hkw : (KeyPair.generate realCrypto w).publicKey =
        x25519EncT (x25519Dh.dh w x25519Dh.base) :=
      KeyPair_generate_publicKey x25519RealizesDh_realCrypto w
    rw [hkw, hpkQ] at heq
    exact encT_injective x25519RealizesDh_realCrypto heq
  · push Not at hex
    exact ⟨0#256, hex 0#256⟩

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

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

private def synMeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

private def synMeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

private def synKlrPub : List.Vector (BitVec 8) 1568 :=
  List.Vector.replicate 1568 0#8

private def synKlrSec : List.Vector (BitVec 8) 3168 :=
  List.Vector.replicate 3168 0#8

private def synSpkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 3#8)

private def synKB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := synSpkPriv, kpkId := 1#32,
    kpkPub := synKlrPub, kpkSec := synKlrSec, opk := none }

private def synTInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.replicate initiateTapeLen 0#8

private noncomputable def synX : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

private noncomputable def synSpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec synMeB.idPriv
    (djbKey (keyPairOf realPEParams.C synSpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

private noncomputable def synKlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec synMeB.idPriv
    (kyberKey synKlrPub) (List.Vector.replicate 64 0#8)

private noncomputable def synBundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C synMeB synKB synSpkSig synKlrSig

private def synCoinsA : BitVec 256 :=
  bytesToKey32 ((synTInit.toList.drop 160).take 32)

private noncomputable def synEphA : KeyPair :=
  KeyPair.generate realPEParams.C synCoinsA

private structure SynInitWitness where
  xA : RecordExtras
  gA : GhostState Bytes
  pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey
  ck0 : BitVec 256
  pqr0 : BitVec 256

private theorem initiateKeys_some_of
    (P : SignalPqxdh.Primitives) (inp : SignalPqxdh.InitiateKeysInput)
    (htr : inp.trustedPeer = true)
    (hs1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB) inp.bundle.spkSig = true)
    (hs2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true)
    (ss ct : List UInt8) (henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, ct))
    (hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true)
    (hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true)
    (hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true)
    (hopk : inp.bundle.opkB? = none) :
    ∃ dk hdr, SignalPqxdh.Model.initiateKeys P inp = some (dk, hdr) := by
  unfold SignalPqxdh.Model.initiateKeys
  simp only [htr, hs1, hs2, henc, hdh1, hdh2, hdh3, hopk,
    Option.map_none, SignalPqxdh.dhOptNonZero,
    bind, Option.bind, guard, Pure.pure, ↓reduceIte]
  exact ⟨_, _, rfl⟩

private theorem initiateState_of_eq
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (P : Party)
    (me : LocalIdentity) (b : PreKeyBundleFields)
    (t : List.Vector (BitVec 8) initiateTapeLen)
    (dk : SignalPqxdh.DRKey) (hdr : SignalPqxdh.HandshakeHdr)
    (st : SessionState Bytes)
    (hIK : SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W me b t) = some (dk, hdr))
    (hInit : initializeInitiatorSession W.C (pqxdhSpqrSession W)
      ⟨(keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
      (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
      (bytesToKey32 (ofU8 dk.pqrKey)) (bytesToKey32 ((t.toList.drop 160).take 32)) = .ok st) :
    initiateState X W P me b t =
      some (initiatorRecordExtras me b ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt),
        ⟨P, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩) := by
  unfold initiateState
  rw [hIK]
  dsimp only
  rw [hInit]

private theorem initializeInitiatorSession_honest
    (idA idB : IdentityKey) (spkPriv : List.Vector (BitVec 8) 32)
    (rk0 ck0 pqr0 coinsA : BitVec 256) :
    let ephA := KeyPair.generate realPEParams.C coinsA
    let spkPub : PublicKey := (keyPairOf realPEParams.C spkPriv).publicKey
    let pA := rootKdf realPEParams.C.F rk0
      (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
        (realPEParams.C.pubKey (clampScalar spkPriv))).toList
    initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams)
        idA idB spkPub rk0 ck0 pqr0 coinsA =
      .ok (((SessionState.new currentVersion idA idB pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        spkPub ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
  dsimp only [initializeInitiatorSession, KeyPair.generate, keyPairOf]
  rw [rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0
    (CryptoGames.Ratchet.keyToBytesVec32 coinsA) spkPriv]
  rfl

private theorem syn_initiateState_some :
    ∃ w : SynInitWitness,
      initiateState synX realPEParams .A synMeA synBundleB synTInit = some (w.xA, w.gA) ∧
      w.gA.party = .A ∧
      w.gA.epoch = 0 ∧
      w.gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C synMeA.idPriv).publicKey⟩
            ⟨⟨synBundleB.idPub⟩⟩ w.pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b w.pqr0)).addReceiverChain
          ⟨synBundleB.spkPub⟩ ⟨w.ck0, 0#32⟩).setSenderChain
          synEphA ⟨w.pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage ∧
      (∃ kp, w.xA.kyber = some kp ∧ kp.ciphertext.length = 1569) := by
  have hsigs : synBundleB.signaturesVerify synX realPEParams = true := by
    have hik_pk : vecU8 (keyPairOf realPEParams.C synMeB.idPriv).publicKey.bytes =
        synX.sigPkGen (vecU8 synMeB.idPriv) := by
      change vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar synMeB.idPriv)) =
        vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef
          (clampScalar (u8Vec 32 (vecU8 synMeB.idPriv))))
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    unfold PreKeyBundleFields.signaturesVerify
    rw [Bool.and_eq_true]
    dsimp only [synBundleB, honestBundle, synKB, synSpkSig, synKlrSig, initiateInput]
    rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
    have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C synSpkPriv).publicKey.bytes) =
        toU8 (djbKey (keyPairOf realPEParams.C synSpkPriv).publicKey.bytes) := rfl
    have hkem : SignalPqxdh.encodeKEM (vecU8 synKlrPub) = toU8 (kyberKey synKlrPub) := rfl
    rw [hec, hkem]
    exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩
  have hIK_ex : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims synX realPEParams)
      (initiateInput realPEParams synMeA synBundleB synTInit) = some (dk, hdr) := by
    set P := modelPrims synX realPEParams
    set inp := initiateInput realPEParams synMeA synBundleB synTInit
    have hsigs' := (Bool.and_eq_true _ _).mp hsigs
    have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
        inp.bundle.spkSig = true := hsigs'.1
    have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
        inp.bundle.pqspkSig = true := hsigs'.2
    have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
        some (vecU8 (realPEParams.Q.encaps synKlrPub (initiateKemCoins synTInit)).2,
              vecU8 (realPEParams.Q.encaps synKlrPub (initiateKemCoins synTInit)).1) := by
      dsimp only [P, inp, initiateInput, synBundleB, honestBundle, synKB, modelPrims,
        CryptoVerification.E2E.blockLevelPrims]
      simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
        beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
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
      hnz inp.ikASk synSpkPriv
    have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
      hnz inp.ekASk synMeB.idPriv
    have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ekASk synSpkPriv
    exact initiateKeys_some_of P inp rfl hsig1 hsig2 _ _ henc hdh1 hdh2 hdh3 rfl
  obtain ⟨dk, hdr, hIK⟩ := hIK_ex
  set rk0 := bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := bytesToKey32 (ofU8 dk.pqrKey)
  set pA := rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synCoinsA))
      (realPEParams.C.pubKey (clampScalar synSpkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C synMeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨synBundleB.idPub⟩⟩
  set sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
    ⟨synBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    synEphA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  let xA := initiatorRecordExtras synMeA synBundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  let gA : GhostState Bytes := ⟨.A, sA0, 0, [0]⟩
  refine ⟨⟨xA, gA, pA, ck0, pqr0⟩, ?_, rfl, rfl, rfl,
    ⟨_, rfl, by simp [kyberKey, List.Vector.toList_length]⟩⟩
  exact initiateState_of_eq synX realPEParams .A synMeA synBundleB synTInit dk hdr _ hIK
    (initializeInitiatorSession_honest idA_key idB_key synSpkPriv rk0 ck0 pqr0 synCoinsA)

private noncomputable def synInitW : SynInitWitness :=
  Classical.choose syn_initiateState_some

/-- Concrete `RecordExtras` for Alice's post-`init` session. -/
noncomputable def synXA : RecordExtras := synInitW.xA

/-- Concrete `GhostState` for Alice's post-`init` session. -/
noncomputable def synGA : GhostState Bytes := synInitW.gA

/-- Concrete initial `(rootKey, sendChainKey)` derived by `init`. -/
noncomputable def synPA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  synInitW.pA

/-- Concrete initial receiver chain key `ck0`. -/
noncomputable def synCk0 : BitVec 256 := synInitW.ck0

/-- Concrete initial SPQR root key `pqr0`. -/
noncomputable def synPqr0 : BitVec 256 := synInitW.pqr0

private theorem syn_init_spec :
    initiateState synX realPEParams .A synMeA synBundleB synTInit = some (synXA, synGA) ∧
    synGA.party = .A ∧
    synGA.epoch = 0 ∧
    synGA.session =
      (((SessionState.new currentVersion
          ⟨(keyPairOf realPEParams.C synMeA.idPriv).publicKey⟩
          ⟨⟨synBundleB.idPub⟩⟩ synPA.1
          ((pqxdhSpqrSession realPEParams).init .a2b synPqr0)).addReceiverChain
        ⟨synBundleB.spkPub⟩ ⟨synCk0, 0#32⟩).setSenderChain
        synEphA ⟨synPA.2, 0#32⟩).setUnacknowledgedPreKeyMessage ∧
    (∃ kp, synXA.kyber = some kp ∧ kp.ciphertext.length = 1569) :=
  Classical.choose_spec syn_initiateState_some

/-- Concrete post-`init` initiator `PqParty` shared by Bug12, Bug11, and Bug03. -/
noncomputable def synStA1 : PqParty :=
  { party := .A
    me := synMeA
    peerId := some ⟨⟨synBundleB.idPub⟩⟩
    session := some (synXA, synGA)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- `synStA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem synStA1_in_domain : PqxdhPartyInSpecDomain realPEParams synStA1 := by
  obtain ⟨hinit, hparty, _, _, _⟩ := syn_init_spec
  have hR : CryptoVerification.E2E.ReachablePqxdhSession realPEParams synMeA synXA synGA :=
    .initiate synX .A synMeA synBundleB synTInit synXA synGA hinit
  have hRfor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr hR
  have hrec_le : (encodeRecordUnderExtras (fun _ => synXA) synGA).length ≤ 1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq hRfor rfl
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g hEq
    simp only [synStA1, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨synGA, hR, rfl, rfl⟩, hparty, by omega⟩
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
      have hlen1 : (djbKey (keyPairOf realPEParams.C synMeA.idPriv).publicKey.bytes).length = 33 := by
        simp [djbKey, List.Vector.toList_length]
      have hlen2 : synMeA.idPriv.toList.length = 32 := List.Vector.toList_length _
      have hne1 : djbKey (keyPairOf realPEParams.C synMeA.idPriv).publicKey.bytes ≠ [] := by
        intro h0; simp [h0] at hlen1
      have hne2 : synMeA.idPriv.toList ≠ [] := by
        intro h0; simp [h0] at hlen2
      have hl : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C synMeA.idPriv).publicKey.bytes,
           synMeA.idPriv.toList⟩).length < 256 := by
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

/-- Fresh peer ratchet secret seed whose public key differs from `synBundleB.spkPub`. -/
noncomputable def synPeerKey : BitVec 256 :=
  Classical.choose (exists_keyPair_pub_ne ⟨synBundleB.spkPub⟩)

/-- Fresh peer ratchet public key triggering `dh_ratchet_step` on `synStA1`. -/
noncomputable def synPeerRk : PublicKey :=
  (KeyPair.generate realCrypto synPeerKey).publicKey

private theorem synPeerRk_ne_spkPub : synPeerRk ≠ ⟨synBundleB.spkPub⟩ :=
  Classical.choose_spec (exists_keyPair_pub_ne ⟨synBundleB.spkPub⟩)

/-- Fresh receive coin seed whose generated sender ratchet key differs from `synEphA.publicKey`. -/
noncomputable def synRc : BitVec 256 :=
  Classical.choose (exists_keyPair_pub_ne synEphA.publicKey)

/-- New sender keypair generated during the clean sending DH half-step on `synRc`. -/
noncomputable def synNewSenderKp : KeyPair := KeyPair.generate realCrypto synRc

private theorem synNewSenderKp_pub_ne_ephA : synNewSenderKp.publicKey ≠ synEphA.publicKey :=
  Classical.choose_spec (exists_keyPair_pub_ne synEphA.publicKey)

/-- Receiving DH half-step output `(rk1, recvCkRaw)` shared by clean and all 3 mutants. -/
noncomputable def synDhRecvPair : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  rootKdf realCrypto.F synPA.1
    (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synCoinsA))
      (realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synPeerKey)))).toList

/-- Sending DH half-step output `(rk2, sendCkRaw)` (clean & Bug03; omitted in Bug11). -/
noncomputable def synDhSendPair : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  rootKdf realCrypto.F synDhRecvPair.1
    (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synRc))
      (realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synPeerKey)))).toList

/-- 1-byte plaintext (`"B"`). -/
@[expose] def synPlaintext : List (BitVec 8) := [0x42#8]

private noncomputable def synIdA : IdentityKey :=
  ⟨(keyPairOf realPEParams.C synMeA.idPriv).publicKey⟩

private noncomputable def synIdB : IdentityKey := ⟨⟨synBundleB.idPub⟩⟩

private noncomputable def synRecvCk0 : ChainKey := ⟨synDhRecvPair.2, 0#32⟩

private noncomputable def synMkg : MessageKeyGenerator :=
  synRecvCk0.messageKeys realCrypto.F

private noncomputable def synMks : CryptoGames.LibsignalSession.MessageKeys :=
  synMkg.generateKeys realCrypto.F none

private noncomputable def synRecvAddrs : Option (List (BitVec 8)) :=
  serializedPartyAddresses uuidTryParse .B .A

private noncomputable def synCiphertext : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E synMks.cipherKey synMks.iv synPlaintext

/-- Concrete valid whisper `SignalMessage` for `synStA1` triggering `dh_ratchet_step` and
`spqr::recv` `Ordering::Greater` with zero ML-KEM calls. -/
noncomputable def synSm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion synMks.macKey
    synRecvAddrs synPeerRk 0#32 0#32 synCiphertext synIdB synIdA synPqMsg

/-- Concrete whisper `recv` CLI input shared by Bug12, Bug11, and Bug03. -/
@[expose] noncomputable def synRecvInp : Inputs :=
  pqRecvInputs realPEParams synStA1 (wireWhisper :: synSm.serialized) synRc

theorem synRecvInp_argv : synRecvInp.argv = (Cmd.recv (partyAddress .B)).argv := by
  unfold synRecvInp pqRecvInputs; rfl

theorem synSm_tryFrom : SignalMessage.tryFrom protoSignalCodec synSm.serialized = .ok synSm := by
  have hshort := signalWireShort_firstMsg uuidTryParse .B .A synPeerRk realCrypto.E
    synMks.cipherKey synMks.iv synPlaintext synPqMsg (by decide) (by decide)
  exact tryFrom_new realCrypto.F currentVersion synMks.macKey synRecvAddrs synPeerRk
    0#32 0#32 synCiphertext synIdB synIdA synPqMsg (signalRoundTripShort_proto _ _ hshort)

private theorem synSm_verifyMac :
    synSm.verifyMacWithAddresses realCrypto.F synRecvAddrs synIdB synIdA synMks.macKey = true :=
  verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion synMks.macKey
    synRecvAddrs synRecvAddrs synPeerRk 0#32 0#32 synCiphertext synIdB synIdA synPqMsg
    (addrsOk_refl _)

private theorem synSm_aesDec :
    aesCbcDecrypt aes256Dec synMks.cipherKey synMks.iv synSm.ciphertext = some synPlaintext :=
  aesCbcDecrypt_aes256Enc synMks.cipherKey synMks.iv synPlaintext

theorem synSm_serialized_len_le : synSm.serialized.length ≤ 513 := by
  have ha : ∀ a, synRecvAddrs = some a → a.length ≤ 64 := by
    intro a ha
    have h36 := addrsE_length ha
    omega
  have hlen := signalMessage_new_len_le (F := realCrypto.F) (ver := currentVersion)
    (macK := synMks.macKey) (addrs := synRecvAddrs) (rk := synPeerRk) (ctr := 0#32)
    (pctr := 0#32) (ptext := synPlaintext) (sIk := synIdB) (rIk := synIdA) (pqMsg := synPqMsg)
    (k := synMks.cipherKey) (iv := synMks.iv) (by decide : synPqMsg.length ≤ 64) ha
  exact hlen

theorem synRecv_stdin_within_cap : (wireWhisper :: synSm.serialized).length ≤ stdinCapBytes := by
  have hle := synSm_serialized_len_le
  have hcap : stdinCapBytes = 1048576 := rfl
  simp only [List.length_cons]
  omega

/-! ## 4. Shared `CliProtocolModelOps`, Mutant Evaluators, & Unified Separation -/

/-- `CliProtocolModelOps` for the 3 synthetic ratchet-state mutants: disables `SampleNTT`
excuses, keeps `verify_mac` enabled, and restricts `spqr::recv` to `synSpqrRecvGreater`. -/
@[expose] noncomputable def synProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := True
    spqrRecvTerminates := synSpqrRecvGreater }

/-- Closed HRM stack bound matching `cliProtocolOps` / `cliStoresSpqrOps`. -/
@[expose] noncomputable def synHrmStack : Nat :=
  hrmStackMax synProtocolOps cliStoresSpqrOps

/-- Pure DH ratchet step of `Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`): performs
only the receiving half-step and leaves `senderChain` and `previousCounter` unchanged. -/
@[expose] def evalDhRatchetStepBug11 (pops : CliProtocolModelOps)
    (rs : RatchetState) (theirEk : PublicKey) : Option (RatchetState × ChainKey) :=
  match rs.senderChain with
  | none => none
  | some oldSc =>
    match pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | .error _ => none
    | .ok (rk1Bs, recvCk) =>
      let appended := rs.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
      let trimmed := appended.drop (appended.length - 5)
      some ({ rs with rootKey := bytesToKey32 rk1Bs, receiverChains := trimmed }, recvCk)

/-- Pure `try_decrypt_with_state` evaluator for `Synthetic/Bug11`. -/
@[expose] def evalTryDecryptBug11 (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8)
    (_tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
  let selfSession := ratchetIsSelfSend sd recipientName senderName
  match pops.trExtract sd selfSession with
  | .error _ => .err
  | .ok tr =>
    let chainStepOpt : Option (RatchetState × ChainKey) :=
      match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
      | none => none
      | some (some ck) => some (tr.ratchet, ck)
      | some none => evalDhRatchetStepBug11 pops tr.ratchet sm.senderRatchetKey
    match chainStepOpt with
    | none => .err
    | some (rs1, ck) =>
      let (mkRes, rs2) :=
        pops.consumeMkEval F sm.senderRatchetKey ck sm.counter .whisper rs1
      match mkRes with
      | .error .panic => .panic
      | .error _ => .err
      | .ok mkg =>
        match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
        | .error (.panic _) => .panic
        | .error (.err _) => .err
        | .ok spqrOut =>
          match recvKeyToSalt? spqrOut.key with
          | none => .panic
          | some salt =>
            let mks := evalMkgGenerateKeys F (.seed mkg) salt
            let serAddrs :=
              serializeProtocolAddresses uuidTryParse
                senderName (senderDev.zeroExtend 32)
                recipientName (recipientDev.zeroExtend 32)
            if !sm.verifyMacWithAddresses F serAddrs
                tr.remoteIdentityKey tr.localIdentityKey mks.macKey then
              .err
            else
              match aesCbcDecrypt aes256Dec
                  (bytesToKey (keyToBytes32 mks.cipherKey))
                  (bytesToBlock (blockToBytesLE mks.iv))
                  sm.ciphertext with
              | none => .err
              | some pt =>
                let tr' : TripleRatchet (List (BitVec 8)) :=
                  { tr with ratchet := rs2, pqrState := spqrOut.state }
                let sd'' : ProtoSessionData :=
                  { applyTrProto tr' sd with
                    pendingPreKey := none
                    pendingKyberPreKey := none }
                .ok (pt, sd'', tr.remoteIdentityKey)

/-- Sets `senderRatchetKeyPrivate := priv` on the `idx`-th element of a `ProtoChainData` list. -/
@[expose] def setNthRecvChainPriv (idx : Nat) (priv : List (BitVec 8))
    (chs : List ProtoChainData) : List ProtoChainData :=
  chs.mapIdx fun i ch => if i = idx then { ch with senderRatchetKeyPrivate := priv } else ch

/-- Pure `try_decrypt_with_state` evaluator for `Synthetic/Bug03`
(`synthetic-recv-chain-priv-retained`): identical to clean `evalTryDecryptWithState` except that
on a non-evicting DH ratchet step (`receiverChains.length ≤ 4`) the newly pushed receiver chain
retains the 32-byte `sender_private_key`. -/
@[expose] def evalTryDecryptBug03 (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
  match evalTryDecryptWithState F K pops sd sm senderName senderDev recipientName recipientDev tape with
  | .panic => .panic
  | .err => .err
  | .ok (pt, sd'', rik) =>
    let selfSession := ratchetIsSelfSend sd recipientName senderName
    match pops.trExtract sd selfSession with
    | .ok tr =>
      match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption,
          tr.ratchet.senderChain with
      | some none, some oldSc =>
        if tr.ratchet.receiverChains.length ≤ 4 then
          let rcs' := setNthRecvChainPriv tr.ratchet.receiverChains.length
            oldSc.ratchetKey.privateKey.bytes.toList sd''.receiverChains
          .ok (pt, { sd'' with receiverChains := rcs' }, rik)
        else .ok (pt, sd'', rik)
      | _, _ => .ok (pt, sd'', rik)
    | .error _ => .ok (pt, sd'', rik)

/-- Happy-path `try_decrypt_with_state` preconditions shared by Bug12, Bug11, and Bug03
(ensuring `trExtract` succeeds, `findReceiverChainKey = .ok none`, `receiverChains.length ≤ 4`,
`sm.counter = 0#32`, `spqr::recv` satisfies `synSpqrRecvGreater`, and `32 ≤ tape.length`). -/
@[expose] def synTryHappyDom
    (sd : ProtoSessionData) (sm : SignalMessage)
    (rName : List (BitVec 8)) (lName : List (BitVec 8)) (tape : List (BitVec 8)) : Prop :=
  (∀ tr, synProtocolOps.trExtract sd false = .ok tr →
    ¬ sd.remoteIdentityPublic.isEmpty ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey ∧
    (∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
    ChainsOk tr.ratchet ∧
    tr.ratchet.maxForwardJumps ≤ 25000 ∧
    (∀ rs1 ck, evalDhRatchetStep synProtocolOps tr.ratchet sm.senderRatchetKey tape =
      some (rs1, ck) → ChainsOk rs1) ∧
    (∀ rs1 ck, evalDhRatchetStepBug11 synProtocolOps tr.ratchet sm.senderRatchetKey =
      some (rs1, ck) → ChainsOk rs1) ∧
    tr.pqrState.length ≤ 300000 ∧
    synProtocolOps.trPqrValid tr.pqrState ∧
    tr.ratchet.receiverChains.length ≤ 4 ∧
    (∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61) ∧
    tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none ∧
    tr.ratchet.senderChain.isSome ∧
    sm.counter = 0#32 ∧
    32 ≤ tape.length ∧
    synSpqrRecvGreater tr.pqrState sm.pqRatchet) ∧
  (∃ localIk remoteIk,
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    isSameAccountBool localIk lName remoteIk rName = false ∧
    ∃ tr, synProtocolOps.trExtract sd false = .ok tr)

/-- Single-path happy-path domain predicate for `libsignal_cli_ratchet::decrypt_signal`
parameterized by `evalTry` and `persistMut` (`fun sd _ => sd` for Bug12; `fun _ sd' => sd'`
for Bug11 & Bug03). -/
@[expose] def synDecSignalDom
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (_chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  (serviceIdParse uuidTryParse rName).isSome ∧
  (serviceIdParse uuidTryParse lName).isSome ∧
  8 ≤ sm.serialized.length ∧
  sm.serialized.length < 2 ^ 58 ∧
  sm.pqRatchet.length ≤ 2097152 ∧
  sm.ciphertext.length ≤ MAX_MALLOC_REQ ∧
  sm.ciphertext.length ≤ sm.serialized.length + 4096 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs) ∧
  ∃ sd pt sdAfter remoteIk,
    evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some (some ([], some sd)) ∧
    sd.sessionVersion ≠ 0#32 ∧
    sd.sessionVersion = sm.messageVersion.zeroExtend 32 ∧
    sd.localIdentityPublic.length = 33 ∧
    sd.remoteIdentityPublic.length = 33 ∧
    sd.rootKey.length = 32 ∧
    sd.aliceBaseKey.length = 33 ∧
    sd.pqRatchetState.length ≠ 0 ∧
    (∃ sc, sd.senderChain = some sc ∧
      sc.senderRatchetKey.length ≠ 0 ∧ sc.senderRatchetKeyPrivate.length ≠ 0 ∧
      (∃ ck, sc.chainKey = some ck ∧ ck.key.length ≠ 0) ∧ sc.messageKeys = []) ∧
    (∃ rc, sd.receiverChains = [rc] ∧
      rc.senderRatchetKey.length ≠ 0 ∧ rc.senderRatchetKeyPrivate = [] ∧
      (∃ ck, rc.chainKey = some ck ∧ ck.key.length ≠ 0) ∧ rc.messageKeys = []) ∧
    (∃ ppk, sd.pendingPreKey = some ppk ∧ ppk.baseKey.length ≠ 0) ∧
    (∃ pkk, sd.pendingKyberPreKey = some pkk ∧ pkk.ciphertext.length ≠ 0) ∧
    SessionStructureCloneBounded sd ∧
    amortizedSessionClonePhysCost sd ≤ 33554432 ∧
    amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
    evalTry sd sm rName rDev lName lDev tape = .ok (pt, sdAfter, remoteIk) ∧
    evalPeerIdentity entries chIdPeers rName = some (some remoteIk) ∧
    cliStoresSpqrOps.sessSerBounded [] (some (persistMut sd sdAfter)) ∧
    synTryHappyDom sd sm rName lName tape

/-- Pure evaluator for `libsignal_cli_ratchet::decrypt_signal` parameterized by `evalTry` and
`persistMut`. -/
@[expose] noncomputable def synDecSignalEval
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev with
  | none | some none | some (some (_, none)) => .err
  | some (some (prev, some sd)) =>
    let sessVer : BitVec 32 := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
    if sessVer != sm.messageVersion.zeroExtend 32 then .err
    else
      match evalTry sd sm rName rDev lName lDev tape with
      | .panic => .panic
      | .err => .err
      | .ok (pt, sdAfter, remoteIk) =>
        match evalPeerIdentity entries chIdPeers rName with
        | none => .err
        | some peerOpt =>
          let trusted : Bool := match peerOpt with | none => true | some known => known == remoteIk
          if !trusted then .err
          else
            let chPeers' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize
            match cliStoresSpqrOps.sessEnc prev (some (persistMut sd sdAfter)) with
            | none => .err
            | some serBs =>
              let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
              .ok (pt, chIdOwn, chPeers', chSess')

/-- Builds a `CliHrmModelOps` whose `init`/`decrypt_prekey`/`encrypt` domains are vacuous (`False`)
and whose `decrypt_signal` uses `(evalTry, persistMut)` with standard `.gib2` budgets. -/
@[expose] noncomputable def mkSynHops
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
  encDom := fun _ _ _ _ _ _ _ _ _ _ => False
  encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decSignalDom := synDecSignalDom evalTry persistMut
  decSignalEval := synDecSignalEval evalTry persistMut
  initPhys := handshakeInitPhys synProtocolOps cliStoresSpqrOps
  initSlots := handshakeInitSlots synProtocolOps cliStoresSpqrOps
  hrmPhys := ratchetPhys synProtocolOps cliStoresSpqrOps
  hrmSlots := ratchetSlots synProtocolOps cliStoresSpqrOps
  hrmStack := synHrmStack

/-- `CliHrmModelOps` for `Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`). -/
@[expose] noncomputable def bug12Hops : CliHrmModelOps :=
  mkSynHops (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps) (fun sd _ => sd)

/-- `CliHrmModelOps` for `Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`). -/
@[expose] noncomputable def bug11Hops : CliHrmModelOps :=
  mkSynHops (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd')

/-- `CliHrmModelOps` for `Synthetic/Bug03` (`synthetic-recv-chain-priv-retained`). -/
@[expose] noncomputable def bug03Hops : CliHrmModelOps :=
  mkSynHops (evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd')

/-! ## 5. Exact Clean, Bug12, Bug11, & Bug03 Post-Receive States & Separation -/

private noncomputable def synRecvCk1 : ChainKey :=
  ⟨bytesToKey32 (chainHmac realCrypto.F synDhRecvPair.2 chainKeySeed), 1#32⟩

private noncomputable def synCleanSession : SessionState Bytes :=
  { synGA.session with
    rootKey := synDhSendPair.1
    senderChain := some ⟨synNewSenderKp, ⟨synDhSendPair.2, 0#32⟩⟩
    receiverChains := [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩,
                       ⟨synPeerRk, some synRecvCk1, []⟩]
    previousCounter := 0#32
    pendingPreKey := false
    pqRatchetState := synSpqrAfterState synPqr0 }

private noncomputable def synSdInit : ProtoSessionData :=
  .ofSession (pqSessionOf synXA synGA)

private noncomputable def synSdClean : ProtoSessionData :=
  .ofSession (pqSessionOf synXA { synGA with session := synCleanSession })

private noncomputable def synSdBug11 : ProtoSessionData :=
  { synSdClean with
    rootKey := keyToBytes32 synDhRecvPair.1
    senderChain := some (.ofSenderChain ⟨synEphA, ⟨synPA.2, 0#32⟩⟩) }

private noncomputable def synSdBug03 : ProtoSessionData :=
  { synSdClean with
    receiverChains := setNthRecvChainPriv 1 synEphA.privateKey.bytes.toList
      synSdClean.receiverChains }

private theorem syn_rootCreateChain_recv :
    rootCreateChain realCrypto synPA.1 synPeerRk synEphA.privateKey =
      .ok (synDhRecvPair.1, synRecvCk0) := by
  change rootCreateChain realCrypto synPA.1
    ⟨realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synPeerKey))⟩
    ⟨clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synCoinsA)⟩ = _
  exact rootCreateChain_honest realCrypto realCrypto_x25519_ne_zero synPA.1
    (CryptoGames.Ratchet.keyToBytesVec32 synCoinsA)
    (CryptoGames.Ratchet.keyToBytesVec32 synPeerKey)

private theorem syn_rootCreateChain_send :
    rootCreateChain realCrypto synDhRecvPair.1 synPeerRk synNewSenderKp.privateKey =
      .ok (synDhSendPair.1, ⟨synDhSendPair.2, 0#32⟩) := by
  change rootCreateChain realCrypto synDhRecvPair.1
    ⟨realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synPeerKey))⟩
    ⟨clampScalar (CryptoGames.Ratchet.keyToBytesVec32 synRc)⟩ = _
  exact rootCreateChain_honest realCrypto realCrypto_x25519_ne_zero synDhRecvPair.1
    (CryptoGames.Ratchet.keyToBytesVec32 synRc)
    (CryptoGames.Ratchet.keyToBytesVec32 synPeerKey)

private theorem syn_createChainEval_recv :
    synProtocolOps.createChainEval (keyToBytes32 synPA.1) synPeerRk synEphA.privateKey =
      .ok (keyToBytes32 synDhRecvPair.1, synRecvCk0) := by
  have hlaws := cliProtocolFullLawsFor_holds
  have h1 := hlaws.createChainEval_eq synPA.1 synPeerRk synEphA.privateKey
  change cliProtocolOps.createChainEval _ _ _ = _
  rw [h1, syn_rootCreateChain_recv]
  rfl

private theorem syn_createChainEval_send :
    synProtocolOps.createChainEval (keyToBytes32 synDhRecvPair.1) synPeerRk
        synNewSenderKp.privateKey =
      .ok (keyToBytes32 synDhSendPair.1, ⟨synDhSendPair.2, 0#32⟩) := by
  have hlaws := cliProtocolFullLawsFor_holds
  have h1 := hlaws.createChainEval_eq synDhRecvPair.1 synPeerRk synNewSenderKp.privateKey
  change cliProtocolOps.createChainEval _ _ _ = _
  rw [h1, syn_rootCreateChain_send]
  rfl

private theorem list_drop_sub5_two {α : Type} (a b : α) :
    ([a] ++ [b]).drop (([a] ++ [b]).length - 5) = [a, b] := rfl

private theorem sessionState_init_expand
    (idA idB : IdentityKey) (rk0 : CryptoGames.Ratchet.RootKey) (pqr0 : Bytes)
    (spkPub : PublicKey) (ck0 : BitVec 256) (ephA : KeyPair) (sck0 : BitVec 256) :
    (((SessionState.new currentVersion idA idB rk0 pqr0).addReceiverChain
        spkPub ⟨ck0, 0#32⟩).setSenderChain
        ephA ⟨sck0, 0#32⟩).setUnacknowledgedPreKeyMessage =
      { sessionVersion := BitVec.ofNat 32 currentVersion.toNat
        localIdentity := idA
        remoteIdentity := some idB
        rootKey := rk0
        previousCounter := 0
        senderChain := some ⟨ephA, ⟨sck0, 0#32⟩⟩
        receiverChains := [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩]
        pendingPreKey := true
        pqRatchetState := pqr0 } := rfl

private theorem tryDecryptFromRecord_dhStep_zero
    (C : CryptoGames.LibsignalSession.Crypto)
    (S : CryptoGames.LibsignalSession.Spqr Bytes Bytes)
    (addrs : Option (List (BitVec 8))) (sm : SignalMessage) (rc : BitVec 256)
    (st : SessionState Bytes) (idA idB : IdentityKey)
    (rk0 : CryptoGames.Ratchet.RootKey) (spkPub peerRk : PublicKey)
    (ck0 sck0 : BitVec 256) (ephA newKp : KeyPair)
    (pqr0 pqr1 : Bytes)
    (rk1 : CryptoGames.Ratchet.RootKey) (recvCk0 : ChainKey)
    (rk2 : CryptoGames.Ratchet.RootKey) (sendCkKey : BitVec 256)
    (recvCk1 : ChainKey) (mkg : MessageKeyGenerator)
    (mks : CryptoGames.LibsignalSession.MessageKeys) (pt : List (BitVec 8))
    (hst : st = { sessionVersion := BitVec.ofNat 32 currentVersion.toNat
                  localIdentity := idA
                  remoteIdentity := some idB
                  rootKey := rk0
                  previousCounter := 0
                  senderChain := some ⟨ephA, ⟨sck0, 0#32⟩⟩
                  receiverChains := [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩]
                  pendingPreKey := true
                  pqRatchetState := pqr0 })
    (hver : ¬ (st.version.toNat ≠ sm.messageVersion.toNat))
    (hsrk : sm.senderRatchetKey = peerRk)
    (hpqm : sm.pqRatchet = sm.pqRatchet)
    (hctr : sm.counter = 0#32)
    (hne : (spkPub == peerRk) = false)
    (hrec : rootCreateChain C rk0 peerRk ephA.privateKey = .ok (rk1, recvCk0))
    (hidx0 : recvCk0.index = 0#32)
    (hkp : KeyPair.generate C rc = newKp)
    (hsnd : rootCreateChain C rk1 peerRk newKp.privateKey = .ok (rk2, ⟨sendCkKey, 0#32⟩))
    (hnext : recvCk0.nextChainKey C.F = .ok recvCk1)
    (hspqr_pan : S.recvPanics pqr0 sm.pqRatchet = false)
    (hspqr_m : S.recv pqr0 sm.pqRatchet = .ok (pqr1, none))
    (hmkg : recvCk0.messageKeys C.F = mkg)
    (hmks : mkg.generateKeys C.F none = mks)
    (hmac : sm.verifyMacWithAddresses C.F addrs idB idA mks.macKey = true)
    (hcbc : aesCbcDecrypt C.D mks.cipherKey mks.iv sm.ciphertext = some pt) :
    SessionState.tryDecryptFromRecord C S addrs sm .whisper rc st =
      (.ok pt, { st with
        rootKey := rk2
        senderChain := some ⟨newKp, ⟨sendCkKey, 0#32⟩⟩
        receiverChains := [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩, ⟨peerRk, some recvCk1, []⟩]
        previousCounter := 0#32
        pendingPreKey := false
        pqRatchetState := pqr1 }) := by
  have _ := hpqm
  have hcnt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
  have hsub0 : ((0#32 : BitVec 32) - 0#32).toNat = 0 := by decide
  unfold SessionState.tryDecryptFromRecord
  simp only [hver, ↓reduceIte]
  rw [hst]
  dsimp only [SessionState.tryDecryptWithState, TripleRatchet.fromSessionState,
    SessionState.takeRatchetState, SessionState.takePqRatchetState,
    TripleRatchet.decrypt, TripleRatchet.onRatchet, CryptoGames.LibsignalSession.zoom,
    RatchetState.ensureReceiverChain, RatchetState.findReceiverChainKey,
    RatchetState.findReceiverChainIndex, List.findIdx?, List.findIdx?.go,
    RatchetState.dhRatchetStep, RatchetState.takeRootKey,
    RatchetState.evictReceiverChains, CryptoGames.LibsignalSession.maxReceiverChains,
    RatchetState.consumeMessageKey, RatchetState.advanceChain,
    RatchetState.setReceiverChainKey,
    Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM,
    ExceptT.lift, Functor.map, StateT.map,
    bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, Pure.pure, ExceptT.pure, StateT.bind, StateT.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hsrk, hctr]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hrec]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hkp, hsnd]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [list_drop_sub5_two]
  simp only [hidx0, hcnt, hsub0, CryptoGames.LibsignalSession.maxForwardJumps,
    Nat.not_lt_zero, ↓reduceIte]
  dsimp only [RatchetState.advanceChain, bind, Bind.bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hnext]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.findIdx?.go]
  simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set]
  simp only [hspqr_pan, Bool.false_eq_true, ↓reduceIte]
  rw [hspqr_m]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set]
  rw [hmkg, hmks, hmac, hcbc]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show (if (0#32 : BitVec 32) = 0 then (0 : BitVec 32) else 0#32 - 1) = 0#32 from rfl]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage]

private theorem syn_clean_tryDecryptFromRecord :
    SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        synRecvAddrs synSm .whisper synRc synGA.session =
      (.ok synPlaintext, synCleanSession) := by
  obtain ⟨_, _, _, hsess, _⟩ := syn_init_spec
  have hst : synGA.session =
      { sessionVersion := BitVec.ofNat 32 currentVersion.toNat
        localIdentity := synIdA
        remoteIdentity := some synIdB
        rootKey := synPA.1
        previousCounter := 0
        senderChain := some ⟨synEphA, ⟨synPA.2, 0#32⟩⟩
        receiverChains := [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩]
        pendingPreKey := true
        pqRatchetState := (pqxdhSpqrSession realPEParams).init .a2b synPqr0 } :=
    hsess.trans (sessionState_init_expand synIdA synIdB synPA.1 _ ⟨synBundleB.spkPub⟩ synCk0 synEphA synPA.2)
  have hver : ¬ (synGA.session.version.toNat ≠ synSm.messageVersion.toNat) := by
    rw [hst]; decide
  have hne_rk : ((⟨synBundleB.spkPub⟩ : PublicKey) == synPeerRk) = false :=
    beq_false_of_ne synPeerRk_ne_spkPub.symm
  have hspqr_ok := synSpqrRecv_greater_ok synPqr0
  have hspqr_pan : (pqxdhSpqrSession realPEParams).recvPanics
      ((pqxdhSpqrSession realPEParams).init .a2b synPqr0) synSm.pqRatchet = false := by
    change CryptoVerification.LibsignalSpqrV1.recvPanicsB
      (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) _ synPqMsg = false
    unfold CryptoVerification.LibsignalSpqrV1.recvPanicsB
    rw [hspqr_ok]
  have hspqr_m : (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .a2b synPqr0) synSm.pqRatchet =
      .ok (synSpqrAfterState synPqr0, none) := by
    change (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F)).recv _ synPqMsg = _
    unfold toSpqrModel; dsimp only; rw [hspqr_ok]; rfl
  exact tryDecryptFromRecord_dhStep_zero realCrypto (pqxdhSpqrSession realPEParams)
    synRecvAddrs synSm synRc synGA.session synIdA synIdB synPA.1 ⟨synBundleB.spkPub⟩
    synPeerRk synCk0 synPA.2 synEphA synNewSenderKp _ (synSpqrAfterState synPqr0)
    synDhRecvPair.1 synRecvCk0 synDhSendPair.1 synDhSendPair.2 synRecvCk1 synMkg synMks
    synPlaintext hst hver rfl rfl rfl hne_rk syn_rootCreateChain_recv rfl rfl
    syn_rootCreateChain_send rfl hspqr_pan hspqr_m rfl rfl synSm_verifyMac synSm_aesDec

private theorem syn_pqRecvWhisperModel_eq :
    pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc =
      some (some ({ synStA1 with
        peerId := some synIdB
        session := some (synXA, { synGA with session := synCleanSession }) }, synPlaintext)) := by
  obtain ⟨_, hparty, _, _, _⟩ := syn_init_spec
  unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
  rw [show synStA1.session = some (synXA, synGA) from rfl, synSm_tryFrom]
  dsimp only
  rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs synGA.party =
      synRecvAddrs by rw [hparty]; rfl]
  rw [show realPEParams.C = realCrypto from rfl, syn_clean_tryDecryptFromRecord]
  dsimp only
  have hrem : synCleanSession.remoteIdentity = some synIdB := by
    dsimp only [synCleanSession]; rw [syn_init_spec.2.2.2.1]; rfl
  have htr : synStA1.trusts synIdB = true := by
    simp [synStA1, PqParty.trusts, synIdB]
  rw [hrem]
  simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem syn_evalTryClean_eq :
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps
        synSdInit synSm (bytesOfString (partyAddress .B).name)
        (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        (keyToBytes32 synRc) =
      .ok (synPlaintext, synSdClean, synIdB) := by
  have hlaws := cliProtocolFullLawsFor_holds
  have hpair := validAddressPair_partyAddress
  obtain ⟨hinit, hparty, _, hsess, _⟩ := syn_init_spec
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate synX .A synMeA synBundleB synTInit synXA synGA hinit)
  have hrem : synGA.session.remoteIdentity = some synIdB := by rw [hsess]; rfl
  have hver : (if synGA.session.sessionVersion == 0#32 then 2#32
      else synGA.session.sessionVersion) = synSm.messageVersion.zeroExtend 32 := by
    rw [hsess]; rfl
  have hbr := evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair synXA synGA
    (reachPqFor_senderChainClamped hR) hrem synSm .whisper synRc hver
  have hmod : SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor realPEParams
        (partyAddress .A) (partyAddress .B)).expectedAddrs synGA.party)
      synSm .whisper synRc synGA.session = (.ok synPlaintext, synCleanSession) := by
    rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress,
        show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).expectedAddrs synGA.party =
          synRecvAddrs by rw [hparty]; rfl]
    exact syn_clean_tryDecryptFromRecord
  have h1 := hbr.1
  have h2 := hbr.2 rfl
  rw [hmod] at h1
  rw [h1] at h2
  rw [hparty] at h2
  dsimp only [addrOfParty, Party.other] at h2
  unfold evalTryDecryptWithState at h2 ⊢
  dsimp only [synSdInit, synProtocolOps] at h2 ⊢
  exact h2

private theorem syn_trInit_eq :
    let tr0 : TripleRatchet Bytes :=
      ⟨⟨synPA.1, some ⟨synEphA, ⟨synPA.2, 0#32⟩⟩,
        [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩], 0#32, 25000⟩,
       (pqxdhSpqrSession realPEParams).init .a2b synPqr0, synIdA, synIdB⟩
    synProtocolOps.trExtract synSdInit false = .ok tr0 := by
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨hinit, _, _, hsess, _⟩ := syn_init_spec
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate synX .A synMeA synBundleB synTInit synXA synGA hinit)
  have hex := hlaws.trExtract_false synXA synGA (reachPqFor_senderChainClamped hR)
  change cliProtocolOps.trExtract (ProtoSessionData.ofSession (pqSessionOf synXA synGA)) false = _
  rw [hex, hsess]
  rfl

private theorem evalTryDecryptBug11_dhStep_zero
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (sName : List (BitVec 8)) (sDev : BitVec 8)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tape : List (BitVec 8))
    (idA idB : IdentityKey) (rk0 : CryptoGames.Ratchet.RootKey)
    (spkPub peerRk : PublicKey) (ck0 sck0 : BitVec 256) (ephA : KeyPair)
    (pqr0 pqr1 : Bytes)
    (rk1 : CryptoGames.Ratchet.RootKey) (recvCk0 recvCk1 : ChainKey)
    (mkg : MessageKeyGenerator) (mks : CryptoGames.LibsignalSession.MessageKeys)
    (addrs : Option (List (BitVec 8))) (pt : List (BitVec 8))
    (hself : ratchetIsSelfSend sd rName sName = false)
    (htr : pops.trExtract sd false =
      .ok ⟨⟨rk0, some ⟨ephA, ⟨sck0, 0#32⟩⟩,
            [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩], 0#32, 25000⟩,
           pqr0, idA, idB⟩)
    (hcons : pops.consumeMkEval = fun F rk ck ctr mt rs =>
      Mut.exec (RatchetState.consumeMessageKey F rk ck ctr mt) rs)
    (hsrk : sm.senderRatchetKey = peerRk)
    (hctr : sm.counter = 0#32)
    (hne : (spkPub == peerRk) = false)
    (hrec : pops.createChainEval (keyToBytes32 rk0) peerRk ephA.privateKey =
      .ok (keyToBytes32 rk1, recvCk0))
    (hidx0 : recvCk0.index = 0#32)
    (hnext : recvCk0.nextChainKey F = .ok recvCk1)
    (hspqr : recv (spqrDeps F K) (spqrHkdfWith F) pqr0 sm.pqRatchet =
      .ok ⟨pqr1, some []⟩)
    (hmkg : recvCk0.messageKeys F = mkg)
    (hmks : evalMkgGenerateKeys F (.seed mkg) none = mks)
    (haddrs : serializeProtocolAddresses uuidTryParse sName (sDev.zeroExtend 32)
      rName (rDev.zeroExtend 32) = addrs)
    (hmac : sm.verifyMacWithAddresses F addrs idB idA mks.macKey = true)
    (hcbc : aesCbcDecrypt aes256Dec mks.cipherKey mks.iv sm.ciphertext = some pt) :
    evalTryDecryptBug11 F K pops sd sm sName sDev rName rDev tape =
      .ok (pt,
        { applyTrProto
            ⟨⟨rk1, some ⟨ephA, ⟨sck0, 0#32⟩⟩,
              [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩, ⟨peerRk, some recvCk1, []⟩], 0#32, 25000⟩,
             pqr1, idA, idB⟩ sd with
          pendingPreKey := none
          pendingKyberPreKey := none },
        idB) := by
  have hcnt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
  have hsub0 : ((0#32 : BitVec 32) - 0#32).toNat = 0 := by decide
  have hkb : bytesToKey32 (keyToBytes32 rk1) = rk1 :=
    LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey32_keyToBytes32 rk1
  unfold evalTryDecryptBug11
  rw [hcons]
  dsimp only
  rw [hself, htr]
  dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
    List.findIdx?, List.findIdx?.go, evalDhRatchetStepBug11]
  simp only [hsrk, hne, Bool.false_eq_true, ↓reduceIte, Except.toOption]
  rw [hrec]
  dsimp only
  rw [list_drop_sub5_two]
  dsimp only [RatchetState.consumeMessageKey, RatchetState.advanceChain,
    RatchetState.setReceiverChainKey, RatchetState.findReceiverChainIndex,
    List.findIdx?, List.findIdx?.go,
    Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM,
    ExceptT.lift, Functor.map, StateT.map,
    bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    pure, Pure.pure, ExceptT.pure, StateT.bind, StateT.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  simp only [hctr, hidx0, hcnt, hsub0, Nat.not_lt_zero, ↓reduceIte]
  dsimp only [RatchetState.advanceChain, bind, Bind.bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE]
  rw [hnext]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.findIdx?.go]
  simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    CryptoGames.LibsignalSession.liftE, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set]
  simp only [hspqr, show recvKeyToSalt? (some []) = some none from rfl,
    hmkg, hmks, haddrs, hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE, hcbc, hkb]

private theorem syn_evalTryBug11_eq :
    evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps
        synSdInit synSm (bytesOfString (partyAddress .B).name)
        (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        (keyToBytes32 synRc) =
      .ok (synPlaintext, synSdBug11, synIdB) := by
  have hpair := validAddressPair_partyAddress
  obtain ⟨_, _, _, hsess, _⟩ := syn_init_spec
  have hloc : decodeIdentityKey synSdInit.localIdentityPublic = .ok synIdA := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize synIdA
  have hrem_ne : synSdInit.remoteIdentityPublic.isEmpty = false := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl
  have hrem : decodeIdentityKey synSdInit.remoteIdentityPublic = .ok synIdB := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize synIdB
  have hself : ratchetIsSelfSend synSdInit (bytesOfString (partyAddress .A).name)
      (bytesOfString (partyAddress .B).name) = false := by
    unfold ratchetIsSelfSend
    rw [hloc, hrem_ne, hrem]
    exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair
      hpair .A synIdA synIdB
  have hne_rk : ((⟨synBundleB.spkPub⟩ : PublicKey) == synPeerRk) = false :=
    beq_false_of_ne synPeerRk_ne_spkPub.symm
  have haddrs : serializeProtocolAddresses uuidTryParse
      (bytesOfString (partyAddress .B).name)
      ((BitVec.ofNat 8 (partyAddress .B).device).zeroExtend 32)
      (bytesOfString (partyAddress .A).name)
      ((BitVec.ofNat 8 (partyAddress .A).device).zeroExtend 32) = synRecvAddrs := by
    have h1 := serializeAddrs_expected_for realPEParams (partyAddress .A) (partyAddress .B) hpair .A
    rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress] at h1
    exact h1
  have hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      ((pqxdhSpqrSession realPEParams).init .a2b synPqr0) synSm.pqRatchet =
      .ok ⟨synSpqrAfterState synPqr0, some []⟩ :=
    synSpqrRecv_greater_ok synPqr0
  have h := evalTryDecryptBug11_dhStep_zero realCrypto.F realPqxdhPrims.K synProtocolOps
    synSdInit synSm (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
    (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
    (keyToBytes32 synRc) synIdA synIdB synPA.1 ⟨synBundleB.spkPub⟩ synPeerRk synCk0 synPA.2
    synEphA _ (synSpqrAfterState synPqr0) synDhRecvPair.1 synRecvCk0 synRecvCk1 synMkg synMks
    synRecvAddrs synPlaintext hself syn_trInit_eq rfl rfl rfl hne_rk syn_createChainEval_recv
    rfl rfl hspqr rfl rfl haddrs synSm_verifyMac synSm_aesDec
  exact h

private theorem syn_evalTryBug03_eq :
    evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps
        synSdInit synSm (bytesOfString (partyAddress .B).name)
        (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        (keyToBytes32 synRc) =
      .ok (synPlaintext, synSdBug03, synIdB) := by
  have hpair := validAddressPair_partyAddress
  obtain ⟨_, _, _, hsess, _⟩ := syn_init_spec
  have hloc : decodeIdentityKey synSdInit.localIdentityPublic = .ok synIdA := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize synIdA
  have hrem_ne : synSdInit.remoteIdentityPublic.isEmpty = false := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl
  have hrem : decodeIdentityKey synSdInit.remoteIdentityPublic = .ok synIdB := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize synIdB
  have hself : ratchetIsSelfSend synSdInit (bytesOfString (partyAddress .A).name)
      (bytesOfString (partyAddress .B).name) = false := by
    unfold ratchetIsSelfSend; rw [hloc, hrem_ne, hrem]
    exact LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair
      hpair .A synIdA synIdB
  have hne_rk : ((⟨synBundleB.spkPub⟩ : PublicKey) == synPeerRk) = false :=
    beq_false_of_ne synPeerRk_ne_spkPub.symm
  unfold evalTryDecryptBug03; dsimp only
  rw [syn_evalTryClean_eq, hself, syn_trInit_eq]
  dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
    List.findIdx?, List.findIdx?.go]
  simp only [show synSm.senderRatchetKey = synPeerRk from rfl, hne_rk, Bool.false_eq_true,
    ↓reduceIte, Except.toOption, List.length_singleton, show (1 : Nat) ≤ 4 from by decide]
  rfl

private theorem syn_sd_bounded_and_deser (sd : ProtoSessionData)
    (hl1 : sd.localIdentityPublic.length = 33)
    (hl2 : sd.remoteIdentityPublic.length = 33)
    (hrk : sd.rootKey.length = 32)
    (hab : sd.aliceBaseKey.length = 33)
    (hpq : sd.pqRatchetState.length ≤ 286196)
    (hsc : ∀ ch, sd.senderChain = some ch →
      ch.senderRatchetKey.length = 33 ∧ ch.senderRatchetKeyPrivate.length = 32 ∧
      (∀ ck, ch.chainKey = some ck → ck.key.length = 32) ∧ ch.messageKeys = [])
    (hrc_len : sd.receiverChains.length ≤ 2)
    (hrcs : ∀ ch ∈ sd.receiverChains,
      ch.senderRatchetKey.length = 33 ∧ ch.senderRatchetKeyPrivate.length ≤ 32 ∧
      (∀ ck, ch.chainKey = some ck → ck.key.length = 32) ∧ ch.messageKeys = [])
    (hpp : sd.pendingPreKey = none)
    (hpk : sd.pendingKyberPreKey = none) :
    SessionDataBounded sd ∧ SessionDataDeserBounded sd ∧
      (encodeRecordStructure [] (some sd)).length ≤ FILE_CAP := by
  have hmax : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hpc_bnd : ∀ ch : ProtoChainData,
      ch.senderRatchetKey.length = 33 → ch.senderRatchetKeyPrivate.length ≤ 32 →
      (∀ ck, ch.chainKey = some ck → ck.key.length = 32) → ch.messageKeys = [] →
      LibsignalBinary.Proofs.Cli.RatchetDefs.ProtoChainCloneBounded ch ∧
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedProtoChainClonePhys ch ≤ 3244032 + 128 ∧
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedProtoChainCloneSlots ch ≤ 192 := by
    intro ch h1 h2 h3 h4
    have hck_p : LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyClonePhysCost ch.chainKey ≤
        1081344 + 32 := by
      cases hck : ch.chainKey with
      | none => simp [LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyClonePhysCost]
      | some ck =>
        have hk := h3 ck hck
        dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyClonePhysCost,
          LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost]
        have hm := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocPhysCost_le_linear ck.key.length
        split <;> omega
    have hck_s : LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyCloneSlotsCost ch.chainKey ≤
        64 := by
      cases hck : ch.chainKey with
      | none => simp [LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyCloneSlotsCost]
      | some ck =>
        dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyCloneSlotsCost,
          LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost]
        have hm := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocSlotsCost_le_const ck.key.length
        split <;> omega
    have hvp1 := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocPhysCost_le_linear
      ch.senderRatchetKey.length
    have hvp2 := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocPhysCost_le_linear
      ch.senderRatchetKeyPrivate.length
    have hvs1 := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocSlotsCost_le_const
      ch.senderRatchetKey.length
    have hvs2 := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocSlotsCost_le_const
      ch.senderRatchetKeyPrivate.length
    refine ⟨⟨by omega, by omega,
      (by cases hck : ch.chainKey with | none => trivial | some ck => have := h3 ck hck; omega),
      by simp [h4], by simp [h4]⟩, ?_, ?_⟩
    · unfold LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedProtoChainClonePhys
        LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost
        LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkClonePhys
      simp only [h4, List.length_nil, ↓reduceIte]
      split <;> split <;> omega
    · unfold LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedProtoChainCloneSlots
        LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost
        LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkCloneSlots
      simp only [h4, List.length_nil, ↓reduceIte]
      split <;> split <;> omega
  have hrc_slice : ∀ cs : List ProtoChainData,
      (∀ ch ∈ cs, ch.senderRatchetKey.length = 33 ∧ ch.senderRatchetKeyPrivate.length ≤ 32 ∧
        (∀ ck, ch.chainKey = some ck → ck.key.length = 32) ∧ ch.messageKeys = []) →
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys cs ≤
        (3244032 + 128) * cs.length ∧
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceCloneSlots cs ≤
        192 * cs.length := by
    intro cs hcs
    induction cs with
    | nil => simp [LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys,
        LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceCloneSlots]
    | cons c rest ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hcs c (List.mem_cons_self ..)
      have hc := hpc_bnd c h1 h2 h3 h4
      have hr := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
      simp only [LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceClonePhys,
        LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedChainSliceCloneSlots, List.length_cons]
      omega
  have hvec_p (bs : List (BitVec 8)) :
      LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost bs ≤ 1081344 + bs.length := by
    unfold LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost
    have := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocPhysCost_le_linear bs.length
    split <;> omega
  have hvec_s (bs : List (BitVec 8)) :
      LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost bs ≤ 64 := by
    unfold LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost
    have := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocSlotsCost_le_const bs.length
    split <;> omega
  have hsc_ps : LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedOptChainClonePhys sd.senderChain ≤
      3244032 + 128 ∧
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedOptChainCloneSlots sd.senderChain ≤ 192 := by
    cases h : sd.senderChain with
    | none => simp [LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedOptChainClonePhys,
        LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedOptChainCloneSlots]
    | some ch =>
      obtain ⟨h1, h2, h3, h4⟩ := hsc ch h
      have hc := hpc_bnd ch h1 (by omega) h3 h4
      exact ⟨hc.2.1, hc.2.2⟩
  have hrc_ps := hrc_slice sd.receiverChains hrcs
  have hrc_vp : LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecChainClonePhys
      sd.receiverChains ≤ 1081344 + 104 * sd.receiverChains.length +
        (3244032 + 128) * sd.receiverChains.length := by
    unfold LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecChainClonePhys
    have hm := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocPhysCost_le_linear
      (104 * sd.receiverChains.length)
    split <;> omega
  have hrc_vs : LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecChainCloneSlots
      sd.receiverChains ≤ 64 + 192 * sd.receiverChains.length := by
    unfold LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecChainCloneSlots
    have hm := LibsignalBinary.Proofs.Cli.RatchetDefs.mallocSlotsCost_le_const
      (104 * sd.receiverChains.length)
    split <;> omega
  have hclone : SessionStructureCloneBounded sd := by
    refine ⟨by omega, by omega, by omega, ?_, by omega, ?_, ?_, ?_, by omega, by omega⟩
    · cases h : sd.senderChain with
      | none => trivial
      | some ch => obtain ⟨h1, h2, h3, h4⟩ := hsc ch h; exact (hpc_bnd ch h1 (by omega) h3 h4).1
    · intro ch hch; obtain ⟨h1, h2, h3, h4⟩ := hrcs ch hch; exact (hpc_bnd ch h1 h2 h3 h4).1
    · rw [hpp]; trivial
    · rw [hpk]; trivial
  have hphys : amortizedSessionClonePhysCost sd ≤ 33554432 := by
    unfold amortizedSessionClonePhysCost
    rw [hpp, hpk]
    dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.optPendingPreKeyClonePhysCost,
      LibsignalBinary.Proofs.Cli.RatchetDefs.optPendingKyberClonePhysCost]
    have b1 := hvec_p sd.localIdentityPublic
    have b2 := hvec_p sd.remoteIdentityPublic
    have b3 := hvec_p sd.rootKey
    have b4 := hvec_p sd.aliceBaseKey
    have b5 := hvec_p sd.pqRatchetState
    omega
  have hslots : amortizedSessionCloneSlotsCost sd ≤ 16384 := by
    unfold amortizedSessionCloneSlotsCost
    rw [hpp, hpk]
    dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.optPendingPreKeyCloneSlotsCost,
      LibsignalBinary.Proofs.Cli.RatchetDefs.optPendingKyberCloneSlotsCost]
    have b1 := hvec_s sd.localIdentityPublic
    have b2 := hvec_s sd.remoteIdentityPublic
    have b3 := hvec_s sd.rootKey
    have b4 := hvec_s sd.aliceBaseKey
    have b5 := hvec_s sd.pqRatchetState
    omega
  have hsdBnd : SessionDataBounded sd := by
    refine ⟨hclone, hphys, hslots, hpq, by omega, by omega, by omega, by omega, by omega,
      fun ch hch => ?_, fun ch hch => ?_,
      (fun _ h => by rw [hpp] at h; cases h),
      (fun _ h => by rw [hpk] at h; cases h)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hrcs ch hch
      exact ⟨by omega, by omega, fun ck hck => by have := h3 ck hck; omega,
        by simp [h4], by simp [h4]⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hsc ch hch
      exact ⟨by omega, by omega, fun ck hck => by have := h3 ck hck; omega, h4⟩
  have hdeser : SessionDataDeserBounded sd := by
    refine ⟨by omega, by omega, by omega, by omega, by omega,
      (fun _ h => by rw [hpp] at h; cases h),
      (fun _ h => by rw [hpk] at h; cases h), by omega, ?_⟩
    rintro ch (hch | hch)
    · obtain ⟨h1, h2, h3, h4⟩ := hrcs ch hch
      exact ⟨by omega, by omega, fun ck hck => by have := h3 ck hck; omega,
        by simp [h4], by simp [h4]⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hsc ch hch
      exact ⟨by omega, by omega, fun ck hck => by have := h3 ck hck; omega,
        by simp [h4], by simp [h4]⟩
  have henc_le : (encodeRecordStructure [] (some sd)).length ≤ FILE_CAP := by
    have hss_le : (encodeSessionStructure sd).length ≤ 300000 := by
      have hp3b (t : BitVec 8) (bs : List (BitVec 8)) :
          (encodeProto3Bytes t bs).length ≤ bs.length + 12 := by
        unfold encodeProto3Bytes; split
        · simp
        · have hv := (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeVarint_length_bounds
            (BitVec.ofNat 64 bs.length)).2
          simp only [List.length_append, List.length_singleton]
          omega
      have hp3u (t : BitVec 8) (v : BitVec 32) : (encodeProto3U32 t v).length ≤ 12 := by
        unfold encodeProto3U32; split
        · simp
        · have hv := (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeVarint_length_bounds
            (v.zeroExtend 64)).2
          simp only [List.length_append, List.length_singleton]; omega
      have hch_le (ch : ProtoChainData)
          (h1 : ch.senderRatchetKey.length = 33) (h2 : ch.senderRatchetKeyPrivate.length ≤ 32)
          (h3 : ∀ ck, ch.chainKey = some ck → ck.key.length = 32) (h4 : ch.messageKeys = []) :
          (encodeChainRaw ch).length ≤ 256 := by
        unfold encodeChainRaw; rw [h4]
        simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKeyList,
          List.length_append, List.length_nil]
        have a1 := hp3b 0x0a#8 ch.senderRatchetKey
        have a2 := hp3b 0x12#8 ch.senderRatchetKeyPrivate
        have a3 : (encodeOptChainKey ch.chainKey).length ≤ 80 := by
          cases hck : ch.chainKey with
          | none => simp [encodeOptChainKey]
          | some ck =>
            have hk := h3 ck hck
            unfold encodeOptChainKey encodeDelimited encodeChainKey
            have c1 := hp3u 0x08#8 ck.index
            have c2 := hp3b 0x12#8 ck.key
            have hv := (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeVarint_length_bounds
              (BitVec.ofNat 64 (encodeProto3U32 0x08#8 ck.index ++ encodeProto3Bytes 0x12#8 ck.key).length)).2
            simp only [List.length_append, List.length_singleton] at hv ⊢; omega
        omega
      have hcl_le : ∀ cs : List ProtoChainData,
          (∀ ch ∈ cs, ch.senderRatchetKey.length = 33 ∧ ch.senderRatchetKeyPrivate.length ≤ 32 ∧
            (∀ ck, ch.chainKey = some ck → ck.key.length = 32) ∧ ch.messageKeys = []) →
          (encodeChainList cs).length ≤ 280 * cs.length := by
        intro cs hcs
        induction cs with
        | nil => simp [encodeChainList]
        | cons c rest ih =>
          obtain ⟨h1, h2, h3, h4⟩ := hcs c (List.mem_cons_self ..)
          have hc := hch_le c h1 h2 h3 h4
          have hr := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
          have hv := (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeVarint_length_bounds
            (BitVec.ofNat 64 (encodeChainRaw c).length)).2
          simp only [encodeChainList, encodeDelimited, List.length_append, List.length_cons,
            List.length_nil] at hv ⊢
          omega
      have hsc_le : (encodeOptChain sd.senderChain).length ≤ 280 := by
        cases h : sd.senderChain with
        | none => simp [encodeOptChain]
        | some ch =>
          obtain ⟨h1, h2, h3, h4⟩ := hsc ch h
          have hc := hch_le ch h1 (by omega) h3 h4
          have hv := (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeVarint_length_bounds
            (BitVec.ofNat 64 (encodeChainRaw ch).length)).2
          simp only [encodeOptChain, encodeDelimited, List.length_append, List.length_singleton]
            at hv ⊢
          omega
      unfold encodeSessionStructure
      rw [hpp, hpk]
      simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingPreKey,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingKyber,
        List.length_append, List.length_nil]
      have u1 := hp3u 0x08#8 sd.sessionVersion
      have u2 := hp3u 0x28#8 sd.previousCounter
      have u3 := hp3u 0x50#8 sd.remoteRegistrationId
      have u4 := hp3u 0x58#8 sd.localRegistrationId
      have b1 := hp3b 0x12#8 sd.localIdentityPublic
      have b2 := hp3b 0x1a#8 sd.remoteIdentityPublic
      have b3 := hp3b 0x22#8 sd.rootKey
      have b4 := hp3b 0x6a#8 sd.aliceBaseKey
      have b5 := hp3b 0x7a#8 sd.pqRatchetState
      have cl := hcl_le sd.receiverChains hrcs
      omega
    have hv := (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeVarint_length_bounds
      (BitVec.ofNat 64 (encodeSessionStructure sd).length)).2
    unfold encodeRecordStructure encodeDelimited encodePrevSessions FILE_CAP
    simp only [List.length_append, List.length_singleton, List.length_nil] at hv ⊢
    omega
  exact ⟨hsdBnd, hdeser, henc_le⟩

private theorem syn_sdClean_bounds :
    SessionDataBounded synSdClean ∧ SessionDataDeserBounded synSdClean ∧
      (encodeRecordStructure [] (some synSdClean)).length ≤ FILE_CAP := by
  obtain ⟨hinit, _, _, hsess, _⟩ := syn_init_spec
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate synX .A synMeA synBundleB synTInit synXA synGA hinit)
  have ht0 := reachPqFor_topStateTight hR
  rw [hsess] at ht0
  have hpq := synSpqrAfterState_len_le synPqr0 ht0
  have hparts := sessionDataParts_reachPqFor hR rfl
  refine syn_sd_bounded_and_deser synSdClean
    (by dsimp only [synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        rw [hsess]; simp [IdentityKey.serialize, PublicKey.serialize])
    (by dsimp only [synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        rw [hsess]
        dsimp only [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
          SessionState.setUnacknowledgedPreKeyMessage, Option.map, Option.getD]
        simp [IdentityKey.serialize, PublicKey.serialize])
    (by dsimp only [synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        simp [keyToBytes32])
    (by dsimp only [synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        exact hparts.2.2.2.1)
    hpq
    (by intro ch hch
        dsimp only [synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession] at hch
        injection hch with hch'; subst hch'
        exact ⟨by simp [ProtoChainData.ofSenderChain, PublicKey.serialize],
               by simp [ProtoChainData.ofSenderChain],
               fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
               rfl⟩)
    (by decide)
    (by intro ch hch
        dsimp only [synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession] at hch
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with rfl | rfl
        · exact ⟨by simp [ProtoChainData.ofReceiverChain, PublicKey.serialize],
                 by simp [ProtoChainData.ofReceiverChain],
                 fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
                 rfl⟩
        · exact ⟨by simp [ProtoChainData.ofReceiverChain, PublicKey.serialize],
                 by simp [ProtoChainData.ofReceiverChain],
                 fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
                 rfl⟩)
    rfl rfl

private theorem syn_sdBug11_bounds :
    SessionDataBounded synSdBug11 ∧ SessionDataDeserBounded synSdBug11 ∧
      (encodeRecordStructure [] (some synSdBug11)).length ≤ FILE_CAP := by
  obtain ⟨hinit, _, _, hsess, _⟩ := syn_init_spec
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate synX .A synMeA synBundleB synTInit synXA synGA hinit)
  have ht0 := reachPqFor_topStateTight hR
  rw [hsess] at ht0
  have hpq := synSpqrAfterState_len_le synPqr0 ht0
  have hparts := sessionDataParts_reachPqFor hR rfl
  refine syn_sd_bounded_and_deser synSdBug11
    (by dsimp only [synSdBug11, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        rw [hsess]; simp [IdentityKey.serialize, PublicKey.serialize])
    (by dsimp only [synSdBug11, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        rw [hsess]
        dsimp only [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
          SessionState.setUnacknowledgedPreKeyMessage, Option.map, Option.getD]
        simp [IdentityKey.serialize, PublicKey.serialize])
    (by dsimp only [synSdBug11]; simp [keyToBytes32])
    (by dsimp only [synSdBug11, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        exact hparts.2.2.2.1)
    hpq
    (by intro ch hch
        dsimp only [synSdBug11] at hch
        injection hch with hch'; subst hch'
        exact ⟨by simp [ProtoChainData.ofSenderChain, PublicKey.serialize],
               by simp [ProtoChainData.ofSenderChain],
               fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
               rfl⟩)
    (by decide)
    (by intro ch hch
        dsimp only [synSdBug11, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession] at hch
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with rfl | rfl
        · exact ⟨by simp [ProtoChainData.ofReceiverChain, PublicKey.serialize],
                 by simp [ProtoChainData.ofReceiverChain],
                 fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
                 rfl⟩
        · exact ⟨by simp [ProtoChainData.ofReceiverChain, PublicKey.serialize],
                 by simp [ProtoChainData.ofReceiverChain],
                 fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
                 rfl⟩)
    rfl rfl

private theorem syn_sdBug03_bounds :
    SessionDataBounded synSdBug03 ∧ SessionDataDeserBounded synSdBug03 ∧
      (encodeRecordStructure [] (some synSdBug03)).length ≤ FILE_CAP := by
  obtain ⟨hinit, _, _, hsess, _⟩ := syn_init_spec
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate synX .A synMeA synBundleB synTInit synXA synGA hinit)
  have ht0 := reachPqFor_topStateTight hR
  rw [hsess] at ht0
  have hpq := synSpqrAfterState_len_le synPqr0 ht0
  have hparts := sessionDataParts_reachPqFor hR rfl
  refine syn_sd_bounded_and_deser synSdBug03
    (by dsimp only [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        rw [hsess]; simp [IdentityKey.serialize, PublicKey.serialize])
    (by dsimp only [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        rw [hsess]
        dsimp only [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
          SessionState.setUnacknowledgedPreKeyMessage, Option.map, Option.getD]
        simp [IdentityKey.serialize, PublicKey.serialize])
    (by dsimp only [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        simp [keyToBytes32])
    (by dsimp only [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
        exact hparts.2.2.2.1)
    hpq
    (by intro ch hch
        dsimp only [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession] at hch
        injection hch with hch'; subst hch'
        exact ⟨by simp [ProtoChainData.ofSenderChain, PublicKey.serialize],
               by simp [ProtoChainData.ofSenderChain],
               fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
               rfl⟩)
    (by dsimp only [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf,
          synCleanSession, setNthRecvChainPriv]; decide)
    (by intro ch hch
        have hch' : ch ∈ [ProtoChainData.ofReceiverChain ⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩,
            { ProtoChainData.ofReceiverChain ⟨synPeerRk, some synRecvCk1, []⟩ with
              senderRatchetKeyPrivate := synEphA.privateKey.bytes.toList }] := hch
        rcases List.mem_cons.mp hch' with rfl | hch''
        · exact ⟨by simp [ProtoChainData.ofReceiverChain, PublicKey.serialize],
                 by simp [ProtoChainData.ofReceiverChain],
                 fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
                 rfl⟩
        · rw [List.mem_singleton] at hch''; subst hch''
          exact ⟨by simp [ProtoChainData.ofReceiverChain, PublicKey.serialize],
                 by simp [List.Vector.toList_length],
                 fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
                 rfl⟩)
    rfl rfl

private theorem syn_sdInit_bounds :
    SessionDataBounded synSdInit ∧ SessionDataDeserBounded synSdInit ∧
      (encodeRecordStructure [] (some synSdInit)).length ≤ FILE_CAP := by
  obtain ⟨hinit, _, _, hsess, _⟩ := syn_init_spec
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate synX .A synMeA synBundleB synTInit synXA synGA hinit)
  have hparts := sessionDataParts_reachPqFor hR rfl
  have hBnd := sessionDataBounded_of_parts hparts
  have hEncEq : encodeRecordStructure [] (some synSdInit) =
      encodeRecordUnderExtras (fun _ => synXA) synGA := by
    have h := cliProtocolFullLawsFor_holds.sessEnc_curr hR rfl
    dsimp only [cliStoresSpqrOps, LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
      sessEnc] at h
    exact Option.some.inj h
  have hEncLe : (encodeRecordStructure [] (some synSdInit)).length ≤ FILE_CAP := by
    rw [hEncEq]
    have h1 := reachPqFor_encodeRecord_le_1209331_of_eq hR rfl
    unfold FILE_CAP; omega
  have hDeser : SessionDataDeserBounded synSdInit := by
    rcases hBnd with ⟨_, _, _, hpq, hl1, hl2, hl3, hl4, hrc5, hrcs, hsc, hpp, hpk⟩
    refine ⟨hl1, hl2, hl3, hl4, Nat.le_trans hpq (by decide), hpp, hpk,
      Nat.le_trans hrc5 (by decide), ?_⟩
    rintro ch (hch | hch)
    · obtain ⟨c1, c2, c3, c4, c5⟩ := hrcs ch hch
      exact ⟨c1, c2, c3, c4, fun mk hmk => by
        obtain ⟨m1, m2, m3, m4⟩ := c5 mk hmk; exact ⟨by simp [m1], by simp [m2], by simp [m3], m4⟩⟩
    · obtain ⟨c1, c2, c3, c4⟩ := hsc ch hch
      exact ⟨c1, c2, c3, by simp [c4], by simp [c4]⟩
  exact ⟨hBnd, hDeser, hEncLe⟩

private theorem syn_commit_session_at_peer (serBs : List (BitVec 8))
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE) :
    let pi := cliProcessInputs synRecvInp
    let peerAddr := partyAddress .B
    let stStores : StoresState :=
      { identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [],
        oneTime := [], pubDir := [],
        identityPeers := [(bytesOfString peerAddr.name, synIdB.publicKey.serialize)],
        sessions := [(addressTextBytes (bytesOfString peerAddr.name)
          (BitVec.ofNat 8 peerAddr.device), serBs)] }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile peerAddr) = some serBs := by
  intro pi peerAddr stStores
  have hpair := validAddressPair_partyAddress
  have hpeer : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress peerAddr :=
    validCliAddress_of_pair hpair .B
  have hpi_eq : pi = cliProcessInputs (pqInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) synStA1 (Cmd.recv peerAddr) [] (keyToBytes32 synRc)
      (wireWhisper :: synSm.serialized)) := by
    dsimp only [pi, synRecvInp, peerAddr]
    rw [← pqRecvInputsFor_partyAddress]; rfl
  have hflat : LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles pi.files := by
    rw [hpi_eq]
    exact flatTwoTierFiles_pqInputsFor realPEParams hpair synStA1 (Cmd.recv peerAddr)
      (by intro _ h; cases h) (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
  have hbnd : StoresCommitBounded stStores :=
    ⟨rfl, rfl, rfl,
     by unfold LibsignalBinary.Proofs.Cli.MainExecDefs.totalStoresEntries
        simp [stStores],
     fun kv hkv => by
       rw [List.mem_singleton] at hkv; subst hkv
       exact ⟨LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliName hpeer,
         by unfold PublicKey.serialize FS_SAFE_MAX_FILESIZE; simp⟩,
     nofun, nofun, nofun,
     fun kv hkv => by
       rw [List.mem_singleton] at hkv; subst hkv
       exact ⟨LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliAddr hpeer, hser_len⟩⟩
  have hdirs : pi.dirs = CryptoVerification.SignalSession.partyDirs ++ [] := by
    rw [hpi_eq, List.append_nil]; rfl
  obtain ⟨hcv, hflat_ch, hfs⟩ := commitStoresValid_and_fsView hdirs nofun hflat hbnd
  refine ⟨hcv, ?_⟩
  rw [hfs, filesOf_eq_of_flat (flatTwoTierFiles_append hflat hflat_ch) (sessionFile peerAddr)]
  have hp_se : Arm64.normalizePath (sessionFile peerAddr) = ["sessions", peerAddr.text] :=
    (LibsignalBinary.Proofs.Cli.MainBridge2.normalizePath_encodeDirFor_paths hpeer 0#32).2.2.2.2.2.1
  have hn_se : Arm64.normalizePath (AtomSep.cStringOfBytes
      (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes
        LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
        (addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)))) =
      ["sessions", peerAddr.text] := by
    rw [LibsignalBinary.Proofs.Cli.MainBridge2.addressTextBytes_validCliAddress hpeer,
        LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_pathBytes,
        LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_static.2.2.2.2.2.1,
        LibsignalBinary.Proofs.Cli.AddressParamDefs.cStringOfBytes_validCliAddress hpeer]
    exact LibsignalBinary.Proofs.Cli.MainBridge1.normalizePath_pair
      LibsignalBinary.Proofs.Cli.MainBridge1.validComp_storeDirs.2.1
      (LibsignalBinary.Proofs.Cli.MainBridge2.validComp_validCliAddressText_mb hpeer)
  have hns : ["sessions", peerAddr.text] ∉
      CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath := fun hm =>
    (by decide : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
      q.head? ≠ some "sessions") _ hm rfl
  have hfq : LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB
      ["sessions", peerAddr.text] = true :=
    (LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB_iff _).mpr
      ⟨by simp, fun _ _ he => by simp at he, fun _ he => by
        injection he with h1 _; revert h1; decide⟩
  rw [hp_se]
  simp only [hns, ↓reduceIte, hfq, revLookup_append]
  unfold LibsignalBinary.Proofs.Cli.MainBridge1.storesChangesToFiles
  dsimp only [stStores]
  have hsess_ne : LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes ≠ [] := by decide
  simp [LibsignalBinary.Proofs.Cli.MainBridge1.dirChangesToFiles,
    LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath, hsess_ne, revLookup, hn_se]

private theorem syn_clean_outcome_session_file :
    let stClean : PqParty :=
      { synStA1 with
        peerId := some synIdB
        session := some (synXA, { synGA with session := synCleanSession }) }
    filesOf (synRecvInp.files ++
        CryptoVerification.SignalSession.encodeDir realPEParams stClean)
      (sessionFile (partyAddress .B)) =
      some (encodeRecordStructure [] (some synSdClean)) := by
  intro stClean
  have hpair := validAddressPair_partyAddress
  have hEncEq : encodeRecordStructure [] (some synSdClean) =
      encodeRecordUnderExtras (fun _ => synXA) { synGA with session := synCleanSession } := by
    have h1 := LibsignalBinary.Proofs.Cli.LinkPureLaws.cliProtocolFullLawsFor_holds
    -- Direct structural encoding equality via `sessEnc` and `encodeRecordStructure`.
    have hrec : encodeRecordUnderExtras (fun _ => synXA) { synGA with session := synCleanSession } =
        encodeRecordStructure [] (some synSdClean) := by
      -- Prove via `encodeSessionStructure` matching `encStateUnderExtras` on `synCleanSession`
      have hss : encodeSessionStructure synSdClean =
          CryptoVerification.E2E.encStateUnderExtras synXA synCleanSession := by
        have hp3u (tag : Nat) (tb : BitVec 8)
            (ht : CryptoVerification.LibsignalProtoCodec.encodeKey tag .varint = [tb])
            (v : BitVec 32) :
            CryptoVerification.E2E.uint32Field tag v = encodeProto3U32 tb v := by
          unfold CryptoVerification.E2E.uint32Field encodeProto3U32
          rw [ht, LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.spqr_encodeVarint_eq]; rfl
        have hp3b (tag : Nat) (tb : BitVec 8)
            (ht : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [tb])
            (bs : List (BitVec 8)) :
            CryptoVerification.E2E.bytesField tag bs = encodeProto3Bytes tb bs := by
          cases bs <;> simp [CryptoVerification.E2E.bytesField, CryptoVerification.E2E.lenField,
            encodeProto3Bytes, ht,
            LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.spqr_encodeVarint_eq]
        have hdel (tag : Nat) (tb : BitVec 8)
            (ht : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [tb])
            (bs : List (BitVec 8)) :
            CryptoVerification.E2E.lenField tag bs = encodeDelimited tb bs := by
          simp [CryptoVerification.E2E.lenField, encodeDelimited, ht,
            LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.spqr_encodeVarint_eq]
        have hck (ck : ChainKey) :
            CryptoVerification.E2E.encChainKey ck = encodeChainKey (.ofChainKey ck) := by
          unfold CryptoVerification.E2E.encChainKey encodeChainKey ProtoChainKeyData.ofChainKey
          rw [hp3u 1 0x08#8 rfl, hp3b 2 0x12#8 rfl]
        have hsc : CryptoVerification.E2E.msgField 6
            (synCleanSession.senderChain.map CryptoVerification.E2E.encSenderChain) =
            encodeOptChain (synCleanSession.senderChain.map .ofSenderChain) := by
          dsimp only [synCleanSession, Option.map, CryptoVerification.E2E.msgField, encodeOptChain,
            CryptoVerification.E2E.encSenderChain, encodeChainRaw, ProtoChainData.ofSenderChain,
            encodeOptChainKey, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKeyList]
          rw [hdel 6 0x32#8 rfl, hp3b 1 0x0a#8 rfl, hp3b 2 0x12#8 rfl, hdel 3 0x1a#8 rfl, hck]
          simp
        have hrc_one (rc : ReceiverChain) (hmk : rc.messageKeys = []) :
            CryptoVerification.E2E.lenField 7 (CryptoVerification.E2E.encReceiverChain rc) =
            encodeDelimited 0x3a#8 (encodeChainRaw (.ofReceiverChain rc)) := by
          rw [hdel 7 0x3a#8 rfl]; congr 1
          unfold CryptoVerification.E2E.encReceiverChain encodeChainRaw
            ProtoChainData.ofReceiverChain
          rw [hmk, hp3b 1 0x0a#8 rfl, show encodeProto3Bytes 0x12#8 [] = [] from rfl,
            List.append_nil]
          cases rc.chainKey with
          | none => rfl
          | some ck =>
            dsimp only [Option.map, CryptoVerification.E2E.msgField, encodeOptChainKey]
            rw [hdel 3 0x1a#8 rfl, hck]; rfl
        have hrcs : (synCleanSession.receiverChains.map fun c =>
              CryptoVerification.E2E.lenField 7 (CryptoVerification.E2E.encReceiverChain c)).flatten =
            encodeChainList (synCleanSession.receiverChains.map .ofReceiverChain) := by
          simp only [synCleanSession, List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, encodeChainList, List.append_nil]
          rw [hrc_one _ rfl, hrc_one _ rfl]
        unfold CryptoVerification.E2E.encStateUnderExtras encodeSessionStructure synSdClean
          ProtoSessionData.ofSession pqSessionOf
        dsimp only
        rw [hp3u 1 0x08#8 rfl, hp3b 2 0x12#8 rfl, hp3b 3 0x1a#8 rfl, hp3b 4 0x22#8 rfl,
            hp3u 5 0x28#8 rfl, hsc, hrcs,
            show synCleanSession.pendingPreKey = false from rfl,
            hp3u 10 0x50#8 rfl, hp3u 11 0x58#8 rfl, hp3b 13 0x6a#8 rfl, hp3b 15 0x7a#8 rfl]
        rfl
      unfold encodeRecordUnderExtras encodeRecordStructure encodePrevSessions
        CryptoVerification.E2E.msgField CryptoVerification.E2E.lenField encodeDelimited
      dsimp only
      rw [hss, List.append_nil,
        show CryptoVerification.LibsignalProtoCodec.encodeKey 1 .lengthDelimited = [0x0a#8] from rfl,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.spqr_encodeVarint_eq]
    exact hrec.symm
  have hpi_eq : synRecvInp.files = (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      synStA1 (Cmd.recv (partyAddress .B)) [] (keyToBytes32 synRc)
      (wireWhisper :: synSm.serialized)).files := by
    dsimp only [synRecvInp]; rw [← pqRecvInputsFor_partyAddress]; rfl
  have hflat1 : LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles synRecvInp.files := by
    rw [hpi_eq]
    exact flatTwoTierFiles_pqInputsFor realPEParams hpair synStA1 (Cmd.recv (partyAddress .B))
      (by intro _ h; cases h) (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
  have hdir_eq : CryptoVerification.SignalSession.encodeDir realPEParams stClean =
      encodeDirFor realPEParams (partyAddress .A) (partyAddress .B) stClean := rfl
  have hflat2 := LibsignalBinary.Proofs.Cli.MainBridge2.flatTwoTierFiles_encodeDirFor
    realPEParams hpair stClean
  rw [hdir_eq, filesOf_eq_of_flat (flatTwoTierFiles_append hflat1 hflat2)
    (sessionFile (partyAddress .B))]
  have hpeer : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress (partyAddress .B) :=
    validCliAddress_of_pair hpair .B
  have hp_se : Arm64.normalizePath (sessionFile (partyAddress .B)) =
      ["sessions", (partyAddress .B).text] :=
    (LibsignalBinary.Proofs.Cli.MainBridge2.normalizePath_encodeDirFor_paths hpeer 0#32).2.2.2.2.2.1
  have hns : ["sessions", (partyAddress .B).text] ∉
      CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath := fun hm =>
    (by decide : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
      q.head? ≠ some "sessions") _ hm rfl
  have hfq : LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB
      ["sessions", (partyAddress .B).text] = true :=
    (LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB_iff _).mpr
      ⟨by simp, fun _ _ he => by simp at he, fun _ he => by
        injection he with h1 _; revert h1; decide⟩
  rw [hp_se]
  simp only [hns, ↓reduceIte, hfq, revLookup_append]
  have hrev : revLookup (encodeDirFor realPEParams (partyAddress .A) (partyAddress .B) stClean)
      ["sessions", (partyAddress .B).text] =
      some (encodeRecordUnderExtras (fun _ => synXA) { synGA with session := synCleanSession }) := by
    unfold encodeDirFor
    dsimp only [stClean, synStA1, addrOfParty, Party.other]
    simp only [List.map_nil, List.flatten_nil, revLookup_append, revLookup, hp_se, ↓reduceIte,
      Option.none_or, Option.some_or]
  rw [hrev, hEncEq]
  rfl

private theorem cliRunDom_recv (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (rName lName body coins : List (BitVec 8))
    (rDev lDev : BitVec 8)
    (hres : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] =
      some (lName, lDev)) :
    cliRunDom hops entries (.recv rName rDev) {} (2#8 :: body) coins =
      (DirValidRead entries [] [] LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes ∧
        ∀ sm, SignalMessage.tryFrom protoSignalCodec body = .ok sm →
          hops.decSignalDom entries sm rName rDev lName lDev [] [] [] coins) := by
  unfold cliRunDom; rw [hres]; rfl

private theorem cliRunEval_recv (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (rName lName body coins : List (BitVec 8))
    (rDev lDev : BitVec 8)
    (hres : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] =
      some (lName, lDev)) :
    cliRunEval hops entries (.recv rName rDev) {} (2#8 :: body) coins =
      (match SignalMessage.tryFrom protoSignalCodec body with
       | .error _ => .err
       | .ok sm => match hops.decSignalEval entries sm rName rDev lName lDev [] [] [] coins with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3) =>
           .ok ({ identityOwn := c1, identityPeers := c2, sessions := c3 }, pt)) := by
  unfold cliRunEval; rw [hres]; rfl

private theorem chainsOk_evalDhRatchetStep_of
    (pops : CliProtocolModelOps) (rs rs1 : RatchetState) (theirEk : PublicKey)
    (tape : List (BitVec 8)) (ck : ChainKey)
    (h1 : ChainsOk rs)
    (hstep : evalDhRatchetStep pops rs theirEk tape = some (rs1, ck)) :
    ChainsOk rs1 := by
  unfold evalDhRatchetStep at hstep
  cases hsc : rs.senderChain with
  | none => simp [hsc] at hstep
  | some oldSc =>
    simp only [hsc] at hstep
    cases hrec : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | error _ => simp [hrec] at hstep
    | ok p1 =>
      simp only [hrec] at hstep
      split at hstep
      · rename_i h32
        cases hsnd : pops.createChainEval p1.1 theirEk ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
        | error _ => simp [hsnd] at hstep
        | ok p2 =>
          simp only [hsnd, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, _⟩
          intro rc hrc
          have hmem : rc ∈ rs.receiverChains ++ [{ senderRatchetKey := theirEk, chainKey := some p1.2, messageKeys := [] }] := by
            dsimp only at hrc
            split at hrc
            · exact List.mem_of_mem_drop hrc
            · exact hrc
          rcases List.mem_append.mp hmem with hmem' | hmem'
          · exact h1 rc hmem'
          · simp only [List.mem_singleton] at hmem'; subst hmem'
            exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
      · cases hstep

private theorem chainsOk_evalDhRatchetStepBug11_of
    (pops : CliProtocolModelOps) (rs rs1 : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey)
    (h1 : ChainsOk rs)
    (hstep : evalDhRatchetStepBug11 pops rs theirEk = some (rs1, ck)) :
    ChainsOk rs1 := by
  unfold evalDhRatchetStepBug11 at hstep
  cases hsc : rs.senderChain with
  | none => simp [hsc] at hstep
  | some oldSc =>
    simp only [hsc] at hstep
    cases hrec : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | error _ => simp [hrec] at hstep
    | ok p1 =>
      simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, _⟩
      intro rc hrc
      have hmem := List.mem_of_mem_drop hrc
      rcases List.mem_append.mp hmem with hmem' | hmem'
      · exact h1 rc hmem'
      · simp only [List.mem_singleton] at hmem'; subst hmem'
        exact ⟨Nat.zero_le _, fun _ h => by cases h⟩

private theorem syn_tryHappyDom :
    synTryHappyDom synSdInit synSm
      (bytesOfString (partyAddress .B).name)
      (bytesOfString (partyAddress .A).name)
      (keyToBytes32 synRc) := by
  have hpair := validAddressPair_partyAddress
  obtain ⟨_, _, _, hsess, _⟩ := syn_init_spec
  have hloc_dec : decodeIdentityKey synSdInit.localIdentityPublic = .ok synIdA := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize synIdA
  have hrem_ne : synSdInit.remoteIdentityPublic.isEmpty = false := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl
  have hrem_dec : decodeIdentityKey synSdInit.remoteIdentityPublic = .ok synIdB := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
    exact LibsignalBinary.Proofs.Cli.MainBridge5.decodeIdentityKey_serialize synIdB
  have hself_f : isSameAccountBool synIdA (bytesOfString (partyAddress .A).name)
      synIdB (bytesOfString (partyAddress .B).name) = false :=
    LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .A synIdA synIdB
  refine ⟨fun tr htr => ?_, synIdA, synIdB, hloc_dec, hrem_dec, hself_f, _, syn_trInit_eq⟩
  have htr_eq : tr =
      ⟨⟨synPA.1, some ⟨synEphA, ⟨synPA.2, 0#32⟩⟩,
        [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩], 0#32, 25000⟩,
       (pqxdhSpqrSession realPEParams).init .a2b synPqr0, synIdA, synIdB⟩ := by
    have hex := syn_trInit_eq
    rw [hex] at htr
    injection htr with htr'
    exact htr'.symm
  subst htr_eq
  have ht0 : TopStateTight realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b synPqr0) :=
    topStateTight_init realCrypto.F realPqxdhPrims.K .a2b synPqr0
  have hne_rk : ((⟨synBundleB.spkPub⟩ : PublicKey) == synPeerRk) = false :=
    beq_false_of_ne synPeerRk_ne_spkPub.symm
  have hch0 : ChainsOk
      ⟨synPA.1, some ⟨synEphA, ⟨synPA.2, 0#32⟩⟩,
       [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩], 0#32, 25000⟩ := by
    intro rc hrc
    simp only [List.mem_singleton] at hrc; subst hrc
    exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
  refine ⟨by simp [hrem_ne], hrem_dec,
    ⟨[⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩], by
      dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl⟩,
    hch0,
    Nat.le_refl _,
    fun rs1 ck hstep => chainsOk_evalDhRatchetStep_of synProtocolOps _ rs1 _ _ ck hch0 hstep,
    fun rs1 ck hstep => chainsOk_evalDhRatchetStepBug11_of synProtocolOps _ rs1 _ ck hch0 hstep,
    Nat.le_trans (topStateTight_length_le _ _ ht0) (by omega),
    ht0, by simp only [List.length_cons, List.length_nil]; omega,
    (fun rc hrc g hg => by simp only [List.mem_singleton] at hrc; subst hrc; cases hg),
    (by dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
          List.findIdx?, List.findIdx?.go]
        simp only [show synSm.senderRatchetKey = synPeerRk from rfl, hne_rk,
          Bool.false_eq_true, ↓reduceIte]),
    rfl, rfl, (by simp [keyToBytes32]), ⟨synPqr0, rfl, rfl⟩⟩

/-- Master image-free separation theorem for all 3 synthetic ratchet-state mutants: given a mutant
`(evalTry, persistMut)` that evaluates on `synSdInit, synSm, synRc` to `.ok (synPlaintext, sdAfter, synIdB)`
with bounded persisted state `sdMut := persistMut synSdInit sdAfter ≠ synSdClean`, `cliExecPre` holds
and `cliExecEval` strictly differs from `pqxdhExpectedOutcome` at `sessionFile (partyAddress .B)`. -/
private theorem syn_recv_exec_and_ne
    (evalTry : ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) →
      HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey))
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (sdAfter : ProtoSessionData)
    (hTryEq : evalTry synSdInit synSm
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      (keyToBytes32 synRc) = .ok (synPlaintext, sdAfter, synIdB))
    (hBnd : SessionDataBounded (persistMut synSdInit sdAfter))
    (hDeser : SessionDataDeserBounded (persistMut synSdInit sdAfter))
    (hEncLen : (encodeRecordStructure [] (some (persistMut synSdInit sdAfter))).length ≤ FILE_CAP)
    (hNe : persistMut synSdInit sdAfter ≠ synSdClean) :
    let hops := mkSynHops evalTry persistMut
    let fs0 := initFsState (cliProcessInputs synRecvInp)
    let cmd := Cmd.recv (partyAddress .B)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
      (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
      pqxdhExpectedOutcome realPEParams synRecvInp
        (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc) := by
  intro hops fs0 cmd
  set sdMut := persistMut synSdInit sdAfter
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) synStA1 :=
    (pqxdhPartyInSpecDomainFor_partyAddress_iff).mpr synStA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨hinit, _, _, hsess, hkyb⟩ := syn_init_spec
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA synGA :=
    (reachablePqxdhSessionFor_partyAddress_iff).mpr
      (.initiate synX .A synMeA synBundleB synTInit synXA synGA hinit)
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) synStA1 cmd []
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)))).entries := by
    dsimp only [fs0, synRecvInp, cmd]; rw [← pqRecvInputsFor_partyAddress]; rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStA1) (cmd := cmd)
    (extra := []) (coins := keyToBytes32 synRc) (stdin := wireWhisper :: synSm.serialized)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
    (stdin := wireWhisper :: synSm.serialized)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
    (stdin := wireWhisper :: synSm.serialized)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own' : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hstores.1
  have hpeer' : evalPeerIdentity fs0.entries [] rName = some (some synIdB) := by
    rw [hfs0_eq]; exact hstores.2.2.2.1
  have hload' : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries [] rName rDev =
      some (some ([], some synSdInit)) := by
    rw [hfs0_eq]; exact hload
  have hcl_init := syn_sdInit_bounds.1
  have hser_mut : cliStoresSpqrOps.sessSerBounded [] (some sdMut) :=
    hlaws.sessSerBounded_of_bounded [] sdMut (by decide) nofun hBnd
  have hsm_bnds := signalMessage_tryFrom_bounds synSm_tryFrom
  have hsm_len := synSm_serialized_len_le
  have htry_dom : synTryHappyDom synSdInit synSm rName lName (keyToBytes32 synRc) := syn_tryHappyDom
  have hparts_init := sessionDataParts_reachPqFor hR rfl
  have hdec_dom : synDecSignalDom evalTry persistMut fs0.entries synSm rName rDev lName lDev
      [] [] [] (keyToBytes32 synRc) := by
    have hsm9 := hsm_bnds.2.1
    have hct_le := hsm_bnds.2.2.1
    refine ⟨by decide, by decide,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by omega, by omega, by rw [show synSm.pqRatchet = synPqMsg from rfl]; decide,
      by unfold MAX_MALLOC_REQ; omega,
      by omega,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide,
      fun bs hg hne => by
        rw [hfs0_eq] at hg
        exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
          (stdin := wireWhisper :: synSm.serialized) hlaws hpair hdom
          (by intro _ h; cases h) (by intro _ h; cases h) hg hne,
      synSdInit, synPlaintext, sdAfter, synIdB, hload',
      (by dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; decide),
      (by dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl),
      hparts_init.1, hparts_init.2.1, hparts_init.2.2.1, hparts_init.2.2.2.1,
      (by dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
          exact synSpqrInitA_len_ne_zero synPqr0),
      ⟨.ofSenderChain ⟨synEphA, ⟨synPA.2, 0#32⟩⟩,
        (by dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl),
        by simp [ProtoChainData.ofSenderChain, PublicKey.serialize],
        by simp [ProtoChainData.ofSenderChain],
        ⟨.ofChainKey ⟨synPA.2, 0#32⟩, rfl, by simp [ProtoChainKeyData.ofChainKey, keyToBytes32]⟩,
        rfl⟩,
      ⟨.ofReceiverChain ⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩,
        (by dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl),
        by simp [ProtoChainData.ofReceiverChain, PublicKey.serialize],
        rfl,
        ⟨.ofChainKey ⟨synCk0, 0#32⟩, rfl, by simp [ProtoChainKeyData.ofChainKey, keyToBytes32]⟩,
        rfl⟩,
      ⟨.ofModel synXA.pending,
        (by dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl),
        by simp [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel,
          PublicKey.serialize]⟩,
      (by obtain ⟨kp, hkp, hkp_len⟩ := hkyb
          refine ⟨.ofModel kp, ?_, ?_⟩
          · dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess, hkp]; rfl
          · simp [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingKyberData.ofModel,
              hkp_len]),
      hcl_init.1, hcl_init.2.1, hcl_init.2.2.1, hTryEq, hpeer', hser_mut, htry_dom⟩
  have hdec_eval : synDecSignalEval evalTry persistMut fs0.entries synSm rName rDev lName lDev
      [] [] [] (keyToBytes32 synRc) =
      .ok (synPlaintext, [], [(rName, synIdB.publicKey.serialize)],
        [(addressTextBytes rName rDev, encodeRecordStructure [] (some sdMut))]) := by
    unfold synDecSignalEval
    rw [hload']
    have hsv : synSdInit.sessionVersion = 4#32 := by
      dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl
    have hver : ((if synSdInit.sessionVersion == 0#32 then 2#32
        else synSdInit.sessionVersion) != synSm.messageVersion.zeroExtend 32) = false := by
      rw [hsv]; rfl
    simp only [hver, Bool.false_eq_true, ↓reduceIte]
    rw [hTryEq, hpeer']
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hdom2 := cliRunDom_recv hops fs0.entries rName lName synSm.serialized (keyToBytes32 synRc)
    rDev lDev hres_own'
  have hev2 := cliRunEval_recv hops fs0.entries rName lName synSm.serialized (keyToBytes32 synRc)
    rDev lDev hres_own'
  have hser_fs : (encodeRecordStructure [] (some sdMut)).length ≤ FS_SAFE_MAX_FILESIZE := by
    unfold FILE_CAP at hEncLen; unfold FS_SAFE_MAX_FILESIZE; omega
  obtain ⟨hcv, hfs_se⟩ := syn_commit_session_at_peer (encodeRecordStructure [] (some sdMut)) hser_fs
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (partyAddress .B) fs0 (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
    (validCliAddress_of_pair hpair .B) rfl
    (by simp [keyToBytes32]; exact show 32 ≤ FILE_CAP by decide)
    (by dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
        rw [show LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes from rfl]
        exact decide_eq_true synRecv_stdin_within_cap)
    (by simp [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
        rw [hdom2]
        refine ⟨by rw [hfs0_eq]; exact hdvr.1 [] nofun, fun sm' htf => ?_⟩
        rw [synSm_tryFrom] at htf; injection htf with hsm'; subst hsm'
        exact hdec_dom)
    (by intro st' out hok
        dsimp only [cmdToCallVal, cmdEffInput, wireWhisper] at hok
        rw [hev2] at hok
        dsimp only [hops, mkSynHops] at hok
        rw [synSm_tryFrom] at hok; dsimp only at hok
        rw [hdec_eval] at hok
        injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact hcv)
  refine ⟨hpre, ?_⟩
  rw [hev]
  dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
  rw [hev2]
  dsimp only [hops, mkSynHops]
  rw [synSm_tryFrom]; dsimp only
  rw [hdec_eval]; dsimp only
  rw [syn_pqRecvWhisperModel_eq]
  unfold pqxdhExpectedOutcome observe
  dsimp only [Option.map]
  intro hEq
  injection hEq with _ _ hFiles
  have hAt := congrFun hFiles (sessionFile (partyAddress .B))
  rw [hfs_se, syn_clean_outcome_session_file] at hAt
  injection hAt with hBytes
  have hDecMut := sessDec_encodeRecordStructure [] (some sdMut)
    (by decide) nofun hEncLen (fun _ h => by injection h with h'; subst h'; exact hDeser)
  have hDecClean := sessDec_encodeRecordStructure [] (some synSdClean)
    (by decide) nofun syn_sdClean_bounds.2.2
    (fun _ h => by injection h with h'; subst h'; exact syn_sdClean_bounds.2.1)
  have hDecEq := congrArg sessDec hBytes
  rw [hDecMut, hDecClean] at hDecEq
  injection hDecEq with hp
  have hOpt := (Prod.mk.inj hp).2
  injection hOpt with hSdEq
  exact hNe hSdEq

/-- Pure witness theorem for `Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`):
`cliExecPre` holds for `bug12Hops`, and the persisted session still carries `pendingPreKey = some _`
while the clean spec clears it to `none`. -/
theorem bug12_recv_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs synRecvInp)
    let cmd := Cmd.recv (partyAddress .B)
    cliExecPre (cliRunDom bug12Hops) (cliRunEval bug12Hops) cmd fs0.entries
      (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
    cliExecEval (cliRunEval bug12Hops) cmd fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
      pqxdhExpectedOutcome realPEParams synRecvInp
        (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc) := by
  refine syn_recv_exec_and_ne
    (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps)
    (fun sd _ => sd) synSdClean syn_evalTryClean_eq
    syn_sdInit_bounds.1 syn_sdInit_bounds.2.1 syn_sdInit_bounds.2.2 ?_
  intro hEq
  have hp := congrArg ProtoSessionData.pendingPreKey hEq
  dsimp only [synSdInit, synSdClean, ProtoSessionData.ofSession, pqSessionOf,
    synCleanSession] at hp
  rw [syn_init_spec.2.2.2.1] at hp
  cases hp

/-- Pure witness theorem for `Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`):
`cliExecPre` holds for `bug11Hops`, and the persisted `senderChain` retains `synEphA.publicKey`
while the clean spec ratchets it to `synNewSenderKp.publicKey ≠ synEphA.publicKey`. -/
theorem bug11_recv_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs synRecvInp)
    let cmd := Cmd.recv (partyAddress .B)
    cliExecPre (cliRunDom bug11Hops) (cliRunEval bug11Hops) cmd fs0.entries
      (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
    cliExecEval (cliRunEval bug11Hops) cmd fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
      pqxdhExpectedOutcome realPEParams synRecvInp
        (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc) := by
  refine syn_recv_exec_and_ne
    (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps)
    (fun _ sd' => sd') synSdBug11 syn_evalTryBug11_eq
    syn_sdBug11_bounds.1 syn_sdBug11_bounds.2.1 syn_sdBug11_bounds.2.2 ?_
  intro hEq
  have hsc := congrArg ProtoSessionData.senderChain hEq
  dsimp only [synSdBug11, synSdClean, ProtoSessionData.ofSession, pqSessionOf,
    synCleanSession] at hsc
  injection hsc with hch
  have hsrk := congrArg ProtoChainData.senderRatchetKey hch
  dsimp only [ProtoChainData.ofSenderChain] at hsrk
  have hpk := congrArg PublicKey.deserialize hsrk
  rw [publicKey_deserialize_serialize, publicKey_deserialize_serialize] at hpk
  injection hpk with hpub
  exact synNewSenderKp_pub_ne_ephA hpub.symm

/-- Pure witness theorem for `Synthetic/Bug03` (`synthetic-recv-chain-priv-retained`):
`cliExecPre` holds for `bug03Hops`, and the newly appended receiver chain stores a 32-byte
`senderRatchetKeyPrivate` while the clean spec stores `[]`. -/
theorem bug03_recv_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs synRecvInp)
    let cmd := Cmd.recv (partyAddress .B)
    cliExecPre (cliRunDom bug03Hops) (cliRunEval bug03Hops) cmd fs0.entries
      (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
    cliExecEval (cliRunEval bug03Hops) cmd fs0
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
      pqxdhExpectedOutcome realPEParams synRecvInp
        (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc) := by
  refine syn_recv_exec_and_ne
    (evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps)
    (fun _ sd' => sd') synSdBug03 syn_evalTryBug03_eq
    syn_sdBug03_bounds.1 syn_sdBug03_bounds.2.1 syn_sdBug03_bounds.2.2 ?_
  intro hEq
  have hrcs := congrArg (fun sd => (sd.receiverChains[1]?.map (·.senderRatchetKeyPrivate.length))) hEq
  simp [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf,
    synCleanSession, setNthRecvChainPriv, ProtoChainData.ofReceiverChain] at hrcs

/-- Whenever `synProtocolOps.trExtract sd selfSession` succeeds with `tr`, decoding
`sd.remoteIdentityPublic` produces `tr.remoteIdentityKey`. Shared across the `SynRatchet`
disproof leaves (`Bug03`, `Bug11`, `Bug12`). -/
theorem trExtract_ok_remoteIk
    {sd : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData} {selfSession : Bool}
    {tr : TripleRatchet (List (BitVec 8))}
    (htr : synProtocolOps.trExtract sd selfSession = .ok tr) :
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey sd.remoteIdentityPublic =
      .ok tr.remoteIdentityKey := by
  change LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd selfSession = .ok tr at htr
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract at htr
  split at htr
  · split at htr
    · nomatch htr
    · split at htr
      · nomatch htr
      · cases hrem : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
            sd.remoteIdentityPublic with
        | error _ => rw [hrem] at htr; nomatch htr
        | ok opt =>
          cases opt with
          | none => rw [hrem] at htr; nomatch htr
          | some rik =>
            rw [hrem] at htr; injection htr with htr_eq; subst htr_eq
            unfold LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode at hrem
            split at hrem
            · cases hrem
            · cases hdec : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
                  sd.remoteIdentityPublic with
              | error _ => simp [hdec, Except.map] at hrem
              | ok k =>
                simp [hdec, Except.map] at hrem
                change LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
                  sd.remoteIdentityPublic = .ok rik
                rw [hdec, hrem]
  · nomatch htr

end BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
