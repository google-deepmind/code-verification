/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17SpqrRecv
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.Protocol.Pqxdh1
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionEncode5a
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.SpqrV1.InitFacts

/-!
# Image-Free Computational Witness for `Natural/Bug17` (`natural-17-spqr-initial-min-version-v0-downgrade`)

Constructs a concrete V0-downgrade `PreKeySignalMessage` `natBug17Msg` (using `CommonWitness`
keys, `synKyberCt0Vec`, empty `pqRatchet := []`, and AES-CBC + HMAC keyed with `salt := none`)
received by responder `synStB0`, proving:
1. `natBug17_clean_model_none`: clean `pqRecvPrekeyModel` (`min_version = V1`) rejects `[]` via
   `clean_spqrRecv_empty_err` (`.error (.err .minimumVersion)`) and returns `some none` (exit `1`).
2. `natBug17_recv_exec`: `cliExecPre` holds for `natBug17Hops` (`allowSampleNttExcuse := False`,
   `bobEval` with `natBug17SpqrInitB2A`, `spqrRecvTerminates` restricted to
   `(natBug17SpqrInitB2A false (keyToBytes32 _), [])`), and `cliExecEval` accepts `natBug17Msg`
   via V0 downgrade (`exitCode = 0`, stdout `[0x41#8]`), strictly differing from exit code `1`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.AES256 (aes256Enc aes256Dec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Ref x25519PubFromSecretRef)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair Mut PublicKey RatchetState SessionState
  ShaCompress SignalMessage TripleRatchet aesCbcEncrypt aesCbcDecrypt currentVersion
  initializeRecipientSession rootCreateChain
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  spqrV1Init recvKeyToSalt?
)
open CryptoVerification.E2E (
  PreKeyMessageFields addrsOk_refl aesCbcDecrypt_aesCbcEncrypt'
  acceptInput keyPairOf modelPrims ofU8 pqxdhSessionParams pqxdhSpqrSession
  recvPrekeyState responderRecordExtras serializedPartyAddresses
  signalMessage_new_firstMsg_length_lt signalWireShort_firstMsg toU8 u8Vec vecU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome cliProcessInputs partyAddress
  pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims
  stdinCapBytes
)
open CryptoGames.LibsignalSM.Proofs.Correctness (tryFrom_new verifyMacWithAddresses_new)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  bytesToKey32_keyToBytes32 keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.Pqxdh1 (publicKeyIsCanonicalPure_eq_modelPrims)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhBobEval pqxdhDeriveKeys pqxdhDeriveKeys_eq_modelPrims pqxdhDeriveKeys_lengths
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  evalGetSignedPreKey evalGetKyberPreKey
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  evalDhRatchetStep evalTryDecryptWithState
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_prekey_recv_fsView_for evalLoadSession_pqInputsFor evalMarkKyberUsed_pqInputsFor
  ext_dirValidRead_nil ext_spkFileBounded_nil pksmParse_bounds pksmParse_canonical_bytes
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdToCallVal
  defaultHrmModelOps sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synMeA synMeB synSpkPriv synEkAPriv synKB synX synStB0 synStB0_in_domain
  synKyberPkVec synKyberSkVec synKyberCt0Vec synKyberSs0Vec
  synKyberSk_decaps_terminates synKyber_decaps_eq
  synEkAPubLit synEkAPub_eq
  synDh1Lit synDh2Lit synDh3Lit synDh1_rev_eq synDh2_rev_eq synDh3_rev_eq
  synSecretsCleanLit
  acceptKeys_of defaultHrmModelOps_decPrekeyDom defaultHrmModelOps_decPrekeyEval
  cliRunDom_recvPrekey_of cliRunEval_recvPrekey_ok exec_trFromSessionState
  evalDhRatchetStep_of evalDhRatchetStep_congr consumeMessageKey_zero_eq
  handshakeDecPrekeyEval_ok_of
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17InitBob (
  natBug17SpqrInitB2A
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17SpqrRecv (
  natBug17SpqrInitB2A_length_le natBug17_spqrRecv_v0Downgrade clean_spqrRecv_empty_err
)

/-! ## 1. `Natural/Bug17` Model Ops & V0-Downgrade Pre-Key Witness Message -/

/-- `CliProtocolModelOps` for `Natural/Bug17`: replaces `bobEval`'s SPQR initializer with
`natBug17SpqrInitB2A`, disables `SampleNTT` excuses, and restricts `spqrRecvTerminates` to
`(natBug17SpqrInitB2A false (keyToBytes32 _), [])`. -/
@[expose] noncomputable def natBug17ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    bobEval := pqxdhBobEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps natBug17SpqrInitB2A
    allowSampleNttExcuse := False
    trPqrValid := fun _ => True
    spqrRecvTerminates := fun stBs msgBs =>
      msgBs = [] ∧ ∃ pqr0, stBs = natBug17SpqrInitB2A false (keyToBytes32 pqr0) }

@[expose] noncomputable def natBug17HrmStack : Nat :=
  hrmStackMax natBug17ProtocolOps cliStoresSpqrOps

@[expose] noncomputable def natBug17Hops : CliHrmModelOps :=
  { defaultHrmModelOps natBug17ProtocolOps cliStoresSpqrOps natBug17HrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False }

private theorem hclamp_idA : clampScalar synMeA.idPriv = synMeA.idPriv := by
  apply List.Vector.eq; rfl_kernel

private theorem hclamp_idB : clampScalar synMeB.idPriv = synMeB.idPriv := by
  apply List.Vector.eq; rfl_kernel

private theorem hclamp_spk : clampScalar synSpkPriv = synSpkPriv := by
  apply List.Vector.eq; rfl_kernel

private theorem hclamp_ek : clampScalar synEkAPriv = synEkAPriv := by
  apply List.Vector.eq; rfl_kernel

private theorem hcb_spk :
    VerifiedLibraries.Common.clampScalarBytes synSpkPriv.toList = synSpkPriv.toList := by
  rfl_kernel

private theorem synDh1_ne_zero : (synDh1Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh2_ne_zero : (synDh2Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh3_ne_zero : (synDh3Lit == List.replicate 32 0#8) = false := by rfl_kernel

/-- Clean PQXDH handshake keys derived from `synSecretsCleanLit`. -/
@[expose] def natBug17Dk : List (BitVec 8) × ChainKey × List (BitVec 8) :=
  pqxdhDeriveKeys realCrypto.F synSecretsCleanLit

/-- Bob receiver chain key after the initial DH ratchet step (`synDh3Lit`). -/
@[expose] def natBug17PA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  CryptoGames.Ratchet.rootKdf realCrypto.F (bytesToKey32 natBug17Dk.1) synDh3Lit

/-- V0-downgrade first-message keys (`salt := none`). -/
@[expose] def natBug17Mk : CryptoGames.LibsignalSession.MessageKeys :=
  ((ChainKey.mk natBug17PA.2 0#32).messageKeys realCrypto.F).generateKeys realCrypto.F none

/-- 1-byte plaintext (`"A"`). -/
@[expose] def natBug17Plaintext : List (BitVec 8) := [0x41#8]

/-- AES-256-CBC ciphertext for `natBug17Plaintext` under `natBug17Mk`. -/
@[expose] def natBug17Ct : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E natBug17Mk.cipherKey natBug17Mk.iv natBug17Plaintext

/-- Serialized party addresses for `A → B`. -/
@[expose] def natBug17AddrsAB : Option (List (BitVec 8)) :=
  serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B

/-- Concrete inner `SignalMessage` with empty V0 downgrade payload (`pqRatchet := []`) and MAC
computed under `natBug17Mk.macKey` (`salt := none`). -/
@[expose] noncomputable def natBug17Sm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion natBug17Mk.macKey
    natBug17AddrsAB (keyPairOf realCrypto synEkAPriv).publicKey 0#32 0#32 natBug17Ct
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ []

/-- Concrete V0-downgrade `PreKeyMessageFields` targeting `synStB0`. -/
@[expose] noncomputable def natBug17Msg : PreKeyMessageFields :=
  { regId := 1#32
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := synKyberCt0Vec
    baseKey := (keyPairOf realCrypto synEkAPriv).publicKey.bytes
    idPub := (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes
    inner := natBug17Sm.serialized }

/-- Responder ratchet coin (`bytesToKey32 synSpkPriv`, so DH ratchet reuses `synDh3Lit`). -/
@[expose] def natBug17Rc : BitVec 256 := bytesToKey32 synSpkPriv.toList

/-- Concrete `recv` CLI input for `Natural/Bug17`. -/
@[expose] noncomputable def natBug17RecvInp : Inputs :=
  pqRecvInputs realPEParams synStB0 (wirePrekey :: natBug17Msg.bytes) natBug17Rc

theorem natBug17RecvInp_argv : natBug17RecvInp.argv = (Cmd.recv (partyAddress .A)).argv := by
  dsimp only [natBug17RecvInp, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, synStB0]
  rfl

/-! ## 2. Wire Bounds & Clean Model Rejection (`pqRecvPrekeyModel = some none`) -/

private theorem synEkAPub_bytes_eq :
    (keyPairOf realCrypto synEkAPriv).publicKey.bytes =
      ⟨synEkAPubLit, by rfl_kernel⟩ := by
  apply List.Vector.eq
  dsimp only [keyPairOf]
  change (x25519PubFromSecretRef (clampScalar synEkAPriv)).toList = synEkAPubLit
  rw [hclamp_ek]; exact synEkAPub_eq

private theorem synEkAPub_canonical :
    publicKeyIsCanonicalPure (keyPairOf realCrypto synEkAPriv).publicKey = true := by
  rw [publicKeyIsCanonicalPure_eq_modelPrims synX realPEParams, synEkAPub_bytes_eq]
  dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, SignalPqxdh.isCanonicalRef]
  rfl_kernel

private theorem natBug17Sm_tryFrom :
    SignalMessage.tryFrom protoSignalCodec natBug17Msg.inner = .ok natBug17Sm := by
  change SignalMessage.tryFrom protoSignalCodec natBug17Sm.serialized = .ok natBug17Sm
  have hrt :=
    CryptoVerification.LibsignalSession.signalRoundTripShort_proto
      ⟨currentVersion, (keyPairOf realCrypto synEkAPriv).publicKey, 0#32, 0#32, [],
        natBug17AddrsAB⟩ natBug17Ct
      (signalWireShort_firstMsg CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
        (keyPairOf realCrypto synEkAPriv).publicKey realCrypto.E
        natBug17Mk.cipherKey natBug17Mk.iv natBug17Plaintext [] (by decide) (by decide))
  exact tryFrom_new realCrypto.F currentVersion natBug17Mk.macKey natBug17AddrsAB
    (keyPairOf realCrypto synEkAPriv).publicKey 0#32 0#32 natBug17Ct
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ [] hrt

theorem natBug17Msg_inner_lt : natBug17Msg.inner.length + 2048 < 2 ^ 32 := by
  exact signalMessage_new_firstMsg_length_lt realCrypto.F
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
    natBug17Mk.macKey (keyPairOf realCrypto synEkAPriv).publicKey realCrypto.E
    natBug17Mk.cipherKey natBug17Mk.iv natBug17Plaintext
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ [] (by decide) (by decide)

private theorem natBug17AddrsAB_eq :
    natBug17AddrsAB = some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
      (partyAddress .A) (partyAddress .B)) :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .B)

theorem natBug17Msg_bytes_le_cap :
    (wirePrekey :: natBug17Msg.bytes).length ≤ stdinCapBytes := by
  have hinner : natBug17Sm.serialized.length ≤ 513 :=
    LibsignalBinary.Proofs.Cli.MainBridge8.signalMessage_new_len_le
      (by decide)
      (by
        intro a ha; rw [natBug17AddrsAB_eq] at ha; injection ha with ha'; subst ha'
        decide)
  change natBug17Msg.bytes.length + 1 ≤ stdinCapBytes
  unfold PreKeyMessageFields.bytes CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
    CryptoVerification.E2E.djbKey CryptoVerification.E2E.kyberKey
  dsimp only [natBug17Msg]
  simp only [List.length_cons, List.length_append]
  have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
      (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤ 11 := by
    cases o with
    | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
    | some v =>
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [List.length_append, LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
        LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
      have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10 (BitVec.ofNat 64 v.toNat)
      unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
  have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (v : List.Vector (BitVec 8) 32) :
      (CryptoGames.LibsignalSessionApi.Prost.bytesField t (some (5#8 :: v.toList))).length ≤ 45 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append,
      LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one ht,
      show (5#8 :: v.toList).length = 33 by simp [v.toList_length],
      LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_len_one (by omega)]
    omega
  have hf4 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 4
      (some natBug17Sm.serialized)).length ≤ 530 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append,
      LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
      LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by omega)]
    have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10
      (BitVec.ofNat 64 natBug17Sm.serialized.length)
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
  have hf8 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 8
      (some (8#8 :: synKyberCt0Vec.toList))).length ≤ 1580 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append,
      LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
      show (8#8 :: synKyberCt0Vec.toList).length = 1569 by simp [synKyberCt0Vec.toList_length],
      LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by decide),
      show (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length = 2
        from rfl]
    omega
  have h1 := hu 1 (by omega) none
  have h2 := hb33 2 (by omega) (keyPairOf realCrypto synEkAPriv).publicKey.bytes
  have h3 := hb33 3 (by omega) (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes
  have h5 := hu 5 (by omega) (some 1#32)
  have h6 := hu 6 (by omega) (some 1#32)
  have h7 := hu 7 (by omega) (some 1#32)
  have hcap : stdinCapBytes = 1048576 := rfl
  omega

private theorem pqxdhSpqr_recv_empty_err (pqr0 : BitVec 256) :
    (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .b2a pqr0) [] = .error false ∧
    (pqxdhSpqrSession realPEParams).recvPanics
      ((pqxdhSpqrSession realPEParams).init .b2a pqr0) [] = false := by
  have h := clean_spqrRecv_empty_err pqr0
  constructor
  · unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    dsimp only
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
        show realPEParams.Q.K = realPqxdhPrims.K from rfl, h]; rfl
  · unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    dsimp only
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel,
      CryptoVerification.LibsignalSpqrV1.recvPanicsB]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
        show realPEParams.Q.K = realPqxdhPrims.K from rfl, h]

/-- Clean `pqRecvPrekeyModel` (`min_version = V1`) rejects `natBug17Msg` (empty `pqRatchet := []`)
with `some none` (exit code `1`). -/
theorem natBug17_clean_model_none :
    pqRecvPrekeyModel synX realPEParams synStB0 natBug17Msg natBug17Rc = some none := by
  have hu32 : ∀ v : List.Vector (BitVec 8) 32, u8Vec 32 (vecU8 v) = v := fun v => by
    apply List.Vector.eq
    simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8, List.map_map, Function.comp_def]
  have hne_u8 : ∀ xs : List (BitVec 8), (xs == List.replicate 32 0#8) = false →
      toU8 xs ≠ List.replicate 32 (0 : UInt8) := fun xs h heq => by
    apply ne_of_beq_false h
    have := congrArg ofU8 heq
    simpa [ofU8, toU8, List.map_map, Function.comp_def] using this
  have hcan_m : (modelPrims synX realPEParams).isCanonical (vecU8 natBug17Msg.baseKey) = true := by
    have h := synEkAPub_canonical
    rw [publicKeyIsCanonicalPure_eq_modelPrims synX realPEParams] at h
    exact h
  have hdh1_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synSpkPriv).privateKey.bytes)
      (vecU8 natBug17Msg.idPub) = toU8 synDh1Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, natBug17Msg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = x25519Ref from rfl, hclamp_spk, hclamp_spk, hclamp_idA]
    exact congrArg toU8 synDh1_rev_eq
  have hdh2_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synMeB.idPriv).privateKey.bytes)
      (vecU8 natBug17Msg.baseKey) = toU8 synDh2Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, natBug17Msg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = x25519Ref from rfl, hclamp_idB, hclamp_idB, hclamp_ek]
    exact congrArg toU8 synDh2_rev_eq
  have hdh3_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synSpkPriv).privateKey.bytes)
      (vecU8 natBug17Msg.baseKey) = toU8 synDh3Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, natBug17Msg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = x25519Ref from rfl, hclamp_spk, hclamp_spk, hclamp_ek]
    exact congrArg toU8 synDh3_rev_eq
  have hkem_m : (modelPrims synX realPEParams).kemDecaps (vecU8 synKyberSkVec)
      (vecU8 natBug17Msg.kyberCt) = some (vecU8 synKyberSs0Vec) := by
    have hlen_ok : ((vecU8 synKyberCt0Vec).length == SignalPqxdh.kyberCtLen) = true := by
      simp [vecU8, synKyberCt0Vec.toList_length, SignalPqxdh.kyberCtLen]
    have hu1 : u8Vec 3168 (vecU8 synKyberSkVec) = synKyberSkVec := by
      apply List.Vector.eq
      simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8, List.map_map, Function.comp_def]
    have hu2 : u8Vec SignalPqxdh.kyberCtLen (vecU8 synKyberCt0Vec) = synKyberCt0Vec := by
      apply List.Vector.eq
      simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8, List.map_map, Function.comp_def,
        SignalPqxdh.kyberCtLen]
    have hstep : ∀ (sk ct : List UInt8), (ct.length == SignalPqxdh.kyberCtLen) = true →
        (modelPrims synX realPEParams).kemDecaps sk ct =
        some (vecU8 (realPEParams.Q.decaps (u8Vec 3168 sk) (u8Vec SignalPqxdh.kyberCtLen ct))) :=
      fun sk ct h => by
        dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]; simp only [h, ↓reduceIte]
    dsimp only [natBug17Msg]
    rw [hstep _ _ hlen_ok, hu1, hu2, synKyber_decaps_eq]
  have hsec_m : SignalPqxdh.buildSecrets (toU8 synDh1Lit) (toU8 synDh2Lit) (toU8 synDh3Lit)
      none (vecU8 synKyberSs0Vec) = toU8 synSecretsCleanLit := by
    unfold SignalPqxdh.buildSecrets SignalPqxdh.F_X25519 synSecretsCleanLit
    simp [toU8, vecU8, synKyberSs0Vec]
  have hAcc : SignalPqxdh.Model.acceptKeys (modelPrims synX realPEParams)
      (acceptInput realPEParams synMeB synKB natBug17Msg) =
      some ((modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit)) := by
    have h0 := acceptKeys_of (modelPrims synX realPEParams)
      (acceptInput realPEParams synMeB synKB natBug17Msg)
      (vecU8 synKyberSs0Vec) (toU8 synDh1Lit) (toU8 synDh2Lit) (toU8 synDh3Lit)
      rfl rfl
      (by simp [acceptInput, vecU8]) (by simp [acceptInput, vecU8])
      hcan_m (by simp [acceptInput, vecU8, SignalPqxdh.kyberCtLen])
      hkem_m hdh1_m hdh2_m hdh3_m rfl rfl
      (hne_u8 _ synDh1_ne_zero) (hne_u8 _ synDh2_ne_zero) (hne_u8 _ synDh3_ne_zero)
    rwa [hsec_m] at h0
  have hdk_eq :
      let dk := (modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit)
      ofU8 dk.rootKey = natBug17Dk.1 ∧
      bytesToKey32 (ofU8 dk.chainKey) = natBug17Dk.2.1.key ∧
      ofU8 dk.pqrKey = natBug17Dk.2.2 := by
    have h := pqxdhDeriveKeys_eq_modelPrims synX realPEParams (toU8 synSecretsCleanLit)
    have hof : ofU8 (toU8 synSecretsCleanLit) = synSecretsCleanLit := by
      simp [ofU8, toU8, List.map_map, Function.comp_def]
    rw [hof, show realPEParams.C.F = realCrypto.F from rfl] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg (fun p => p.2.1.key) h).symm,
      (congrArg (fun p => p.2.2) h).symm⟩
  have hrc1 : rootCreateChain realCrypto (bytesToKey32 natBug17Dk.1)
      natBug17Sm.senderRatchetKey (keyPairOf realCrypto synSpkPriv).privateKey =
      .ok (natBug17PA.1, ⟨natBug17PA.2, 0#32⟩) := by
    rw [show natBug17Sm.senderRatchetKey = (keyPairOf realCrypto synEkAPriv).publicKey from rfl]
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    dsimp only [realCrypto, natBug17PA, keyPairOf]
    rw [hclamp_spk, hclamp_spk, hclamp_ek, synDh3_rev_eq]
    have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
    simp only [hne, ↓reduceIte]; rfl
  have hrc_gen : (KeyPair.generate realCrypto natBug17Rc).privateKey =
      (keyPairOf realCrypto synSpkPriv).privateKey := by
    dsimp only [KeyPair.generate, keyPairOf, natBug17Rc]
    have h0 : CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 synSpkPriv.toList) = synSpkPriv :=
      Subtype.ext (keyToBytes32_bytesToKey32 synSpkPriv.toList_length)
    change CryptoGames.LibsignalSession.PrivateKey.mk
        (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 synSpkPriv.toList))) = _
    rw [h0]
  have hrc2 : rootCreateChain realCrypto natBug17PA.1 natBug17Sm.senderRatchetKey
      (KeyPair.generate realCrypto natBug17Rc).privateKey =
      .ok (let p := CryptoGames.Ratchet.rootKdf realCrypto.F natBug17PA.1 synDh3Lit
           (p.1, ⟨p.2, 0#32⟩)) := by
    rw [hrc_gen,
      show natBug17Sm.senderRatchetKey = (keyPairOf realCrypto synEkAPriv).publicKey from rfl]
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    dsimp only [realCrypto, keyPairOf]
    rw [hclamp_spk, hclamp_spk, hclamp_ek, synDh3_rev_eq]
    have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
    simp only [hne, ↓reduceIte]; rfl
  obtain ⟨hSpqrRecv, hSpqrRecvPan⟩ := pqxdhSpqr_recv_empty_err (bytesToKey32 natBug17Dk.2.2)
  have hdec_err : ∃ sB1, SessionState.tryDecryptFromRecord realPEParams.C
      (pqxdhSpqrSession realPEParams) ((pqxdhSessionParams realPEParams).expectedAddrs .B)
      natBug17Sm .preKey natBug17Rc
      (initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C synMeB.idPriv).publicKey⟩ ⟨⟨natBug17Msg.idPub⟩⟩
        (keyPairOf realPEParams.C synKB.spkPriv)
        (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
          (toU8 synSecretsCleanLit)).rootKey))
        (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
          (toU8 synSecretsCleanLit)).chainKey))
        (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
          (toU8 synSecretsCleanLit)).pqrKey))) =
      (.error (.invalidMessage .preKey .decryptionFailed), sB1) := by
    refine ⟨?_, ?_⟩
    swap
    rw [hdk_eq.1, hdk_eq.2.1, hdk_eq.2.2, show realPEParams.C = realCrypto from rfl]
    unfold SessionState.tryDecryptFromRecord
    have hver : ¬ ((initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ ⟨⟨natBug17Msg.idPub⟩⟩
        (keyPairOf realCrypto synKB.spkPriv) (bytesToKey32 natBug17Dk.1)
        natBug17Dk.2.1.key (bytesToKey32 natBug17Dk.2.2)).version.toNat ≠
        natBug17Sm.messageVersion.toNat) := by
      dsimp only [initializeRecipientSession, SessionState.new, SessionState.setSenderChain,
        SessionState.version, currentVersion, natBug17Sm, SignalMessage.new]
      decide
    rw [ite_eq_right (fun h => absurd h hver)]
    have hcnt : ¬ (natBug17Sm.counter < (0#32 : BitVec 32)) := by
      change ¬ ((0#32 : BitVec 32) < 0#32); decide
    have hsub0 : (natBug17Sm.counter - 0#32).toNat = 0 := by
      change ((0#32 : BitVec 32) - 0#32).toNat = 0; decide
    have hnext : (⟨natBug17PA.2, 0#32⟩ : ChainKey).nextChainKey realCrypto.F =
        .ok ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F natBug17PA.2
          CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := rfl
    dsimp only [initializeRecipientSession, SessionState.new, SessionState.setSenderChain]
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
      bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, get, getThe, MonadStateOf.get,
      StateT.get, set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, CryptoGames.LibsignalSession.liftE]
    rw [show synKB.spkPriv = synSpkPriv from rfl, hrc1]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      CryptoGames.LibsignalSession.liftE]
    rw [hrc2]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      CryptoGames.LibsignalSession.liftE, List.nil_append, List.length_singleton]
    simp only [show (1 - 5 : Nat) = 0 from rfl, List.drop_zero, hcnt, hsub0,
      CryptoGames.LibsignalSession.maxForwardJumps, Nat.not_lt_zero,
      RatchetState.advanceChain, ↓reduceIte]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      CryptoGames.LibsignalSession.liftE, List.findIdx?.go]
    rw [hnext]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      CryptoGames.LibsignalSession.liftE, List.findIdx?.go]
    simp only [beq_self_eq_true, ↓reduceIte]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      CryptoGames.LibsignalSession.liftE, List.getElem?_cons_zero, List.set]
    rw [show natBug17Sm.pqRatchet = [] from rfl]
    simp only [hSpqrRecvPan, Bool.false_eq_true, ↓reduceIte]
    rw [hSpqrRecv]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
      throw, throwThe, MonadExceptOf.throw, SessionState.recordError]
    rfl
  obtain ⟨sB1, hdec_err⟩ := hdec_err
  have hrecv_none : recvPrekeyState synX realPEParams .B synMeB synKB natBug17Msg natBug17Rc =
      some none := by
    unfold recvPrekeyState
    rw [natBug17Sm_tryFrom]; dsimp only
    simp only [show natBug17Msg.spkId = synKB.spkId from rfl,
      show natBug17Msg.kpkId = synKB.kpkId from rfl, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
    rw [hAcc]; dsimp only; rw [hdec_err]
  have hpkn : CryptoVerification.SignalSession.preKeysNamedBy synStB0 natBug17Msg = some synKB := by
    unfold CryptoVerification.SignalSession.preKeysNamedBy
    dsimp only [synStB0, natBug17Msg, synKB, List.lookup, beq_self_eq_true]
    rfl
  unfold pqRecvPrekeyModel
  rw [natBug17Sm_tryFrom]; dsimp only
  rw [show synStB0.trusts ⟨⟨natBug17Msg.idPub⟩⟩ = true from rfl,
    show synStB0.session = none from rfl, hpkn]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show synStB0.party = .B from rfl, show synStB0.me = synMeB from rfl, hrecv_none]

/-! ## 3. Mutant Execution (`cliExecPre` + Exit Code `0 ≠ 1`) -/

private theorem evalTryDecryptWithState_ok_of
    (F : ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : CryptoGames.LibsignalSession.MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8))
    (tr : TripleRatchet (List (BitVec 8))) (rs1 rs2 : RatchetState) (ck : ChainKey)
    (mkg : CryptoGames.LibsignalSession.MessageKeyGenerator)
    (spqrOut : CryptoVerification.LibsignalSpqrV1.Recv)
    (salt : Option (List.Vector (BitVec 8) 32))
    (serAddrs : Option (List (BitVec 8)))
    (pt : List (BitVec 8))
    (hself : LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend
      sd recipientName senderName = false)
    (htr : pops.trExtract sd false = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hdh : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck))
    (hcmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType rs1 = (.ok mkg, rs2))
    (hspqr : CryptoVerification.LibsignalSpqrV1.recv (CryptoVerification.LibsignalSpqrV1.spqrDeps F K)
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hser : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
      senderName senderDev32 recipientName recipientDev32 = serAddrs)
    (hvm : pops.verifyMacEval = SignalMessage.verifyMacWithAddresses)
    (hmac : sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).macKey =
      true)
    (hdec : aesCbcDecrypt aes256Dec
      (CryptoVerification.LibsignalAesCbc.bytesToKey
        (keyToBytes32 (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F
          (.seed mkg) salt).cipherKey))
      (CryptoGames.CBC.bytesToBlock
        (CryptoGames.CBC.blockToBytesLE
          (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F
            (.seed mkg) salt).iv))
      sm.ciphertext = some pt)
    (happly : LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto
      { tr with ratchet := rs2, pqrState := spqrOut.state } (pops.trSessionAfter sd) =
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto
      { tr with ratchet := rs2, pqrState := spqrOut.state } sd)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32
      recipientName recipientDev32 tape =
      .ok (pt,
        { LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto
            { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
          pendingPreKey := none
          pendingKyberPreKey := none }) := by
  unfold evalTryDecryptWithState
  rw [hself]; dsimp only
  rw [htr]; dsimp only
  rw [hfind]; dsimp only
  rw [hdh]; dsimp only
  simp only [hcmk]
  rw [hspqr]; dsimp only
  rw [hsalt]; dsimp only
  rw [hser, hvm, hmac, hcommit]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec, happly]

private theorem trExtract_with_pqr (sd : ProtoSessionData) (pqr : List (BitVec 8)) (selfS : Bool) :
    LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract
      { sd with pqRatchetState := pqr } selfS =
      (LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd selfS).map
        fun tr => { tr with pqrState := pqr } := by
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract
  dsimp only
  split
  · cases LibsignalBinary.Proofs.Protocol.TripleRatchet10a.protoOptSenderChainDecode sd.senderChain
    · rfl
    · cases LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey sd.localIdentityPublic
      · rfl
      · cases LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode sd.remoteIdentityPublic with
        | error _ => rfl
        | ok opt => cases opt <;> rfl
  · rfl

private theorem evalIsSelfSend_with_pqr (sd : ProtoSessionData) (pqr lN rN : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend
      { sd with pqRatchetState := pqr } lN rN =
    LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend sd lN rN := rfl

private theorem natBug17_sessionTargetReady_of_clean
    (sdClean sd sdAfter : ProtoSessionData) (pqr : List (BitVec 8)) (pqrKey : BitVec 256)
    (pm : PreKeySignalMessage) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (tape : List (BitVec 8))
    (hdiff : sd = { sdClean with pqRatchetState := pqr })
    (hpqr_eq : pqr = natBug17SpqrInitB2A false (keyToBytes32 pqrKey))
    (hpqr_len : pqr.length ≤ 2000)
    (hpq_empty : pm.message.pqRatchet = [])
    (hsd_bnd : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sd)
    (hsdAfter_bnd : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sdAfter)
    (htry_ok : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K natBug17ProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (natBug17Plaintext, sdAfter))
    (hrc_empty : ∀ selfS tr, natBug17ProtocolOps.trExtract sd selfS = .ok tr →
      tr.ratchet.receiverChains = [])
    (hclean : SessionTargetReady realCrypto.F realPqxdhPrims.K cliProtocolOps
      sdClean pm rName rDev lName lDev tape) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K natBug17ProtocolOps
      sd pm rName rDev lName lDev tape := by
  obtain ⟨_, hc_rc5, _, _, hc_td, _, hc_set, _, _⟩ := hclean
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hc_td
  have htr_same : ∀ selfS tr, natBug17ProtocolOps.trExtract sd selfS = .ok tr →
      ∃ trC, cliProtocolOps.trExtract sdClean selfS = .ok trC ∧
        tr.ratchet = trC.ratchet ∧ tr.pqrState = pqr := by
    intro selfS tr htr
    change LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd selfS = .ok tr at htr
    rw [hdiff, trExtract_with_pqr] at htr
    cases hc : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sdClean selfS with
    | error e => rw [hc] at htr; cases htr
    | ok trC =>
      rw [hc] at htr; dsimp only [Except.map] at htr
      injection htr with htr_eq; subst htr_eq
      exact ⟨trC, hc, rfl, rfl⟩
  have hdh_congr : ∀ r rs1 ck,
      LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep natBug17ProtocolOps r
        pm.message.senderRatchetKey tape = some (rs1, ck) →
      LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep cliProtocolOps r
        pm.message.senderRatchetKey tape = some (rs1, ck) :=
    fun r rs1 ck h => by
      rwa [evalDhRatchetStep_congr (p1 := natBug17ProtocolOps) (p2 := cliProtocolOps) rfl rfl] at h
  refine ⟨hsd_bnd.1, by rw [hdiff]; exact hc_rc5, hsd_bnd.2.1, hsd_bnd.2.2.1,
    ?_, trivial, hc_set,
    (fun selfS tr htr rc hrc => by rw [hrc_empty selfS tr htr] at hrc; cases hrc),
    (fun pt sd'' hev => by
      rw [htry_ok] at hev; injection hev with hev
      rcases Prod.mk.inj hev with ⟨_, rfl⟩
      exact ⟨hsdAfter_bnd.1, hsdAfter_bnd.2.2.2.2.2.2.2.2.1,
        fun ch hch => by
          have h := hsdAfter_bnd.2.2.2.2.2.2.2.2.2.1 ch hch
          exact ⟨h.2.2.2.1, fun mk hmk => by
            have hm := h.2.2.2.2 mk hmk
            exact ⟨by rw [hm.1]; decide, by rw [hm.2.1]; decide,
              by rw [hm.2.2.1]; decide, hm.2.2.2⟩⟩,
        fun ch hch => by
          have h := hsdAfter_bnd.2.2.2.2.2.2.2.2.2.2.1 ch hch
          exact ⟨by rw [h.2.2.2]; decide, fun mk hmk => by rw [h.2.2.2] at hmk; cases hmk⟩⟩)⟩
  refine ⟨by rw [hdiff]; exact t1, by rw [hdiff]; exact t2, t3, t4, t5, t6, t7,
    t8, t9, fun selfS tr htr => ?_⟩
  obtain ⟨trC, htrC, hrat_eq, hpqr_eq'⟩ := htr_same selfS tr htr
  obtain ⟨u1, u2, u3, u4, _, _, u7, u8, u9, _, u11, u12, u13, u14, u15⟩ := t10 selfS trC htrC
  have hself_eq : LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend sd lName rName =
      LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend sdClean lName rName := by
    rw [hdiff]; exact evalIsSelfSend_with_pqr sdClean pqr lName rName
  refine ⟨by rw [hdiff]; exact u1, hrat_eq ▸ u2,
    fun hs => hrat_eq ▸ u3 (hs.trans hself_eq),
    fun rs1 ck h => u4 rs1 ck (hrat_eq ▸ hdh_congr _ rs1 ck h),
    by rw [hpqr_eq']; omega, trivial,
    hrat_eq ▸ u7, hrat_eq ▸ u8, hrat_eq ▸ u9,
    Or.inr ⟨hpq_empty, pqrKey, hpqr_eq'.trans hpqr_eq⟩,
    u11, u12, u13, hrat_eq ▸ u14,
    fun hfind rs1 ck mt hdh =>
      u15 (hrat_eq ▸ hfind) rs1 ck mt (hrat_eq ▸ hdh_congr _ rs1 ck hdh)⟩

/-- Headline image-free witness theorem for `Natural/Bug17`: `natBug17Hops` satisfies `cliExecPre`
on `natBug17RecvInp` and accepts the V0-downgraded message (exit code `0`), strictly differing from
clean `pqRecvPrekeyModel` (exit code `1`). -/
theorem natBug17_recv_exec :
    let fs0 := initFsState (cliProcessInputs natBug17RecvInp)
    let cmd := Cmd.recv (partyAddress .A)
    cliExecPre (cliRunDom natBug17Hops) (cliRunEval natBug17Hops) cmd fs0.tree
      (keyToBytes32 natBug17Rc) (wirePrekey :: natBug17Msg.bytes) ∧
    cliExecEval (cliRunEval natBug17Hops) cmd fs0
      (keyToBytes32 natBug17Rc) (wirePrekey :: natBug17Msg.bytes) ≠
      pqxdhExpectedOutcome realPEParams natBug17RecvInp
        (pqRecvPrekeyModel synX realPEParams synStB0 natBug17Msg natBug17Rc) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) synStB0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStB0_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  have hcap := natBug17Msg_bytes_le_cap
  have hinner_lt64 : natBug17Msg.inner.length < 2 ^ 64 := by
    have := natBug17Msg_inner_lt; omega
  obtain ⟨pm, hparse, hpk, hpm_msg, _⟩ :=
    (pksmParse_canonical_bytes natBug17Msg hinner_lt64).2 natBug17Sm natBug17Sm_tryFrom
  obtain ⟨hpm_ver, hpm_reg, hpm_opk, hpm_spk, hpm_kpk, hpm_bk, hpm_ik, _⟩ :=
    LibsignalBinary.Proofs.Cli.MainBridge8.pkToE?_inv hpk
  set rName := bytesOfString (partyAddress .A).name
  set rDev := BitVec.ofNat 8 (partyAddress .A).device
  set lName := bytesOfString (partyAddress .B).name
  set lDev := BitVec.ofNat 8 (partyAddress .B).device
  have hfs0_eq : fs0 = initFsState (cliProcessInputs
      (pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) synStB0
        (wirePrekey :: natBug17Msg.bytes) natBug17Rc)) := by
    dsimp only [fs0, natBug17RecvInp]; rw [← pqRecvInputsFor_partyAddress]
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStB0)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 natBug17Rc)
    (stdin := wirePrekey :: natBug17Msg.bytes) hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 natBug17Rc)
    (stdin := wirePrekey :: natBug17Msg.bytes) (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 natBug17Rc)
    (stdin := wirePrekey :: natBug17Msg.bytes) (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 natBug17Rc)
    (stdin := wirePrekey :: natBug17Msg.bytes) (by intro _ h; cases h) (by intro _ h; cases h)
  rw [show pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) synStB0
      (wirePrekey :: natBug17Msg.bytes) natBug17Rc =
      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) synStB0 cmd [] (keyToBytes32 natBug17Rc)
        (wirePrekey :: natBug17Msg.bytes) from rfl] at hfs0_eq
  dsimp only at hdvr hspk_b hload hstores
  rw [← hfs0_eq] at hdvr hspk_b hload hstores
  dsimp only [synStB0, addrOfParty, CryptoGames.Party.other, Option.map] at hdvr hspk_b hload hstores
  -- Compute `bobSd` produced by `natBug17ProtocolOps.bobEval`
  have hdk_len := pqxdhDeriveKeys_lengths realCrypto.F synSecretsCleanLit
  have hpqr_rt : keyToBytes32 (bytesToKey32 natBug17Dk.2.2) = natBug17Dk.2.2 :=
    keyToBytes32_bytesToKey32 hdk_len.2.2
  set pqrBytes : List (BitVec 8) := natBug17SpqrInitB2A false natBug17Dk.2.2
  have hpqrBytes_eq : pqrBytes =
      natBug17SpqrInitB2A false (keyToBytes32 (bytesToKey32 natBug17Dk.2.2)) := by
    dsimp only [pqrBytes]; rw [hpqr_rt]
  have hpqrBytes_len : pqrBytes.length ≤ 2000 := by
    rw [hpqrBytes_eq]; exact natBug17SpqrInitB2A_length_le _
  set st0Nat17 : SessionState (List (BitVec 8)) :=
    { initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
        ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
        (keyPairOf realCrypto synSpkPriv)
        (bytesToKey32 natBug17Dk.1) natBug17Dk.2.1.key (bytesToKey32 natBug17Dk.2.2) with
      pqRatchetState := pqrBytes }
  set bobSd := ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras synMeB natBug17Msg)
    ⟨.B, st0Nat17, 1, [1]⟩)
  have hbob_eq :
      natBug17ProtocolOps.bobEval
        ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
        (keyPairOf realCrypto synMeB.idPriv).privateKey
        (keyPairOf realCrypto synSpkPriv)
        pm.identityKey pm.baseKey
        synKyberPkVec.toList synKyberSkVec.toList
        (8#8 :: synKyberCt0Vec.toList) none false (keyPairOf realCrypto synSpkPriv) =
      .ok { bobSd with remoteRegistrationId := 0#32, localRegistrationId := 0#32 } := by
    have hpm_ik' : pm.identityKey = ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ := by
      rw [hpm_ik]; rfl
    have hpm_bk' : pm.baseKey = (keyPairOf realCrypto synEkAPriv).publicKey := by
      rw [hpm_bk]; rfl
    rw [hpm_ik', hpm_bk']
    dsimp only [natBug17ProtocolOps, pqxdhBobEval, LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval]
    have hdh1' : (x25519Ref (keyPairOf realCrypto synSpkPriv).privateKey.bytes
        (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes).toList = synDh1Lit := by
      dsimp only [keyPairOf]
      change (x25519Ref (clampScalar synSpkPriv)
        (x25519PubFromSecretRef (clampScalar synMeA.idPriv))).toList = synDh1Lit
      rw [hclamp_spk, hclamp_idA]; exact synDh1_rev_eq
    have hdh2' : (x25519Ref (keyPairOf realCrypto synMeB.idPriv).privateKey.bytes
        (keyPairOf realCrypto synEkAPriv).publicKey.bytes).toList = synDh2Lit := by
      dsimp only [keyPairOf]
      change (x25519Ref (clampScalar synMeB.idPriv)
        (x25519PubFromSecretRef (clampScalar synEkAPriv))).toList = synDh2Lit
      rw [hclamp_idB, hclamp_ek]; exact synDh2_rev_eq
    have hdh3' : (x25519Ref (keyPairOf realCrypto synSpkPriv).privateKey.bytes
        (keyPairOf realCrypto synEkAPriv).publicKey.bytes).toList = synDh3Lit := by
      dsimp only [keyPairOf]
      change (x25519Ref (clampScalar synSpkPriv)
        (x25519PubFromSecretRef (clampScalar synEkAPriv))).toList = synDh3Lit
      rw [hclamp_spk, hclamp_ek]; exact synDh3_rev_eq
    have hdec_kyb : CryptoGames.MLKEM.kyber1024Decaps synKyberSkVec.toList synKyberCt0Vec.toList =
        synKyberSs0Vec.toList :=
      congrArg List.Vector.toList synKyber_decaps_eq
    have hct_len : (8#8 :: synKyberCt0Vec.toList).length = 1569 := by
      simp [synKyberCt0Vec.toList_length]
    rw [synEkAPub_canonical, hdh1', hdh2', hdh3']
    simp only [Bool.not_true, synDh1_ne_zero, synDh2_ne_zero, synDh3_ne_zero, Bool.false_eq_true,
      ↓reduceIte, hct_len, show ((8#8 : BitVec 8) != 8#8) = false from rfl,
      show (1569 != 1569) = false from rfl, hdec_kyb, List.append_nil]
    rw [show List.replicate 32 0xff#8 ++ synDh1Lit ++ synDh2Lit ++ synDh3Lit ++
        synKyberSs0Vec.toList = synSecretsCleanLit from rfl,
      show pqxdhDeriveKeys realCrypto.F synSecretsCleanLit = natBug17Dk from rfl]
    congr 1
    unfold protoSessionNew bobSd ProtoSessionData.ofSession pqSessionOf st0Nat17
      initializeRecipientSession SessionState.new SessionState.setSenderChain
      ProtoChainData.ofSenderChain ProtoChainKeyData.ofChainKey currentVersion
    simp only [Option.map_some, Option.getD_some, List.map_nil]
    rw [show natBug17Dk.2.1.index = 0#32 from hdk_len.2.1,
      keyToBytes32_bytesToKey32 (show natBug17Dk.1.length = 32 from hdk_len.1)]
    rfl
  have hspk_get : evalGetSignedPreKey fs0.entries [] 1#32 = some
      { id := 1#32
        publicKey := CryptoVerification.E2E.djbKey (keyPairOf realCrypto synSpkPriv).publicKey.bytes
        privateKey := synSpkPriv.toList
        signature := CommonWitness.synSpkSig.toList
        timestamp := 0#64 } := by
    have h := hstores.2.2.2.2.1 1#32
    rw [show realPEParams.C = realCrypto from rfl] at h
    simpa [List.lookup] using h
  have hkpk_get : evalGetKyberPreKey fs0.entries [] [] 1#32 = some
      { id := 1#32
        publicKey := CryptoVerification.E2E.kyberKey synKyberPkVec
        privateKey := 8#8 :: synKyberSkVec.toList
        signature := CommonWitness.synKlrSig.toList
        timestamp := 0#64 } := by
    have h := hstores.2.2.2.2.2.2 1#32
    simpa [List.lookup] using h
  have hspk_dec : curveKeyPairDecode
      (CryptoVerification.E2E.djbKey (keyPairOf realCrypto synSpkPriv).publicKey.bytes)
      synSpkPriv.toList = .ok (keyPairOf realCrypto synSpkPriv) := by
    unfold curveKeyPairDecode
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]
    simp only [List.Vector.toList_length, ↓reduceDIte]
    apply congrArg Except.ok
    have hpriv : (⟨⟨VerifiedLibraries.Common.clampScalarBytes synSpkPriv.toList,
        by simp [VerifiedLibraries.Common.clampScalarBytes]⟩⟩ :
        CryptoGames.LibsignalSession.PrivateKey) =
        (keyPairOf realCrypto synSpkPriv).privateKey := by
      dsimp only [keyPairOf]; rw [hclamp_spk]
      exact congrArg CryptoGames.LibsignalSession.PrivateKey.mk (Subtype.ext hcb_spk)
    rcases hkp : keyPairOf realCrypto synSpkPriv with ⟨⟨pub⟩, priv⟩
    rw [hkp] at hpriv
    exact congrArg (KeyPair.mk ⟨pub⟩) hpriv
  -- Evaluate `handshakeProcessPrekeyEval`
  have hproc : handshakeProcessPrekeyEval natBug17ProtocolOps fs0.entries pm rName lName
      [] [] [] [] [] [] none = some ([], bobSd, some (1#32, 1#32), none) := by
    have hkpk_dec : kemKeyPairOpt (CryptoVerification.E2E.kyberKey synKyberPkVec)
        (8#8 :: synKyberSkVec.toList) =
        some (synKyberPkVec.toList, synKyberSkVec.toList) := by
      unfold kemKeyPairOpt CryptoVerification.E2E.kyberKey
      simp [synKyberPkVec.toList_length, synKyberSkVec.toList_length]
    have hself_f : isSameAccountBool ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
        lName pm.identityKey rName = false :=
      isSameAccountBool_validPair hpair .B ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
        pm.identityKey
    have hpm_kpk' : pm.kyberPayload = some ⟨1#32, 8#8 :: synKyberCt0Vec.toList⟩ := hpm_kpk
    unfold handshakeProcessPrekeyEval
    rw [hstores.2.2.2.1]; dsimp only
    rw [show natBug17ProtocolOps.promoteMatch = cliProtocolOps.promoteMatch from rfl,
      hlaws.promoteMatch_none, hpm_ver]
    simp only [show ((4#8 : BitVec 8) == 3#8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hpm_spk, natBug17Msg, hspk_get, hspk_dec, hpm_kpk', hkpk_get, hkpk_dec, hpm_opk,
      hstores.2.1, show realPEParams.C = realCrypto from rfl, hself_f]
    rw [hbob_eq]; dsimp only
    rw [hstores.2.2.1, show natBug17ProtocolOps.promotePrev = cliProtocolOps.promotePrev from rfl,
      hlaws.promotePrev_nil_none, hpm_reg]
    congr 2
  -- Evaluate `evalTryDecryptWithState` → `.ok (natBug17Plaintext, sdAfter)` via V0 downgrade
  let rs0Nat17 : RatchetState :=
    ⟨st0Nat17.rootKey, st0Nat17.senderChain, st0Nat17.receiverChains,
     st0Nat17.previousCounter, 25000⟩
  let tr0Nat17 : TripleRatchet (List (BitVec 8)) :=
    ⟨rs0Nat17, st0Nat17.pqRatchetState,
     ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩,
     ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩⟩
  have hsc_cl : LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped
      st0Nat17.senderChain := by
    intro sc hsc
    dsimp only [st0Nat17, initializeRecipientSession, SessionState.new,
      SessionState.setSenderChain] at hsc
    injection hsc with hsc; subst hsc
    change VerifiedLibraries.Common.clampScalarBytes
      (keyPairOf realCrypto synSpkPriv).privateKey.bytes.toList =
      (keyPairOf realCrypto synSpkPriv).privateKey.bytes.toList
    dsimp only [keyPairOf]; rw [hclamp_spk]; exact hcb_spk
  have htr_ok : natBug17ProtocolOps.trExtract bobSd false = .ok tr0Nat17 := by
    rw [show natBug17ProtocolOps.trExtract = cliProtocolOps.trExtract from rfl]
    have h := hlaws.trExtract_false (responderRecordExtras synMeB natBug17Msg)
      ⟨.B, st0Nat17, 1, [1]⟩ hsc_cl
    rw [exec_trFromSessionState] at h
    exact h
  have hself_ev : LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend bobSd lName rName =
      false := by
    unfold LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
    have hloc : bobSd.localIdentityPublic =
        CryptoVerification.E2E.djbKey (keyPairOf realCrypto synMeB.idPriv).publicKey.bytes := rfl
    have hrem : bobSd.remoteIdentityPublic =
        CryptoVerification.E2E.djbKey (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes := rfl
    rw [hloc, hrem, LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey,
      LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]
    have hne : (CryptoVerification.E2E.djbKey (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes).isEmpty =
        false := rfl
    rw [hne]; dsimp only [Except.map, Bool.false_eq_true, ↓reduceIte]
    exact isSameAccountBool_validPair hpair .B
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
  have hcc1 : natBug17ProtocolOps.createChainEval (keyToBytes32 rs0Nat17.rootKey)
      natBug17Sm.senderRatchetKey (keyPairOf realCrypto synSpkPriv).privateKey =
      .ok (keyToBytes32 natBug17PA.1, ⟨natBug17PA.2, 0#32⟩) := by
    rw [show natBug17ProtocolOps.createChainEval = cliProtocolOps.createChainEval from rfl,
      hlaws.createChainEval_eq,
      show natBug17Sm.senderRatchetKey = (keyPairOf realCrypto synEkAPriv).publicKey from rfl]
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    dsimp only [realCrypto, rs0Nat17, st0Nat17, initializeRecipientSession,
      SessionState.new, SessionState.setSenderChain, natBug17PA, keyPairOf]
    rw [hclamp_spk, hclamp_spk, hclamp_ek, synDh3_rev_eq]
    have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
    simp only [hne, ↓reduceIte, Except.map]; rfl
  have hrc_len : (keyToBytes32 natBug17Rc).length = 32 := by simp [keyToBytes32]
  have hrc_eq : keyToBytes32 natBug17Rc = synSpkPriv.toList :=
    keyToBytes32_bytesToKey32 synSpkPriv.toList_length
  have h32 : ((keyToBytes32 natBug17Rc).take 32).length = 32 := by simp [hrc_len]
  have hcl_rc : clampScalar ⟨(keyToBytes32 natBug17Rc).take 32, h32⟩ = synSpkPriv := by
    have ht : (⟨(keyToBytes32 natBug17Rc).take 32, h32⟩ : List.Vector (BitVec 8) 32) =
        synSpkPriv := Subtype.ext ((List.take_of_length_le (by omega)).trans hrc_eq)
    rw [ht]; exact hclamp_spk
  have hcc2 : natBug17ProtocolOps.createChainEval (keyToBytes32 natBug17PA.1)
      natBug17Sm.senderRatchetKey ⟨synSpkPriv⟩ =
      .ok (let p := CryptoGames.Ratchet.rootKdf realCrypto.F natBug17PA.1 synDh3Lit
           (keyToBytes32 p.1, ⟨p.2, 0#32⟩)) := by
    rw [show natBug17ProtocolOps.createChainEval = cliProtocolOps.createChainEval from rfl,
      hlaws.createChainEval_eq,
      show natBug17Sm.senderRatchetKey = (keyPairOf realCrypto synEkAPriv).publicKey from rfl]
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    dsimp only [realCrypto, keyPairOf]
    rw [hclamp_spk, hclamp_ek, synDh3_rev_eq]
    have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
    simp only [hne, ↓reduceIte, Except.map]; rfl
  obtain ⟨rs1, hdh_eq, hrs1_rc, hrs1_sc⟩ := evalDhRatchetStep_of natBug17ProtocolOps rs0Nat17
    natBug17Sm.senderRatchetKey (keyToBytes32 natBug17Rc)
    ⟨keyPairOf realCrypto synSpkPriv, ⟨natBug17Dk.2.1.key, 0#32⟩⟩
    (keyToBytes32 natBug17PA.1)
    (keyToBytes32 (CryptoGames.Ratchet.rootKdf realCrypto.F natBug17PA.1 synDh3Lit).1)
    ⟨natBug17PA.2, 0#32⟩
    ⟨(CryptoGames.Ratchet.rootKdf realCrypto.F natBug17PA.1 synDh3Lit).2, 0#32⟩
    synSpkPriv rfl rfl hcc1 h32 hcl_rc hcc2
  let rs2 : RatchetState :=
    { rs1 with receiverChains :=
      [{ senderRatchetKey := natBug17Sm.senderRatchetKey,
         chainKey := some ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F natBug17PA.2
           CryptoGames.Ratchet.chainKeySeed), 1#32⟩,
         messageKeys := [] }] }
  have hcmk : natBug17ProtocolOps.consumeMkEval realCrypto.F natBug17Sm.senderRatchetKey
      ⟨natBug17PA.2, 0#32⟩ natBug17Sm.counter .preKey rs1 =
      (.ok ((ChainKey.mk natBug17PA.2 0#32).messageKeys realCrypto.F), rs2) := by
    rw [show natBug17ProtocolOps.consumeMkEval = cliProtocolOps.consumeMkEval from rfl,
      hlaws.consumeMkEval_eq, show natBug17Sm.counter = 0#32 from rfl]
    exact consumeMessageKey_zero_eq realCrypto.F natBug17Sm.senderRatchetKey natBug17PA.2
      rs1 hrs1_rc
  have hspqr_tr : CryptoVerification.LibsignalSpqrV1.recv
      (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F realPqxdhPrims.K)
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F)
      tr0Nat17.pqrState natBug17Sm.pqRatchet = .ok { state := [], key := none } := by
    change CryptoVerification.LibsignalSpqrV1.recv
      (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F realPqxdhPrims.K)
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F)
      pqrBytes [] = .ok { state := [], key := none }
    rw [hpqrBytes_eq]
    exact natBug17_spqrRecv_v0Downgrade (bytesToKey32 natBug17Dk.2.2)
  have hserAddrs_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse rName (rDev.zeroExtend 32)
      lName (lDev.zeroExtend 32) = natBug17AddrsAB := by
    have h := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_expected_for realPEParams
      (partyAddress .A) (partyAddress .B) hpair .B
    rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress] at h
    exact h
  have hmac_t : natBug17Sm.verifyMacWithAddresses realCrypto.F natBug17AddrsAB
      tr0Nat17.remoteIdentityKey tr0Nat17.localIdentityKey
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
        (.seed ((ChainKey.mk natBug17PA.2 0#32).messageKeys realCrypto.F)) none).macKey = true := by
    change natBug17Sm.verifyMacWithAddresses realCrypto.F natBug17AddrsAB
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ natBug17Mk.macKey = true
    exact verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion natBug17Mk.macKey
      natBug17AddrsAB natBug17AddrsAB (keyPairOf realCrypto synEkAPriv).publicKey 0#32 0#32
      natBug17Ct ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ [] (addrsOk_refl _)
  have hcbc_ok : aesCbcDecrypt aes256Dec
      (CryptoVerification.LibsignalAesCbc.bytesToKey
        (keyToBytes32 (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
          (.seed ((ChainKey.mk natBug17PA.2 0#32).messageKeys realCrypto.F)) none).cipherKey))
      (CryptoGames.CBC.bytesToBlock
        (CryptoGames.CBC.blockToBytesLE
          (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
            (.seed ((ChainKey.mk natBug17PA.2 0#32).messageKeys realCrypto.F)) none).iv))
      natBug17Sm.ciphertext = some natBug17Plaintext := by
    have hkey : CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 natBug17Mk.cipherKey) =
        natBug17Mk.cipherKey :=
      LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32 natBug17Mk.cipherKey
    have hiv : CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE natBug17Mk.iv) =
        natBug17Mk.iv :=
      CryptoGames.CBC.bytesToBlock_blockToBytesLE natBug17Mk.iv
    change aesCbcDecrypt aes256Dec
      (CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 natBug17Mk.cipherKey))
      (CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE natBug17Mk.iv))
      natBug17Ct = some natBug17Plaintext
    rw [hkey, hiv]
    exact aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc natBug17Mk.cipherKey natBug17Mk.iv
      natBug17Plaintext
  set sdAfter : ProtoSessionData :=
    { LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto
        { tr0Nat17 with ratchet := rs2, pqrState := [] } bobSd with
      pendingPreKey := none
      pendingKyberPreKey := none }
  have htry_ok : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K natBug17ProtocolOps
      bobSd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 natBug17Rc) = .ok (natBug17Plaintext, sdAfter) := by
    rw [hpm_msg]
    exact evalTryDecryptWithState_ok_of realCrypto.F realPqxdhPrims.K natBug17ProtocolOps
      bobSd natBug17Sm .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 natBug17Rc) tr0Nat17 rs1 rs2 ⟨natBug17PA.2, 0#32⟩
      ((ChainKey.mk natBug17PA.2 0#32).messageKeys realCrypto.F)
      { state := [], key := none } none natBug17AddrsAB natBug17Plaintext
      hself_ev htr_ok rfl hdh_eq hcmk hspqr_tr rfl hserAddrs_eq rfl hmac_t hcbc_ok
      (hlaws.trSessionAfter_apply _ bobSd)
  -- Prove `sdAfter` bounded (`pqRatchetState = []`, 1 receiver chain, 0 message keys)
  have hrcAfter_eq : sdAfter.receiverChains =
      ([⟨natBug17Sm.senderRatchetKey,
          some ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F natBug17PA.2
            CryptoGames.Ratchet.chainKeySeed), 1#32⟩,
          []⟩] : List CryptoGames.LibsignalSession.ReceiverChain).map
        ProtoChainData.ofReceiverChain := rfl
  have hscAfter_eq : sdAfter.senderChain =
      some (ProtoChainData.ofSenderChain
        { ratchetKey :=
            ⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey synSpkPriv.toList,
                LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.hs_x25519Pubkey_len synSpkPriv.toList⟩⟩,
             ⟨synSpkPriv⟩⟩,
          chainKey := ⟨(CryptoGames.Ratchet.rootKdf realCrypto.F natBug17PA.1 synDh3Lit).2,
            0#32⟩ }) := by
    dsimp only [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, rs2]
    rw [hrs1_sc]; rfl
  have hsdAfter_bnd : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sdAfter := by
    apply LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataBounded_of_parts
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    · simp [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, bobSd,
        ProtoSessionData.ofSession, pqSessionOf, st0Nat17, initializeRecipientSession,
        SessionState.new, SessionState.setSenderChain, IdentityKey.serialize, PublicKey.serialize]
    · simp [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, bobSd,
        ProtoSessionData.ofSession, pqSessionOf, st0Nat17, initializeRecipientSession,
        SessionState.new, SessionState.setSenderChain, IdentityKey.serialize, PublicKey.serialize]
    · simp [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, keyToBytes32]
    · simp [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, bobSd,
        ProtoSessionData.ofSession, pqSessionOf, responderRecordExtras, CryptoVerification.E2E.djbKey]
    · show ([] : List (BitVec 8)).length ≤ 286196; decide
    · intro sc hsc
      rw [hscAfter_eq] at hsc; injection hsc with hsc; subst hsc
      refine ⟨Or.inr (by simp [ProtoChainData.ofSenderChain, PublicKey.serialize,
          LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.hs_x25519Pubkey_len]),
        Or.inr (by simp [ProtoChainData.ofSenderChain]),
        fun ck hck => by
          simp only [ProtoChainData.ofSenderChain, Option.some.injEq] at hck
          subst hck; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
        rfl⟩
    · exact ⟨_, hrcAfter_eq, by decide, fun rc hrc => by
        rw [List.mem_singleton] at hrc; subst hrc
        exact ⟨by decide, fun _ hm => nomatch hm⟩⟩
  -- Build `SessionTargetReady` for `bobSd` on `natBug17ProtocolOps`
  have hbobSd_bnd : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded bobSd := by
    apply LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataBounded_of_parts
    refine ⟨?_, ?_, ?_, ?_, by change pqrBytes.length ≤ 286196; omega, ?_,
      ⟨[], rfl, by decide, nofun⟩, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    · simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0Nat17, initializeRecipientSession,
        SessionState.new, SessionState.setSenderChain, IdentityKey.serialize, PublicKey.serialize]
    · simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0Nat17, initializeRecipientSession,
        SessionState.new, SessionState.setSenderChain, IdentityKey.serialize, PublicKey.serialize]
    · simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0Nat17, initializeRecipientSession,
        SessionState.new, SessionState.setSenderChain, keyToBytes32]
    · simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, responderRecordExtras,
        CryptoVerification.E2E.djbKey]
    · intro sc hsc
      dsimp only [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0Nat17,
        initializeRecipientSession, SessionState.new, SessionState.setSenderChain,
        Option.map] at hsc
      injection hsc with hsc; subst hsc
      refine ⟨Or.inr (by simp [ProtoChainData.ofSenderChain, PublicKey.serialize]),
        Or.inr (by simp [ProtoChainData.ofSenderChain]),
        fun ck hck => by
          simp only [ProtoChainData.ofSenderChain, Option.some.injEq] at hck
          subst hck; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
        rfl⟩
  have hready_nat17 : SessionTargetReady realCrypto.F realPqxdhPrims.K natBug17ProtocolOps
      bobSd pm rName rDev lName lDev (keyToBytes32 natBug17Rc) := by
    let dkB_dr : SignalPqxdh.DRKey :=
      { rootKey := toU8 natBug17Dk.1
        chainKey := toU8 (keyToBytes32 natBug17Dk.2.1.key)
        pqrKey := toU8 natBug17Dk.2.2 }
    have hclean := (LibsignalBinary.Proofs.Cli.MainBridge8.sessionTargetReady_of_bobInit_for
      hlaws hpair (st := synStB0) (k := synKB) (m := natBug17Msg) (dk := dkB_dr) (rc := natBug17Rc)
      hcap hparse).1
    have hof_eq : ofU8 dkB_dr.rootKey = natBug17Dk.1 ∧
        bytesToKey32 (ofU8 dkB_dr.chainKey) = natBug17Dk.2.1.key :=
      ⟨by simp [dkB_dr, ofU8, toU8, List.map_map, Function.comp_def],
       by simp [dkB_dr, ofU8, toU8, List.map_map, Function.comp_def]⟩
    have hbob_diff : bobSd =
        { ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras synStB0.me natBug17Msg)
            ⟨synStB0.party,
             initializeRecipientSession (pqxdhSpqrSession realPEParams)
               ⟨(keyPairOf realCrypto synStB0.me.idPriv).publicKey⟩ ⟨⟨natBug17Msg.idPub⟩⟩
               (keyPairOf realCrypto synKB.spkPriv)
               (bytesToKey32 (ofU8 dkB_dr.rootKey))
               (bytesToKey32 (ofU8 dkB_dr.chainKey))
               (bytesToKey32 (ofU8 dkB_dr.pqrKey)), 1, [1]⟩) with
          pqRatchetState := pqrBytes } := by
      dsimp only [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0Nat17, synStB0,
        initializeRecipientSession, SessionState.new, SessionState.setSenderChain]
      rw [hof_eq.1, hof_eq.2]; rfl
    have hrc_empty : ∀ selfS tr, natBug17ProtocolOps.trExtract bobSd selfS = .ok tr →
        tr.ratchet.receiverChains = [] := fun selfS tr htr => by
      obtain ⟨_, _, hrcs_tr, _⟩ := hlaws.trExtract_ok (responderRecordExtras synMeB natBug17Msg)
        ⟨.B, st0Nat17, 1, [1]⟩ selfS tr htr
      exact hrcs_tr
    exact natBug17_sessionTargetReady_of_clean _ bobSd sdAfter pqrBytes (bytesToKey32 natBug17Dk.2.2)
      pm rName rDev lName lDev (keyToBytes32 natBug17Rc)
      hbob_diff hpqrBytes_eq hpqrBytes_len (by rw [hpm_msg]; rfl)
      hbobSd_bnd hsdAfter_bnd htry_ok hrc_empty hclean
  -- Prove `handshakeDecPrekeyDom`
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K natBug17ProtocolOps
      cliStoresSpqrOps fs0.tree pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 natBug17Rc) := by
    obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have hcap' : natBug17Msg.bytes.length + 1 ≤ stdinCapBytes := by simpa using hcap
    have hp_len (Q : Party) :
        (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
      cases Q <;> decide
    refine ⟨hp_len .A, hp_len .B,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      by omega, by omega, by rw [hser]; omega, by rw [hser]; unfold MAX_MALLOC_REQ; omega,
      by omega, by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
      fun kp hkp => ⟨by have := hkp_lt kp hkp; omega,
        by have := hkp_lt kp hkp; unfold MAX_MALLOC_REQ; omega⟩,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .A)
        (validCliAddress_of_pair hpair .A) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .A)
        (validCliAddress_of_pair hpair .A) [] nofun,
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
        (cmd := cmd) (extra := []) (coins := keyToBytes32 natBug17Rc)
        (stdin := wirePrekey :: natBug17Msg.bytes)
        (by intro _ h; cases h) (by intro _ h; cases h) (by rw [← hfs0_eq]; exact hg) hne,
      (fun _ _ hls => by rw [show fs0.tree.entries = fs0.entries from rfl, hload] at hls; cases hls),
      ?_, Or.inr ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
    · intro curr hcurr
      have hc_none : curr = none := by
        rcases hcurr with ⟨_, rfl⟩ | ⟨_, hls⟩
        · rfl
        · rw [show fs0.tree.entries = fs0.entries from rfl, hload] at hls; cases hls
      subst hc_none
      refine ⟨hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none,
        fun matched prev' curr' hpm' => ?_,
        fun prevFinal sd kyberUsedOpt opkUsedOpt hpr => ?_⟩
      · rw [show natBug17ProtocolOps.promoteMatch = cliProtocolOps.promoteMatch from rfl,
          hlaws.promoteMatch_none] at hpm'
        injection hpm' with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, (fun h => by cases h), fun _ => ⟨hlaws.archiveCurrBounded_none,
          by rw [show natBug17ProtocolOps.promotePrev = cliProtocolOps.promotePrev from rfl,
            hlaws.promotePrev_nil_none]; decide,
          fun bs hbs => by rw [show natBug17ProtocolOps.promotePrev = cliProtocolOps.promotePrev
            from rfl, hlaws.promotePrev_nil_none] at hbs; cases hbs⟩⟩
      · rw [show fs0.tree.entries = fs0.entries from rfl, hproc] at hpr; injection hpr with h'
        rcases Prod.mk.inj h' with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        refine ⟨hready_nat17, fun pt sd'' hev => ?_, Or.inl rfl⟩
        rw [htry_ok] at hev; injection hev with hev
        rcases Prod.mk.inj hev with ⟨_, rfl⟩
        exact hlaws.sessSerBounded_of_bounded [] sdAfter (by simp) nofun hsdAfter_bnd
    · intro kp kpkRec kpkPub kpkSec hkp hget hdec
      have hkp_id : kp.preKeyId = 1#32 := by
        rw [hkp] at hpm_kpk
        exact congrArg CryptoGames.LibsignalSessionApi.KyberPayload.preKeyId
          (Option.some.inj hpm_kpk)
      rw [hkp_id] at hget
      have hget_eq := hstores.2.2.2.2.2.2 1#32
      simp only [List.lookup, beq_self_eq_true] at hget_eq
      rw [show fs0.tree.entries = fs0.entries from rfl, hget_eq] at hget; injection hget with hrec; subst hrec
      unfold kemKeyPairOpt CryptoVerification.E2E.kyberKey at hdec
      simp [synKyberPkVec.toList_length, synKyberSkVec.toList_length] at hdec
      rw [← hdec.2]
      exact synKyberSk_decaps_terminates
  -- Evaluate `handshakeDecPrekeyEval = .ok (...)` & `CommitStoresValid`
  have hmk_eq : CryptoVerification.SignalSession.markKyberUsed synStB0 natBug17Msg =
      some { synStB0 with kyberLastResort :=
        [(1#32, ⟨synKyberPkVec, synKyberSkVec, CommonWitness.synKlrSig, 0#64⟩,
          [(1#32, natBug17Msg.baseKey)])] } := by
    unfold CryptoVerification.SignalSession.markKyberUsed
    simp only [synStB0, natBug17Msg, List.lookup, beq_self_eq_true, List.length_nil,
      Nat.mul_zero, CryptoVerification.SignalSession.fileCapBytes,
      show ¬(0 > 2097152 ∨ (1#32, (keyPairOf realCrypto synEkAPriv).publicKey.bytes) ∈ ([] : List _))
        by simp,
      ↓reduceIte, List.map_cons, List.map_nil, List.nil_append]
  have hmk_cli := evalMarkKyberUsed_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStB0)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 natBug17Rc)
    (stdin := wirePrekey :: natBug17Msg.bytes) hpair hdom
    (by intro _ h; cases h) (by intro _ h; cases h) natBug17Msg (by simp [synStB0, natBug17Msg])
  dsimp only at hmk_cli
  rw [← hfs0_eq, hmk_eq] at hmk_cli
  obtain ⟨hmk_ok, hmk_ch⟩ := hmk_cli
  let serBs : List (BitVec 8) :=
    LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeRecordStructure [] (some sdAfter)
  have hser_eq : cliStoresSpqrOps.sessEnc [] (some sdAfter) = some serBs := rfl
  have hser_len : serBs.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    have hss : LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.sessionStructureEncodedLen sdAfter ≤
        1000 := by
      unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.sessionStructureEncodedLen
      have hu32 (v : BitVec 32) :
          LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.u32Proto3FieldLen v ≤ 11 := by
        unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.u32Proto3FieldLen
        split
        · omega
        · have := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
            (v.zeroExtend 64)).2; omega
      have hb_le (n : Nat) (hn : n ≤ 33) :
          LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.bytesProto3FieldLen n ≤ 45 := by
        unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.bytesProto3FieldLen
        split
        · omega
        · have := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
            (BitVec.ofNat 64 n)).2; omega
      have hch_le (ch : ProtoChainData) (h1 : ch.senderRatchetKey.length ≤ 33)
          (h2 : ch.senderRatchetKeyPrivate.length ≤ 32)
          (h3 : ∀ ck, ch.chainKey = some ck → ck.key.length ≤ 32)
          (h4 : ch.messageKeys = []) :
          LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.protoChainEncodedLen ch ≤ 160 := by
        unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.protoChainEncodedLen
        rw [h4]
        have ha := hb_le ch.senderRatchetKey.length h1
        have hb := hb_le ch.senderRatchetKeyPrivate.length (by omega)
        have hc : LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.optChainKeyFieldLen ch.chainKey ≤ 70 := by
          cases hck : ch.chainKey with
          | none => simp [LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.optChainKeyFieldLen]
          | some ck =>
            have hk := h3 ck hck
            unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.optChainKeyFieldLen
              LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen
              LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.protoChainKeyEncodedLen
            have hu := hu32 ck.index
            have hbk := hb_le ck.key.length (by omega)
            have hv := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
              (BitVec.ofNat 64 (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.u32Proto3FieldLen ck.index +
                LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.bytesProto3FieldLen ck.key.length))).2
            dsimp only; omega
        change _ + _ + _ + 0 ≤ 160; omega
      have hsc_le : LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.optChainFieldLen
          sdAfter.senderChain ≤ 175 := by
        rw [hscAfter_eq]
        unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.optChainFieldLen
          LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen
        set sc0 := ProtoChainData.ofSenderChain
          { ratchetKey :=
              ⟨⟨⟨CryptoGames.RFC7748.x25519Pubkey synSpkPriv.toList,
                  LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.hs_x25519Pubkey_len synSpkPriv.toList⟩⟩,
               ⟨synSpkPriv⟩⟩,
            chainKey := ⟨(CryptoGames.Ratchet.rootKdf realCrypto.F natBug17PA.1 synDh3Lit).2,
              0#32⟩ }
        have hc := hch_le sc0
          (by simp [sc0, ProtoChainData.ofSenderChain, PublicKey.serialize,
            LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.hs_x25519Pubkey_len])
          (by simp [sc0, ProtoChainData.ofSenderChain])
          (fun ck hck => by
            simp only [sc0, ProtoChainData.ofSenderChain, Option.some.injEq] at hck
            subst hck; simp [ProtoChainKeyData.ofChainKey, keyToBytes32])
          rfl
        have hv := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
          (BitVec.ofNat 64 (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.protoChainEncodedLen sc0))).2
        dsimp only; omega
      have hrc_le : LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.protoChainListEncodedLen
          sdAfter.receiverChains ≤ 175 := by
        rw [hrcAfter_eq]
        simp only [List.map_cons, List.map_nil]
        unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.protoChainListEncodedLen
          LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen
        set rc0 := ProtoChainData.ofReceiverChain
          ⟨natBug17Sm.senderRatchetKey,
            some ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F natBug17PA.2
              CryptoGames.Ratchet.chainKeySeed), 1#32⟩,
            []⟩
        have hc := hch_le rc0
          (by simp [rc0, ProtoChainData.ofReceiverChain, PublicKey.serialize])
          (by simp [rc0, ProtoChainData.ofReceiverChain])
          (fun ck hck => by
            simp only [rc0, ProtoChainData.ofReceiverChain, Option.map_some, Option.some.injEq] at hck
            subst hck; simp [ProtoChainKeyData.ofChainKey, keyToBytes32])
          rfl
        have hv := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
          (BitVec.ofNat 64 (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.protoChainEncodedLen rc0))).2
        dsimp only [LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.protoChainListEncodedLen]; omega
      have hppk : LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.optPendingPreKeyFieldLen
          sdAfter.pendingPreKey = 0 := rfl
      have hpkb : LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.optPendingKyberFieldLen
          sdAfter.pendingKyberPreKey = 0 := rfl
      have hpq : LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.bytesProto3FieldLen
          sdAfter.pqRatchetState.length = 0 := rfl
      have hl := hb_le sdAfter.localIdentityPublic.length (by
        simp [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, bobSd,
          ProtoSessionData.ofSession, pqSessionOf, st0Nat17, initializeRecipientSession,
          SessionState.new, SessionState.setSenderChain, IdentityKey.serialize, PublicKey.serialize])
      have hr := hb_le sdAfter.remoteIdentityPublic.length (by
        simp [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, bobSd,
          ProtoSessionData.ofSession, pqSessionOf, st0Nat17, initializeRecipientSession,
          SessionState.new, SessionState.setSenderChain, IdentityKey.serialize, PublicKey.serialize])
      have hk := hb_le sdAfter.rootKey.length (by
        simp [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, keyToBytes32])
      have hb := hb_le sdAfter.aliceBaseKey.length (by
        simp [sdAfter, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto, bobSd,
          ProtoSessionData.ofSession, pqSessionOf, responderRecordExtras,
          CryptoVerification.E2E.djbKey])
      have hv1 := hu32 sdAfter.sessionVersion
      have hv2 := hu32 sdAfter.previousCounter
      have hv3 := hu32 sdAfter.remoteRegistrationId
      have hv4 := hu32 sdAfter.localRegistrationId
      omega
    have hlen := LibsignalBinary.Proofs.Protocol.SessionEncode5a.encodeRecordStructure_length
      [] (some sdAfter)
    dsimp only [LibsignalBinary.Proofs.Protocol.SessionEncode5a.prevBodySum,
      LibsignalBinary.Proofs.Protocol.SessionEncode5a.currSessionFieldLen,
      LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen,
      List.length_nil] at hlen
    have hv := (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.varintLen_bounds
      (BitVec.ofNat 64 (LibsignalBinary.Proofs.Protocol.CodecsEncodedLen.sessionStructureEncodedLen sdAfter))).2
    unfold Arm64.FS_SAFE_MAX_FILESIZE
    change (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeRecordStructure [] (some sdAfter)).length ≤ _
    omega
  have hpm_bk_eq : pm.baseKey = ⟨natBug17Msg.baseKey⟩ := by rw [hpm_bk]
  set markRes := LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed fs0.entries [] []
    1#32 1#32 pm.baseKey
  have hmark_eq : markRes = (true, markRes.2.1, markRes.2.2) := by
    have h1 : markRes.1 = true := by
      dsimp only [markRes]; rw [hpm_bk_eq]; exact hmk_ok
    rcases markRes with ⟨b, a, c⟩; dsimp only at h1; subst h1; rfl
  have hev_pk : handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K natBug17ProtocolOps
      cliStoresSpqrOps fs0.entries pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 natBug17Rc) =
      .ok (natBug17Plaintext, [],
        [(rName, pm.identityKey.publicKey.serialize)],
        markRes.2.1, markRes.2.2, [],
        [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes rName rDev, serBs)]) :=
    handshakeDecPrekeyEval_ok_of realCrypto.F realPqxdhPrims.K natBug17ProtocolOps
      cliStoresSpqrOps fs0.entries pm rName rDev lName lDev (keyToBytes32 natBug17Rc)
      bobSd sdAfter natBug17Plaintext markRes.2.1 markRes.2.2 serBs
      hload hproc rfl (by rw [hpm_msg]; rfl) htry_ok hmark_eq hser_eq
  have hdec_dom_eq : natBug17Hops.decPrekeyDom =
      handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K natBug17ProtocolOps cliStoresSpqrOps :=
    defaultHrmModelOps_decPrekeyDom natBug17ProtocolOps cliStoresSpqrOps natBug17HrmStack
  have hdec_eval_eq : natBug17Hops.decPrekeyEval =
      handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K natBug17ProtocolOps cliStoresSpqrOps :=
    defaultHrmModelOps_decPrekeyEval natBug17ProtocolOps cliStoresSpqrOps natBug17HrmStack
  have hrun_dom : cliRunDom natBug17Hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: natBug17Msg.bytes)) (keyToBytes32 natBug17Rc) :=
    cliRunDom_recvPrekey_of natBug17Hops fs0.tree rName rDev lName lDev natBug17Msg.bytes
      (keyToBytes32 natBug17Rc) pm (hdvr.1 [] nofun) hstores.1 hparse (hdec_dom_eq.symm ▸ hdom_pk)
  have hrun_ok : cliRunEval natBug17Hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: natBug17Msg.bytes)) (keyToBytes32 natBug17Rc) =
      .ok ({ identityOwn := [],
             identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
             kyberOneTime := markRes.2.1,
             kyberLastResort := markRes.2.2,
             oneTime := [],
             sessions := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes rName rDev,
               serBs)] }, natBug17Plaintext) :=
    cliRunEval_recvPrekey_ok natBug17Hops fs0.entries rName rDev lName lDev natBug17Msg.bytes
      (keyToBytes32 natBug17Rc) pm natBug17Plaintext _ _ _ _ _ _ hstores.1 hparse
      (hdec_eval_eq.symm ▸ hev_pk)
  have hcom_valid : LibsignalBinary.Proofs.Cli.MainExecDefs.CommitStoresValid fs0.tree
      { identityOwn := [],
        identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
        kyberOneTime := markRes.2.1,
        kyberLastResort := markRes.2.2,
        oneTime := [],
        sessions := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes rName rDev,
          serBs)] } := by
    have hcv := (commit_prekey_recv_fsView_for (W := realPEParams)
      (aA := partyAddress .A) (aB := partyAddress .B) (st := synStB0)
      (coins := keyToBytes32 natBug17Rc) (stdin := wirePrekey :: natBug17Msg.bytes)
      (m := natBug17Msg) (cOt := markRes.2.1) (cLr := markRes.2.2)
      (idA := pm.identityKey) (x' := responderRecordExtras synMeB natBug17Msg)
      (g' := ⟨.B, st0Nat17, 1, [1]⟩) (serBs := serBs)
      hpair hdom hmk_eq (by rw [← hpm_bk_eq] at hmk_ch; exact hmk_ch)
      (fun _ h => by cases h) hser_len).1
    rw [show addrOfParty (partyAddress .A) (partyAddress .B) synStB0.party.other =
        partyAddress .A from rfl] at hcv
    rw [← hfs0_eq] at hcv
    exact hcv
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom natBug17Hops) (re := cliRunEval natBug17Hops)
    cmd (partyAddress .A) fs0 (keyToBytes32 natBug17Rc) (wirePrekey :: natBug17Msg.bytes)
    (validCliAddress_of_pair hpair .A) rfl
    (by simp [keyToBytes32, LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP])
    (by simpa [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd,
          stdinCapBytes, LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP] using hcap)
    (by simp [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    hrun_dom
    (fun st' out hok => by
      rw [hrun_ok] at hok; injection hok with h'
      rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcom_valid)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_ok]; dsimp -zeta only
  rw [natBug17_clean_model_none]
  unfold pqxdhExpectedOutcome CryptoVerification.SignalSession.observe
  dsimp only [Option.map]
  intro hEq; cases hEq

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug17Witness
