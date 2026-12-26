/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
public import BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk
public import BugInjection.Proofs.Computational.SynPqxdh.Sha256Fast
public import BugInjection.Proofs.Computational.SynPqxdh.Aes256Fast
public import BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs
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
import LibsignalBinary.Proofs.Protocol.Pqxdh1
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.SpqrV1.InitFacts

/-!
# Image-Free Computational Witness for `Synthetic/Bug10` (`synthetic-pqxdh-kem-ss-omitted`)

Constructs a concrete clean pre-key message `synCleanMsg` (using `CommonWitness` keys,
`synKyberCt0Vec`, and `SpqrZeroChunk.synPqMsg0`) received by responder `synStB0`, proving:
1. `synCleanMsg_bug10AcceptPre`: `bug10AcceptPre` holds on `synCleanMsg` (canonical `baseKey`,
   non-zero DH1–DH3, `opk = none`, tagged 1569-byte Kyber ciphertext).
2. `bug10_verifyMac_false`: omitting the KEM shared secret causes `SignalMessage.verifyMacWithAddresses`
   to return `false` on `synCleanMsg` (certified via `Sha256Fast` + `rfl_kernel`).
3. `bug10_clean_model_ok`: clean `pqRecvPrekeyModel` succeeds on `synCleanMsg` (exit code `0`,
   stdout `[0x41#8]`).
4. `bug10_recv_exec`: `cliExecPre` holds for `bug10Hops` (`allowSampleNttExcuse := False`,
   `spqrRecvTerminates` restricted to `(spqrV1Init .b2a _, synPqMsg0)`, `bobEval := bug10BobEval`),
   and `cliExecEval` exits with code `1 ≠ 0` (`pqxdhExpectedOutcome`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness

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
  spqrV1Init spqrV1Init_eq recvKeyToSalt? messageKeyToSalt?
)
open CryptoVerification.E2E (
  Bytes PreKeyMessageFields RecordExtras addrsOk_refl aesCbcDecrypt_aesCbcEncrypt'
  acceptInput keyPairOf modelPrims ofU8 pqxdhSessionParams pqxdhSpqrSession
  recvPrekeyModel recvPrekeyState responderRecordExtras serializedPartyAddresses
  signalMessage_new_firstMsg_length_lt signalWireShort_firstMsg toU8 u8Vec vecU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain cliProcessInputs partyAddress
  pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims
  stdinCapBytes
)
open CryptoGames.LibsignalSM.Proofs.Correctness (tryFrom_new verifyMacWithAddresses_new)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.Pqxdh1 (publicKeyIsCanonicalPure_eq_modelPrims)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhDeriveKeys pqxdhDeriveKeys_eq_modelPrims pqxdhDeriveKeys_lengths
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  evalLoadSession evalPeerIdentity evalGetIdentityKeyPair evalGetLocalRegId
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
  evalLoadSession_pqInputsFor ext_dirValidRead_nil ext_spkFileBounded_nil
  pksmParse_bounds pksmParse_canonical_bytes storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdToCallVal
  concreteHrmModelOps defaultHrmModelOps sessDeserBounded_pqInputsFor
  sessionTargetReady_of_bobInit_for
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps cliSpqrInitB2A)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synMeA synMeB synSpkPriv synEkAPriv synKB synX synStB0 synStB0_in_domain
  synKyberPkVec synKyberSkVec synKyberCt0Vec synKyberSs0Vec
  synKyberSk_decaps_terminates synKyber_decaps_eq
  synIkAPubLit synIkBPubLit synEkAPubLit synIkAPub_eq synIkBPub_eq synEkAPub_eq
  synDh1Lit synDh2Lit synDh3Lit synDh1_rev_eq synDh2_rev_eq synDh3_rev_eq
  synSecretsCleanLit synSecretsBug10Lit
  acceptKeys_of recvPrekeyState_of pqRecvPrekeyModel_of
  defaultHrmModelOps_decPrekeyDom defaultHrmModelOps_decPrekeyEval
  cliRunDom_recvPrekey_of cliRunEval_recvPrekey_err exec_trFromSessionState
  evalDhRatchetStep_of evalDhRatchetStep_congr consumeMessageKey_zero_eq
)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk (
  synPqMsg0 synPqMsg0_length spqrFirstMsgKey spqrFirstMsgKey_length spqrFirstSalt
  spqrRecv_zeroChunk pqxdhSpqr_recv_zeroChunk
)
open BugInjection.Proofs.Computational.SynPqxdh.Sha256Fast (
  hkdfBlocksLoop hkdfFast hkdfFast_eq hmacWithFast hmacWithFast_eq
  withForcedBytes withForcedBytes_eq withForcedBV128 withForcedBV128_eq
  withForcedBV256 withForcedBV256_eq
)
open BugInjection.Proofs.Computational.SynPqxdh.Aes256Fast (aes256EncFast aes256EncFast_eq)
open BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs (
  bug10AcceptPre bug10AcceptEval_of_pre bug10BobEval
)

/-! ## 1. `Bug10` Model Ops & Concrete Pre-Key Witness Message -/

/-- `CliProtocolModelOps` for `Synthetic/Bug10`: replaces `bobEval` with `bug10BobEval`,
disables `SampleNTT` excuses, and restricts `spqrRecvTerminates` to `(spqrV1Init .b2a _, synPqMsg0)`. -/
@[expose] noncomputable def bug10ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    bobPre := bug10AcceptPre
    bobEval := bug10BobEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A
    allowSampleNttExcuse := False
    spqrRecvTerminates := fun stBs msgBs =>
      msgBs = synPqMsg0 ∧ ∃ pqr0, stBs = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0 }

@[expose] noncomputable def bug10HrmStack : Nat :=
  hrmStackMax bug10ProtocolOps cliStoresSpqrOps

@[expose] noncomputable def bug10Hops : CliHrmModelOps :=
  { defaultHrmModelOps bug10ProtocolOps cliStoresSpqrOps bug10HrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False }

private theorem hclamp_idA : clampScalar synMeA.idPriv = synMeA.idPriv := by
  apply List.Vector.eq; rfl_kernel

private theorem hclamp_idB : clampScalar synMeB.idPriv = synMeB.idPriv := by
  apply List.Vector.eq; rfl_kernel

private theorem hclamp_spk : clampScalar synSpkPriv = synSpkPriv := by
  apply List.Vector.eq; rfl_kernel

private theorem hclamp_ek : clampScalar synEkAPriv = synEkAPriv := by
  apply List.Vector.eq; rfl_kernel

private theorem synDh1_ne_zero : (synDh1Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh2_ne_zero : (synDh2Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh3_ne_zero : (synDh3Lit == List.replicate 32 0#8) = false := by rfl_kernel

/-- Clean PQXDH handshake keys derived from `synSecretsCleanLit`. -/
@[expose] def synCleanDk : List (BitVec 8) × ChainKey × List (BitVec 8) :=
  pqxdhDeriveKeys realCrypto.F synSecretsCleanLit

/-- `Bug10` PQXDH handshake keys derived from `synSecretsBug10Lit` (KEM SS omitted). -/
@[expose] def synBug10Dk : List (BitVec 8) × ChainKey × List (BitVec 8) :=
  pqxdhDeriveKeys realCrypto.F synSecretsBug10Lit

/-- Clean Bob receiver chain key after the initial DH ratchet step (`synDh3Lit`). -/
@[expose] def synCleanPA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  CryptoGames.Ratchet.rootKdf realCrypto.F (bytesToKey32 synCleanDk.1) synDh3Lit

/-- `Bug10` Bob receiver chain key after the initial DH ratchet step (`synDh3Lit`). -/
@[expose] def synBug10PA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  CryptoGames.Ratchet.rootKdf realCrypto.F (bytesToKey32 synBug10Dk.1) synDh3Lit

/-- Clean first-message keys (`cipherKey, macKey, iv`). -/
@[expose] def synCleanMk : CryptoGames.LibsignalSession.MessageKeys :=
  ((ChainKey.mk synCleanPA.2 0#32).messageKeys realCrypto.F).generateKeys realCrypto.F
    (spqrFirstSalt realCrypto.F (bytesToKey32 synCleanDk.2.2))

/-- `Bug10` first-message keys (`cipherKey, macKey, iv`). -/
@[expose] def synBug10Mk : CryptoGames.LibsignalSession.MessageKeys :=
  ((ChainKey.mk synBug10PA.2 0#32).messageKeys realCrypto.F).generateKeys realCrypto.F
    (spqrFirstSalt realCrypto.F (bytesToKey32 synBug10Dk.2.2))

/-- Clean 1-byte plaintext (`"A"`). -/
@[expose] def synPlaintext : List (BitVec 8) := [0x41#8]

/-- Clean AES-256-CBC ciphertext for `synPlaintext`. -/
@[expose] def synCleanCt : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E synCleanMk.cipherKey synCleanMk.iv synPlaintext

/-- Serialized party addresses for `A → B`. -/
@[expose] def synAddrsAB : Option (List (BitVec 8)) :=
  serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B

private theorem synAddrsAB_eq :
    synAddrsAB = some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
      (partyAddress .A) (partyAddress .B)) :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .B)

/-- Concrete inner `SignalMessage` authenticated under clean PQXDH + SPQR keys. -/
@[expose] noncomputable def synCleanSm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion synCleanMk.macKey
    synAddrsAB (keyPairOf realCrypto synEkAPriv).publicKey 0#32 0#32 synCleanCt
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ synPqMsg0

/-- Concrete clean `PreKeyMessageFields` targeting `synStB0`. -/
@[expose] noncomputable def synCleanMsg : PreKeyMessageFields :=
  { regId := 1#32
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := synKyberCt0Vec
    baseKey := (keyPairOf realCrypto synEkAPriv).publicKey.bytes
    idPub := (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes
    inner := synCleanSm.serialized }

/-- Responder ratchet coin (`bytesToKey32 synSpkPriv`, so DH ratchet reuses `synDh3Lit`). -/
@[expose] def synRc : BitVec 256 := bytesToKey32 synSpkPriv.toList

/-- Concrete `recv` CLI input for `Synthetic/Bug10`. -/
@[expose] noncomputable def bug10RecvInp : Inputs :=
  pqRecvInputs realPEParams synStB0 (wirePrekey :: synCleanMsg.bytes) synRc

theorem bug10RecvInp_argv : bug10RecvInp.argv = (Cmd.recv (partyAddress .A)).argv := by
  dsimp only [bug10RecvInp, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, synStB0]
  rfl

/-! ## 2. Certified `bug10AcceptPre` & MAC-Rejection Lemmas -/

private theorem synEkAPub_bytes_eq :
    (keyPairOf realCrypto synEkAPriv).publicKey.bytes =
      ⟨synEkAPubLit, by rfl_kernel⟩ := by
  apply List.Vector.eq
  dsimp only [keyPairOf]
  change (x25519PubFromSecretRef (clampScalar synEkAPriv)).toList = synEkAPubLit
  rw [hclamp_ek]; exact synEkAPub_eq

private theorem synIkAPub_bytes_eq :
    (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes =
      ⟨synIkAPubLit, by rfl_kernel⟩ := by
  apply List.Vector.eq
  dsimp only [keyPairOf]
  change (x25519PubFromSecretRef (clampScalar synMeA.idPriv)).toList = synIkAPubLit
  rw [hclamp_idA]; exact synIkAPub_eq

private theorem synIkBPub_bytes_eq :
    (keyPairOf realCrypto synMeB.idPriv).publicKey.bytes =
      ⟨synIkBPubLit, by rfl_kernel⟩ := by
  apply List.Vector.eq
  dsimp only [keyPairOf]
  change (x25519PubFromSecretRef (clampScalar synMeB.idPriv)).toList = synIkBPubLit
  rw [hclamp_idB]; exact synIkBPub_eq

theorem synEkAPub_canonical :
    publicKeyIsCanonicalPure (keyPairOf realCrypto synEkAPriv).publicKey = true := by
  rw [publicKeyIsCanonicalPure_eq_modelPrims synX realPEParams, synEkAPub_bytes_eq]
  dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, SignalPqxdh.isCanonicalRef]
  rfl_kernel

/-- Happy-path `bug10AcceptPre` holds on `synCleanMsg` and `synStB0`'s keys. -/
theorem synCleanMsg_bug10AcceptPre :
    bug10AcceptPre ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
      (keyPairOf realCrypto synMeB.idPriv).privateKey
      (keyPairOf realCrypto synSpkPriv)
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      (keyPairOf realCrypto synEkAPriv).publicKey
      (8#8 :: synKyberCt0Vec.toList) none := by
  refine ⟨synEkAPub_canonical, ?_, ?_, ?_, rfl, synKyberCt0Vec.toList, rfl,
    synKyberCt0Vec.toList_length⟩
  · dsimp only [keyPairOf]
    change ((x25519Ref (clampScalar synSpkPriv)
      (x25519PubFromSecretRef (clampScalar synMeA.idPriv))).toList == List.replicate 32 0#8) = false
    rw [hclamp_spk, hclamp_idA, synDh1_rev_eq]; exact synDh1_ne_zero
  · dsimp only [keyPairOf]
    change ((x25519Ref (clampScalar synMeB.idPriv)
      (x25519PubFromSecretRef (clampScalar synEkAPriv))).toList == List.replicate 32 0#8) = false
    rw [hclamp_idB, hclamp_ek, synDh2_rev_eq]; exact synDh2_ne_zero
  · dsimp only [keyPairOf]
    change ((x25519Ref (clampScalar synSpkPriv)
      (x25519PubFromSecretRef (clampScalar synEkAPriv))).toList == List.replicate 32 0#8) = false
    rw [hclamp_spk, hclamp_ek, synDh3_rev_eq]; exact synDh3_ne_zero

private theorem pqxdhSpqrInit_b2a_eq (k : BitVec 256) :
    (pqxdhSpqrSession realPEParams).init .b2a k =
      spqrV1Init realCrypto.F realPqxdhPrims.K .b2a k := rfl

private def hkdfBytesFast (saltBs ikm info : List (BitVec 8)) (L : Nat) : List (BitVec 8) :=
  withForcedBytes (hmacWithFast saltBs ikm) fun prk =>
    ((hkdfBlocksLoop prk info ((L + 31) / 32) 1 [] []).flatten).take L

private theorem hkdfBytesFast_none (ikm info : List (BitVec 8)) (L : Nat) :
    hkdfBytesFast (List.replicate 32 0#8) ikm info L =
      CryptoGames.HKDF.hkdf realCrypto.F none ikm info L :=
  hkdfFast_eq none ikm info L

private theorem hkdfBytesFast_eq_some (bs ikm info : List (BitVec 8)) (L : Nat)
    (hbs : bs.length = 32) :
    hkdfBytesFast bs ikm info L =
      CryptoGames.HKDF.hkdf realCrypto.F (some ⟨bs, hbs⟩) ikm info L :=
  hkdfFast_eq (some ⟨bs, hbs⟩) ikm info L

private def bug10VerifyMacCheck : Bool :=
  let idA : IdentityKey := ⟨⟨⟨synIkAPubLit, by rfl_kernel⟩⟩⟩
  let idB : IdentityKey := ⟨⟨⟨synIkBPubLit, by rfl_kernel⟩⟩⟩
  let ekA : PublicKey := ⟨⟨synEkAPubLit, by rfl_kernel⟩⟩
  let addrs := some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
    (partyAddress .A) (partyAddress .B))
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) synSecretsCleanLit
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96) fun okm0C =>
  withForcedBytes (hkdfBytesFast (okm0C.take 32) synDh3Lit
      CryptoGames.Ratchet.whisperRatchetInfo 64) fun okmRC =>
  withForcedBytes (hmacWithFast ((okmRC.drop 32).take 32)
      [CryptoGames.Ratchet.messageKeySeed]) fun mkgSeedC =>
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) ((okm0C.drop 64).take 32)
      CryptoVerification.LibsignalSpqrV1.chainStartInfo 96) fun genr8r0C =>
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) ((genr8r0C.drop 32).take 32)
      (CryptoGames.HMAC.toBEBytes 4 1#32 ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64)
    fun gNextC =>
  withForcedBytes (hkdfBytesFast ((gNextC.drop 32).take 32) mkgSeedC
      CryptoGames.HKDF.whisperMessageKeys 80) fun okmC =>
  withForcedBV256 (bytesToKey32 (okmC.take 32)) fun ckC =>
  withForcedBV128 (CryptoGames.CBC.bytesToBlock ((okmC.drop 64).take 16)) fun ivC =>
  withForcedBytes ((okmC.drop 32).take 32) fun macKeyC =>
  withForcedBytes (aesCbcEncrypt aes256EncFast ckC ivC synPlaintext) fun ctC =>
  withForcedBytes (CryptoGames.LibsignalSession.serializeContent protoSignalCodec currentVersion
      ekA 0#32 0#32 ctC synPqMsg0 addrs) fun content =>
  withForcedBytes ((CryptoGames.LibsignalSession.macIds idA idB).toList ++ content) fun macInp =>
  withForcedBytes ((hmacWithFast macKeyC macInp).take 8) fun macC =>
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) synSecretsBug10Lit
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96) fun okm0B =>
  withForcedBytes (hkdfBytesFast (okm0B.take 32) synDh3Lit
      CryptoGames.Ratchet.whisperRatchetInfo 64) fun okmRB =>
  withForcedBytes (hmacWithFast ((okmRB.drop 32).take 32)
      [CryptoGames.Ratchet.messageKeySeed]) fun mkgSeedB =>
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) ((okm0B.drop 64).take 32)
      CryptoVerification.LibsignalSpqrV1.chainStartInfo 96) fun genr8r0B =>
  withForcedBytes (hkdfBytesFast (List.replicate 32 0#8) ((genr8r0B.drop 32).take 32)
      (CryptoGames.HMAC.toBEBytes 4 1#32 ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64)
    fun gNextB =>
  withForcedBytes (hkdfBytesFast ((gNextB.drop 32).take 32) mkgSeedB
      CryptoGames.HKDF.whisperMessageKeys 80) fun okmB =>
  withForcedBytes ((okmB.drop 32).take 32) fun macKeyB =>
  ((hmacWithFast macKeyB macInp).take 8) == macC

private theorem bug10_verifyMac_fast_false : bug10VerifyMacCheck = false := by
  rfl_kernel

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
      | cons _ tl ih => simp [CryptoGames.HMAC.toBEBytes, ih]; omega
    rw [hmap]; exact congrArg (4 * ·) (List.Vector.toList_length _)
  simp [hfull]

private theorem bug10VerifyMacCheck_eq :
    bug10VerifyMacCheck =
      let idA : IdentityKey := ⟨⟨⟨synIkAPubLit, by rfl_kernel⟩⟩⟩
      let idB : IdentityKey := ⟨⟨⟨synIkBPubLit, by rfl_kernel⟩⟩⟩
      let ekA : PublicKey := ⟨⟨synEkAPubLit, by rfl_kernel⟩⟩
      let addrs := some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
        (partyAddress .A) (partyAddress .B))
      let content := CryptoGames.LibsignalSession.serializeContent protoSignalCodec currentVersion
        ekA 0#32 0#32 synCleanCt synPqMsg0 addrs
      (CryptoGames.LibsignalSession.computeMac realCrypto.F idA idB synBug10Mk.macKey content ==
        CryptoGames.LibsignalSession.computeMac realCrypto.F idA idB synCleanMk.macKey content) := by
  unfold bug10VerifyMacCheck
  simp only [withForcedBytes_eq, withForcedBV256_eq, withForcedBV128_eq]
  rw [hkdfBytesFast_none synSecretsCleanLit LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96,
      hkdfBytesFast_none synSecretsBug10Lit LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96]
  have hokm0C_len : (CryptoGames.HKDF.hkdf realCrypto.F none synSecretsCleanLit
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).length = 96 :=
    LibsignalBinary.Proofs.Protocol.Pqxdh1a.hkdfExpand_96_length _ _ _
  have hokm0B_len : (CryptoGames.HKDF.hkdf realCrypto.F none synSecretsBug10Lit
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).length = 96 :=
    LibsignalBinary.Proofs.Protocol.Pqxdh1a.hkdfExpand_96_length _ _ _
  have hdk1C_len : ((CryptoGames.HKDF.hkdf realCrypto.F none synSecretsCleanLit
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).take 32).length = 32 := by
    simp [hokm0C_len]
  have hdk3C_len : (((CryptoGames.HKDF.hkdf realCrypto.F none synSecretsCleanLit
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).drop 64).take 32).length = 32 := by
    simp [hokm0C_len]
  have hdk1B_len : ((CryptoGames.HKDF.hkdf realCrypto.F none synSecretsBug10Lit
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).take 32).length = 32 := by
    simp [hokm0B_len]
  have hdk3B_len : (((CryptoGames.HKDF.hkdf realCrypto.F none synSecretsBug10Lit
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).drop 64).take 32).length = 32 := by
    simp [hokm0B_len]
  rw [show (CryptoGames.HKDF.hkdf realCrypto.F none synSecretsCleanLit
        LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).take 32 =
        keyToBytes32 (bytesToKey32 synCleanDk.1) from (keyToBytes32_bytesToKey32 hdk1C_len).symm,
      show (CryptoGames.HKDF.hkdf realCrypto.F none synSecretsBug10Lit
        LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).take 32 =
        keyToBytes32 (bytesToKey32 synBug10Dk.1) from (keyToBytes32_bytesToKey32 hdk1B_len).symm,
      hkdfBytesFast_eq_some (keyToBytes32 (bytesToKey32 synCleanDk.1)) _ _ _ (by simp [keyToBytes32]),
      hkdfBytesFast_eq_some (keyToBytes32 (bytesToKey32 synBug10Dk.1)) _ _ _ (by simp [keyToBytes32])]
  have hckRC_len : (((CryptoGames.HKDF.hkdf realCrypto.F
      (CryptoGames.Ratchet.rootSalt (bytesToKey32 synCleanDk.1))
      synDh3Lit CryptoGames.Ratchet.whisperRatchetInfo 64).drop 32).take 32).length = 32 := by
    simp [CryptoGames.HKDF.hkdf]
  have hckRB_len : (((CryptoGames.HKDF.hkdf realCrypto.F
      (CryptoGames.Ratchet.rootSalt (bytesToKey32 synBug10Dk.1))
      synDh3Lit CryptoGames.Ratchet.whisperRatchetInfo 64).drop 32).take 32).length = 32 := by
    simp [CryptoGames.HKDF.hkdf]
  rw [show ((CryptoGames.HKDF.hkdf realCrypto.F (some ⟨keyToBytes32 (bytesToKey32 synCleanDk.1),
        by simp [keyToBytes32]⟩) synDh3Lit CryptoGames.Ratchet.whisperRatchetInfo 64).drop 32).take 32 =
        keyToBytes32 synCleanPA.2 from (keyToBytes32_bytesToKey32 hckRC_len).symm,
      show ((CryptoGames.HKDF.hkdf realCrypto.F (some ⟨keyToBytes32 (bytesToKey32 synBug10Dk.1),
        by simp [keyToBytes32]⟩) synDh3Lit CryptoGames.Ratchet.whisperRatchetInfo 64).drop 32).take 32 =
        keyToBytes32 synBug10PA.2 from (keyToBytes32_bytesToKey32 hckRB_len).symm,
      show ((CryptoGames.HKDF.hkdf realCrypto.F none synSecretsCleanLit
        LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).drop 64).take 32 =
        keyToBytes32 (bytesToKey32 synCleanDk.2.2) from (keyToBytes32_bytesToKey32 hdk3C_len).symm,
      show ((CryptoGames.HKDF.hkdf realCrypto.F none synSecretsBug10Lit
        LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).drop 64).take 32 =
        keyToBytes32 (bytesToKey32 synBug10Dk.2.2) from (keyToBytes32_bytesToKey32 hdk3B_len).symm,
      hmacWithFast_eq, hmacWithFast_eq, hkdfBytesFast_none, hkdfBytesFast_none,
      hkdfBytesFast_none, hkdfBytesFast_none]
  have hspqrC : ((CryptoGames.HKDF.hkdf realCrypto.F none
      (((CryptoGames.HKDF.hkdf realCrypto.F none (keyToBytes32 (bytesToKey32 synCleanDk.2.2))
        CryptoVerification.LibsignalSpqrV1.chainStartInfo 96).drop 32).take 32)
      (CryptoGames.HMAC.toBEBytes 4 1#32 ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64).drop 32).take 32 =
      spqrFirstMsgKey realCrypto.F (bytesToKey32 synCleanDk.2.2) := rfl
  have hspqrB : ((CryptoGames.HKDF.hkdf realCrypto.F none
      (((CryptoGames.HKDF.hkdf realCrypto.F none (keyToBytes32 (bytesToKey32 synBug10Dk.2.2))
        CryptoVerification.LibsignalSpqrV1.chainStartInfo 96).drop 32).take 32)
      (CryptoGames.HMAC.toBEBytes 4 1#32 ++ CryptoVerification.LibsignalSpqrV1.chainNextInfo) 64).drop 32).take 32 =
      spqrFirstMsgKey realCrypto.F (bytesToKey32 synBug10Dk.2.2) := rfl
  rw [hspqrC, hspqrB,
      hkdfBytesFast_eq_some (spqrFirstMsgKey realCrypto.F (bytesToKey32 synCleanDk.2.2)) _ _ _
        (spqrFirstMsgKey_length realCrypto.F _),
      hkdfBytesFast_eq_some (spqrFirstMsgKey realCrypto.F (bytesToKey32 synBug10Dk.2.2)) _ _ _
        (spqrFirstMsgKey_length realCrypto.F _),
      aes256EncFast_eq]
  have hmkC_len : (((CryptoGames.HKDF.hkdf realCrypto.F
      (spqrFirstSalt realCrypto.F (bytesToKey32 synCleanDk.2.2))
      ((ChainKey.mk synCleanPA.2 0#32).messageKeys realCrypto.F).seed
      CryptoGames.HKDF.whisperMessageKeys 80).drop 32).take 32).length = 32 := by
    simp [CryptoGames.HKDF.hkdf]
  have hmkB_len : (((CryptoGames.HKDF.hkdf realCrypto.F
      (spqrFirstSalt realCrypto.F (bytesToKey32 synBug10Dk.2.2))
      ((ChainKey.mk synBug10PA.2 0#32).messageKeys realCrypto.F).seed
      CryptoGames.HKDF.whisperMessageKeys 80).drop 32).take 32).length = 32 := by
    simp [CryptoGames.HKDF.hkdf]
  rw [hmacWithFast_eq, hmacWithFast_eq,
      show ((CryptoGames.HKDF.hkdf realCrypto.F
        (some ⟨spqrFirstMsgKey realCrypto.F (bytesToKey32 synCleanDk.2.2),
          spqrFirstMsgKey_length realCrypto.F _⟩)
        (CryptoGames.HMAC.hmacWith realCrypto.F (keyToBytes32 synCleanPA.2)
          [CryptoGames.Ratchet.messageKeySeed])
        CryptoGames.HKDF.whisperMessageKeys 80).drop 32).take 32 =
        keyToBytes32 synCleanMk.macKey from (keyToBytes32_bytesToKey32 hmkC_len).symm,
      show ((CryptoGames.HKDF.hkdf realCrypto.F
        (some ⟨spqrFirstMsgKey realCrypto.F (bytesToKey32 synBug10Dk.2.2),
          spqrFirstMsgKey_length realCrypto.F _⟩)
        (CryptoGames.HMAC.hmacWith realCrypto.F (keyToBytes32 synBug10PA.2)
          [CryptoGames.Ratchet.messageKeySeed])
        CryptoGames.HKDF.whisperMessageKeys 80).drop 32).take 32 =
        keyToBytes32 synBug10Mk.macKey from (keyToBytes32_bytesToKey32 hmkB_len).symm]
  rfl

/-- Certified MAC rejection of `synCleanSm` under `Bug10`'s derived `macKey`. -/
theorem bug10_verifyMac_false :
    synCleanSm.verifyMacWithAddresses realCrypto.F synAddrsAB
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
      synBug10Mk.macKey = false := by
  have hek : (keyPairOf realCrypto synEkAPriv).publicKey = ⟨⟨synEkAPubLit, by rfl_kernel⟩⟩ :=
    congrArg PublicKey.mk synEkAPub_bytes_eq
  have hikA : (⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ : IdentityKey) =
      ⟨⟨⟨synIkAPubLit, by rfl_kernel⟩⟩⟩ :=
    congrArg (fun v => IdentityKey.mk ⟨v⟩) synIkAPub_bytes_eq
  have hikB : (⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ : IdentityKey) =
      ⟨⟨⟨synIkBPubLit, by rfl_kernel⟩⟩⟩ :=
    congrArg (fun v => IdentityKey.mk ⟨v⟩) synIkBPub_bytes_eq
  have hvm : synCleanSm.verifyMac realCrypto.F
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ synBug10Mk.macKey = false := by
    unfold SignalMessage.verifyMac synCleanSm SignalMessage.new
    dsimp only
    rw [hek, hikA, hikB, synAddrsAB_eq]
    have hml := computeMac_length realCrypto.F
      ⟨⟨⟨synIkAPubLit, by rfl_kernel⟩⟩⟩ ⟨⟨⟨synIkBPubLit, by rfl_kernel⟩⟩⟩ synCleanMk.macKey
      (CryptoGames.LibsignalSession.serializeContent protoSignalCodec currentVersion
        ⟨⟨synEkAPubLit, by rfl_kernel⟩⟩ 0#32 0#32 synCleanCt synPqMsg0
        (some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
          (partyAddress .A) (partyAddress .B))))
    have hlen : (CryptoGames.LibsignalSession.serializeContent protoSignalCodec currentVersion
        ⟨⟨synEkAPubLit, by rfl_kernel⟩⟩ 0#32 0#32 synCleanCt synPqMsg0
        (some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
          (partyAddress .A) (partyAddress .B))) ++
      CryptoGames.LibsignalSession.computeMac realCrypto.F
        ⟨⟨⟨synIkAPubLit, by rfl_kernel⟩⟩⟩ ⟨⟨⟨synIkBPubLit, by rfl_kernel⟩⟩⟩ synCleanMk.macKey
        (CryptoGames.LibsignalSession.serializeContent protoSignalCodec currentVersion
          ⟨⟨synEkAPubLit, by rfl_kernel⟩⟩ 0#32 0#32 synCleanCt synPqMsg0
          (some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
            (partyAddress .A) (partyAddress .B))))).length -
      CryptoGames.LibsignalSession.macLength =
      (CryptoGames.LibsignalSession.serializeContent protoSignalCodec currentVersion
        ⟨⟨synEkAPubLit, by rfl_kernel⟩⟩ 0#32 0#32 synCleanCt synPqMsg0
        (some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
          (partyAddress .A) (partyAddress .B)))).length := by
      rw [List.length_append, hml]; rfl
    rw [hlen, List.take_left, List.drop_left]
    exact bug10VerifyMacCheck_eq.symm.trans bug10_verifyMac_fast_false
  unfold SignalMessage.verifyMacWithAddresses
  rw [hvm]; rfl

/-! ## 3. Wire-Format Roundtrip & Clean `pqRecvPrekeyModel` Success -/

private theorem synCleanSm_tryFrom :
    SignalMessage.tryFrom protoSignalCodec synCleanMsg.inner = .ok synCleanSm := by
  have hrt : (CryptoGames.LibsignalSession.signalWireCodec protoSignalCodec).parse
      ((CryptoGames.LibsignalSession.signalWireCodec protoSignalCodec).encode
        ⟨currentVersion, (keyPairOf realCrypto synEkAPriv).publicKey, 0#32, 0#32, synPqMsg0,
          synAddrsAB⟩ synCleanCt) =
      some (⟨currentVersion, (keyPairOf realCrypto synEkAPriv).publicKey, 0#32, 0#32, synPqMsg0,
        synAddrsAB⟩, synCleanCt) :=
    CryptoVerification.LibsignalSession.signalRoundTripShort_proto
      ⟨currentVersion, (keyPairOf realCrypto synEkAPriv).publicKey, 0#32, 0#32, synPqMsg0,
        synAddrsAB⟩ synCleanCt
      (signalWireShort_firstMsg CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
        (keyPairOf realCrypto synEkAPriv).publicKey realCrypto.E
        synCleanMk.cipherKey synCleanMk.iv synPlaintext synPqMsg0 (by decide)
        (by rw [synPqMsg0_length]; decide))
  exact tryFrom_new realCrypto.F currentVersion synCleanMk.macKey synAddrsAB
    (keyPairOf realCrypto synEkAPriv).publicKey 0#32 0#32 synCleanCt
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ synPqMsg0 hrt

theorem synCleanMsg_inner_lt : synCleanMsg.inner.length + 2048 < 2 ^ 32 := by
  have h := signalMessage_new_firstMsg_length_lt realCrypto.F
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
    synCleanMk.macKey (keyPairOf realCrypto synEkAPriv).publicKey realCrypto.E
    synCleanMk.cipherKey synCleanMk.iv synPlaintext
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ synPqMsg0
    (by decide) (by rw [synPqMsg0_length]; decide)
  exact h

theorem synCleanMsg_bytes_le_cap : (wirePrekey :: synCleanMsg.bytes).length ≤ stdinCapBytes := by
  have hinner_le : synCleanSm.serialized.length ≤ 513 :=
    LibsignalBinary.Proofs.Cli.MainBridge8.signalMessage_new_len_le
      (by rw [synPqMsg0_length]; decide)
      (by
        intro a ha; rw [synAddrsAB_eq] at ha; injection ha with ha'; subst ha'
        decide)
  unfold CryptoVerification.E2E.PreKeyMessageFields.bytes
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
  dsimp only [synCleanMsg, CryptoVerification.E2E.djbKey, CryptoVerification.E2E.kyberKey]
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
      (some synCleanSm.serialized)).length ≤ 530 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append,
      LibsignalBinary.Proofs.Cli.MainBridge5.prostKey_len_one (by omega),
      LibsignalBinary.Proofs.Cli.MainBridge5.prostVarint_eq_encodeVarint (by omega)]
    have := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10
      (BitVec.ofNat 64 synCleanSm.serialized.length)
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

/-- Clean `pqRecvPrekeyModel` succeeds on `synStB0` and `synCleanMsg`, returning plaintext
`synPlaintext` (exit code `0`). -/
theorem bug10_clean_model_ok :
    ∃ stB1, pqRecvPrekeyModel synX realPEParams synStB0 synCleanMsg synRc =
      some (some (stB1, synPlaintext)) := by
  have hu32 : ∀ v : List.Vector (BitVec 8) 32, u8Vec 32 (vecU8 v) = v := fun v => by
    apply List.Vector.eq
    simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8, List.map_map, Function.comp_def]
  have hne_u8 : ∀ xs : List (BitVec 8), (xs == List.replicate 32 0#8) = false →
      toU8 xs ≠ List.replicate 32 (0 : UInt8) := fun xs h heq => by
    apply ne_of_beq_false h
    have := congrArg ofU8 heq
    simpa [ofU8, toU8, List.map_map, Function.comp_def] using this
  have hcan_m : (modelPrims synX realPEParams).isCanonical (vecU8 synCleanMsg.baseKey) = true := by
    have h := synEkAPub_canonical
    rw [publicKeyIsCanonicalPure_eq_modelPrims synX realPEParams] at h
    exact h
  have hdh1_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synSpkPriv).privateKey.bytes)
      (vecU8 synCleanMsg.idPub) = toU8 synDh1Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, synCleanMsg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = x25519Ref from rfl, hclamp_spk, hclamp_spk, hclamp_idA]
    exact congrArg toU8 synDh1_rev_eq
  have hdh2_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synMeB.idPriv).privateKey.bytes)
      (vecU8 synCleanMsg.baseKey) = toU8 synDh2Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, synCleanMsg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = x25519Ref from rfl, hclamp_idB, hclamp_idB, hclamp_ek]
    exact congrArg toU8 synDh2_rev_eq
  have hdh3_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synSpkPriv).privateKey.bytes)
      (vecU8 synCleanMsg.baseKey) = toU8 synDh3Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, synCleanMsg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = x25519Ref from rfl, hclamp_spk, hclamp_spk, hclamp_ek]
    exact congrArg toU8 synDh3_rev_eq
  have hkem_m : (modelPrims synX realPEParams).kemDecaps (vecU8 synKyberSkVec)
      (vecU8 synCleanMsg.kyberCt) = some (vecU8 synKyberSs0Vec) := by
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
    dsimp only [synCleanMsg]
    rw [hstep _ _ hlen_ok, hu1, hu2, synKyber_decaps_eq]
  have hsec_m : SignalPqxdh.buildSecrets (toU8 synDh1Lit) (toU8 synDh2Lit) (toU8 synDh3Lit)
      none (vecU8 synKyberSs0Vec) = toU8 synSecretsCleanLit := by
    unfold SignalPqxdh.buildSecrets SignalPqxdh.F_X25519 synSecretsCleanLit
    simp [toU8, vecU8, synKyberSs0Vec]
  have hAcc : SignalPqxdh.Model.acceptKeys (modelPrims synX realPEParams)
      (acceptInput realPEParams synMeB synKB synCleanMsg) =
      some ((modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit)) := by
    have h0 := acceptKeys_of (modelPrims synX realPEParams)
      (acceptInput realPEParams synMeB synKB synCleanMsg)
      (vecU8 synKyberSs0Vec) (toU8 synDh1Lit) (toU8 synDh2Lit) (toU8 synDh3Lit)
      rfl rfl
      (by simp [acceptInput, vecU8]) (by simp [acceptInput, vecU8])
      hcan_m (by simp [acceptInput, vecU8, SignalPqxdh.kyberCtLen])
      hkem_m hdh1_m hdh2_m hdh3_m rfl rfl
      (hne_u8 _ synDh1_ne_zero) (hne_u8 _ synDh2_ne_zero) (hne_u8 _ synDh3_ne_zero)
    rwa [hsec_m] at h0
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
  have hrc1 : rootCreateChain realCrypto (bytesToKey32 synCleanDk.1)
      synCleanSm.senderRatchetKey (keyPairOf realCrypto synSpkPriv).privateKey =
      .ok (synCleanPA.1, ⟨synCleanPA.2, 0#32⟩) := by
    rw [show synCleanSm.senderRatchetKey = (keyPairOf realCrypto synEkAPriv).publicKey from rfl]
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    dsimp only [realCrypto, synCleanPA, keyPairOf]
    rw [hclamp_spk, hclamp_spk, hclamp_ek, synDh3_rev_eq]
    have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
    simp only [hne, ↓reduceIte]; rfl
  have hrc_gen : (KeyPair.generate realCrypto synRc).privateKey =
      (keyPairOf realCrypto synSpkPriv).privateKey := by
    dsimp only [KeyPair.generate, keyPairOf, synRc]
    have h0 : CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 synSpkPriv.toList) = synSpkPriv :=
      Subtype.ext (keyToBytes32_bytesToKey32 synSpkPriv.toList_length)
    change CryptoGames.LibsignalSession.PrivateKey.mk
        (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 synSpkPriv.toList))) = _
    rw [h0]
  have hrc2 : rootCreateChain realCrypto synCleanPA.1 synCleanSm.senderRatchetKey
      (KeyPair.generate realCrypto synRc).privateKey =
      .ok (let p := CryptoGames.Ratchet.rootKdf realCrypto.F synCleanPA.1 synDh3Lit
           (p.1, ⟨p.2, 0#32⟩)) := by
    rw [hrc_gen,
      show synCleanSm.senderRatchetKey = (keyPairOf realCrypto synEkAPriv).publicKey from rfl]
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    dsimp only [realCrypto, keyPairOf]
    rw [hclamp_spk, hclamp_spk, hclamp_ek, synDh3_rev_eq]
    have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
    simp only [hne, ↓reduceIte]; rfl
  obtain ⟨stB1_pq, hSpqrRecv, hSpqrRecvPan⟩ :=
    pqxdhSpqr_recv_zeroChunk realPEParams (bytesToKey32 synCleanDk.2.2)
  have hmac : synCleanSm.verifyMacWithAddresses realCrypto.F
      ((pqxdhSessionParams realPEParams).expectedAddrs .B)
      ⟨⟨synCleanMsg.idPub⟩⟩ ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
      synCleanMk.macKey = true := by
    change synCleanSm.verifyMacWithAddresses realCrypto.F synAddrsAB
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ synCleanMk.macKey = true
    exact verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion synCleanMk.macKey
      synAddrsAB synAddrsAB (keyPairOf realCrypto synEkAPriv).publicKey 0#32 0#32
      synCleanCt ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ synPqMsg0 (addrsOk_refl _)
  have hcbc : aesCbcDecrypt realCrypto.D synCleanMk.cipherKey synCleanMk.iv synCleanSm.ciphertext =
      some synPlaintext :=
    aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc synCleanMk.cipherKey synCleanMk.iv synPlaintext
  have hdec_st : ∃ sB1, SessionState.tryDecryptFromRecord realPEParams.C
      (pqxdhSpqrSession realPEParams) ((pqxdhSessionParams realPEParams).expectedAddrs .B)
      synCleanSm .preKey synRc
      (initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C synMeB.idPriv).publicKey⟩ ⟨⟨synCleanMsg.idPub⟩⟩
        (keyPairOf realPEParams.C synKB.spkPriv)
        (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
          (toU8 synSecretsCleanLit)).rootKey))
        (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
          (toU8 synSecretsCleanLit)).chainKey))
        (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
          (toU8 synSecretsCleanLit)).pqrKey))) = (.ok synPlaintext, sB1) := by
    refine ⟨?_, ?_⟩
    swap
    rw [hdk_eq.1, hdk_eq.2.1, hdk_eq.2.2, show realPEParams.C = realCrypto from rfl]
    unfold SessionState.tryDecryptFromRecord
    have hver : ¬ ((initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ ⟨⟨synCleanMsg.idPub⟩⟩
        (keyPairOf realCrypto synKB.spkPriv) (bytesToKey32 synCleanDk.1)
        synCleanDk.2.1.key (bytesToKey32 synCleanDk.2.2)).version.toNat ≠
        synCleanSm.messageVersion.toNat) := by
      dsimp only [initializeRecipientSession, SessionState.new, SessionState.setSenderChain,
        SessionState.version, currentVersion, synCleanSm, SignalMessage.new]
      decide
    rw [ite_eq_right (fun h => absurd h hver)]
    have hcnt : ¬ (synCleanSm.counter < (0#32 : BitVec 32)) := by
      change ¬ ((0#32 : BitVec 32) < 0#32); decide
    have hsub0 : (synCleanSm.counter - 0#32).toNat = 0 := by
      change ((0#32 : BitVec 32) - 0#32).toNat = 0; decide
    have hnext : (⟨synCleanPA.2, 0#32⟩ : ChainKey).nextChainKey realCrypto.F =
        .ok ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F synCleanPA.2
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
    rw [show synCleanSm.pqRatchet = synPqMsg0 from rfl]
    simp only [hSpqrRecvPan, Bool.false_eq_true, ↓reduceIte]
    rw [hSpqrRecv]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
      show ((ChainKey.mk synCleanPA.2 0#32).messageKeys realCrypto.F).generateKeys realCrypto.F
        (spqrFirstSalt realCrypto.F (bytesToKey32 synCleanDk.2.2)) = synCleanMk from rfl,
      hmac, hcbc]
    rfl
  obtain ⟨sB1, hdec_st⟩ := hdec_st
  have hrecv_st : recvPrekeyState synX realPEParams .B synMeB synKB synCleanMsg synRc =
      some (some (responderRecordExtras synMeB synCleanMsg, ⟨.B, sB1, 1, [1]⟩, synPlaintext)) :=
    recvPrekeyState_of synCleanSm_tryFrom rfl rfl hAcc hdec_st
  have htr : synStB0.trusts ⟨⟨synCleanMsg.idPub⟩⟩ = true := rfl
  have hpkn : CryptoVerification.SignalSession.preKeysNamedBy synStB0 synCleanMsg = some synKB := by
    unfold CryptoVerification.SignalSession.preKeysNamedBy
    dsimp only [synStB0, synCleanMsg, List.lookup]
    simp only [beq_self_eq_true]; rfl
  have hmk : ∃ st1, CryptoVerification.SignalSession.markKyberUsed synStB0 synCleanMsg =
      some st1 := by
    unfold CryptoVerification.SignalSession.markKyberUsed
    dsimp only [synStB0, synCleanMsg, List.lookup]
    simp only [beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero,
      List.not_mem_nil, or_false,
      show ¬ (0 > CryptoVerification.SignalSession.fileCapBytes) by decide]
    exact ⟨_, rfl⟩
  obtain ⟨st1, hmk⟩ := hmk
  exact ⟨_, pqRecvPrekeyModel_of synCleanSm_tryFrom htr rfl hpkn hrecv_st hmk⟩

/-! ## 4. Main `Bug10` Execution Witness (`bug10_recv_exec`) -/

private theorem hcb_spk :
    VerifiedLibraries.Common.clampScalarBytes synSpkPriv.toList = synSpkPriv.toList := by
  decide

private theorem evalTryDecryptWithState_err_of
    (F : ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : CryptoGames.LibsignalSession.MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8))
    (tr : TripleRatchet (List (BitVec 8))) (rs1 : RatchetState) (ck : ChainKey)
    (mkg : CryptoGames.LibsignalSession.MessageKeyGenerator)
    (spqrOut : CryptoVerification.LibsignalSpqrV1.Recv)
    (salt : Option (List.Vector (BitVec 8) 32))
    (serAddrs : Option (List (BitVec 8)))
    (hself : LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.evalIsSelfSend
      sd recipientName senderName = false)
    (htr : pops.trExtract sd false = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hdh : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck))
    (hcmk : (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType rs1).1 = .ok mkg)
    (hspqr : CryptoVerification.LibsignalSpqrV1.recv (CryptoVerification.LibsignalSpqrV1.spqrDeps F K)
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hser : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
      senderName senderDev32 recipientName recipientDev32 = serAddrs)
    (hvm : pops.verifyMacEval = SignalMessage.verifyMacWithAddresses)
    (hmac : sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt).macKey = false) :
    evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32
      recipientName recipientDev32 tape = .err := by
  unfold evalTryDecryptWithState
  rw [hself]; dsimp only
  rw [htr]; dsimp only
  rw [hfind]; dsimp only
  rw [hdh]; dsimp only
  rw [hcmk]; dsimp only
  rw [hspqr]; dsimp only
  rw [hsalt]; dsimp only
  rw [hser, hvm, hmac]; rfl

private theorem handshakeDecPrekeyEval_err_of
    (F : ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (pops : CliProtocolModelOps)
    (sops : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliStoresSpqrOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (tape : List (BitVec 8))
    (prevFinal : List (List (BitVec 8))) (sd : ProtoSessionData)
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32)) (opkUsedOpt : Option (BitVec 32))
    (hload : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      sops.sessDec entries [] rName rDev = some none)
    (hproc : handshakeProcessPrekeyEval pops entries pm rName lName [] [] [] [] [] [] none =
      some (prevFinal, sd, kyberUsedOpt, opkUsedOpt))
    (hver : sd.sessionVersion = 4#32)
    (hmver : pm.message.messageVersion = 4#8)
    (htry : evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .err) :
    handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      [] [] [] [] [] [] [] tape = .err := by
  unfold handshakeDecPrekeyEval
  rw [hload]; dsimp only
  rw [hproc]; dsimp only
  rw [hver, hmver]
  simp only [show ((4#32 : BitVec 32) == 0#32) = false from rfl,
    show ((4#32 : BitVec 32) != (4#8 : BitVec 8).zeroExtend 32) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, htry]

/-- Headline image-free witness theorem for `Synthetic/Bug10`: `bug10Hops` satisfies `cliExecPre`
on `bug10RecvInp` and exits with code `1` (MAC rejection), strictly differing from clean
`pqRecvPrekeyModel` (exit code `0`). -/
theorem bug10_recv_exec :
    let fs0 := initFsState (cliProcessInputs bug10RecvInp)
    let cmd := Cmd.recv (partyAddress .A)
    cliExecPre (cliRunDom bug10Hops) (cliRunEval bug10Hops) cmd fs0.tree
      (keyToBytes32 synRc) (wirePrekey :: synCleanMsg.bytes) ∧
    cliExecEval (cliRunEval bug10Hops) cmd fs0
      (keyToBytes32 synRc) (wirePrekey :: synCleanMsg.bytes) ≠
      pqxdhExpectedOutcome realPEParams bug10RecvInp
        (pqRecvPrekeyModel synX realPEParams synStB0 synCleanMsg synRc) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) synStB0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStB0_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  have hcap := synCleanMsg_bytes_le_cap
  have hinner_lt64 : synCleanMsg.inner.length < 2 ^ 64 := by
    have := synCleanMsg_inner_lt; omega
  obtain ⟨pm, hparse, hpk, hpm_msg, _⟩ :=
    (pksmParse_canonical_bytes synCleanMsg hinner_lt64).2 synCleanSm synCleanSm_tryFrom
  obtain ⟨hpm_ver, hpm_reg, hpm_opk, hpm_spk, hpm_kpk, hpm_bk, hpm_ik, _⟩ :=
    LibsignalBinary.Proofs.Cli.MainBridge8.pkToE?_inv hpk
  set rName := bytesOfString (partyAddress .A).name
  set rDev := BitVec.ofNat 8 (partyAddress .A).device
  set lName := bytesOfString (partyAddress .B).name
  set lDev := BitVec.ofNat 8 (partyAddress .B).device
  have hfs0_eq : fs0 = initFsState (cliProcessInputs
      (pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) synStB0
        (wirePrekey :: synCleanMsg.bytes) synRc)) := by
    dsimp only [fs0, bug10RecvInp]; rw [← pqRecvInputsFor_partyAddress]
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStB0)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
    (stdin := wirePrekey :: synCleanMsg.bytes) hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hspk_b := spkFileBounded_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
    (stdin := wirePrekey :: synCleanMsg.bytes) (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
    (stdin := wirePrekey :: synCleanMsg.bytes) (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
    (stdin := wirePrekey :: synCleanMsg.bytes) (by intro _ h; cases h) (by intro _ h; cases h)
  rw [show pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) synStB0
      (wirePrekey :: synCleanMsg.bytes) synRc =
      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) synStB0 cmd [] (keyToBytes32 synRc)
        (wirePrekey :: synCleanMsg.bytes) from rfl] at hfs0_eq
  dsimp only at hdvr hspk_b hload hstores
  rw [← hfs0_eq] at hdvr hspk_b hload hstores
  dsimp only [synStB0, addrOfParty, CryptoGames.Party.other, Option.map] at hdvr hspk_b hload hstores
  -- Compute `bobSd` produced by `bug10BobEval`
  have hdkB_len := pqxdhDeriveKeys_lengths realCrypto.F synSecretsBug10Lit
  have hspqr_b2a : cliSpqrInitB2A false synBug10Dk.2.2 =
      spqrV1Init realCrypto.F realPqxdhPrims.K .b2a (bytesToKey32 synBug10Dk.2.2) := by
    obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .b2a
      (bytesToKey32 synBug10Dk.2.2)
    unfold cliSpqrInitB2A; rw [hok, hinit]
  set st0Bug10 := initializeRecipientSession (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    (keyPairOf realCrypto synSpkPriv)
    (bytesToKey32 synBug10Dk.1) synBug10Dk.2.1.key (bytesToKey32 synBug10Dk.2.2)
  set bobSd := ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras synMeB synCleanMsg)
    ⟨.B, st0Bug10, 1, [1]⟩)
  have hbob_eq :
      let bobSd0 := bug10BobEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A
        ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
        (keyPairOf realCrypto synMeB.idPriv).privateKey
        (keyPairOf realCrypto synSpkPriv)
        pm.identityKey pm.baseKey
        synKyberPkVec.toList synKyberSkVec.toList
        (8#8 :: synKyberCt0Vec.toList) none false (keyPairOf realCrypto synSpkPriv)
      bobSd0 = .ok { bobSd with remoteRegistrationId := 0#32, localRegistrationId := 0#32 } := by
    have hpm_ik' : pm.identityKey = ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ := by
      rw [hpm_ik]; rfl
    have hpm_bk' : pm.baseKey = (keyPairOf realCrypto synEkAPriv).publicKey := by
      rw [hpm_bk]; rfl
    rw [hpm_ik', hpm_bk']
    dsimp only [bug10BobEval]
    rw [bug10AcceptEval_of_pre synCleanMsg_bug10AcceptPre]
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
    rw [hdh1', hdh2', hdh3',
      show List.replicate 32 0xff#8 ++ synDh1Lit ++ synDh2Lit ++ synDh3Lit =
        synSecretsBug10Lit from rfl,
      show pqxdhDeriveKeys realCrypto.F synSecretsBug10Lit = synBug10Dk from rfl]
    dsimp -zeta only
    rw [hspqr_b2a]
    congr 1
    unfold protoSessionNew bobSd ProtoSessionData.ofSession pqSessionOf st0Bug10
      initializeRecipientSession SessionState.new SessionState.setSenderChain pqxdhSpqrSession
      ProtoChainData.ofSenderChain ProtoChainKeyData.ofChainKey currentVersion
    simp only [Option.map_some, Option.getD_some, List.map_nil,
      CryptoVerification.LibsignalSpqrV1.spqrV1Session_init,
      show synBug10Dk.2.1.index = 0#32 from rfl]
    rw [keyToBytes32_bytesToKey32 (show synBug10Dk.1.length = 32 from hdkB_len.1)]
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
  have hproc : handshakeProcessPrekeyEval bug10ProtocolOps fs0.entries pm rName lName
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
    rw [show bug10ProtocolOps.promoteMatch = cliProtocolOps.promoteMatch from rfl,
      hlaws.promoteMatch_none, hpm_ver]
    simp only [show ((4#8 : BitVec 8) == 3#8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hpm_spk, synCleanMsg, hspk_get, hspk_dec, hpm_kpk', hkpk_get, hkpk_dec, hpm_opk,
      hstores.2.1, show realPEParams.C = realCrypto from rfl, hself_f,
      show bug10ProtocolOps.bobEval = bug10BobEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps
        cliSpqrInitB2A from rfl]
    rw [hbob_eq]; dsimp only
    rw [hstores.2.2.1, show bug10ProtocolOps.promotePrev = cliProtocolOps.promotePrev from rfl,
      hlaws.promotePrev_nil_none, hpm_reg]
    congr 2
  -- Evaluate `evalTryDecryptWithState` → `.err` (MAC verification fails under `Bug10`)
  have htry_err : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K bug10ProtocolOps
      bobSd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 synRc) = .err := by
    let rs0Bug10 : RatchetState :=
      ⟨st0Bug10.rootKey, st0Bug10.senderChain, st0Bug10.receiverChains,
       st0Bug10.previousCounter, 25000⟩
    let tr0Bug10 : TripleRatchet (List (BitVec 8)) :=
      ⟨rs0Bug10, st0Bug10.pqRatchetState,
       ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩,
       ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩⟩
    have hsc_cl : LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped
        st0Bug10.senderChain := by
      intro sc hsc
      dsimp only [st0Bug10, initializeRecipientSession, SessionState.new,
        SessionState.setSenderChain] at hsc
      injection hsc with hsc; subst hsc
      change VerifiedLibraries.Common.clampScalarBytes
        (keyPairOf realCrypto synSpkPriv).privateKey.bytes.toList =
        (keyPairOf realCrypto synSpkPriv).privateKey.bytes.toList
      dsimp only [keyPairOf]; rw [hclamp_spk]; exact hcb_spk
    have htr_ok : bug10ProtocolOps.trExtract bobSd false = .ok tr0Bug10 := by
      rw [show bug10ProtocolOps.trExtract = cliProtocolOps.trExtract from rfl]
      have h := hlaws.trExtract_false (responderRecordExtras synMeB synCleanMsg)
        ⟨.B, st0Bug10, 1, [1]⟩ hsc_cl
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
    have hcc1 : bug10ProtocolOps.createChainEval (keyToBytes32 rs0Bug10.rootKey)
        synCleanSm.senderRatchetKey (keyPairOf realCrypto synSpkPriv).privateKey =
        .ok (keyToBytes32 synBug10PA.1, ⟨synBug10PA.2, 0#32⟩) := by
      rw [show bug10ProtocolOps.createChainEval = cliProtocolOps.createChainEval from rfl,
        hlaws.createChainEval_eq,
        show synCleanSm.senderRatchetKey = (keyPairOf realCrypto synEkAPriv).publicKey from rfl]
      unfold rootCreateChain CryptoGames.Ratchet.createChain
      dsimp only [realCrypto, rs0Bug10, st0Bug10, initializeRecipientSession,
        SessionState.new, SessionState.setSenderChain, synBug10PA, keyPairOf]
      rw [hclamp_spk, hclamp_spk, hclamp_ek, synDh3_rev_eq]
      have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
      simp only [hne, ↓reduceIte, Except.map]; rfl
    have hrc_len : (keyToBytes32 synRc).length = 32 := by simp [keyToBytes32]
    have hrc_eq : keyToBytes32 synRc = synSpkPriv.toList :=
      keyToBytes32_bytesToKey32 synSpkPriv.toList_length
    have h32 : ((keyToBytes32 synRc).take 32).length = 32 := by simp [hrc_len]
    have hcl_rc : clampScalar ⟨(keyToBytes32 synRc).take 32, h32⟩ = synSpkPriv := by
      have ht : (⟨(keyToBytes32 synRc).take 32, h32⟩ : List.Vector (BitVec 8) 32) =
          synSpkPriv := Subtype.ext ((List.take_of_length_le (by omega)).trans hrc_eq)
      rw [ht]; exact hclamp_spk
    have hcc2 : bug10ProtocolOps.createChainEval (keyToBytes32 synBug10PA.1)
        synCleanSm.senderRatchetKey ⟨synSpkPriv⟩ =
        .ok (let p := CryptoGames.Ratchet.rootKdf realCrypto.F synBug10PA.1 synDh3Lit
             (keyToBytes32 p.1, ⟨p.2, 0#32⟩)) := by
      rw [show bug10ProtocolOps.createChainEval = cliProtocolOps.createChainEval from rfl,
        hlaws.createChainEval_eq,
        show synCleanSm.senderRatchetKey = (keyPairOf realCrypto synEkAPriv).publicKey from rfl]
      unfold rootCreateChain CryptoGames.Ratchet.createChain
      dsimp only [realCrypto, keyPairOf]
      rw [hclamp_spk, hclamp_ek, synDh3_rev_eq]
      have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
      simp only [hne, ↓reduceIte, Except.map]; rfl
    obtain ⟨rs1, hdh_eq, hrs1_rc, _⟩ := evalDhRatchetStep_of bug10ProtocolOps rs0Bug10
      synCleanSm.senderRatchetKey (keyToBytes32 synRc)
      ⟨keyPairOf realCrypto synSpkPriv, ⟨synBug10Dk.2.1.key, 0#32⟩⟩
      (keyToBytes32 synBug10PA.1)
      (keyToBytes32 (CryptoGames.Ratchet.rootKdf realCrypto.F synBug10PA.1 synDh3Lit).1)
      ⟨synBug10PA.2, 0#32⟩
      ⟨(CryptoGames.Ratchet.rootKdf realCrypto.F synBug10PA.1 synDh3Lit).2, 0#32⟩
      synSpkPriv rfl rfl hcc1 h32 hcl_rc hcc2
    have hcmk : (bug10ProtocolOps.consumeMkEval realCrypto.F synCleanSm.senderRatchetKey
        ⟨synBug10PA.2, 0#32⟩ synCleanSm.counter .preKey rs1).1 =
        .ok ((ChainKey.mk synBug10PA.2 0#32).messageKeys realCrypto.F) := by
      rw [show bug10ProtocolOps.consumeMkEval = cliProtocolOps.consumeMkEval from rfl,
        hlaws.consumeMkEval_eq, show synCleanSm.counter = 0#32 from rfl]
      exact congrArg Prod.fst
        (consumeMessageKey_zero_eq realCrypto.F synCleanSm.senderRatchetKey synBug10PA.2 rs1 hrs1_rc)
    obtain ⟨stB1_pq, hspqr_ok⟩ := spqrRecv_zeroChunk realCrypto.F realPqxdhPrims.K
      (bytesToKey32 synBug10Dk.2.2)
    have hspqr_tr : CryptoVerification.LibsignalSpqrV1.recv
        (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F realPqxdhPrims.K)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F)
        tr0Bug10.pqrState synCleanSm.pqRatchet =
        .ok ⟨stB1_pq, some (spqrFirstMsgKey realCrypto.F (bytesToKey32 synBug10Dk.2.2))⟩ := by
      change CryptoVerification.LibsignalSpqrV1.recv
        (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F realPqxdhPrims.K)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F)
        ((pqxdhSpqrSession realPEParams).init .b2a (bytesToKey32 synBug10Dk.2.2))
        synPqMsg0 = _
      rw [pqxdhSpqrInit_b2a_eq]
      exact hspqr_ok
    have hsalt_ok : recvKeyToSalt? (some (spqrFirstMsgKey realCrypto.F
        (bytesToKey32 synBug10Dk.2.2))) =
        some (spqrFirstSalt realCrypto.F (bytesToKey32 synBug10Dk.2.2)) := by
      have hms : messageKeyToSalt? (some (spqrFirstMsgKey realCrypto.F
          (bytesToKey32 synBug10Dk.2.2))) =
          some (spqrFirstSalt realCrypto.F (bytesToKey32 synBug10Dk.2.2)) := by
        simp [messageKeyToSalt?, spqrFirstSalt, spqrFirstMsgKey_length]
      rw [CryptoVerification.LibsignalSpqrV1.recvKeyToSalt?_of_isSome (by rw [hms]; rfl), hms]
    have hserAddrs_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse rName (rDev.zeroExtend 32)
        lName (lDev.zeroExtend 32) = synAddrsAB := by
      have h := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_expected_for realPEParams
        (partyAddress .A) (partyAddress .B) hpair .B
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress] at h
      exact h
    have hmac_f : synCleanSm.verifyMacWithAddresses realCrypto.F synAddrsAB
        tr0Bug10.remoteIdentityKey tr0Bug10.localIdentityKey
        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
          (.seed ((ChainKey.mk synBug10PA.2 0#32).messageKeys realCrypto.F))
          (spqrFirstSalt realCrypto.F (bytesToKey32 synBug10Dk.2.2))).macKey = false := by
      rw [show LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
        (.seed ((ChainKey.mk synBug10PA.2 0#32).messageKeys realCrypto.F))
        (spqrFirstSalt realCrypto.F (bytesToKey32 synBug10Dk.2.2)) = synBug10Mk from rfl]
      exact bug10_verifyMac_false
    rw [hpm_msg]
    exact evalTryDecryptWithState_err_of realCrypto.F realPqxdhPrims.K bug10ProtocolOps
      bobSd synCleanSm .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 synRc) tr0Bug10 rs1 ⟨synBug10PA.2, 0#32⟩
      ((ChainKey.mk synBug10PA.2 0#32).messageKeys realCrypto.F)
      ⟨stB1_pq, some (spqrFirstMsgKey realCrypto.F (bytesToKey32 synBug10Dk.2.2))⟩
      (spqrFirstSalt realCrypto.F (bytesToKey32 synBug10Dk.2.2)) synAddrsAB
      hself_ev htr_ok rfl hdh_eq hcmk hspqr_tr hsalt_ok hserAddrs_eq rfl hmac_f
  -- Upgrade `sessionTargetReady_of_bobInit_for` to `bug10ProtocolOps`
  have hready_bug10 : SessionTargetReady realCrypto.F realPqxdhPrims.K bug10ProtocolOps
      bobSd pm rName rDev lName lDev (keyToBytes32 synRc) := by
    let dkB_dr : SignalPqxdh.DRKey :=
      { rootKey := toU8 synBug10Dk.1
        chainKey := toU8 (keyToBytes32 synBug10Dk.2.1.key)
        pqrKey := toU8 synBug10Dk.2.2 }
    have hclean := (sessionTargetReady_of_bobInit_for hlaws hpair (st := synStB0)
      (k := synKB) (m := synCleanMsg) (dk := dkB_dr) (rc := synRc) hcap hparse).1
    have hof_eq : ofU8 dkB_dr.rootKey = synBug10Dk.1 ∧
        bytesToKey32 (ofU8 dkB_dr.chainKey) = synBug10Dk.2.1.key ∧
        ofU8 dkB_dr.pqrKey = synBug10Dk.2.2 := by
      refine ⟨by simp [dkB_dr, ofU8, toU8, List.map_map, Function.comp_def],
        by simp [dkB_dr, ofU8, toU8, List.map_map, Function.comp_def],
        by simp [dkB_dr, ofU8, toU8, List.map_map, Function.comp_def]⟩
    have hbob_rfl : ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras synMeB synCleanMsg)
        ⟨.B, initializeRecipientSession (pqxdhSpqrSession realPEParams)
          ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ ⟨⟨synCleanMsg.idPub⟩⟩
          (keyPairOf realCrypto synKB.spkPriv) (bytesToKey32 (ofU8 dkB_dr.rootKey))
          (bytesToKey32 (ofU8 dkB_dr.chainKey)) (bytesToKey32 (ofU8 dkB_dr.pqrKey)), 1, [1]⟩) =
        bobSd := by
      rw [hof_eq.1, hof_eq.2.1, hof_eq.2.2]; rfl
    dsimp only [addrOfParty, synStB0, CryptoGames.Party.other] at hclean
    rw [hbob_rfl] at hclean
    obtain ⟨h1, h2, h3, h4, htd, hpred, hset, hmk, _⟩ := hclean
    refine ⟨h1, h2, h3, h4, ?_, hpred, hset, hmk,
      fun pt sd'' hev => by rw [htry_err] at hev; cases hev⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := htd
    refine ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, fun selfS tr htr => ?_⟩
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, _, u11, u12, u13, u14, u15⟩ := t10 selfS tr htr
    obtain ⟨_, hpqr_tr, _, _⟩ := hlaws.trExtract_ok (responderRecordExtras synMeB synCleanMsg)
      ⟨.B, st0Bug10, 1, [1]⟩ selfS tr htr
    have hpqr_eq : tr.pqrState = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a
        (bytesToKey32 synBug10Dk.2.2) := by
      have hs : st0Bug10.pqRatchetState =
          (pqxdhSpqrSession realPEParams).init .b2a (bytesToKey32 synBug10Dk.2.2) := rfl
      rw [hpqr_tr, hs, pqxdhSpqrInit_b2a_eq]
    have hdh_congr : ∀ rs1 ck,
        LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep bug10ProtocolOps tr.ratchet
          pm.message.senderRatchetKey (keyToBytes32 synRc) = some (rs1, ck) →
        LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep cliProtocolOps tr.ratchet
          pm.message.senderRatchetKey (keyToBytes32 synRc) = some (rs1, ck) := fun rs1 ck h => by
      rwa [evalDhRatchetStep_congr (p1 := bug10ProtocolOps) (p2 := cliProtocolOps) rfl rfl] at h
    refine ⟨u1, u2, u3, fun rs1 ck h => u4 rs1 ck (hdh_congr rs1 ck h),
      u5, u6, u7, u8, u9,
      Or.inr ⟨by rw [hpm_msg]; rfl, bytesToKey32 synBug10Dk.2.2, hpqr_eq⟩,
      u11, u12, u13, u14, fun hfind rs1 ck mt hdh => u15 hfind rs1 ck mt (hdh_congr rs1 ck hdh)⟩
  -- Prove `handshakeDecPrekeyDom` & `handshakeDecPrekeyEval = .err`
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K bug10ProtocolOps
      cliStoresSpqrOps fs0.tree pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 synRc) := by
    obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have hcap' : synCleanMsg.bytes.length + 1 ≤ stdinCapBytes := by simpa using hcap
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
        (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
        (stdin := wirePrekey :: synCleanMsg.bytes)
        (by intro _ h; cases h) (by intro _ h; cases h) (by rw [← hfs0_eq]; exact hg) hne,
      (fun _ _ hls => by rw [show fs0.tree.entries = fs0.entries from rfl, hload] at hls; cases hls),
      ?_, Or.inr ?_, ?_⟩
    · intro curr hcurr
      have hc_none : curr = none := by
        rcases hcurr with ⟨_, rfl⟩ | ⟨_, hls⟩
        · rfl
        · rw [show fs0.tree.entries = fs0.entries from rfl, hload] at hls; cases hls
      subst hc_none
      refine ⟨hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none,
        fun matched prev' curr' hpm' => ?_,
        fun prevFinal sd kyberUsedOpt opkUsedOpt hpr => ?_⟩
      · rw [show bug10ProtocolOps.promoteMatch = cliProtocolOps.promoteMatch from rfl,
          hlaws.promoteMatch_none] at hpm'
        injection hpm' with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, (fun h => by cases h), fun _ => ⟨hlaws.archiveCurrBounded_none,
          by rw [show bug10ProtocolOps.promotePrev = cliProtocolOps.promotePrev from rfl,
            hlaws.promotePrev_nil_none]; decide,
          fun bs hbs => by rw [show bug10ProtocolOps.promotePrev = cliProtocolOps.promotePrev
            from rfl, hlaws.promotePrev_nil_none] at hbs; cases hbs⟩⟩
      · rw [show fs0.tree.entries = fs0.entries from rfl, hproc] at hpr; injection hpr with h'
        rcases Prod.mk.inj h' with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        exact ⟨hready_bug10, (fun pt sd'' hev => by rw [htry_err] at hev; cases hev), Or.inl rfl⟩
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
    · intro ourIk ourIdSk ourSpkKp kp kpkRec kpkPub kpkSec ourOpkKp
        hget_id ⟨spkRec, hget_spk, hdec_spk⟩ hkp _ _ hopk
      rw [show fs0.tree.entries = fs0.entries from rfl, hstores.2.1, show realPEParams.C = realCrypto from rfl] at hget_id
      injection hget_id with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      rw [show fs0.tree.entries = fs0.entries from rfl, hpm_spk, show synCleanMsg.spkId = 1#32 from rfl, hspk_get] at hget_spk
      injection hget_spk with hrec; subst hrec
      rw [hspk_dec] at hdec_spk; injection hdec_spk with hspk_eq; subst hspk_eq
      rw [hpm_kpk] at hkp; injection hkp with hkp_eq; subst hkp_eq
      have hopk_none : ourOpkKp = none := by
        rcases hopk with ⟨_, rfl⟩ | ⟨opkId, _, _, hopk_some, _, _, _⟩
        · rfl
        · rw [hpm_opk] at hopk_some; cases hopk_some
      subst hopk_none
      have hpm_ik' : pm.identityKey = ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ := by
        rw [hpm_ik]; rfl
      have hpm_bk' : pm.baseKey = (keyPairOf realCrypto synEkAPriv).publicKey := by
        rw [hpm_bk]; rfl
      rw [hpm_ik', hpm_bk']
      exact synCleanMsg_bug10AcceptPre
  have hev_pk : handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K bug10ProtocolOps
      cliStoresSpqrOps fs0.entries pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 synRc) = .err :=
    handshakeDecPrekeyEval_err_of realCrypto.F realPqxdhPrims.K bug10ProtocolOps
      cliStoresSpqrOps fs0.entries pm rName rDev lName lDev (keyToBytes32 synRc)
      [] bobSd (some (1#32, 1#32)) none hload hproc rfl (by rw [hpm_msg]; rfl) htry_err
  have hdec_dom_eq : bug10Hops.decPrekeyDom =
      handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K bug10ProtocolOps cliStoresSpqrOps :=
    defaultHrmModelOps_decPrekeyDom bug10ProtocolOps cliStoresSpqrOps bug10HrmStack
  have hdec_eval_eq : bug10Hops.decPrekeyEval =
      handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K bug10ProtocolOps cliStoresSpqrOps :=
    defaultHrmModelOps_decPrekeyEval bug10ProtocolOps cliStoresSpqrOps bug10HrmStack
  have hrun_err : cliRunEval bug10Hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: synCleanMsg.bytes)) (keyToBytes32 synRc) = .err :=
    cliRunEval_recvPrekey_err bug10Hops fs0.entries rName rDev lName lDev synCleanMsg.bytes
      (keyToBytes32 synRc) pm hstores.1 hparse (hdec_eval_eq.symm ▸ hev_pk)
  have hrun_dom : cliRunDom bug10Hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: synCleanMsg.bytes)) (keyToBytes32 synRc) :=
    cliRunDom_recvPrekey_of bug10Hops fs0.tree rName rDev lName lDev synCleanMsg.bytes
      (keyToBytes32 synRc) pm (hdvr.1 [] nofun) hstores.1 hparse (hdec_dom_eq.symm ▸ hdom_pk)
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom bug10Hops) (re := cliRunEval bug10Hops)
    cmd (partyAddress .A) fs0 (keyToBytes32 synRc) (wirePrekey :: synCleanMsg.bytes)
    (validCliAddress_of_pair hpair .A) rfl (by simp [keyToBytes32]; decide)
    (by simpa [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd,
          stdinCapBytes, LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP] using hcap)
    (by simp [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    hrun_dom
    (by intro st' out hok; rw [hrun_err] at hok; cases hok)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_err]; dsimp -zeta only
  obtain ⟨stB1, hmod⟩ := bug10_clean_model_ok
  rw [hmod]
  unfold pqxdhExpectedOutcome CryptoVerification.SignalSession.observe
  dsimp only [Option.map]
  intro hEq; cases hEq

end BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness
