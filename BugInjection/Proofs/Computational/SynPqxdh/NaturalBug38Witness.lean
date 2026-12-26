/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import LibsignalBinary.Specifications.SignalSession.PqDir
import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionEncode5a
import LibsignalBinary.Proofs.Protocol.Pqxdh1
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.Spec
import BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk

/-!
# Image-Free Computational Witness for `Natural/Bug38` (`SynPqxdh.NaturalBug38Witness`)

Proves that `natural-38-triple-ratchet-decrypt-drops-spqr-state` (which drops `spqr::recv`'s
updated SPQR state inside `try_decrypt_with_state` instead of assigning
`triple_ratchet.pq_ratchet = pq_ratchet`) diverges from clean `pqRecvPrekeyModel` on Clause 4's
clean `PreKeySignalMessage` input `Bug10Witness.bug10RecvInp`:
- Both clean and mutated binaries exit `0` with plaintext `synPlaintext`,
- Clean commits `sessions/alice.1` with `pqRatchetState := stB1_pq` (`200 ≤ stB1_pq.length`),
- Mutated `Bug38` commits `sessions/alice.1` with `pqRatchetState := pqr0` (`pqr0.length = 158`),
- All other 12 fields of `ProtoSessionData` are identical, so by `encodeRecordStructure_length`
  and `varintLen_bounds` (`1 ≤ varintLen _ ≤ 10`), the mutated session record is strictly shorter
  than the clean record, yielding `mutOut.fs (sessionFile (partyAddress .A)) ≠ cleanOut.fs ...`.

Also defines `natBug38TryDecryptPred`, `natBug38ProtocolOps` (`commitSpqrState := false`), and
`natBug38Hops` shared with `NaturalBug38TryDecrypt` and `NaturalBug38Carve`.
-/

set_option autoImplicit false
set_option maxRecDepth 400000

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64
open Arm64.Process (ProcessOutcome bytesOfString initFsState)
open AtomSep (AbiSpec Dfrac SepProp emp ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator MessageType Mut PublicKey RatchetState
  SenderChain SessionState ShaCompress SignalMessage SignalProtocolError TripleRatchet
  aesCbcDecrypt aesCbcEncrypt currentVersion initializeRecipientSession rootCreateChain
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.LibsignalSM.Proofs.Correctness (tryFrom_new verifyMacWithAddresses_new)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Recv recv recvKeyToSalt? recvKeyToSalt?_of_isSome messageKeyToSalt?
  spqrDeps spqrHkdfWith spqrV1Init spqrV1Init_eq spqrV1_eq spqrV1Session toSpqrModel recvPanicsB
)
open CryptoVerification.E2E (
  PreKeyMessageFields RecordExtras addrsOk_refl aesCbcDecrypt_aesCbcEncrypt' acceptInput
  encodeRecordUnderExtras keyPairOf modelPrims ofU8 pqxdhSessionParams pqxdhSpqrSession
  recvPrekeyModel recvPrekeyState responderRecordExtras signalWireShort_firstMsg toU8 u8Vec vecU8
  wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty cliProcessInputs encodeDir filesOf fsView partyAddress
  pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims
  sessionFile stdinCapBytes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainKeyData ProtoSessionData ProtocolAddressOwn SessionStructureOwn
  SignalMessageOwn messageTypeByte
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  bytesProto3FieldLen nestedMsgFieldLen varintLen varintLen_bounds
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (sessionStructureEncodedLen)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  currSessionFieldLen encodeRecordStructure_length prevBodySum
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhBobEval pqxdhDeriveKeys pqxdhDeriveKeys_eq_modelPrims pqxdhDeriveKeys_lengths
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliHwStorageInv PollReadyVecResultOwn addressTextBytes decimalBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  curveKeyPairDecode decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyTrProto evalMkgGenerateKeys)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  dirUpsert evalGetKyberPreKey evalGetSignedPreKey evalLoadSession evalMarkKyberUsed
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalDhRatchetStep evalIsSelfSend evalTryDecryptWithState
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_prekey_recv_fsView_for evalDhRatchetStep_eq evalLoadSession_pqInputsFor
  evalMarkKyberUsed_pqInputsFor ext_dirValidRead_nil ext_spkFileBounded_nil
  pksmParse_bounds pksmParse_canonical_bytes storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdToCallVal defaultHrmModelOps
  sessDeserBounded_pqInputsFor sessionTargetReady_of_bobInit_for
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty encodeDirFor_partyAddress
  pqRecvInputsFor pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps cliSpqrInitB2A)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synMeA synMeB synSpkPriv synEkAPriv synKB synX synStB0 synStB0_in_domain
  synKyberPkVec synKyberSkVec synKyberCt0Vec synKyberSs0Vec
  synKyberSk_decaps_terminates synKyber_decaps_eq
  synDh1Lit synDh2Lit synDh3Lit synDh1_rev_eq synDh2_rev_eq synDh3_rev_eq
  synSecretsCleanLit
  acceptKeys_of recvPrekeyState_of pqRecvPrekeyModel_of
  cliRunDom_recvPrekey_of cliRunEval_recvPrekey_ok exec_trFromSessionState
  consumeMessageKey_zero_eq handshakeDecPrekeyEval_ok_of
)
open BugInjection.Proofs.Computational.SynPqxdh.SpqrZeroChunk (
  synPqMsg0 synPqMsg0_length spqrFirstMsgKey spqrFirstMsgKey_length spqrFirstSalt
  spqrRecv_zeroChunk_with_len
)
open BugInjection.Proofs.Computational.SynPqxdh.Bug10Witness (
  synCleanDk synCleanPA synCleanMk synPlaintext synCleanCt synAddrsAB synCleanSm synCleanMsg
  synRc bug10RecvInp synEkAPub_canonical synCleanMsg_inner_lt synCleanMsg_bytes_le_cap
)

/-! ## 1. `Natural/Bug38` No-SPQR-Commit Evaluators, Spec, & Happy-Path Predicate -/

/-- Happy-path predicate for `Natural/Bug38`'s mutated `try_decrypt_with_state<Coins>`.
Restricts to `msgType = .preKey`, valid local/remote identity keys, `findReceiverChainKey = Ok(None)`
with `receiverChains.length ≤ 4` (no eviction), successful DH ratchet + `consume_message_key` +
`spqr::recv` + MAC verify + AES-256-CBC decrypt. Vacuously `False` for `.whisper`, discharging
the mutated `libsignal_cli_ratchet::try_decrypt_with_state` clone in one line. -/
@[expose] def natBug38TryDecryptPred
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8)
    (tape : List (BitVec 8)) : Prop :=
  msgType = .preKey ∧
  (∃ localIk, decodeIdentityKey sd.localIdentityPublic = .ok localIk) ∧
  sd.remoteIdentityPublic.isEmpty = false ∧
  (∃ remoteIk, decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk) ∧
  ∃ (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (rs1 : RatchetState)
    (mkg : MessageKeyGenerator) (rs2 : RatchetState)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)),
    pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
    tr.ratchet.receiverChains.length ≤ 4 ∧
    tr.ratchet.senderChain = some oldSc ∧
    pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
    evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, recvCk) ∧
    pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rs1 = (.ok mkg, rs2) ∧
    recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
    recvKeyToSalt? spqrOut.key = some salt ∧
    pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName (senderDev.zeroExtend 32)
        recipientName (recipientDev.zeroExtend 32))
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true ∧
    aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mkg) salt).iv))
      sm.ciphertext = some pt

/-- `CliProtocolModelOps` for `Natural/Bug38`: keeps all clean `Protocol`/`Crypto`/`Spqr` ops,
sets `commitSpqrState := false` (mutated `try_decrypt_with_state` omits `set_spqr_state`),
disables `SampleNTT` excuses, restricts `spqrRecvTerminates` to `(spqrV1Init .b2a _, synPqMsg0)`,
and sets `tryDecryptPred := natBug38TryDecryptPred realCrypto.F realPqxdhPrims.K cliProtocolOps`. -/
@[expose] noncomputable def natBug38ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    commitSpqrState := false
    allowSampleNttExcuse := False
    spqrRecvTerminates := fun stBs msgBs =>
      msgBs = synPqMsg0 ∧ ∃ pqr0, stBs = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqr0
    tryDecryptPred := natBug38TryDecryptPred realCrypto.F realPqxdhPrims.K cliProtocolOps }

@[expose] noncomputable def natBug38HrmStack : Nat :=
  hrmStackMax natBug38ProtocolOps cliStoresSpqrOps

@[expose] noncomputable def natBug38Hops : CliHrmModelOps :=
  { defaultHrmModelOps natBug38ProtocolOps cliStoresSpqrOps natBug38HrmStack with
    decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False }

/-! ## 2. Record-Length Divergence Lemma (`158` vs `≥ 200`, Zero Crypto Evaluation) -/

/-- If two `ProtoSessionData` records agree on every field except `pqRatchetState`, and
`sdBug.pqRatchetState.length = 158` while `200 ≤ sdClean.pqRatchetState.length`, then
`encodeRecordStructure [] (some sdBug)` is strictly shorter than
`encodeRecordStructure [] (some sdClean)` (gap `≥ 42` beats the `≤ 9` varint variance). -/
theorem encodeRecordStructure_pqRatchet_len_lt
    (sdClean : ProtoSessionData) (pqrBug : List (BitVec 8))
    (hbug : pqrBug.length = 158) (hclean : 200 ≤ sdClean.pqRatchetState.length) :
    (encodeRecordStructure [] (some { sdClean with pqRatchetState := pqrBug })).length <
      (encodeRecordStructure [] (some sdClean)).length := by
  let sdBug : ProtoSessionData := { sdClean with pqRatchetState := pqrBug }
  have h1 := encodeRecordStructure_length [] (some sdBug)
  have h2 := encodeRecordStructure_length [] (some sdClean)
  dsimp only [prevBodySum, currSessionFieldLen, nestedMsgFieldLen, List.length_nil] at h1 h2
  have hb_bug : bytesProto3FieldLen pqrBug.length ≤ 169 := by
    unfold bytesProto3FieldLen
    rw [hbug]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hv := (varintLen_bounds (BitVec.ofNat 64 158)).2
    omega
  have hb_clean : 202 ≤ bytesProto3FieldLen sdClean.pqRatchetState.length := by
    unfold bytesProto3FieldLen
    have hnz : sdClean.pqRatchetState.length ≠ 0 := by omega
    simp only [hnz, ↓reduceIte]
    have hv := (varintLen_bounds (BitVec.ofNat 64 sdClean.pqRatchetState.length)).1
    omega
  have hss_gap :
      sessionStructureEncodedLen sdBug + 33 ≤ sessionStructureEncodedLen sdClean := by
    unfold sessionStructureEncodedLen
    dsimp only [sdBug]
    omega
  have hv1 := varintLen_bounds (BitVec.ofNat 64 (sessionStructureEncodedLen sdBug))
  have hv2 := varintLen_bounds (BitVec.ofNat 64 (sessionStructureEncodedLen sdClean))
  change (encodeRecordStructure [] (some sdBug)).length <
    (encodeRecordStructure [] (some sdClean)).length
  omega

/-! ## 3. Clean `pqRecvPrekeyModel` Exact State & Helper Lemmas -/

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
  decide

private theorem synDh1_ne_zero : (synDh1Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh2_ne_zero : (synDh2Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh3_ne_zero : (synDh3Lit == List.replicate 32 0#8) = false := by rfl_kernel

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
      (signalWireShort_firstMsg uuidTryParse .A .B
        (keyPairOf realCrypto synEkAPriv).publicKey realCrypto.E
        synCleanMk.cipherKey synCleanMk.iv synPlaintext synPqMsg0 (by decide)
        (by rw [synPqMsg0_length]; decide))
  exact tryFrom_new realCrypto.F currentVersion synCleanMk.macKey synAddrsAB
    (keyPairOf realCrypto synEkAPriv).publicKey 0#32 0#32 synCleanCt
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ synPqMsg0 hrt

private theorem evalTryDecryptWithState_noCommit_ok_of
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8))
    (tr : TripleRatchet (List (BitVec 8))) (rs1 rs2 : RatchetState) (ck : ChainKey)
    (mkg : MessageKeyGenerator) (spqrOut : Recv)
    (salt : CryptoGames.HKDF.Salt) (serAddrs : Option (List (BitVec 8)))
    (pt : List (BitVec 8))
    (hcommit : pops.commitSpqrState = false)
    (hself : evalIsSelfSend sd recipientName senderName = false)
    (htr : pops.trExtract sd false = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hdh : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, ck))
    (hcmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType rs1 = (.ok mkg, rs2))
    (hspqr : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hser : serializeProtocolAddresses uuidTryParse senderName senderDev32
      recipientName recipientDev32 = serAddrs)
    (hvm : pops.verifyMacEval = SignalMessage.verifyMacWithAddresses)
    (hmac : sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true)
    (hdec : aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mkg) salt).iv))
      sm.ciphertext = some pt)
    (happly : applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState }
        (pops.trSessionAfter sd) =
      applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState } sd) :
    evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32
      recipientName recipientDev32 tape =
      .ok (pt,
        { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState } sd with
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

private theorem natBug38_sessionTargetReady_of_clean
    (sd sdAfter : ProtoSessionData) (pt : List (BitVec 8)) (pqrKey : BitVec 256)
    (pm : PreKeySignalMessage) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (tape : List (BitVec 8))
    (hpq_msg0 : pm.message.pqRatchet = synPqMsg0)
    (htr_pqr : ∀ selfS tr, cliProtocolOps.trExtract sd selfS = .ok tr →
      tr.pqrState = spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqrKey)
    (htd_pred : natBug38TryDecryptPred realCrypto.F realPqxdhPrims.K cliProtocolOps
      sd pm.message .preKey rName rDev lName lDev tape)
    (htry : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K natBug38ProtocolOps
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (pt, sdAfter))
    (hbnd : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sdAfter)
    (hclean : SessionTargetReady realCrypto.F realPqxdhPrims.K cliProtocolOps
      sd pm rName rDev lName lDev tape) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K natBug38ProtocolOps
      sd pm rName rDev lName lDev tape := by
  obtain ⟨hcl, hrc5, hcp, hcs, htb, _, hset, hmk_nz, _⟩ := hclean
  obtain ⟨hlik, hrik, hsn, hs1, hs2, hser1, hser2, hpq, hct, htr_all⟩ := htb
  refine ⟨hcl, hrc5, hcp, hcs, ?_, htd_pred, hset, hmk_nz, fun pt' sd'' hev => ?_⟩
  · refine ⟨hlik, hrik, hsn, hs1, hs2, hser1, hser2, hpq, hct, fun selfS tr htr => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14, h15⟩ := htr_all selfS tr htr
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
      Or.inr ⟨hpq_msg0, pqrKey, htr_pqr selfS tr htr⟩, h11, h12, h13, h14, h15⟩
  · rw [htry] at hev; injection hev with hev; rcases Prod.mk.inj hev with ⟨_, rfl⟩
    obtain ⟨hcl', _, _, _, _, _, _, _, hrc5', hrcs', hsc', _, _⟩ := hbnd
    refine ⟨hcl', hrc5',
      fun ch hch => ⟨(hrcs' ch hch).2.2.2.1, fun mk hmk => ?_⟩,
      fun ch hch => by rw [(hsc' ch hch).2.2.2]; exact ⟨by decide, nofun⟩⟩
    obtain ⟨hc0, hm0, hi0, hs64⟩ := (hrcs' ch hch).2.2.2.2 mk hmk
    exact ⟨by simp [hc0], by simp [hm0], by simp [hi0], hs64⟩

/-! ## 4. Main `Natural/Bug38` Execution Witness (`natBug38_recv_exec`) -/

set_option maxHeartbeats 800000 in

/-- Headline image-free witness theorem for `Natural/Bug38`: `natBug38Hops` satisfies `cliExecPre`
on `bug10RecvInp` and commits a strictly shorter `sessions/alice.1` record (with stale 158-byte
initial SPQR state instead of the `≥ 200`-byte post-`recv` state), strictly differing from clean
`pqRecvPrekeyModel`'s expected outcome. -/
theorem natBug38_recv_exec :
    let fs0 := initFsState (cliProcessInputs bug10RecvInp)
    let cmd := Cmd.recv (partyAddress .A)
    cliExecPre (cliRunDom natBug38Hops) (cliRunEval natBug38Hops) cmd fs0.tree
      (keyToBytes32 synRc) (wirePrekey :: synCleanMsg.bytes) ∧
    cliExecEval (cliRunEval natBug38Hops) cmd fs0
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
  -- Step 1: Clean PQXDH acceptKeys + SPQR recv with length bounds (`158` vs `≥ 200`)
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
    rw [LibsignalBinary.Proofs.Protocol.Pqxdh1.publicKeyIsCanonicalPure_eq_modelPrims
      synX realPEParams] at h
    exact h
  have hdh1_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synSpkPriv).privateKey.bytes)
      (vecU8 synCleanMsg.idPub) = toU8 synDh1Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, synCleanMsg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = CryptoGames.RFC7748.x25519Ref from rfl,
      hclamp_spk, hclamp_spk, hclamp_idA]
    exact congrArg toU8 synDh1_rev_eq
  have hdh2_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synMeB.idPriv).privateKey.bytes)
      (vecU8 synCleanMsg.baseKey) = toU8 synDh2Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, synCleanMsg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = CryptoGames.RFC7748.x25519Ref from rfl,
      hclamp_idB, hclamp_idB, hclamp_ek]
    exact congrArg toU8 synDh2_rev_eq
  have hdh3_m : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synSpkPriv).privateKey.bytes)
      (vecU8 synCleanMsg.baseKey) = toU8 synDh3Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, synCleanMsg, keyPairOf]
    rw [hu32, hu32, show realPEParams.C.X = CryptoGames.RFC7748.x25519Ref from rfl,
      hclamp_spk, hclamp_spk, hclamp_ek]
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
  -- SPQR zero-chunk recv with exact `158` vs `≥ 200` length bounds
  set pqrKey0 : BitVec 256 := bytesToKey32 synCleanDk.2.2
  set pqr0 : List (BitVec 8) := spqrV1Init realCrypto.F realPqxdhPrims.K .b2a pqrKey0
  obtain ⟨stB1_pq, hSpqrRecv_raw, hpqr0_len, hstB1_len⟩ :=
    spqrRecv_zeroChunk_with_len realCrypto.F realPqxdhPrims.K pqrKey0
  have hSalt0 : recvKeyToSalt? (some (spqrFirstMsgKey realCrypto.F pqrKey0)) =
      some (spqrFirstSalt realCrypto.F pqrKey0) := by
    have hms : messageKeyToSalt? (some (spqrFirstMsgKey realCrypto.F pqrKey0)) =
        some (spqrFirstSalt realCrypto.F pqrKey0) := by
      simp [messageKeyToSalt?, spqrFirstSalt, spqrFirstMsgKey_length]
    rw [recvKeyToSalt?_of_isSome (by rw [hms]; rfl), hms]
  have hSpqrRecv_m : (pqxdhSpqrSession realPEParams).recv pqr0 synPqMsg0 =
      .ok (stB1_pq, spqrFirstSalt realCrypto.F pqrKey0) := by
    unfold pqxdhSpqrSession spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    dsimp only; rw [spqrV1_eq]; dsimp only [toSpqrModel]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
      show realPEParams.Q.K = realPqxdhPrims.K from rfl, hSpqrRecv_raw]
    dsimp only; rw [hSalt0]
  have hSpqrRecvPan : (pqxdhSpqrSession realPEParams).recvPanics pqr0 synPqMsg0 = false := by
    unfold pqxdhSpqrSession spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    dsimp only; rw [spqrV1_eq]; dsimp only [toSpqrModel, recvPanicsB]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
      show realPEParams.Q.K = realPqxdhPrims.K from rfl, hSpqrRecv_raw]
  -- Step 2: Clean Bob init + DH ratchet + consumeMk + MAC + AES
  set st0Clean := initializeRecipientSession (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
    (keyPairOf realCrypto synSpkPriv)
    (bytesToKey32 synCleanDk.1) synCleanDk.2.1.key pqrKey0
  set bobSd := ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras synMeB synCleanMsg)
    ⟨.B, st0Clean, 1, [1]⟩)
  let rs0Clean : RatchetState :=
    ⟨st0Clean.rootKey, st0Clean.senderChain, st0Clean.receiverChains, st0Clean.previousCounter, 25000⟩
  let tr0Clean : TripleRatchet (List (BitVec 8)) :=
    ⟨rs0Clean, st0Clean.pqRatchetState,
     ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩,
     ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩⟩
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
  have hmac : synCleanSm.verifyMacWithAddresses realCrypto.F
      ((pqxdhSessionParams realPEParams).expectedAddrs .B)
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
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
  -- Compute exact `Mut.exec (dhRatchetStep ...) rs0Clean` so clean & mutant share the exact `rs1`, `rs2`!
  let p2 := CryptoGames.Ratchet.rootKdf realCrypto.F synCleanPA.1 synDh3Lit
  let rs1 : RatchetState :=
    { rootKey := p2.1
      senderChain := some ⟨KeyPair.generate realCrypto synRc, ⟨p2.2, 0#32⟩⟩
      receiverChains :=
        [{ senderRatchetKey := synCleanSm.senderRatchetKey,
           chainKey := some ⟨synCleanPA.2, 0#32⟩,
           messageKeys := [] }]
      previousCounter := 0#32
      maxForwardJumps := 25000 }
  let dhRes := Mut.exec (RatchetState.dhRatchetStep realCrypto synCleanSm.senderRatchetKey synRc)
    rs0Clean
  have hdh_exec : dhRes = (.ok ⟨synCleanPA.2, 0#32⟩, rs1) := by
    dsimp only [dhRes, RatchetState.dhRatchetStep, RatchetState.takeRootKey,
      RatchetState.evictReceiverChains, CryptoGames.LibsignalSession.maxReceiverChains,
      rs0Clean, st0Clean, initializeRecipientSession, SessionState.new, SessionState.setSenderChain,
      Mut.exec, ExceptT.run, StateT.run, Id.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, get, getThe, MonadStateOf.get, StateT.get,
      set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, Functor.map,
      StateT.map, CryptoGames.LibsignalSession.liftE]
    rw [hrc1]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      StateT.bind, StateT.pure, StateT.map, get, getThe, MonadStateOf.get, StateT.get,
      set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      CryptoGames.LibsignalSession.liftE]
    rw [hrc2]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
      StateT.bind, StateT.pure, StateT.map, get, getThe, MonadStateOf.get, StateT.get,
      set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      CryptoGames.LibsignalSession.liftE, List.nil_append, List.length_singleton]
    simp only [show (1 - 5 : Nat) = 0 from rfl, List.drop_zero]
    rfl
  have hcmk_clean := consumeMessageKey_zero_eq realCrypto.F synCleanSm.senderRatchetKey
    synCleanPA.2 rs1 rfl
  let rs2 : RatchetState :=
    { rs1 with receiverChains :=
      [{ senderRatchetKey := synCleanSm.senderRatchetKey,
         chainKey := some ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F synCleanPA.2
           CryptoGames.Ratchet.chainKeySeed), 1#32⟩,
         messageKeys := [] }] }
  let sTaken : SessionState (List (BitVec 8)) :=
    { st0Clean with receiverChains := [], pqRatchetState := [] }
  let sB1 : SessionState (List (BitVec 8)) :=
    ({ tr0Clean with ratchet := rs2, pqrState := stB1_pq }.applyToSessionState sTaken).clearUnacknowledgedPreKeyMessage
  have hdec_st : SessionState.tryDecryptFromRecord realPEParams.C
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
    rw [hdk_eq.1, hdk_eq.2.1, hdk_eq.2.2, show realPEParams.C = realCrypto from rfl]
    change SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParams realPEParams).expectedAddrs .B) synCleanSm .preKey synRc st0Clean =
      (.ok synPlaintext, sB1)
    unfold SessionState.tryDecryptFromRecord
    have hver : ¬ (st0Clean.version.toNat ≠ synCleanSm.messageVersion.toNat) := by
      dsimp only [st0Clean, initializeRecipientSession, SessionState.new, SessionState.setSenderChain,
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
    dsimp only [st0Clean, initializeRecipientSession, SessionState.new, SessionState.setSenderChain,
      SessionState.tryDecryptWithState, TripleRatchet.fromSessionState,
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
    rw [hrc1]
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
    rw [show (pqxdhSpqrSession realPEParams).init .b2a pqrKey0 = pqr0 from rfl,
      show synCleanSm.pqRatchet = synPqMsg0 from rfl]
    simp only [hSpqrRecvPan, Bool.false_eq_true, ↓reduceIte]
    rw [hSpqrRecv_m]
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, ExceptT.pure, StateT.bind, StateT.pure, StateT.map,
      get, getThe, MonadStateOf.get, StateT.get, set, StateT.set]
    rw [show ((ChainKey.mk synCleanPA.2 0#32).messageKeys realCrypto.F).generateKeys realCrypto.F
        (spqrFirstSalt realCrypto.F pqrKey0) = synCleanMk from rfl, hmac]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hcbc]; rfl
  let gClean : GhostState (List (BitVec 8)) := ⟨.B, sB1, 1, [1]⟩
  have hrecv_st : recvPrekeyState synX realPEParams .B synMeB synKB synCleanMsg synRc =
      some (some (responderRecordExtras synMeB synCleanMsg, gClean, synPlaintext)) :=
    recvPrekeyState_of synCleanSm_tryFrom rfl rfl hAcc hdec_st
  have hR_clean : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeB (responderRecordExtras synMeB synCleanMsg) gClean :=
    ReachablePqxdhSessionFor.recvPrekey synX .B synMeB synKB synCleanMsg synRc
      (responderRecordExtras synMeB synCleanMsg) gClean synPlaintext
      ((LibsignalBinary.Proofs.Cli.AddressParamDefs.recvPrekeyStateFor_partyAddress
        synX realPEParams .B synMeB synKB synCleanMsg synRc).trans hrecv_st)
  have hmk_eq : CryptoVerification.SignalSession.markKyberUsed synStB0 synCleanMsg =
      some { synStB0 with kyberLastResort :=
        [(1#32, ⟨synKyberPkVec, synKyberSkVec, CommonWitness.synKlrSig, 0#64⟩,
          [(1#32, synCleanMsg.baseKey)])] } := by
    unfold CryptoVerification.SignalSession.markKyberUsed
    simp only [synStB0, synCleanMsg, List.lookup, beq_self_eq_true, List.length_nil,
      Nat.mul_zero, CryptoVerification.SignalSession.fileCapBytes,
      show ¬(0 > 2097152 ∨ (1#32, (keyPairOf realCrypto synEkAPriv).publicKey.bytes) ∈ ([] : List _))
        by simp,
      ↓reduceIte, List.map_cons, List.map_nil, List.nil_append]
  set st1 : PqParty := { synStB0 with kyberLastResort :=
    [(1#32, ⟨synKyberPkVec, synKyberSkVec, CommonWitness.synKlrSig, 0#64⟩,
      [(1#32, synCleanMsg.baseKey)])] }
  set stClean : PqParty := { CryptoVerification.SignalSession.removeOpk st1 synCleanMsg with
    peerId := some ⟨⟨synCleanMsg.idPub⟩⟩,
    session := some (responderRecordExtras synMeB synCleanMsg, gClean) }
  have hclean_model : pqRecvPrekeyModel synX realPEParams synStB0 synCleanMsg synRc =
      some (some (stClean, synPlaintext)) := by
    have htr : synStB0.trusts ⟨⟨synCleanMsg.idPub⟩⟩ = true := rfl
    have hpkn : CryptoVerification.SignalSession.preKeysNamedBy synStB0 synCleanMsg = some synKB := by
      unfold CryptoVerification.SignalSession.preKeysNamedBy
      dsimp only [synStB0, synCleanMsg, List.lookup]
      simp only [beq_self_eq_true]; rfl
    exact pqRecvPrekeyModel_of synCleanSm_tryFrom htr rfl hpkn hrecv_st hmk_eq
  -- Step 3: Evaluate `handshakeProcessPrekeyEval` (clean Bob init) → `bobSd`
  have hdkC_len := pqxdhDeriveKeys_lengths realCrypto.F synSecretsCleanLit
  have hspqr_b2a : cliSpqrInitB2A false synCleanDk.2.2 = pqr0 := by
    obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .b2a pqrKey0
    unfold cliSpqrInitB2A; rw [hok]; exact hinit.symm
  have hbob_eq :
      cliProtocolOps.bobEval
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
    change pqxdhBobEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
      (keyPairOf realCrypto synMeB.idPriv).privateKey
      (keyPairOf realCrypto synSpkPriv)
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      (keyPairOf realCrypto synEkAPriv).publicKey
      synKyberPkVec.toList synKyberSkVec.toList
      (8#8 :: synKyberCt0Vec.toList) none false (keyPairOf realCrypto synSpkPriv) = _
    unfold pqxdhBobEval LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval
    have hdh1' : (CryptoGames.RFC7748.x25519Ref (keyPairOf realCrypto synSpkPriv).privateKey.bytes
        (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes).toList = synDh1Lit := by
      dsimp only [keyPairOf]
      change (CryptoGames.RFC7748.x25519Ref (clampScalar synSpkPriv)
        (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar synMeA.idPriv))).toList = synDh1Lit
      rw [hclamp_spk, hclamp_idA]; exact synDh1_rev_eq
    have hdh2' : (CryptoGames.RFC7748.x25519Ref (keyPairOf realCrypto synMeB.idPriv).privateKey.bytes
        (keyPairOf realCrypto synEkAPriv).publicKey.bytes).toList = synDh2Lit := by
      dsimp only [keyPairOf]
      change (CryptoGames.RFC7748.x25519Ref (clampScalar synMeB.idPriv)
        (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar synEkAPriv))).toList = synDh2Lit
      rw [hclamp_idB, hclamp_ek]; exact synDh2_rev_eq
    have hdh3' : (CryptoGames.RFC7748.x25519Ref (keyPairOf realCrypto synSpkPriv).privateKey.bytes
        (keyPairOf realCrypto synEkAPriv).publicKey.bytes).toList = synDh3Lit := by
      dsimp only [keyPairOf]
      change (CryptoGames.RFC7748.x25519Ref (clampScalar synSpkPriv)
        (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar synEkAPriv))).toList = synDh3Lit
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
      show pqxdhDeriveKeys realCrypto.F synSecretsCleanLit = synCleanDk from rfl, hspqr_b2a]
    apply congrArg Except.ok
    unfold protoSessionNew bobSd ProtoSessionData.ofSession pqSessionOf st0Clean
      initializeRecipientSession SessionState.new SessionState.setSenderChain pqxdhSpqrSession
      ProtoChainData.ofSenderChain ProtoChainKeyData.ofChainKey currentVersion
    simp only [Option.map_some, Option.getD_some, List.map_nil,
      CryptoVerification.LibsignalSpqrV1.spqrV1Session_init,
      show synCleanDk.2.1.index = 0#32 from hdkC_len.2.1]
    rw [keyToBytes32_bytesToKey32 (show synCleanDk.1.length = 32 from hdkC_len.1)]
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
  have hproc : handshakeProcessPrekeyEval natBug38ProtocolOps fs0.entries pm rName lName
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
    rw [show natBug38ProtocolOps.promoteMatch = cliProtocolOps.promoteMatch from rfl,
      hlaws.promoteMatch_none, hpm_ver]
    simp only [show ((4#8 : BitVec 8) == 3#8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hpm_spk, synCleanMsg, hspk_get, hspk_dec, hpm_kpk', hkpk_get, hkpk_dec, hpm_opk,
      hstores.2.1, show realPEParams.C = realCrypto from rfl, hself_f,
      show natBug38ProtocolOps.bobEval = cliProtocolOps.bobEval from rfl]
    rw [hbob_eq]; dsimp only
    rw [hstores.2.2.1, show natBug38ProtocolOps.promotePrev = cliProtocolOps.promotePrev from rfl,
      hlaws.promotePrev_nil_none, hpm_reg]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, synMeB, synCleanMsg]
    have hbob_reg : { bobSd with remoteRegistrationId := 1#32, localRegistrationId := 2#32 } = bobSd := by
      have h1 : bobSd.remoteRegistrationId = 1#32 := rfl
      have h2 : bobSd.localRegistrationId = 2#32 := rfl
      generalize bobSd = sd at h1 h2 ⊢
      cases sd; simp_all
    rw [hbob_reg]
  -- Step 4: Evaluate `evalTryDecryptWithStateNoCommit` + prove `natBug38TryDecryptPred`
  have hsc_cl : LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped
      st0Clean.senderChain := by
    intro sc hsc
    have hsc_eq : st0Clean.senderChain =
        some ⟨keyPairOf realCrypto synSpkPriv, ⟨synCleanDk.2.1.key, 0#32⟩⟩ := rfl
    rw [hsc_eq] at hsc; cases hsc
    change VerifiedLibraries.Common.clampScalarBytes
      (keyPairOf realCrypto synSpkPriv).privateKey.bytes.toList =
      (keyPairOf realCrypto synSpkPriv).privateKey.bytes.toList
    dsimp only [keyPairOf]; rw [hclamp_spk]; exact hcb_spk
  have htr_ok : cliProtocolOps.trExtract bobSd false = .ok tr0Clean := by
    have h := hlaws.trExtract_false (responderRecordExtras synMeB synCleanMsg)
      ⟨.B, st0Clean, 1, [1]⟩ hsc_cl
    rw [exec_trFromSessionState] at h
    exact h
  have hloc_dec : decodeIdentityKey bobSd.localIdentityPublic =
      .ok ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ := by
    unfold decodeIdentityKey
    change (CryptoGames.LibsignalSession.PublicKey.deserialize
      (CryptoVerification.E2E.djbKey (keyPairOf realCrypto synMeB.idPriv).publicKey.bytes)).map
      IdentityKey.mk = _
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]; rfl
  have hrem_dec : decodeIdentityKey bobSd.remoteIdentityPublic =
      .ok ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ := by
    unfold decodeIdentityKey
    change (CryptoGames.LibsignalSession.PublicKey.deserialize
      (CryptoVerification.E2E.djbKey (keyPairOf realCrypto synMeA.idPriv).publicKey.bytes)).map
      IdentityKey.mk = _
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.deserialize_djbKey]; rfl
  have hrem_ne : bobSd.remoteIdentityPublic.isEmpty = false := rfl
  have hself_ev : evalIsSelfSend bobSd lName rName = false := by
    unfold evalIsSelfSend
    rw [hloc_dec, hrem_ne, hrem_dec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact isSameAccountBool_validPair hpair .B
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
  have hcc1 : cliProtocolOps.createChainEval (keyToBytes32 rs0Clean.rootKey)
      synCleanSm.senderRatchetKey (keyPairOf realCrypto synSpkPriv).privateKey =
      .ok (keyToBytes32 synCleanPA.1, ⟨synCleanPA.2, 0#32⟩) := by
    rw [hlaws.createChainEval_eq]
    have h1 := hrc1
    change (rootCreateChain realCrypto (bytesToKey32 synCleanDk.1) synCleanSm.senderRatchetKey
      (keyPairOf realCrypto synSpkPriv).privateKey).map _ = _
    rw [h1]; rfl
  have hdh_eq : evalDhRatchetStep cliProtocolOps rs0Clean synCleanSm.senderRatchetKey
      (keyToBytes32 synRc) = some (rs1, ⟨synCleanPA.2, 0#32⟩) := by
    have h := (evalDhRatchetStep_eq hlaws rs0Clean synCleanSm.senderRatchetKey synRc).1
    rw [h]
    change dhRes.1.toOption.map (fun ck => (dhRes.2, ck)) = _
    rw [hdh_exec]; rfl
  have hserAddrs_eq : serializeProtocolAddresses uuidTryParse
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) = synAddrsAB := by
    have h := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_expected_for realPEParams
      (partyAddress .A) (partyAddress .B) hpair .B
    have heq_ab : (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor realPEParams
        (partyAddress .A) (partyAddress .B)).expectedAddrs .B = synAddrsAB := rfl
    rw [heq_ab] at h
    simpa [rName, rDev, lName, lDev, addrOfParty, CryptoGames.Party.other] using h
  have hmac_t : synCleanSm.verifyMacWithAddresses realCrypto.F synAddrsAB
      tr0Clean.remoteIdentityKey tr0Clean.localIdentityKey
      (evalMkgGenerateKeys realCrypto.F (.seed ((ChainKey.mk synCleanPA.2 0#32).messageKeys
        realCrypto.F)) (spqrFirstSalt realCrypto.F pqrKey0)).macKey = true := by
    change synCleanSm.verifyMacWithAddresses realCrypto.F synAddrsAB
      ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩
      ⟨(keyPairOf realCrypto synMeB.idPriv).publicKey⟩ synCleanMk.macKey = true
    exact hmac
  have hcbc_ok : aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys realCrypto.F
        (.seed ((ChainKey.mk synCleanPA.2 0#32).messageKeys realCrypto.F))
        (spqrFirstSalt realCrypto.F pqrKey0)).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys realCrypto.F
        (.seed ((ChainKey.mk synCleanPA.2 0#32).messageKeys realCrypto.F))
        (spqrFirstSalt realCrypto.F pqrKey0)).iv))
      synCleanSm.ciphertext = some synPlaintext := by
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32,
      CryptoGames.CBC.bytesToBlock_blockToBytesLE]
    exact hcbc
  set sdClean : ProtoSessionData :=
    ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras synMeB synCleanMsg) gClean)
  set sdBug38 : ProtoSessionData :=
    { applyTrProto { tr0Clean with ratchet := rs2, pqrState := tr0Clean.pqrState } bobSd with
      pendingPreKey := none
      pendingKyberPreKey := none }
  have hsdBug38_eq : sdBug38 = { sdClean with pqRatchetState := pqr0 } := by
    dsimp only [sdBug38, sdClean, applyTrProto, bobSd, ProtoSessionData.ofSession, pqSessionOf,
      gClean, sB1, sTaken, TripleRatchet.applyToSessionState,
      SessionState.clearUnacknowledgedPreKeyMessage, tr0Clean, st0Clean,
      initializeRecipientSession, SessionState.new, SessionState.setSenderChain]
    rfl
  have htd_pred : natBug38TryDecryptPred realCrypto.F realPqxdhPrims.K cliProtocolOps
      bobSd pm.message .preKey rName rDev lName lDev (keyToBytes32 synRc) := by
    rw [hpm_msg]
    refine ⟨rfl, ⟨_, hloc_dec⟩, hrem_ne, ⟨_, hrem_dec⟩,
      tr0Clean, ⟨keyPairOf realCrypto synSpkPriv, synCleanDk.2.1⟩,
      keyToBytes32 synCleanPA.1, ⟨synCleanPA.2, 0#32⟩, rs1,
      (ChainKey.mk synCleanPA.2 0#32).messageKeys realCrypto.F, rs2,
      { state := stB1_pq, key := some (spqrFirstMsgKey realCrypto.F pqrKey0) },
      spqrFirstSalt realCrypto.F pqrKey0, synPlaintext,
      by rw [hself_ev]; exact htr_ok, rfl, by decide, rfl, hcc1, hdh_eq, hcmk_clean,
      hSpqrRecv_raw, hSalt0, by rw [hserAddrs_eq]; exact hmac_t, hcbc_ok⟩
  have htry_mut : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K natBug38ProtocolOps
      bobSd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 synRc) = .ok (synPlaintext, sdBug38) := by
    rw [hpm_msg]
    exact evalTryDecryptWithState_noCommit_ok_of realCrypto.F realPqxdhPrims.K natBug38ProtocolOps
      bobSd synCleanSm .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32)
      (keyToBytes32 synRc) tr0Clean rs1 rs2 ⟨synCleanPA.2, 0#32⟩
      ((ChainKey.mk synCleanPA.2 0#32).messageKeys realCrypto.F)
      { state := stB1_pq, key := some (spqrFirstMsgKey realCrypto.F pqrKey0) }
      (spqrFirstSalt realCrypto.F pqrKey0) synAddrsAB synPlaintext
      rfl hself_ev htr_ok rfl hdh_eq hcmk_clean hSpqrRecv_raw hSalt0 hserAddrs_eq rfl hmac_t hcbc_ok
      (hlaws.trSessionAfter_apply _ bobSd)
  have hsdBug38_bnd : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sdBug38 := by
    have hp := LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataParts_reachPqFor hR_clean rfl
    obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ := hp
    refine LibsignalBinary.Proofs.Cli.MainBridge3.sessionDataBounded_of_parts ?_
    rw [hsdBug38_eq]
    exact ⟨h1, h2, h3, h4, by dsimp only; rw [hpqr0_len]; decide, h6, h7, h8, h9⟩
  -- Step 5: `SessionTargetReady` + `handshakeDecPrekeyDom`
  have hready_nat38 : SessionTargetReady realCrypto.F realPqxdhPrims.K natBug38ProtocolOps
      bobSd pm rName rDev lName lDev (keyToBytes32 synRc) := by
    let dkC_dr : SignalPqxdh.DRKey :=
      { rootKey := toU8 synCleanDk.1
        chainKey := toU8 (keyToBytes32 synCleanDk.2.1.key)
        pqrKey := toU8 synCleanDk.2.2 }
    have hclean := (sessionTargetReady_of_bobInit_for hlaws hpair
      (st := synStB0) (k := synKB) (m := synCleanMsg) (dk := dkC_dr) (rc := synRc)
      hcap hparse).1
    have hof_eq : ofU8 dkC_dr.rootKey = synCleanDk.1 ∧
        bytesToKey32 (ofU8 dkC_dr.chainKey) = synCleanDk.2.1.key ∧
        ofU8 dkC_dr.pqrKey = synCleanDk.2.2 :=
      ⟨by simp [dkC_dr, ofU8, toU8, List.map_map, Function.comp_def],
       by simp [dkC_dr, ofU8, toU8, List.map_map, Function.comp_def],
       by simp [dkC_dr, ofU8, toU8, List.map_map, Function.comp_def]⟩
    have hbob_eq_clean :
        ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras synStB0.me synCleanMsg)
          ⟨synStB0.party,
           initializeRecipientSession (pqxdhSpqrSession realPEParams)
             ⟨(keyPairOf realCrypto synStB0.me.idPriv).publicKey⟩ ⟨⟨synCleanMsg.idPub⟩⟩
             (keyPairOf realCrypto synKB.spkPriv)
             (bytesToKey32 (ofU8 dkC_dr.rootKey))
             (bytesToKey32 (ofU8 dkC_dr.chainKey))
             (bytesToKey32 (ofU8 dkC_dr.pqrKey)), 1, [1]⟩) = bobSd := by
      dsimp only [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0Clean, synStB0,
        initializeRecipientSession, SessionState.new, SessionState.setSenderChain]
      rw [hof_eq.1, hof_eq.2.1, hof_eq.2.2]; rfl
    rw [hbob_eq_clean] at hclean
    have htr_pqr : ∀ selfS tr, cliProtocolOps.trExtract bobSd selfS = .ok tr →
        tr.pqrState = pqr0 := fun selfS tr htr => by
      obtain ⟨_, hpqr_tr, _, _⟩ := hlaws.trExtract_ok (responderRecordExtras synMeB synCleanMsg)
        ⟨.B, st0Clean, 1, [1]⟩ selfS tr htr
      exact hpqr_tr
    exact natBug38_sessionTargetReady_of_clean bobSd sdBug38 synPlaintext pqrKey0 pm rName rDev lName
      lDev (keyToBytes32 synRc) (by rw [hpm_msg]; rfl) htr_pqr htd_pred htry_mut hsdBug38_bnd hclean
  have hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K natBug38ProtocolOps
      cliStoresSpqrOps fs0.tree pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 synRc) := by
    obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
    have hcap_val : stdinCapBytes = 1048576 := rfl
    have hcap' : synCleanMsg.bytes.length + 1 ≤ stdinCapBytes := by simpa using hcap
    have hp_len (Q : CryptoGames.Party) :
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
      · rw [show natBug38ProtocolOps.promoteMatch = cliProtocolOps.promoteMatch from rfl,
          hlaws.promoteMatch_none] at hpm'
        injection hpm' with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, (fun h => by cases h), fun _ => ⟨hlaws.archiveCurrBounded_none,
          by rw [show natBug38ProtocolOps.promotePrev = cliProtocolOps.promotePrev from rfl,
            hlaws.promotePrev_nil_none]; decide,
          fun bs hbs => by rw [show natBug38ProtocolOps.promotePrev = cliProtocolOps.promotePrev
            from rfl, hlaws.promotePrev_nil_none] at hbs; cases hbs⟩⟩
      · rw [show fs0.tree.entries = fs0.entries from rfl, hproc] at hpr; injection hpr with h'
        rcases Prod.mk.inj h' with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        refine ⟨hready_nat38, fun pt sd'' hev => ?_, Or.inl rfl⟩
        rw [htry_mut] at hev; injection hev with hev
        rcases Prod.mk.inj hev with ⟨_, rfl⟩
        exact hlaws.sessSerBounded_of_bounded [] sdBug38 (by simp) nofun hsdBug38_bnd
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
  -- Step 6: Session-record length divergence (`serBsBug38.length < serBsClean.length`)
  let serBsClean : List (BitVec 8) := encodeRecordStructure [] (some sdClean)
  let serBsBug38 : List (BitVec 8) := encodeRecordStructure [] (some sdBug38)
  have hserClean_eq_rec : serBsClean =
      encodeRecordUnderExtras (fun _ => responderRecordExtras synMeB synCleanMsg) gClean :=
    Option.some.inj (hlaws.sessEnc_curr hR_clean rfl)
  have hlen_lt : serBsBug38.length < serBsClean.length := by
    dsimp only [serBsBug38, serBsClean]
    rw [hsdBug38_eq]
    exact encodeRecordStructure_pqRatchet_len_lt sdClean pqr0 hpqr0_len hstB1_len
  have hserClean_le : serBsClean.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    rw [hserClean_eq_rec]
    have h1 := reachPqFor_encodeRecord_le_1209331_of_eq hR_clean rfl
    unfold Arm64.FS_SAFE_MAX_FILESIZE; omega
  have hserBug38_le : serBsBug38.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by omega
  have hmk_cli := evalMarkKyberUsed_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStB0)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
    (stdin := wirePrekey :: synCleanMsg.bytes) hpair hdom
    (by intro _ h; cases h) (by intro _ h; cases h) synCleanMsg (by simp [synStB0, synCleanMsg])
  dsimp only at hmk_cli
  rw [← hfs0_eq, hmk_eq] at hmk_cli
  obtain ⟨hmk_ok, hmk_ch⟩ := hmk_cli
  have hpm_bk_eq : pm.baseKey = ⟨synCleanMsg.baseKey⟩ := by rw [hpm_bk]
  set markRes := evalMarkKyberUsed fs0.entries [] [] 1#32 1#32 pm.baseKey
  have hmark_eq : markRes = (true, markRes.2.1, markRes.2.2) := by
    have h1 : markRes.1 = true := by
      dsimp only [markRes]; rw [hpm_bk_eq]; exact hmk_ok
    rcases markRes with ⟨b, a, c⟩; dsimp only at h1; subst h1; rfl
  have hev_pk : handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K natBug38ProtocolOps
      cliStoresSpqrOps fs0.entries pm rName rDev lName lDev [] [] [] [] [] [] []
      (keyToBytes32 synRc) =
      .ok (synPlaintext, [],
        [(rName, pm.identityKey.publicKey.serialize)],
        markRes.2.1, markRes.2.2, [],
        [(addressTextBytes rName rDev, serBsBug38)]) :=
    handshakeDecPrekeyEval_ok_of realCrypto.F realPqxdhPrims.K natBug38ProtocolOps
      cliStoresSpqrOps fs0.entries pm rName rDev lName lDev (keyToBytes32 synRc)
      bobSd sdBug38 synPlaintext markRes.2.1 markRes.2.2 serBsBug38
      hload hproc rfl (by rw [hpm_msg]; rfl) htry_mut hmark_eq rfl
  have hrun_dom : cliRunDom natBug38Hops fs0.tree (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: synCleanMsg.bytes)) (keyToBytes32 synRc) :=
    cliRunDom_recvPrekey_of natBug38Hops fs0.tree rName rDev lName lDev synCleanMsg.bytes
      (keyToBytes32 synRc) pm (hdvr.1 [] nofun) hstores.1 hparse hdom_pk
  have hrun_ok : cliRunEval natBug38Hops fs0.entries (cmdToCallVal cmd rName rDev) {}
      (cmdEffInput cmd (wirePrekey :: synCleanMsg.bytes)) (keyToBytes32 synRc) =
      .ok ({ identityOwn := [],
             identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
             kyberOneTime := markRes.2.1,
             kyberLastResort := markRes.2.2,
             oneTime := [],
             sessions := [(addressTextBytes rName rDev, serBsBug38)] }, synPlaintext) :=
    cliRunEval_recvPrekey_ok natBug38Hops fs0.entries rName rDev lName lDev synCleanMsg.bytes
      (keyToBytes32 synRc) pm synPlaintext _ _ _ _ _ _ hstores.1 hparse hev_pk
  have hcom_mut := commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStB0)
    (coins := keyToBytes32 synRc) (stdin := wirePrekey :: synCleanMsg.bytes)
    (m := synCleanMsg) (cOt := markRes.2.1) (cLr := markRes.2.2)
    (idA := pm.identityKey) (x' := responderRecordExtras synMeB synCleanMsg)
    (g' := gClean) (serBs := serBsBug38)
    hpair hdom hmk_eq (by rw [← hpm_bk_eq] at hmk_ch; exact hmk_ch)
    (fun _ h => by cases h) hserBug38_le
  have hcom_clean := commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStB0)
    (coins := keyToBytes32 synRc) (stdin := wirePrekey :: synCleanMsg.bytes)
    (m := synCleanMsg) (cOt := markRes.2.1) (cLr := markRes.2.2)
    (idA := ⟨⟨synCleanMsg.idPub⟩⟩) (x' := responderRecordExtras synMeB synCleanMsg)
    (g' := gClean) (serBs := encodeRecordUnderExtras (fun _ => responderRecordExtras synMeB synCleanMsg) gClean)
    hpair hdom hmk_eq (by rw [← hpm_bk_eq] at hmk_ch; exact hmk_ch)
    (fun _ h => by cases h) (hserClean_eq_rec ▸ hserClean_le)
  dsimp only at hcom_mut hcom_clean
  rw [show addrOfParty (partyAddress .A) (partyAddress .B) synStB0.party.other =
      partyAddress .A from rfl] at hcom_mut hcom_clean
  rw [← hfs0_eq] at hcom_mut hcom_clean
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom natBug38Hops) (re := cliRunEval natBug38Hops)
    cmd (partyAddress .A) fs0 (keyToBytes32 synRc) (wirePrekey :: synCleanMsg.bytes)
    (validCliAddress_of_pair hpair .A) rfl
    (by simp [keyToBytes32, LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP])
    (by simpa [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd,
          stdinCapBytes, LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP] using hcap)
    (by simp [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    hrun_dom
    (fun st' out hok => by
      rw [hrun_ok] at hok; injection hok with h'
      rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcom_mut.1)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_ok, hclean_model]
  unfold pqxdhExpectedOutcome CryptoVerification.SignalSession.observe
  dsimp -zeta only [Option.map]
  intro hEq
  let stMutStores : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
    { identityOwn := [],
      identityPeers := [(rName, pm.identityKey.publicKey.serialize)],
      kyberOneTime := markRes.2.1,
      kyberLastResort := markRes.2.2,
      oneTime := [],
      sessions := [(addressTextBytes rName rDev, serBsBug38)] }
  have hfs_eq : fsView
      { fs0 with tree :=
        LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresTree fs0.tree stMutStores }
      (sessionFile (partyAddress .A)) =
      filesOf (bug10RecvInp.files ++ encodeDir realPEParams stClean)
        (sessionFile (partyAddress .A)) := by
    have h := congrArg
      (fun o : Outcome => match o with
        | .exited _ _ f => f (sessionFile (partyAddress .A))
        | .aborted => none) hEq
    exact h
  have hclean_fs :
      filesOf (bug10RecvInp.files ++ encodeDir realPEParams stClean)
        (sessionFile (partyAddress .A)) = some serBsClean := by
    have h1 := hcom_clean.2.2.2 rfl
    have h2 := hcom_clean.2.1
    rw [h1] at h2
    rw [encodeDirFor_partyAddress,
      show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) synStB0 cmd [] (keyToBytes32 synRc)
        (wirePrekey :: synCleanMsg.bytes)).files = bug10RecvInp.files by
        dsimp only [bug10RecvInp, cmd]; rw [← pqRecvInputsFor_partyAddress]; rfl] at h2
    rw [hserClean_eq_rec]; exact h2
  dsimp only [synCleanMsg] at hcom_mut
  dsimp only [stMutStores, rName, rDev] at hfs_eq
  rw [hcom_mut.2.1, hclean_fs] at hfs_eq
  have hbytes_eq : serBsBug38 = serBsClean := Option.some.inj hfs_eq
  have hlen_eq : serBsBug38.length = serBsClean.length := congrArg List.length hbytes_eq
  omega

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Witness
