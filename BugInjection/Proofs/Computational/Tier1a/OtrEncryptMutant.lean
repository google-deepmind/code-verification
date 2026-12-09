/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
public import LibsignalBinary.Proofs.Cli.SpqrSend1a
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.Cli.SpqrSendPanic

/-!
# Parameterized `<OutgoingTripleRatchet>::encrypt::<Coins>` (`OtrEncryptMutant`)

Lifts ANY mutant `ChainKey::message_keys`, `ChainKey::next_chain_key`, or
`SignalMessage::new` contract through the unchanged `otrEncryptCoinsAtom`
(`876` bytes), serving all four Tier 1a `send` bugs: `Natural/Bug18`,
`Natural/Bug25`, `Historical/WrongSenderUks`, and
`Historical/WrongReceiverUks`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved CodeAtomLoaded Dfrac Entails
  MachineRegs Reaches SepPersistent SepProp StackBelow emp extract_pers ptsTo
  ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsTo_append ptsTo_va_bound
  ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_intro
  sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageKeyGenerator OutgoingTripleRatchet PublicKey
  ShaCompress SignalMessage SignalProtocolError aesCbcEncrypt
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Error MlKem Send send sendPanicsB spqrDeps spqrHkdfWith spqrV1
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt KeyPairAt OptVecU8Own OutgoingTripleRatchetOwn
  PublicKeyAt RustVecU8Own SignalMessageOwn SignalMessageResultOwn
  vecNoneNicheWord
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  AesHwStorageInv featuresAesStorageSym
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcEncryptSpec aes256CbcEncryptSpec_frameX16
  aes256CbcEncryptSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendLoadedCtx CliSpqrSendPlacement aes256CbcEncryptSym
  allocFormatInnerSym chainKeyMessageKeysSym chainKeyNextChainKeySym
  messageKeyGenGenerateKeysSym otrEncryptCoinsAtom signalMessageNewSym
  spqrSendCoinsAtom
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrErrorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  SendResultOwn SpqrSendSampleNttTerminates
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (
  chainKeyNextChainKeyPanicSpec chainKeyNextChainKeyPanicSpec_frameX16
  chainKeyNextChainKeyPanicSpec_frameX30 reaches_false_elim
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  SampleNttStuckPost sampleNttStuckPost_absorb
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrSendTapeAfter step_atom_call26_enter
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets MessageKeyGeneratorOwn MessageKeysAt OtrValidAddrs
  allocFmtFormatInnerErrSpec messageKeyGenGenerateKeysCallSpec
  spqrSendCoinsSpec spqrSendNextPtrAfter
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  SimdCalleeSavedPreserved aesCbcEncResultOwn_mk_eq blockToBytesLE_len
  calleeSavedPreserved_of_simd_only cmn1_ne_zero_of_lt_pow63
  ctext_length_eq_outLen keyToBytes32_len le_maxOverSpqrMsgLen maxOverSpqrMsgLen
  ofNat64_eq_zero_iff
  otrEncryptPhysNeed otrEncryptSlotsNeed otrEncryptStackNeed
  otrEncrypt_outLen_bounds sendPanicsPureB_of_sendPanicsB
  simdCalleeSavedPreserved_finish simdCalleeSavedPreserved_refl
  simdCalleeSavedPreserved_step simdCalleeSavedPreserved_trans
  spqrSend_dichotomy
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout (
  OptVecU8Rest SignalMessageBackings SpqrErrorRest VecU8TailOwn
  dealloc_block_no_refund_ok freeBlockNoRefundSpec
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  optVecU8Own_of_u64_q0 optVecU8Own_to_u64_q0 reaches_forget_ptsTo
  reaches_forget_vec_data reaches_materialize_pull reaches_merge_uninit
  signalMessageOwn_of_chunks signalMessageOwn_to_chunks
  signalMessageResultOwn_error_invalidState spqrErrorOwn_of_chunks
  spqrErrorOwn_to_chunks spqrErrorOwn_to_raw24 vecU8_backing_split_read
)
open LibsignalBinary.Generated.Cli (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom str1_1_off567Atom
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (leBytes64_word64_exact)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (spqrSend_fmt_bounded)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight
)

/-! ## 0. Parameterized Mutant Operations & Callee Contracts -/

/-- Parameterized operations for `<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
structure OtrMutOps (F : ShaCompress) where
  ckMessageKeys : ChainKey → MessageKeyGenerator := fun ck => ck.messageKeys F
  ckNextChainKey : ChainKey → ChainKey := fun ck =>
    ⟨bytesToKey32 (chainHmac F ck.key chainKeySeed), ck.index + 1⟩
  smNew : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey
        →
      List (BitVec 8) → SignalMessage × Option (List (BitVec 8)) :=
    fun ver macKey addrs rk ctr pctr ct lik rik pq =>
      (SignalMessage.new F protoSignalCodec ver macKey addrs rk ctr pctr ct
        lik rik pq, addrs)
  smDom : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey
        →
      List (BitVec 8) → Prop :=
    fun _ _ _ _ _ _ _ _ _ _ => True

/-- Parameterized pure evaluator matching `OtrMutOps`. -/
def otrEncryptPureOf {F : ShaCompress} (ops : OtrMutOps F) (K : MlKem)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (paddedTape : List (BitVec 8)) :
    Except SignalProtocolError
      ((SignalMessage × Option (List (BitVec 8))) ×
        OutgoingTripleRatchet (List (BitVec 8))) :=
  match (spqrV1 F K).send otr.pqrState paddedTape with
  | Option.none => .error .invalidState
  | Option.some (newPqrState, pqrKey, pqrMsg) =>
    let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    let smPair := ops.smNew otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index
      otr.previousCounter ctext otr.localIdentityKey otr.remoteIdentityKey pqrMsg
    let nextCk := ops.ckNextChainKey otr.senderChainKey
    .ok (smPair, { otr with senderChainKey := nextCk, pqrState := newPqrState })

/-- Parameterized `ChainKey::message_keys` `AbiSpec`. -/
def chainKeyMessageKeysCallSpecOf (ckMsgKeys : ChainKey → MessageKeyGenerator)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗ ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - mallocPhysCost 32 ≤ physAfter ∧
        slotsAvail - mallocSlotsCost 32 ≤ slotsAfter⌝ ∗
      MessageKeyGeneratorOwn block sretPtr .full (ckMsgKeys ck) ∗
      ChainKeyAt ckPtr dqCk ck ∗ heap physAfter slotsAfter

#derive_abi_frames chainKeyMessageKeysCallSpecOf

/-- Parameterized `ChainKey::next_chain_key` `AbiSpec`. -/
def chainKeyNextChainKeyCallSpecOf (ckNext : ChainKey → ChainKey)
    (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      ck.index ≠ BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 36 ∗ ChainKeyAt ckPtr dqCk ck ∗ heap pa sa
  post := fun _ _ =>
    ChainKeyAt sretPtr .full (ckNext ck) ∗ ChainKeyAt ckPtr dqCk ck ∗ heap pa sa

#derive_abi_frames chainKeyNextChainKeyCallSpecOf

/-- Parameterized `SignalMessage::new` `AbiSpec`. -/
def signalMessageNewCallSpecOf
    (smNew : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey
        →
      List (BitVec 8) → SignalMessage × Option (List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
      pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    ⌜rb.x0 = ver.zeroExtend 64 ∧
      rb.x1 = macKeyPtr ∧ rb.x2 = 32#64 ∧
      rb.x3 = localAddrOptPtr ∧ rb.x4 = remoteAddrPtr ∧
      rb.x5 = srkPtr ∧
      rb.x6.truncate 32 = counter ∧ rb.x7.truncate 32 = prevCounter ∧
      rb.x8 = sretPtr ∧
      rb.sp.toNat + 0x30 ≤ 2 ^ 64 ∧
      macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧
      pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo rb.sp .full stackArgsBytes ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
    IdentityKeyAt localIkPtr dqLik localIk ∗
    IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
    ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    let smPair := smNew ver macKey serializedAddrs srk counter prevCounter ct
      localIk remoteIk pqMsg
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤
        slotsAfter⌝ ∗
      SignalMessageResultOwn block sretPtr .full (.ok smPair) ∗
      ptsTo rb.sp .full stackArgsBytes ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn ∗ heap physAfter slotsAfter

#derive_abi_frames signalMessageNewCallSpecOf

/-- Parameterized `otrEncryptCoinsSpec` matching `OtrMutOps`. -/
def otrEncryptCoinsSpecOf {F : ShaCompress} (ops : OtrMutOps F)
    (pl : LinkPlacement) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let padded := coinsTapePad tape
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧
      rb.x2 = ptPtr ∧ rb.x3 = BitVec.ofNat 64 ptext.length ∧
      rb.x4 = localAddrOptPtr ∧ rb.x5 = remoteAddrPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 200 ≤ 2 ^ 64 ∧
      ptPtr.toNat + ptext.length < 2 ^ 64 ∧ ptext.length < 2 ^ 30 ∧
      otr.pqrState.length ≤ 300000 ∧
      TopStateTight F K otr.pqrState ∧
      otr.senderChainKey.index ≠ BitVec.allOnes 32 ∧
      SpqrSendSampleNttTerminates F otr.pqrState padded ∧
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded = false ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗
    OutgoingTripleRatchetOwn block selfPtr .full otr ∗
    ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
    CoinsState pl dqTape nextPtr tape ∗
    (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let padded := coinsTapePad tape
    ∃ₛ physAfter slotsAfter : Nat, ∃ₛ aesSt : BitVec 8,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤
        slotsAfter ∧
        (aesSt = 0xff#8 ∨ aesSt = 1#8)⌝ ∗
      (match otrEncryptPureOf ops K otr ptext serializedAddrs padded with
       | .ok (smPair, otr') =>
         SignalMessageResultOwn block sretPtr .full (.ok smPair) ∗
         OutgoingTripleRatchetOwn block selfPtr .full otr'
       | .error err =>
         SignalMessageResultOwn block sretPtr .full (.error err) ∗
         OutgoingTripleRatchetOwn block selfPtr .full otr) ∗
      ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
      CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
        (spqrSendTapeAfter F K otr.pqrState tape) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) .full aesSt ∗
      SpqrOnceStorageInv pl ∗ heap physAfter slotsAfter

#derive_abi_frames otrEncryptCoinsSpecOf

/-- Minimal callee contract bundle for `otrEncryptCoinsAtom` parameterized by
`OtrMutOps F`. -/
structure CliSpqrSendMutExtDeps (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (ops : OtrMutOps F) : Prop where
  runtime : RuntimeSatisfiesModule pl
  ck_message_keys_ok : ∀ ckPtr sretPtr dqCk ck pa sa,
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpecOf ops.ckMessageKeys m.Heap m.Block ckPtr
        sretPtr dqCk ck pa sa B.ckMessageKeysStack)
  mkg_generate_keys_ok : ∀ mkgPtr optKeyPtr sretPtr mkg salt pa sa,
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr
        sretPtr mkg salt pa sa B.mkgGenerateKeysStack)
  ck_next_chain_key_ok : ∀ ckPtr sretPtr dqCk ck pa sa,
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpecOf ops.ckNextChainKey m.Heap ckPtr sretPtr
        dqCk ck pa sa B.ckNextChainKeyStack)
  signal_message_new_ok :
    ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
      ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
      localIk remoteIk pa sa,
      OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs
        addrOwn →
      ops.smDom ver macKey serializedAddrs srk counter prevCounter ct
        localIk remoteIk pqMsg →
      AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
        (signalMessageNewCallSpecOf ops.smNew m.Heap m.Block macKeyPtr
          localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
          pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
          addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk
          remoteIk pa sa (B.signalMsgNewPhys ct.length pqMsg.length)
          (B.signalMsgNewSlots ct.length pqMsg.length) B.signalMsgNewStack)
  aes256_cbc_encrypt_ok : ∀ sretPtr ptPtr keyPtr ivPtr dqPt dqK dqIv
      pt key iv pa sa,
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr
        dqPt dqK dqIv pt key iv MAX_MALLOC_REQ pa sa m.mallocStackNeed
        B.aesInitStack)
  fmt_inner_err_ok : ∀ piecesPtr argsPtr errPtr sretPtr dqErr err pa sa,
    piecesPtr = pl.atomAddr str1_1_off567Atom.id →
    (match err with
     | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
     | _ => True) →
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr
        sretPtr dqErr err pa sa B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack)

attribute [local simp]
  aes256CbcEncryptSpec_frameX16 aes256CbcEncryptSpec_frameX30
  chainKeyMessageKeysCallSpecOf_frameX16 chainKeyMessageKeysCallSpecOf_frameX30
  chainKeyNextChainKeyCallSpecOf_frameX16 chainKeyNextChainKeyCallSpecOf_frameX30
  signalMessageNewCallSpecOf_frameX16 signalMessageNewCallSpecOf_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  chainKeyNextChainKeyPanicSpec_frameX16 chainKeyNextChainKeyPanicSpec_frameX30

attribute [local irreducible]
  SimdCalleeSavedPreserved SpqrOnceStorageInv
  maxOverSpqrMsgLen ChainKey.messageKeys MessageKeyGenerator.generateKeys
  aesCbcEncrypt SignalMessage.new

/-! ## 1. Pure Byte-Slice & Separation-Logic Helpers -/

private theorem ctx_otr_encrypt_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded
      otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem reaches_trans_ctx_frame {onExit : ProcessOutcome → Prop} {pc :
  BitVec 64}
    {ctx P P1 R : SepProp} [SepPersistent ctx] {mid post : BitVec 64 → SepProp}
    (hpull : P ⊢ P1 ∗ R) (h1 : Reaches onExit pc (ctx ∗ P1) mid)
    (h2 : ∀ pc1, Reaches onExit pc1 (ctx ∗ mid pc1 ∗ R) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  rw [AtomSep.pers_dup_left ctx P]
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right ctx hpull)) ?_
  have hperm : (ctx ∗ ctx ∗ P1 ∗ R) = ((ctx ∗ P1) ∗ (ctx ∗ R)) := by
    sep_perm
  rw [hperm]; refine Reaches.trans (Reaches.frame (ctx ∗ R) h1) fun pc1 => ?_
  have hperm2 : (mid pc1 ∗ ctx ∗ R) = (ctx ∗ mid pc1 ∗ R) := by sep_perm
  rw [hperm2]; exact h2 pc1

private theorem stackBelow_sp_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow; apply pure_sepConj_elim_left; intro h
  exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

private theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16)
  :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem leBytes128_pair_32 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 0) ++ leBytes128 (word128OfBytesLE xs 16) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    List.drop_zero, show (xs.drop 16).take 16 = xs.drop 16 from
      List.take_of_length_le (by simp [h]), List.take_append_drop]

private theorem leBytes128_readSlice_pair_32 {xs : List (BitVec 8)} (h : xs.length =
  32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 16 16) 0) = xs := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_zero, leBytes128_word128_exact (by simp [h]),
    show (xs.drop 16).take 16 = xs.drop 16 from List.take_of_length_le (by
      simp
      [h]),
    leBytes128_word128_exact (by simp [h]), List.take_append_drop]

private theorem leBytes128_append_left {a b : List (BitVec 8)} (ha : a.length = 16)
  :
    leBytes128 (word128OfBytesLE (a ++ b) 0) = a := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ha]), List.drop_zero,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem leBytes128_append_right {a b : List (BitVec 8)} (ha : a.length = 16)
  (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 16) = b := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb]),
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    ha, Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)]

private theorem merge_u64_pair (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) = ptsTo p .full (leBytes64
      a ++ leBytes64 b) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 :=
    leBytes64 b) (by simp)
  rw [show (leBytes64 a).length = 8 by simp] at h; exact h.symm

private theorem merge_u32_pair (p : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) = ptsTo p .full (leBytes32
      a ++ leBytes32 b) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 a) (bs2 :=
    leBytes32 b) (by simp)
  rw [show (leBytes32 a).length = 4 by simp] at h; exact h.symm

private theorem reaches_open_single_vec {onExit : ProcessOutcome → Prop} {pc :
  BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec
      8))
    (hpull : P ⊢ RustVecU8Own block hdrPtr .full bs ∗ R)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64)
          .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              block bufPtr cap) ∗ R) post) :
    Reaches onExit pc P post := by
  have hopen : RustVecU8Own block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64)
          .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              block bufPtr cap)) := by
    unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R hopen)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => Reaches.mono_pre (by
    sep_perm) (hk cap bufPtr h1 h2 h3 h4 h5)

private theorem reaches_unpack_optVecU8 {onExit : ProcessOutcome → Prop} {pc :
  BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (opt : Option (List
      (BitVec 8)))
    (hpull : P ⊢ OptVecU8Own block ptr .full opt ∗ R)
    (hk : ∀ (w0 : BitVec 64) (bs16 : List (BitVec 8)), bs16.length = 16 →
      Reaches onExit pc (ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bs16 ∗
        OptVecU8Rest block opt w0 bs16 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R
    (optVecU8Own_to_u64_q0 block ptr opt))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun w0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bs16 => ?_
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left fun h16 => hk w0 bs16 h16

private theorem reaches_unpack_signalMessage {onExit : ProcessOutcome → Prop} {pc
  : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (src : BitVec 64) (sm : SignalMessage)
      (addrs : Option (List (BitVec 8)))
    (hpull : P ⊢ SignalMessageOwn block src .full sm addrs ∗ R)
    (hk : ∀ (smCap : Nat) (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)),
      smCap < 2 ^ 63 → c0.length = 16 → c1.length = 16 → c2.length = 16 →
        c3.length = 16 →
      c4.length = 16 → c5.length = 16 → c6.length = 16 →
      Reaches onExit pc (ptsToU64 src .full (BitVec.ofNat 64 smCap) ∗
        ptsTo (src + 0x08#64) .full c0 ∗ ptsTo (src + 0x18#64) .full c1 ∗ ptsTo
          (src + 0x28#64) .full c2 ∗
        ptsTo (src + 0x38#64) .full c3 ∗ ptsTo (src + 0x48#64) .full c4 ∗ ptsTo
          (src + 0x58#64) .full c5 ∗
        ptsTo (src + 0x68#64) .full c6 ∗ SignalMessageBackings block sm addrs
          smCap c0 c1 c2 c3 c4 c5 c6 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R
    (signalMessageOwn_to_chunks block src sm addrs))) ?_
  iterate 8 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  iterate 9 rw [sepConj_assoc]
  exact Reaches.pure_left fun ⟨hlt, h0, h1, h2, h3, h4, h5, h6⟩ => hk _ _ _ _ _
    _ _ _ hlt h0 h1 h2 h3 h4 h5 h6

private theorem reaches_ptsTo_bound64 {onExit : ProcessOutcome → Prop} {pc :
  BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} {addr : BitVec 64} {dq : Dfrac}
      {bs : List (BitVec 8)}
    (hne : bs ≠ []) (hpull : P ⊢ ptsTo addr dq bs ∗ R)
    (hk : addr.toNat + bs.length ≤ 2 ^ 64 → Reaches onExit pc (ptsTo addr dq bs
      ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R (extract_pers
    (ptsTo_va_bound (addr := addr) (dq := dq) hne)))) ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun hva => hk (Nat.le_trans hva (by
    decide : USER_VA_LIMIT
    ≤ 2 ^ 64))

-- Forget a `ptsTo` chunk at `base + off` of size `sz` and immediately merge it onto `ptsToUninit base off`.
set_option hygiene false in
local macro "forget_merge" base:term "," off:term "," sz:term "," hlen:term : tactic =>
  `(tactic| (
    refine reaches_forget_ptsTo ($base + BitVec.ofNat 64 $off) $sz (by
      sep_frame;
      exact Entails.rfl) $hlen ?_
    refine reaches_merge_uninit $base $off $sz (by decide) (by
      sep_frame; exact
      Entails.rfl) ?_))

private theorem reclaim_send_sret_88 {onExit : ProcessOutcome → Prop} {pc : BitVec
  64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p w0 : BitVec 64) (b1 b2 b3 b4 : List (BitVec 8))
    (hb1 : b1.length = 16) (hb2 : b2.length = 16) (hb3 : b3.length = 16) (hb4 :
      b4.length = 16)
    (hpull : P ⊢ (ptsToU64 p .full w0 ∗ ptsTo (p + 0x08#64) .full b1 ∗ ptsTo
      (p + 0x18#64) .full b2 ∗
      ptsTo (p + 0x28#64) .full b3 ∗ ptsTo (p + 0x38#64) .full b4 ∗ ptsToUninit
        (p + 0x48#64) 16) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x58 ∗ R) post) : Reaches onExit pc P
      post := by
  refine Reaches.mono_pre hpull ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  forget_merge p, 8, 16, hb1; forget_merge p, 24, 16, hb2; forget_merge p, 40, 16,
    hb3; forget_merge p, 56, 16, hb4
  exact reaches_merge_uninit p 72 16 (by decide) (by sep_cancel) hk

private theorem reclaim_aes_sret_56 {onExit : ProcessOutcome → Prop} {pc : BitVec
  64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p w0 : BitVec 64) (b16 : List (BitVec 8)) (hb16 : b16.length = 16)
    (hpull : P ⊢ (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full b16 ∗
      ptsToUninit (p + 24#64) 32) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 56 ∗ R) post) : Reaches onExit pc P
      post := by
  refine Reaches.mono_pre hpull ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  forget_merge p, 8, 16, hb16
  exact reaches_merge_uninit p 24 32 (by decide) (by sep_cancel) hk

private theorem reclaim_sm_sret_120 {onExit : ProcessOutcome → Prop} {pc : BitVec
  64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p w0 : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (h0 : c0.length = 16) (h1 : c1.length = 16) (h2 : c2.length = 16) (h3 :
      c3.length = 16)
    (h4 : c4.length = 16) (h5 : c5.length = 16) (h6 : c6.length = 16)
    (hpull : P ⊢ (ptsToU64 p .full w0 ∗ ptsTo (p + 0x08#64) .full c0 ∗ ptsTo
      (p + 0x18#64) .full c1 ∗
      ptsTo (p + 0x28#64) .full c2 ∗ ptsTo (p + 0x38#64) .full c3 ∗ ptsTo (p +
        0x48#64) .full c4 ∗
      ptsTo (p + 0x58#64) .full c5 ∗ ptsTo (p + 0x68#64) .full c6) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 120 ∗ R) post) : Reaches onExit pc P
      post := by
  refine Reaches.mono_pre hpull ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  forget_merge p, 8, 16, h0; forget_merge p, 24, 16, h1; forget_merge p, 40, 16, h2
  forget_merge p, 56, 16, h3; forget_merge p, 72, 16, h4; forget_merge p, 88, 16, h5
  refine reaches_forget_ptsTo (p + 0x68#64) 16 (by sep_frame; exact Entails.rfl) h6
    ?_
  exact reaches_merge_uninit p 104 16 (by decide) (by sep_cancel) hk

private theorem reclaim_mid_50_e8 {onExit : ProcessOutcome → Prop} {pc : BitVec
  64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (p w50 : BitVec 64) (b58 b78 b98 : List (BitVec 8)) (wa8 : BitVec 32) (bb0 bd0 :
      List (BitVec 8))
    (h58 : b58.length = 32) (h78 : b78.length = 32) (h98 : b98.length = 16) (hb0 :
      bb0.length = 32) (hd0 : bd0.length = 16)
    (hpull : P ⊢ (ptsToU64 p .full w50 ∗ ptsTo (p + 0x08#64) .full b58 ∗ ptsTo
      (p + 0x28#64) .full b78 ∗
      ptsTo (p + 0x48#64) .full b98 ∗ ptsToU32 (p + 0x58#64) .full wa8 ∗
        ptsToUninit (p + 0x5c#64) 4 ∗
      ptsTo (p + 0x60#64) .full bb0 ∗ ptsTo (p + 0x80#64) .full bd0 ∗
        ptsToUninit (p + 0x90#64) 8) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x98 ∗ R) post) : Reaches onExit pc P
      post := by
  refine Reaches.mono_pre hpull ?_
  refine reaches_forget_ptsTo p 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  forget_merge p, 8, 32, h58; forget_merge p, 40, 32, h78; forget_merge p, 72, 16,
    h98
  forget_merge p, 88, 4, (by simp)
  refine reaches_merge_uninit p 92 4 (by decide) (by sep_frame; exact Entails.rfl)
    ?_
  forget_merge p, 96, 32, hb0; forget_merge p, 128, 16, hd0
  exact reaches_merge_uninit p 144 8 (by decide) (by sep_cancel) hk

/-! ## 2. Shared CPS Pipeline Stages (`0x054..0x0c4`, `0x0c4..0x15c`,
  `0x15c..0x350`, Epilogue) -/

set_option maxHeartbeats 400000 in
/-- Stage A1 (`0x054..0x0c4`): key derivation (`message_keys` + `generate_keys`) and
  AES-256-CBC. -/
private theorem otr_encrypt_054_to_0c4 {onExit : ProcessOutcome → Prop} {pl :
  LinkPlacement}
    {ctx Frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B :
      CliSpqrSendBudgets} {ops : OtrMutOps F}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hext :
      CliSpqrSendMutExtDeps onExit pl ctx m F K B ops)
    (rb : MachineRegs) (sp1 sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr
      stPtr : BitVec 64)
    (dqPt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List
      (BitVec 8))
    (s : Send) (pqrKey : Salt) (stCap pa1 sa1 remStack : Nat)
    (hsp1_al : sp1.toNat % 16 = 0) (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem_ckmk : B.ckMessageKeysStack ≤ remStack) (hrem_mkg :
      B.mkgGenerateKeysStack ≤ remStack)
    (hrem_aes : 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack) ≤
      remStack)
    (hrb_sp : rb.sp = sp1 - 544#64) (hrb_x29 : rb.x29 = sp1) (hrb_x8 : rb.x8 =
      BitVec.ofNat 64 stCap)
    (hrb_x19 : rb.x19 = sretPtr) (hrb_x23 : rb.x23 = (sp1 - 544#64) + 0xe8#64)
      (hrb_x24 : rb.x24 = selfPtr)
    (hrb_x25 : rb.x25 = BitVec.ofNat 64 ptext.length) (hrb_x26 : rb.x26 = ptPtr)
    (hrb_x27 : rb.x27 = remoteAddrPtr) (hrb_x28 : rb.x28 = localAddrOptPtr)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (hpt_len : ptext.length < 2 ^
      30)
    (hskey : s.key = pqrKey.map List.Vector.toList)
    (hpa1 : mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) ≤
      pa1)
    (hsa1 : mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) ≤
      sa1)
    (hk : ∀ (rbM : MachineRegs) (outPtr msgPtr : BitVec 64) (msgCap pa3 sa3 :
      Nat),
      let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
      let outLen := (ptext.length / 16 + 1) * 16
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      rbM.sp = sp1 - 544#64 → rbM.x29 = sp1 → rbM.x19 = sretPtr → rbM.x20 =
        (sp1 - 544#64) + 0x58#64 →
      rbM.x21 = msgPtr → rbM.x22 = BitVec.ofNat 64 s.msg.length → rbM.x23 = (sp1
        - 544#64) + 0xe8#64 →
      rbM.x24 = selfPtr → rbM.x25 = BitVec.ofNat 64 outLen → rbM.x27 =
        remoteAddrPtr → rbM.x28 = localAddrOptPtr →
      SimdCalleeSavedPreserved rb rbM →
      outPtr ≠ 0#64 → outPtr.toNat + ctext.length ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → s.msg.length ≤ msgCap → msgCap < 2 ^ 63 →
        msgPtr.toNat + msgCap ≤ 2 ^ 64 →
      pa1 - mallocPhysCost 32 ≤ pa3 → sa1 - mallocSlotsCost 32 ≤ sa3 →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x0c4#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (sp1 - 544#64) remStack ∗
          ptsToUninit (sp1 - 544#64) 0x30 ∗
          ptsTo ((sp1 - 544#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64
            s.state.length) ++ leBytes64 stPtr) ∗
          ptsToU64 ((sp1 - 544#64) + 0x40#64) .full (BitVec.ofNat 64 stCap) ∗
          ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
          ptsTo ((sp1 - 544#64) + 0x58#64) .full (keyToBytes32 mks.cipherKey) ∗
          ptsTo ((sp1 - 544#64) + 0x78#64) .full (keyToBytes32 mks.macKey) ∗
          ptsTo ((sp1 - 544#64) + 0x98#64) .full (blockToBytesLE mks.iv) ∗
          ptsToU32 ((sp1 - 544#64) + 0xa8#64) .full mks.counter ∗
          ptsToUninit ((sp1 - 544#64) + 0xac#64) 4 ∗
          ptsToU64 ((sp1 - 544#64) + 0xb0#64) .full (BitVec.ofNat 64 outLen) ∗
          ptsTo ((sp1 - 544#64) + 0xb8#64) .full (leBytes64 outPtr ++ leBytes64
            (BitVec.ofNat 64 outLen)) ∗
          ptsToUninit ((sp1 - 544#64) + 0xc8#64) 344 ∗
          ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
          ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap
            s.msg.length ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsTo ptPtr dqPt ptext ∗ ptsToU8 (pl.symAddr featuresAesStorageSym)
            .full 1#8 ∗
          m.Heap (pa3 - mallocPhysCost outLen) (sa3 - mallocSlotsCost outLen) ∗
            Frame) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x054#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsToUninit (sp1 - 544#64) 0x50 ∗ ptsToUninit ((sp1 - 544#64) + 0x58#64)
          0x90 ∗
        ptsToU64 ((sp1 - 544#64) + 0xe8#64) .full (BitVec.ofNat 64 stCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0xf0#64) .full stPtr ∗
        ptsToU64 ((sp1 - 544#64) + 0xf8#64) .full (BitVec.ofNat 64 s.state.length)
          ∗
        RustVecU8Own m.Block ((sp1 - 544#64) + 0x100#64) .full s.msg ∗
        OptVecU8Own m.Block ((sp1 - 544#64) + 0x118#64) .full s.key ∗
        ptsToUninit ((sp1 - 544#64) + 0x130#64) 0xf0 ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsTo ptPtr dqPt ptext ∗ AesHwStorageInv pl ∗ m.Heap pa1 sa1 ∗ Frame)
          post := by
  let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
  let outLen := (ptext.length / 16 + 1) * 16
  let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
  obtain ⟨houtPos, houtLt63, houtMaxReq, _⟩ := otrEncrypt_outLen_bounds hpt_len
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rb = { rb with
      sp := sp1 - 544#64, x29 := sp1, x8 := BitVec.ofNat 64 stCap, x19 := sretPtr,
      x23 := (sp1 - 544#64) + 0xe8#64, x24 := selfPtr, x25 := BitVec.ofNat 64
        ptext.length,
      x26 := ptPtr, x27 := remoteAddrPtr, x28 := localAddrOptPtr } := by
    cases rb
    dsimp only at hrb_sp hrb_x29 hrb_x8 hrb_x19 hrb_x23 hrb_x24 hrb_x25
    dsimp only at hrb_x26 hrb_x27 hrb_x28 ⊢
    subst_vars; rfl
  rw [hrb_eq]
  have hcode := ctx_otr_encrypt_code hctx
  have hven80 := hpl.no_veneers otrEncryptCoinsAtom.id 0x80
  have hven94 := hpl.no_veneers otrEncryptCoinsAtom.id 0x94
  have hvenb4 := hpl.no_veneers otrEncryptCoinsAtom.id 0xb4
  sym_open_inv [RustVecU8Own] as ⟨msgCap, msgPtr⟩
  have hmsgLe : s.msg.length ≤ msgCap := ‹_›; have hmsgLt63 : msgCap < 2 ^ 63 :=
    ‹_›
  have hmsgNe : msgPtr ≠ 0#64 := ‹_›; have hmsgAddrBnd : msgPtr.toNat + msgCap
    ≤ 2 ^ 64 := ‹_›
  refine reaches_unpack_optVecU8 m.Block ((sp1 - 544#64) + 0x118#64) s.key (by
    sep_frame; exact Entails.rfl) ?_
  intro keyW0 keyBs16 hkeyBs16
  have hf0_m := merge_u64_pair ((sp1 - 544#64) + 0xf0#64) stPtr (BitVec.ofNat 64
    s.state.length)
  have h100_m := merge_u64_pair ((sp1 - 544#64) + 0x100#64) (BitVec.ofNat 64 msgCap)
    msgPtr
  have h110_m := merge_u64_pair ((sp1 - 544#64) + 0x110#64) (BitVec.ofNat 64
    s.msg.length) keyW0
  refine Reaches.mono_pre (by
    simp only [↓reduceIte]
    rw [show ((sp1 - 544#64) + 0xf0#64) + 8#64 = (sp1 - 544#64) + 0xf8#64 by
      bv_omega] at hf0_m
    rw [show ((sp1 - 544#64) + 0x110#64) + 8#64 = (sp1 - 544#64) + 0x118#64 by
      bv_omega] at h110_m
    rw [show ((sp1 - 544#64) + 0x100#64) + 16#64 = (sp1 - 544#64) + 0x110#64 by
      bv_omega,
      show ((sp1 - 544#64) + 0x118#64) + 8#64 = (sp1 - 544#64) + 0x120#64 by
        bv_omega]
    sep_rw [hf0_m, h100_m, h110_m, vecU8_backing_split_read m.Block msgPtr msgCap
      s.msg hmsgLe]; exact Entails.rfl) ?_
  sym_steps to 0x080
  have hkey_pack : (ptsToU64 ((sp1 - 544#64) + 0x1f0#64) .full keyW0 ∗
      ptsTo (((sp1 - 544#64) + 0x1f0#64) + 8#64) .full keyBs16 ∗ OptVecU8Rest
        m.Block s.key keyW0 keyBs16) ⊢
      OptVecU8Own m.Block ((sp1 - 544#64) + 0x1f0#64) .full (pqrKey.map
        List.Vector.toList) := by
    rw [← hskey]; exact optVecU8Own_of_u64_q0 m.Block ((sp1 - 544#64) + 0x1f0#64)
      s.key keyW0 keyBs16 (by bv_omega)
  refine Reaches.mono_pre (by
    rw [leBytes128_word128_exact hkeyBs16, show sp1 - 0x30#64 = (sp1 - 544#64) +
      0x1f0#64 by bv_omega,
      show sp1 - 0x28#64 = ((sp1 - 544#64) + 0x1f0#64) + 8#64 by bv_omega]
    sep_rw [hkey_pack]; exact Entails.rfl) ?_
  refine reclaim_send_sret_88 ((sp1 - 544#64) + 0xe8#64) (BitVec.ofNat 64 stCap)
    (leBytes64 stPtr ++ leBytes64 (BitVec.ofNat 64 s.state.length)) (leBytes64
      (BitVec.ofNat 64 msgCap) ++ leBytes64 msgPtr)
    (leBytes64 (BitVec.ofNat 64 s.msg.length) ++ leBytes64 keyW0) keyBs16 (by simp)
      (by simp) (by simp) hkeyBs16
    (by
      rw [show ((sp1 - 544#64) + 0xe8#64) + 0x08#64 = (sp1 - 544#64) + 0xf0#64 by
        bv_omega,
        show ((sp1 - 544#64) + 0xe8#64) + 0x18#64 = (sp1 - 544#64) + 0x100#64 by
          bv_omega,
        show ((sp1 - 544#64) + 0xe8#64) + 0x28#64 = (sp1 - 544#64) + 0x110#64 by
          bv_omega,
        show ((sp1 - 544#64) + 0xe8#64) + 0x38#64 = (sp1 - 544#64) + 0x120#64 by
          bv_omega,
        show ((sp1 - 544#64) + 0xe8#64) + 0x48#64 = (sp1 - 544#64) + 0x130#64 by
          bv_omega]
      sep_frame; exact Entails.rfl) ?_
  sym_call (hext.ck_message_keys_ok (selfPtr + 0x98#64) ((sp1 - 544#64) + 0xe8#64)
    .full otr.senderChainKey pa1 sa1)
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rb)
    hcs
  sym_open_inv as ⟨pa2, sa2⟩; sym_steps to 0x094
  refine Reaches.mono_pre (by
    rw [show sp1 - 0x30#64 = (sp1 - 544#64) + 0x1f0#64 by
    bv_omega]; exact Entails.rfl) ?_
  sym_call (hext.mkg_generate_keys_ok ((sp1 - 544#64) + 0xe8#64) ((sp1 - 544#64) +
    0x1f0#64) ((sp1 - 544#64) + 0x58#64)
    (ops.ckMessageKeys otr.senderChainKey) pqrKey pa2 sa2)
  have hsimd2 := simdCalleeSavedPreserved_step hsimd1 hcs
  sym_open_inv [MessageKeysAt] as ⟨pa3, sa3⟩; sym_steps to 0x0b4
  have hkey32 := keyToBytes32_len mks.cipherKey; have hiv16 := blockToBytesLE_len
    mks.iv
  have hpa3_need : mallocPhysCost outLen ≤ pa3 := by dsimp only [outLen]; omega
  have hsa3_need : mallocSlotsCost outLen ≤ sa3 := by dsimp only [outLen]; omega
  refine Reaches.mono_pre (by
    rw [show ((sp1 - 544#64) + 0x58#64) + 0x20#64 = (sp1 - 544#64) + 0x78#64 by
      bv_omega,
      show ((sp1 - 544#64) + 0x58#64) + 0x40#64 = (sp1 - 544#64) + 0x98#64 by
        bv_omega,
      show ((sp1 - 544#64) + 0x58#64) + 0x50#64 = (sp1 - 544#64) + 0xa8#64 by
        bv_omega]; exact Entails.rfl) ?_
  sym_call (hext.aes256_cbc_encrypt_ok ((sp1 - 544#64) + 0xb0#64) ptPtr ((sp1 -
    544#64) + 0x58#64) ((sp1 - 544#64) + 0x98#64)
    dqPt .full .full ptext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa3
      sa3)
  have hsimd3 := simdCalleeSavedPreserved_step hsimd2 hcs
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (aesCbcEncResultOwn_mk_eq m.Block ((sp1 - 544#64) +
      0xb0#64) mks.cipherKey mks.iv ptext)]
    exact Entails.rfl) ?_
  dsimp only; sym_open_inv as ⟨outPtr⟩; have houtNe : outPtr ≠ 0#64 := ‹_›
  have hctNeNil : ctext ≠ [] := by
    intro hnil; have h0 := ctext_length_eq_outLen mks.cipherKey mks.iv ptext
    change ctext.length = outLen at h0; rw [hnil, List.length_nil] at h0; dsimp only
      [outLen] at h0; omega
  refine reaches_ptsTo_bound64 hctNeNil (addr := outPtr) (bs := ctext) (by
    sep_frame; exact Entails.rfl) ?_
  intro houtBnd
  have hb8_m := merge_u64_pair ((sp1 - 544#64) + 0xb8#64) outPtr (BitVec.ofNat 64
    outLen)
  refine Reaches.mono_pre (by
    rw [show ((sp1 - 544#64) + 0xb0#64) + 8#64 = (sp1 - 544#64) + 0xb8#64 by
      bv_omega,
      show ((sp1 - 544#64) + 0xb0#64) + 16#64 = ((sp1 - 544#64) + 0xb8#64) + 8#64 by
        bv_omega]
    sep_rw [hb8_m]; exact Entails.rfl) ?_
  sym_steps to 0x0c0; sym_branch hbr
  · rw [cmn1_ne_zero_of_lt_pow63 houtLt63] at hbr; cases hbr
  sym_bind_regs rbM
  refine Reaches.mono_pre (by sep_perm)
    (hk rbM outPtr msgPtr msgCap pa3 sa3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCalleeSavedPreserved_finish rbM hsimd3)
      houtNe houtBnd hmsgNe hmsgLe hmsgLt63 hmsgAddrBnd (by omega) (by omega))

set_option maxHeartbeats 400000 in
/-- Stage A2 (`0x0c4..0x15c`): `SignalMessage::new`, stack staging, and `sret`
  reclamation right
before `ChainKey::next_chain_key` (shared by both normal `Ok` and `index = allOnes
  32` panic). -/
private theorem otr_encrypt_0c4_to_15c {onExit : ProcessOutcome → Prop} {pl :
  LinkPlacement}
    {ctx Frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B :
      CliSpqrSendBudgets} {ops : OtrMutOps F}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hext :
      CliSpqrSendMutExtDeps onExit pl ctx m F K B ops)
    (rbM : MachineRegs) (sp1 sretPtr selfPtr localAddrOptPtr remoteAddrPtr outPtr
      msgPtr stPtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (s : Send) (pqrKey : Salt) (stCap msgCap pa3 sa3 remStack : Nat)
    (hsp1_al : sp1.toNat % 16 = 0) (hsp1_bnd : 544 ≤ sp1.toNat) (hrem_sm :
      B.signalMsgNewStack ≤ remStack)
    (hrb_sp : rbM.sp = sp1 - 544#64) (hrb_x29 : rbM.x29 = sp1) (hrb_x19 : rbM.x19 =
      sretPtr)
    (hrb_x20 : rbM.x20 = (sp1 - 544#64) + 0x58#64) (hrb_x21 : rbM.x21 = msgPtr)
    (hrb_x22 : rbM.x22 = BitVec.ofNat 64 s.msg.length) (hrb_x23 : rbM.x23 = (sp1 -
      544#64) + 0xe8#64)
    (hrb_x24 : rbM.x24 = selfPtr) (hrb_x25 : rbM.x25 = BitVec.ofNat 64
      ((ptext.length / 16 + 1) * 16))
    (hrb_x27 : rbM.x27 = remoteAddrPtr) (hrb_x28 : rbM.x28 = localAddrOptPtr)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64) (hpt_len : ptext.length < 2 ^ 30)
      (hmsg_len : s.msg.length ≤ 64)
    (hout_ne : outPtr ≠ 0#64)
    (hout_bnd : outPtr.toNat + (aesCbcEncrypt aes256Enc
      (((ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey).cipherKey)
      (((ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey).iv)
        ptext).length ≤ 2 ^ 64)
    (hmsg_ne : msgPtr ≠ 0#64) (hmsg_le : s.msg.length ≤ msgCap) (hmsg_bnd :
      msgPtr.toNat + msgCap ≤ 2 ^ 64)
    (hpa3 : mallocPhysCost ((ptext.length / 16 + 1) * 16) + maxOverSpqrMsgLen
      (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) ≤ pa3)
    (hsa3 : mallocSlotsCost ((ptext.length / 16 + 1) * 16) + maxOverSpqrMsgLen
      (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) ≤ sa3)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs
      addrOwn)
    (hsmDom : ops.smDom otr.sessionVersion ((ops.ckMessageKeys
      otr.senderChainKey).generateKeys F pqrKey).macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
      (aesCbcEncrypt aes256Enc ((ops.ckMessageKeys otr.senderChainKey).generateKeys
      F pqrKey).cipherKey ((ops.ckMessageKeys otr.senderChainKey).generateKeys F
      pqrKey).iv ptext) otr.localIdentityKey otr.remoteIdentityKey s.msg)
    (hk : ∀ (rbPreCk : MachineRegs) (smCap pa4 sa4 : Nat) (c0 c1 c2 c3 c4 c5 c6 :
      List (BitVec 8)),
      let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
      let outLen := (ptext.length / 16 + 1) * 16
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      let sm := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
          ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg).1
      let outAddrs := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
          ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg).2
      rbPreCk.sp = sp1 - 544#64 → rbPreCk.x29 = sp1 → rbPreCk.x8 = (sp1 -
        544#64) + 0xe8#64 →
      rbPreCk.x0 = selfPtr + 0x98#64 → rbPreCk.x19 = sretPtr → rbPreCk.x21 =
        msgPtr →
      rbPreCk.x23 = (sp1 - 544#64) + 0xe8#64 → rbPreCk.x24 = selfPtr →
        rbPreCk.x25 = BitVec.ofNat 64 outLen →
      rbPreCk.x26 = outPtr → rbPreCk.x27 = BitVec.ofNat 64 smCap →
      SimdCalleeSavedPreserved rbM rbPreCk →
      c0.length = 16 → c1.length = 16 → c2.length = 16 → c3.length = 16 →
        c4.length = 16 → c5.length = 16 → c6.length = 16 →
      pa3 - (mallocPhysCost outLen + maxOverSpqrMsgLen (B.signalMsgNewPhys outLen))
        ≤ pa4 →
      sa3 - (mallocSlotsCost outLen + maxOverSpqrMsgLen (B.signalMsgNewSlots
        outLen)) ≤ sa4 →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x15c#64)
        (ctx ∗ regsOwn rbPreCk ∗ StackBelow (sp1 - 544#64) remStack ∗
          ptsTo (sp1 - 544#64) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64
            ctext.length) ++
            leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64) ++
            leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) ∗
          ptsTo ((sp1 - 544#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64
            s.state.length) ++ leBytes64 stPtr) ∗
          ptsToU64 ((sp1 - 544#64) + 0x40#64) .full (BitVec.ofNat 64 stCap) ∗
          ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
          ptsToU64 ((sp1 - 544#64) + 0x50#64) .full remoteAddrPtr ∗
          ptsTo ((sp1 - 544#64) + 0x58#64) .full (keyToBytes32 mks.cipherKey) ∗
          ptsTo ((sp1 - 544#64) + 0x78#64) .full (keyToBytes32 mks.macKey) ∗
          ptsTo ((sp1 - 544#64) + 0x98#64) .full (blockToBytesLE mks.iv) ∗
          ptsToU32 ((sp1 - 544#64) + 0xa8#64) .full mks.counter ∗
          ptsToUninit ((sp1 - 544#64) + 0xac#64) 4 ∗
          ptsTo ((sp1 - 544#64) + 0xb0#64) .full (leBytes128 (word128OfBytesLE c0 0)
            ++ leBytes128 (word128OfBytesLE c1 0)) ∗
          ptsTo ((sp1 - 544#64) + 0xd0#64) .full (leBytes128 (word128OfBytesLE c2
            0)) ∗
          ptsToUninit ((sp1 - 544#64) + 0xe0#64) 8 ∗
          ptsToUninit ((sp1 - 544#64) + 0xe8#64) 120 ∗
          PublicKeyAt ((sp1 - 544#64) + 0x160#64) .full
            otr.senderRatchetKey.publicKey ∗
          ptsTo ((sp1 - 544#64) + 0x180#64) .full (c3 ++ c4) ∗
          ptsTo ((sp1 - 544#64) + 0x1a0#64) .full (c5 ++ c6) ∗
          ptsTo ((sp1 - 544#64) + 0x1c0#64) .full (c0 ++ c1) ∗
          ptsTo ((sp1 - 544#64) + 0x1e0#64) .full c2 ∗
          ptsToUninit ((sp1 - 544#64) + 0x1f0#64) 0x30 ∗
          SignalMessageBackings m.Block sm outAddrs smCap c0 c1 c2 c3 c4 c5 c6 ∗
          ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗ ptsTo msgPtr .full
            s.msg ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          addrOwn ∗ m.Heap pa4 sa4 ∗ Frame) post) :
    let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
    let outLen := (ptext.length / 16 + 1) * 16
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x0c4#64)
      (ctx ∗ regsOwn rbM ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsToUninit (sp1 - 544#64) 0x30 ∗
        ptsTo ((sp1 - 544#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64
          s.state.length) ++ leBytes64 stPtr) ∗
        ptsToU64 ((sp1 - 544#64) + 0x40#64) .full (BitVec.ofNat 64 stCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0x50#64) .full remoteAddrPtr ∗
        ptsTo ((sp1 - 544#64) + 0x58#64) .full (keyToBytes32 mks.cipherKey) ∗
        ptsTo ((sp1 - 544#64) + 0x78#64) .full (keyToBytes32 mks.macKey) ∗
        ptsTo ((sp1 - 544#64) + 0x98#64) .full (blockToBytesLE mks.iv) ∗
        ptsToU32 ((sp1 - 544#64) + 0xa8#64) .full mks.counter ∗
        ptsToUninit ((sp1 - 544#64) + 0xac#64) 4 ∗
        ptsToU64 ((sp1 - 544#64) + 0xb0#64) .full (BitVec.ofNat 64 outLen) ∗
        ptsTo ((sp1 - 544#64) + 0xb8#64) .full (leBytes64 outPtr ++ leBytes64
          (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit ((sp1 - 544#64) + 0xc8#64) 344 ∗
        ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗ ptsTo msgPtr .full
          s.msg ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        addrOwn ∗ m.Heap (pa3 - mallocPhysCost outLen) (sa3 - mallocSlotsCost
          outLen) ∗ Frame) post := by
  dsimp only
  let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
  let outLen := (ptext.length / 16 + 1) * 16
  let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
  let sm := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
      ctext
    otr.localIdentityKey otr.remoteIdentityKey s.msg).1
  let outAddrs := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
      ctext
    otr.localIdentityKey otr.remoteIdentityKey s.msg).2
  obtain ⟨_, _, _, hsmMaxReqFn⟩ := otrEncrypt_outLen_bounds hpt_len
  have hctLenEq : ctext.length = outLen := ctext_length_eq_outLen mks.cipherKey
    mks.iv ptext
  have hsmMaxReq : ctext.length + s.msg.length + 256 ≤ MAX_MALLOC_REQ := by
    rw [hctLenEq]; exact hsmMaxReqFn hmsg_len
  have hsmPhysLe := le_maxOverSpqrMsgLen (B.signalMsgNewPhys outLen) hmsg_len
  have hsmSlotsLe := le_maxOverSpqrMsgLen (B.signalMsgNewSlots outLen) hmsg_len
  have hsmPhysOk : B.signalMsgNewPhys ctext.length s.msg.length ≤ pa3 -
    mallocPhysCost outLen := by rw [hctLenEq]; dsimp only [outLen] at *; omega
  have hsmSlotsOk : B.signalMsgNewSlots ctext.length s.msg.length ≤ sa3 -
    mallocSlotsCost outLen := by rw [hctLenEq]; dsimp only [outLen] at *; omega
  have hmsgSliceBnd : msgPtr.toNat + s.msg.length ≤ 2 ^ 64 := by omega
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rbM = { rbM with
      sp := sp1 - 544#64, x29 := sp1, x19 := sretPtr, x20 := (sp1 - 544#64) +
        0x58#64,
      x21 := msgPtr, x22 := BitVec.ofNat 64 s.msg.length, x23 := (sp1 - 544#64) +
        0xe8#64, x24 := selfPtr,
      x25 := BitVec.ofNat 64 outLen, x27 := remoteAddrPtr, x28 := localAddrOptPtr } := by
    cases rbM
    dsimp only [outLen] at hrb_sp hrb_x29 hrb_x19 hrb_x20 hrb_x21 hrb_x22
    dsimp only [outLen] at hrb_x23 hrb_x24 hrb_x25 hrb_x27 hrb_x28 ⊢
    subst_vars; rfl
  rw [hrb_eq]
  have hcode := ctx_otr_encrypt_code hctx
  have hven108 := hpl.no_veneers otrEncryptCoinsAtom.id 0x108
  sym_open_inv [KeyPairAt, PublicKeyAt, ChainKeyAt]
  have hb8_u32 := merge_u32_pair (selfPtr + 0xb8#64) otr.senderChainKey.index
    otr.previousCounter
  refine Reaches.mono_pre (by
    rw [show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by
      rw [BitVec.add_assoc]; rfl]
    rw [show (selfPtr + 0xb8#64) + 4#64 = selfPtr + 0xbc#64 by
      rw [BitVec.add_assoc]; rfl] at hb8_u32
    sep_rw [hb8_u32]; exact Entails.rfl) ?_
  sym_steps to 0x108
  have hsrk_pack : ptsTo ((sp1 - 544#64) + 0x160#64) .full
    otr.senderRatchetKey.publicKey.bytes.toList ⊢
      PublicKeyAt ((sp1 - 544#64) + 0x160#64) .full otr.senderRatchetKey.publicKey :=
    pure_sepConj_intro_left (by bv_omega) Entails.rfl
  have hkp_pack : (ptsTo (selfPtr + 0x18#64) .full
    otr.senderRatchetKey.publicKey.bytes.toList ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.PrivateKeyAt ((selfPtr + 0x18#64) +
        32#64) .full otr.senderRatchetKey.privateKey) ⊢
      KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey := by
    unfold KeyPairAt PublicKeyAt
    exact pure_sepConj_intro_left (by omega) (sepConj_mono_left _
      (pure_sepConj_intro_left (by omega) Entails.rfl))
  have hck_repack : (ptsTo (selfPtr + 0x98#64) .full (keyToBytes32
    otr.senderChainKey.key) ∗
      ptsTo (selfPtr + 0xb8#64) .full (leBytes32 otr.senderChainKey.index ++
        leBytes32 otr.previousCounter)) ⊢
      (ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗ ptsToU32 (selfPtr
        + 0xbc#64) .full otr.previousCounter) := by
    have hs := hb8_u32.symm
    rw [show (selfPtr + 0xb8#64) + 4#64 = selfPtr + 0xbc#64 by
      rw [BitVec.add_assoc]; rfl] at hs; rw [hs]; unfold ChainKeyAt
    rw [show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by
      rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
    exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl)
  have hstackArgs :
      (ptsTo (sp1 - 544#64) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64
        outLen)) ∗
        ptsTo ((sp1 - 544#64) + 0x10#64) .full (leBytes64 (selfPtr + 0x58#64) ++
          leBytes64 (selfPtr + 0x78#64)) ∗
        ptsTo ((sp1 - 544#64) + 0x20#64) .full (leBytes64 msgPtr ++ leBytes64
          (BitVec.ofNat 64 s.msg.length))) =
      ptsTo (sp1 - 544#64) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64
        ctext.length) ++
        leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64) ++
        leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) := by
    rw [hctLenEq]
    have h1 := ptsTo_append (addr := sp1 - 544#64) (dq := .full)
      (bs1 := leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen))
      (bs2 := leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64)) (by
        simp)
    rw [show (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)).length = 16 by
      simp] at h1
    have h2 := ptsTo_append (addr := sp1 - 544#64) (dq := .full)
      (bs1 := (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ++
        (leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64)))
      (bs2 := leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) (by
        simp)
    rw [show ((leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ++
      (leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64))).length = 32 by
        simp] at h2
    simp only [List.append_assoc] at h1 h2 ⊢; rw [← sepConj_assoc, ← h1, ←
      h2]
  refine Reaches.mono_pre (by
    rw [leBytes128_readSlice_pair_32 (List.Vector.toList_length
      otr.senderRatchetKey.publicKey.bytes),
      show sp1 - 0xc0#64 = (sp1 - 544#64) + 0x160#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
      show (sp1 - 544#64) + BitVec.ofNat 64 (88 + 32) = (sp1 - 544#64) + 0x78#64
        from rfl]
    sep_rw [hsrk_pack, hkp_pack, hck_repack, hstackArgs]; exact Entails.rfl) ?_
  sym_call (hext.signal_message_new_ok ((sp1 - 544#64) + 0x78#64) localAddrOptPtr
    remoteAddrPtr ((sp1 - 544#64) + 0x160#64)
    outPtr (selfPtr + 0x58#64) (selfPtr + 0x78#64) msgPtr ((sp1 - 544#64) + 0xe8#64)
    .full .full .full .full .full .full otr.sessionVersion mks.macKey addrOwn
      serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
      ctext s.msg
    otr.localIdentityKey otr.remoteIdentityKey (pa3 - mallocPhysCost outLen) (sa3 -
      mallocSlotsCost outLen) haddr hsmDom)
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rbM)
    hcs
  sym_open_inv as ⟨pa4, sa4⟩; dsimp only [SignalMessageResultOwn]
  refine reaches_unpack_signalMessage m.Block ((sp1 - 544#64) + 0xe8#64) sm outAddrs
    (by sep_frame; exact Entails.rfl) ?_
  intro smCap c0 c1 c2 c3 c4 c5 c6 hsmCapLt hc0 hc1 hc2 hc3 hc4 hc5 hc6
  refine reclaim_aes_sret_56 ((sp1 - 544#64) + 0xb0#64) (BitVec.ofNat 64 outLen)
    (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) (by simp)
    (by
      rw [show ((sp1 - 544#64) + 0xb0#64) + 24#64 = (sp1 - 544#64) + 0xc8#64 by
        rw [BitVec.add_assoc]; rfl]
      sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x128; sym_branch hbr
  · rw [cmn1_ne_zero_of_lt_pow63 hsmCapLt] at hbr; cases hbr
  sym_steps to 0x15c; sym_bind_regs rbPreCk
  refine reclaim_sm_sret_120 ((sp1 - 544#64) + 0xe8#64) (BitVec.ofNat 64 smCap) c0
    c1 c2 c3 c4 c5 c6
    hc0 hc1 hc2 hc3 hc4 hc5 hc6 (by sep_frame; exact Entails.rfl) ?_
  have hpa4_le : pa3 - (mallocPhysCost outLen + maxOverSpqrMsgLen
    (B.signalMsgNewPhys outLen)) ≤ pa4 := by
    rw [ctext_length_eq_outLen] at *; dsimp only [outLen] at *; omega
  have hsa4_le : sa3 - (mallocSlotsCost outLen + maxOverSpqrMsgLen
    (B.signalMsgNewSlots outLen)) ≤ sa4 := by
    rw [ctext_length_eq_outLen] at *; dsimp only [outLen] at *; omega
  refine Reaches.mono_pre (by
    rw [leBytes128_word128_exact hc0, leBytes128_word128_exact hc1,
      leBytes128_word128_exact hc2,
      leBytes128_word128_exact hc3, leBytes128_word128_exact hc4,
        leBytes128_word128_exact hc5, leBytes128_word128_exact hc6,
      show ((sp1 - 544#64) + 0xb0#64) + 32#64 = (sp1 - 544#64) + 0xd0#64 by
        rw [BitVec.add_assoc]; rfl,
      show ((sp1 - 544#64) + 0xd0#64) + 16#64 = (sp1 - 544#64) + 0xe0#64 by
        rw [BitVec.add_assoc]; rfl,
      show (((((sp1 - 544#64) + 200#64) + 184#64) + 32#64) + 32#64 + 32#64 + 16#64)
        = (sp1 - 544#64) + 0x1f0#64 by simp only [BitVec.add_assoc]; rfl,
      show (((((sp1 - 544#64) + 200#64) + 184#64) + 32#64) + 32#64 + 32#64) = (sp1 -
        544#64) + 0x1e0#64 by simp only [BitVec.add_assoc]; rfl,
      show ((((sp1 - 544#64) + 200#64) + 184#64) + 32#64 + 32#64) = (sp1 - 544#64) +
        0x1c0#64 by simp only [BitVec.add_assoc]; rfl,
      show (((sp1 - 544#64) + 200#64) + 184#64 + 32#64) = (sp1 - 544#64) + 0x1a0#64 by
        simp only [BitVec.add_assoc]; rfl,
      show ((sp1 - 544#64) + 200#64) + 184#64 = (sp1 - 544#64) + 0x180#64 by
        rw [BitVec.add_assoc]; rfl]
    sep_perm)
    (hk rbPreCk smCap pa4 sa4 c0 c1 c2 c3 c4 c5 c6 rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl
      (simdCalleeSavedPreserved_finish rbPreCk hsimd1)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hpa4_le hsa4_le)

set_option maxHeartbeats 400000 in
/-- Stage B (`0x15c..0x350`): `ChainKey::next_chain_key`, state write-back, temp
  deallocs, and
scratch-frame free on the non-panicking `Ok(s)` path. -/
private theorem otr_encrypt_15c_to_350 {onExit : ProcessOutcome → Prop} {pl :
  LinkPlacement}
    {ctx Frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B :
      CliSpqrSendBudgets} {ops : OtrMutOps F}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx) (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m F K B ops)
    (rbPreCk : MachineRegs) (sp1 sretPtr selfPtr outPtr msgPtr stPtr remoteAddrPtr :
      BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pad7_otr : List (BitVec 8))
    (ptext : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (s : Send) (pqrKey : Salt) (stCap msgCap smCap pa4 sa4 remStack : Nat)
    (c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8))
    (hsp1_al : sp1.toNat % 16 = 0) (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem_nextck : B.ckNextChainKeyStack ≤ remStack) (hrem_free : m.freeStackNeed
      ≤ remStack)
    (hrb_sp : rbPreCk.sp = sp1 - 544#64) (hrb_x29 : rbPreCk.x29 = sp1)
    (hrb_x8 : rbPreCk.x8 = (sp1 - 544#64) + 0xe8#64) (hrb_x0 : rbPreCk.x0 = selfPtr
      + 0x98#64)
    (hrb_x19 : rbPreCk.x19 = sretPtr) (hrb_x21 : rbPreCk.x21 = msgPtr)
    (hrb_x23 : rbPreCk.x23 = (sp1 - 544#64) + 0xe8#64) (hrb_x24 : rbPreCk.x24 =
      selfPtr)
    (hrb_x25 : rbPreCk.x25 = BitVec.ofNat 64 ((ptext.length / 16 + 1) * 16))
    (hrb_x26 : rbPreCk.x26 = outPtr) (hrb_x27 : rbPreCk.x27 = BitVec.ofNat 64 smCap)
    (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 200
      ≤ 2 ^ 64)
    (hpad7 : pad7_otr.length = 7) (hpt_len : ptext.length < 2 ^ 30)
    (hidx : otr.senderChainKey.index ≠ BitVec.allOnes 32)
    (hout_ne : outPtr ≠ 0#64) (hmsg_ne : msgPtr ≠ 0#64) (hmsg_le : s.msg.length
      ≤ msgCap) (hmsg_lt63 : msgCap < 2 ^ 63)
    (hst_le : s.state.length ≤ stCap) (hst_lt63 : stCap < 2 ^ 63) (hst_ne : stPtr
      ≠ 0#64) (hst_bnd : stPtr.toNat + stCap ≤ 2 ^ 64)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16) (hc3 :
      c3.length = 16)
    (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 16)
    (hk : ∀ rb2 : MachineRegs,
      let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      let sm := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
          ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg).1
      let outAddrs := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
          ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg).2
      let nextCk : ChainKey := ops.ckNextChainKey otr.senderChainKey
      let otr' : OutgoingTripleRatchet (List (BitVec 8)) := { otr with
        senderChainKey := nextCk, pqrState := s.state }
      rb2.sp = sp1 → SimdCalleeSavedPreserved rbPreCk rb2 →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow sp1 (remStack + 544) ∗
          SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, outAddrs)) ∗
          OutgoingTripleRatchetOwn m.Block selfPtr .full otr' ∗ m.Heap pa4 sa4 ∗
            Frame) post) :
    let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
    let outLen := (ptext.length / 16 + 1) * 16
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    let sm := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
        ctext
      otr.localIdentityKey otr.remoteIdentityKey s.msg).1
    let outAddrs := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
        ctext
      otr.localIdentityKey otr.remoteIdentityKey s.msg).2
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x15c#64)
      (ctx ∗ regsOwn rbPreCk ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsTo (sp1 - 544#64) .full (leBytes64 outPtr ++ leBytes64 (BitVec.ofNat 64
          ctext.length) ++
          leBytes64 (selfPtr + 0x58#64) ++ leBytes64 (selfPtr + 0x78#64) ++
          leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 s.msg.length)) ∗
        ptsTo ((sp1 - 544#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64
          s.state.length) ++ leBytes64 stPtr) ∗
        ptsToU64 ((sp1 - 544#64) + 0x40#64) .full (BitVec.ofNat 64 stCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
        ptsToU64 ((sp1 - 544#64) + 0x50#64) .full remoteAddrPtr ∗
        ptsTo ((sp1 - 544#64) + 0x58#64) .full (keyToBytes32 mks.cipherKey) ∗
        ptsTo ((sp1 - 544#64) + 0x78#64) .full (keyToBytes32 mks.macKey) ∗
        ptsTo ((sp1 - 544#64) + 0x98#64) .full (blockToBytesLE mks.iv) ∗
        ptsToU32 ((sp1 - 544#64) + 0xa8#64) .full mks.counter ∗
        ptsToUninit ((sp1 - 544#64) + 0xac#64) 4 ∗
        ptsTo ((sp1 - 544#64) + 0xb0#64) .full (leBytes128 (word128OfBytesLE c0 0)
          ++ leBytes128 (word128OfBytesLE c1 0)) ∗
        ptsTo ((sp1 - 544#64) + 0xd0#64) .full (leBytes128 (word128OfBytesLE c2 0))
          ∗
        ptsToUninit ((sp1 - 544#64) + 0xe0#64) 8 ∗
        ptsToUninit ((sp1 - 544#64) + 0xe8#64) 120 ∗
        PublicKeyAt ((sp1 - 544#64) + 0x160#64) .full otr.senderRatchetKey.publicKey
          ∗
        ptsTo ((sp1 - 544#64) + 0x180#64) .full (c3 ++ c4) ∗
        ptsTo ((sp1 - 544#64) + 0x1a0#64) .full (c5 ++ c6) ∗
        ptsTo ((sp1 - 544#64) + 0x1c0#64) .full (c0 ++ c1) ∗
        ptsTo ((sp1 - 544#64) + 0x1e0#64) .full c2 ∗
        ptsToUninit ((sp1 - 544#64) + 0x1f0#64) 0x30 ∗
        ptsToUninit sretPtr 120 ∗
        RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
        (if stCap = 0 then emp else ptsTo stPtr .full s.state ∗
          ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap -
            s.state.length) ∗ m.Block stPtr stCap) ∗
        SignalMessageBackings m.Block sm outAddrs smCap c0 c1 c2 c3 c4 c5 c6 ∗
        ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
        ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap s.msg.length
          ∗
        KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
        IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
        ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
        ptsTo (selfPtr + 0xc1#64) .full pad7_otr ∗ m.Heap pa4 sa4 ∗ Frame) post := by
  dsimp only
  let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
  let outLen := (ptext.length / 16 + 1) * 16
  let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
  let sm := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
      ctext
    otr.localIdentityKey otr.remoteIdentityKey s.msg).1
  let outAddrs := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
      ctext
    otr.localIdentityKey otr.remoteIdentityKey s.msg).2
  let nextCk : ChainKey := ops.ckNextChainKey otr.senderChainKey
  let otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
    { otr with senderChainKey := nextCk, pqrState := s.state }
  obtain ⟨houtPos, houtLt63, _, _⟩ := otrEncrypt_outLen_bounds hpt_len
  have hct_len : ctext.length = outLen := ctext_length_eq_outLen mks.cipherKey
    mks.iv ptext
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rbPreCk = { rbPreCk with
      sp := sp1 - 544#64, x29 := sp1, x8 := (sp1 - 544#64) + 0xe8#64,
      x0 := selfPtr + 0x98#64, x19 := sretPtr, x21 := msgPtr, x23 := (sp1 - 544#64)
        + 0xe8#64, x24 := selfPtr,
      x25 := BitVec.ofNat 64 outLen, x26 := outPtr, x27 := BitVec.ofNat 64 smCap } := by
    cases rbPreCk
    dsimp only [outLen] at hrb_sp hrb_x29 hrb_x8 hrb_x0 hrb_x19 hrb_x21 hrb_x23
    dsimp only [outLen] at hrb_x24 hrb_x25 hrb_x26 hrb_x27 ⊢
    subst_vars; rfl
  conv in regsOwn rbPreCk => rw [hrb_eq]
  have hcode := ctx_otr_encrypt_code hctx
  have hven15c := hpl.no_veneers otrEncryptCoinsAtom.id 0x15c
  have hven184 := hpl.no_veneers otrEncryptCoinsAtom.id 0x184
  have hven1d8 := hpl.no_veneers otrEncryptCoinsAtom.id 0x1d8
  have hven348 := hpl.no_veneers otrEncryptCoinsAtom.id 0x348
  sym_call (hext.ck_next_chain_key_ok (selfPtr + 0x98#64) ((sp1 - 544#64) + 0xe8#64)
    .full otr.senderChainKey pa4 sa4)
  have hsimd0 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl
    rbPreCk) hcs
  refine reaches_forget_ptsTo (sp1 - 544#64) 0x30 (by sep_frame; exact Entails.rfl)
    (by simp) ?_
  sym_open_inv [PublicKeyAt]
  refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x160#64) 32 (by
    sep_frame; exact
    Entails.rfl)
    (List.Vector.toList_length otr.senderRatchetKey.publicKey.bytes) ?_
  refine reaches_merge_uninit ((sp1 - 544#64) + 0x10c#64) 84 32 (by decide)
    (by rw [show ((sp1 - 544#64) + 0x10c#64) + 84#64 = (sp1 - 544#64) + 0x160#64 by
      rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
  refine reclaim_mid_50_e8 ((sp1 - 544#64) + 0x50#64) remoteAddrPtr
    (keyToBytes32 mks.cipherKey) (keyToBytes32 mks.macKey) (blockToBytesLE mks.iv)
      mks.counter
    (leBytes128 (word128OfBytesLE c0 0) ++ leBytes128 (word128OfBytesLE c1 0))
      (leBytes128 (word128OfBytesLE c2 0))
    (keyToBytes32_len mks.cipherKey) (keyToBytes32_len mks.macKey)
      (blockToBytesLE_len mks.iv) (by simp) (by simp)
    (by
      rw [show ((sp1 - 544#64) + 0x50#64) + 0x08#64 = (sp1 - 544#64) + 0x58#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x28#64 = (sp1 - 544#64) + 0x78#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x48#64 = (sp1 - 544#64) + 0x98#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x58#64 = (sp1 - 544#64) + 0xa8#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x5c#64 = (sp1 - 544#64) + 0xac#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x60#64 = (sp1 - 544#64) + 0xb0#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x80#64 = (sp1 - 544#64) + 0xd0#64 by
          rw [BitVec.add_assoc]; rfl,
        show ((sp1 - 544#64) + 0x50#64) + 0x90#64 = (sp1 - 544#64) + 0xe0#64 by
          rw [BitVec.add_assoc]; rfl]
      sep_frame; exact Entails.rfl) ?_
  have h30_split : ptsTo ((sp1 - 544#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat
    64 s.state.length) ++ leBytes64 stPtr) =
      (ptsToU64 ((sp1 - 544#64) + 0x30#64) .full (BitVec.ofNat 64 s.state.length)
        ∗ ptsToU64 ((sp1 - 544#64) + 0x38#64) .full stPtr) := by
    have h := ptsTo_append (addr := (sp1 - 544#64) + 0x30#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 s.state.length)) (bs2 := leBytes64 stPtr)
        (by simp)
    rwa [show (leBytes64 (BitVec.ofNat 64 s.state.length)).length = 8 by simp,
      show ((sp1 - 544#64) + 0x30#64) + 8#64 = (sp1 - 544#64) + 0x38#64 by
        rw [BitVec.add_assoc]; rfl] at h
  have h38_m := merge_u64_pair ((sp1 - 544#64) + 0x38#64) stPtr (BitVec.ofNat 64
    stCap)
  rw [show ((sp1 - 544#64) + 0x38#64) + 8#64 = (sp1 - 544#64) + 0x40#64 by
    rw [BitVec.add_assoc]; rfl] at h38_m
  sym_open_inv [ChainKeyAt, RustVecU8Own] as ⟨oldCap, oldPtr⟩
  have holdLe : otr.pqrState.length ≤ oldCap := by omega
  have holdKey32 : (keyToBytes32 otr.senderChainKey.key).length = 32 :=
    keyToBytes32_len otr.senderChainKey.key
  have hnextKey32 : (keyToBytes32 (ops.ckNextChainKey
    otr.senderChainKey).key).length = 32 := keyToBytes32_len _
  have hnextKey32' : (keyToBytes32 nextCk.key).length = 32 := keyToBytes32_len
    nextCk.key
  have hck98_split : ptsTo (selfPtr + 0x98#64) .full (keyToBytes32
    otr.senderChainKey.key) =
      (ptsTo (selfPtr + 0x98#64) .full ((keyToBytes32 otr.senderChainKey.key).take
        16) ∗
        ptsTo (selfPtr + 0xa8#64) .full ((keyToBytes32 otr.senderChainKey.key).drop
          16)) := by
    conv_lhs => rw [← List.take_append_drop 16 (keyToBytes32
      otr.senderChainKey.key)]
    have h := ptsTo_append (addr := selfPtr + 0x98#64) (dq := .full)
      (bs1 := (keyToBytes32 otr.senderChainKey.key).take 16) (bs2 := (keyToBytes32
        otr.senderChainKey.key).drop 16) (by simp [holdKey32])
    rwa [show ((keyToBytes32 otr.senderChainKey.key).take 16).length = 16 by simp
      [holdKey32],
      show (selfPtr + 0x98#64) + 16#64 = selfPtr + 0xa8#64 by bv_omega] at h
  refine Reaches.mono_pre (by
    simp only [↓reduceIte]
    rw [show ((sp1 - 544#64) + 0xe8#64) + 0x20#64 = (sp1 - 544#64) + 0x108#64 by
      bv_omega,
      show (selfPtr + 0x98#64) + 0x20#64 = selfPtr + 0xb8#64 by bv_omega]
    sep_rw [h30_split, h38_m, hck98_split]; exact Entails.rfl) ?_
  sym_steps to 0x178
  have hw_lo : AtomSep.Pure.writeSlice ((keyToBytes32 otr.senderChainKey.key).take
    16) 0
      (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0)) = leBytes128
        (word128OfBytesLE (keyToBytes32 nextCk.key) 0) := by
    simp [AtomSep.Pure.writeSlice]
  have hw_hi : AtomSep.Pure.writeSlice ((keyToBytes32 otr.senderChainKey.key).drop
    16) 0
      (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 16)) = leBytes128
        (word128OfBytesLE (keyToBytes32 nextCk.key) 16) := by
    simp [AtomSep.Pure.writeSlice, holdKey32]
  have hnextCkPack : (ptsTo (selfPtr + 0x98#64) .full (leBytes128 (word128OfBytesLE
    (keyToBytes32 nextCk.key) 0)) ∗
      ptsTo (selfPtr + 0xa8#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32
        nextCk.key) 16)) ∗
      ptsToU32 (selfPtr + 0xb8#64) .full nextCk.index) ⊢ ChainKeyAt (selfPtr +
        0x98#64) .full nextCk := by
    have hm := ptsTo_append (addr := selfPtr + 0x98#64) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0))
      (bs2 := leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 16)) (by simp)
    rw [show (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0)).length = 16 by
      simp,
      show (selfPtr + 0x98#64) + 16#64 = selfPtr + 0xa8#64 by bv_omega,
        leBytes128_pair_32 hnextKey32'] at hm
    sep_rw [hm.symm]; unfold ChainKeyAt; rw [show (selfPtr + 0x98#64) + 0x20#64 =
      selfPtr + 0xb8#64 by bv_omega]
    exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  refine Reaches.mono_pre (by
    rw [hw_lo, hw_hi]; sep_rw [hnextCkPack]; exact
    Entails.rfl) ?_
  have h_after_old : ∀ (rbJ : MachineRegs),
      rbJ.sp = sp1 - 544#64 → rbJ.x29 = sp1 → rbJ.x19 = sretPtr → rbJ.x21 =
        msgPtr → rbJ.x24 = selfPtr →
      rbJ.x25 = BitVec.ofNat 64 outLen → rbJ.x26 = outPtr → rbJ.x27 =
        BitVec.ofNat 64 smCap →
      SimdCalleeSavedPreserved rbPreCk rbJ →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x188#64)
        (ctx ∗ regsOwn rbJ ∗ StackBelow (sp1 - 544#64) remStack ∗
          ptsToUninit (sp1 - 544#64) 0x30 ∗
          ptsToU64 ((sp1 - 544#64) + 0x30#64) .full (BitVec.ofNat 64 s.state.length)
            ∗
          ptsTo ((sp1 - 544#64) + 0x38#64) .full (leBytes64 stPtr ++ leBytes64
            (BitVec.ofNat 64 stCap)) ∗
          ptsToU64 ((sp1 - 544#64) + 0x48#64) .full (BitVec.ofNat 64 msgCap) ∗
          ptsToUninit ((sp1 - 544#64) + 0x50#64) 0x98 ∗
          ptsTo ((sp1 - 544#64) + 0xe8#64) .full (keyToBytes32 nextCk.key) ∗
          ptsToU32 ((sp1 - 544#64) + 0x108#64) .full nextCk.index ∗
          ptsToUninit ((sp1 - 544#64) + 0x10c#64) 0x74 ∗
          ptsTo ((sp1 - 544#64) + 0x180#64) .full (c3 ++ c4) ∗ ptsTo ((sp1 -
            544#64) + 0x1a0#64) .full (c5 ++ c6) ∗
          ptsTo ((sp1 - 544#64) + 0x1c0#64) .full (c0 ++ c1) ∗ ptsTo ((sp1 -
            544#64) + 0x1e0#64) .full c2 ∗
          ptsToUninit ((sp1 - 544#64) + 0x1f0#64) 0x30 ∗ ptsToUninit sretPtr 120
            ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr +
            8#64) .full oldPtr ∗
          ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 otr.pqrState.length)
            ∗
          (if stCap = 0 then emp else ptsTo stPtr .full s.state ∗
            ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap -
              s.state.length) ∗ m.Block stPtr stCap) ∗
          KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
          IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
          ChainKeyAt (selfPtr + 0x98#64) .full nextCk ∗
          ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
          ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗
          ptsTo (selfPtr + 0xc1#64) .full pad7_otr ∗
          SignalMessageBackings m.Block sm outAddrs smCap c0 c1 c2 c3 c4 c5 c6 ∗
          ptsTo outPtr .full ctext ∗ m.Block outPtr outLen ∗
          ptsTo msgPtr .full s.msg ∗ VecU8TailOwn m.Block msgPtr msgCap
            s.msg.length ∗
          m.Heap pa4 sa4 ∗ Frame) post := by
    intro rbJ hrsp hrx29 hrx19 hrx21 hrx24 hrx25 hrx26 hrx27 hsimdJ
    have hrbJ_eq : rbJ = { rbJ with
        sp := sp1 - 544#64, x29 := sp1, x19 := sretPtr, x21 := msgPtr,
        x24 := selfPtr, x25 := BitVec.ofNat 64 outLen, x26 := outPtr, x27 :=
          BitVec.ofNat 64 smCap } := by
      cases rbJ; dsimp only at hrsp hrx29 hrx19 hrx21 hrx24 hrx25 hrx26 hrx27 ⊢;
        subst_vars; rfl
    rw [hrbJ_eq]
    refine Reaches.mono_pre (by
      sep_rw [merge_u64_pair selfPtr (BitVec.ofNat 64
      oldCap) oldPtr]; exact Entails.rfl) ?_
    sym_steps to 0x1c8
    have hself_split : ptsTo selfPtr .full (leBytes64 (BitVec.ofNat 64 stCap) ++
      leBytes64 stPtr) =
        (ptsToU64 selfPtr .full (BitVec.ofNat 64 stCap) ∗ ptsToU64 (selfPtr +
          8#64) .full stPtr) := by
      have h := ptsTo_append (addr := selfPtr) (dq := .full) (bs1 := leBytes64
        (BitVec.ofNat 64 stCap)) (bs2 := leBytes64 stPtr) (by simp)
      rwa [show (leBytes64 (BitVec.ofNat 64 stCap)).length = 8 by simp] at h
    have hstVec : (ptsToU64 selfPtr .full (BitVec.ofNat 64 stCap) ∗ ptsToU64
      (selfPtr + 8#64) .full stPtr ∗
        ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 s.state.length) ∗
        (if stCap = 0 then emp else ptsTo stPtr .full s.state ∗
          ptsToUninit (stPtr + BitVec.ofNat 64 s.state.length) (stCap -
            s.state.length) ∗ m.Block stPtr stCap)) ⊢
        RustVecU8Own m.Block selfPtr .full s.state := by
      unfold RustVecU8Own; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ stCap); refine Entails.trans ?_
        (sepExists_intro _ stPtr)
      exact pure_sepConj_intro_left ⟨by omega, hst_le, hst_lt63, hst_ne,
        hst_bnd⟩ Entails.rfl
    have hotrPack : (RustVecU8Own m.Block selfPtr .full s.state ∗ KeyPairAt
      (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full nextCk ∗ ptsToU32 (selfPtr + 0xbc#64)
          .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗ ptsTo (selfPtr +
          0xc1#64) .full pad7_otr) ⊢
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr' := by
      unfold OutgoingTripleRatchetOwn; refine Entails.trans ?_ (sepExists_intro _
        pad7_otr)
      exact pure_sepConj_intro_left ⟨hself_bnd, hpad7⟩ Entails.rfl
    have hsmPack := signalMessageOwn_of_chunks m.Block sretPtr sm outAddrs smCap c0
      c1 c2 c3 c4 c5 c6 hsret_bnd hc3 hc4
    refine Reaches.mono_pre (by
      rw [leBytes128_append_left hc0, leBytes128_append_right hc0 hc1,
        leBytes128_word128_exact hc2,
        leBytes128_append_left hc3, leBytes128_append_right hc3 hc4,
          leBytes128_append_left hc5, leBytes128_append_right hc5 hc6]
      sep_rw [hself_split, hstVec, hotrPack, hsmPack]; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo ((sp1 - 544#64) + 0xe8#64) 32 (by
      sep_frame; exact
      Entails.rfl) (keyToBytes32_len nextCk.key) ?_
    refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x180#64) 32 (by
      sep_frame; exact
      Entails.rfl) (by simp [hc3, hc4]) ?_
    refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x1a0#64) 32 (by
      sep_frame; exact
      Entails.rfl) (by simp [hc5, hc6]) ?_
    refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x1c0#64) 32 (by
      sep_frame; exact
      Entails.rfl) (by simp [hc0, hc1]) ?_
    refine reaches_forget_ptsTo ((sp1 - 544#64) + 0x1e0#64) 16 (by
      sep_frame; exact
      Entails.rfl) hc2 ?_
    sym_branch hbr
    · exfalso
      have h0 := (ofNat64_eq_zero_iff (by omega : outLen < 2 ^ 64)).mp hbr
      omega
    sym_steps to 0x1d8
    refine reaches_forget_ptsTo outPtr outLen (by sep_frame; exact Entails.rfl)
      hct_len ?_
    sym_call (dealloc_block_no_refund_ok m hext.runtime hrctx hmctx outPtr outLen
      pa4 sa4)
    have hsimd1 := simdCalleeSavedPreserved_step hsimdJ hcs
    sym_steps to 0x1e0; sym_branch hbrMsg
    · sym_steps to 0x350; sym_stack_free; sym_bind_regs rb2
      exact Reaches.mono_pre (by dsimp only [SignalMessageResultOwn]; sep_perm)
        (hk rb2 rfl (simdCalleeSavedPreserved_finish rb2 hsimd1))
    · have hmsgCapNe : msgCap ≠ 0 := by intro h0; subst h0; cases hbrMsg
      sym_steps to 0x348
      refine Reaches.mono_pre (by
        simp only [VecU8TailOwn, hmsgCapNe, ↓reduceIte];
        exact Entails.rfl) ?_
      refine reaches_forget_vec_data msgPtr msgCap s.msg hmsg_le (by omega) (by
        sep_frame; exact Entails.rfl) ?_
      sym_call (dealloc_block_no_refund_ok m hext.runtime hrctx hmctx msgPtr msgCap
        pa4 sa4)
      have hsimd2 := simdCalleeSavedPreserved_step hsimd1 hcs
      sym_steps to 0x350; sym_stack_free; sym_bind_regs rb2
      exact Reaches.mono_pre (by dsimp only [SignalMessageResultOwn]; sep_perm)
        (hk rb2 rfl (simdCalleeSavedPreserved_finish rb2 hsimd2))
  sym_branch hbrOld
  · sym_bind_regs rbJ
    exact Reaches.mono_pre (by sep_perm)
      (h_after_old rbJ rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCalleeSavedPreserved_finish rbJ hsimd0))
  · have holdCapNe : oldCap ≠ 0 := by intro h0; subst h0; cases hbrOld
    sym_steps to 0x184
    refine Reaches.mono_pre (by
      simp only [holdCapNe, ↓reduceIte]; exact
      Entails.rfl) ?_
    refine reaches_forget_vec_data oldPtr oldCap otr.pqrState holdLe (by omega) (by
      sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_block_no_refund_ok m hext.runtime hrctx hmctx oldPtr oldCap
      pa4 sa4)
    have hsimd1 := simdCalleeSavedPreserved_step hsimd0 hcs; sym_bind_regs rbJ
    exact Reaches.mono_pre (by sep_perm)
      (h_after_old rbJ rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCalleeSavedPreserved_finish rbJ hsimd1))

private theorem otr_encrypt_epilogue_step {onExit : ProcessOutcome → Prop} {pl :
  LinkPlacement}
    {ctx Q : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb0 rb2 : MachineRegs) (stackNeed : Nat)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 96 ≤ rb0.sp.toNat) (hsn : 640
      ≤ stackNeed)
    (hrb2_sp : rb2.sp = rb0.sp - 96#64) (hsimd : SimdCalleeSavedPreserved rb0 rb2) :
    let sp1 := rb0.sp - 96#64
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow sp1 ((stackNeed - 96 - 544) + 544) ∗
        ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp1 + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (sp1 + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (sp1 + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (sp1 + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (sp1 + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0
        rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗ Q) := by
  dsimp only
  have hcs02 := calleeSavedPreserved_of_simd_only hsimd
  have hsp1_al : (rb0.sp - 96#64).toNat % 16 = 0 := by bv_omega
  have hrb2_eq : rb2 = { rb2 with sp := rb0.sp - 96#64 } := by
    cases rb2; dsimp only at hrb2_sp ⊢; subst_vars; rfl
  rw [hrb2_eq, show (stackNeed - 96 - 544) + 544 = stackNeed - 96 by omega]
  have hcode := ctx_otr_encrypt_code hctx
  sym_steps to 0x368; sym_stack_free; sym_ret

private theorem reaches_unpack_spqrError {onExit : ProcessOutcome → Prop} {pc :
  BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (err : Error)
    (hpull : P ⊢ SpqrErrorOwn ptr .full err ∗ R)
    (hk : ∀ c0 c1 : List (BitVec 8), c0.length = 16 → c1.length = 8 →
      Reaches onExit pc
        (ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗
          SpqrErrorRest err (c0 ++ c1) ∗ R)
        post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R
    (spqrErrorOwn_to_chunks ptr err))) ?_
  iterate 2 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  iterate 3 rw [sepConj_assoc]
  exact Reaches.pure_left fun ⟨hc0, hc1⟩ => hk _ _ hc0 hc1

private theorem reaches_spqrError_to_raw24 {onExit : ProcessOutcome → Prop} {pc :
  BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (err : Error)
    (hpull : P ⊢ SpqrErrorOwn ptr .full err ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = 24 →
      Reaches onExit pc (ptsTo ptr .full bs ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R
    (spqrErrorOwn_to_raw24 ptr err))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bs => ?_
  rw [sepConj_assoc]; exact Reaches.pure_left fun hbs => hk bs hbs


section PrivateSteps

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}

private theorem otr_encrypt_err_step
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m F K B ops)
    (rb : MachineRegs) (sp1 sretPtr remoteAddrPtr : BitVec 64)
    (err : Error) (tail40 : List (BitVec 8)) (pa1 sa1 remStack : Nat)
    (hsp1_al : sp1.toNat % 16 = 0) (hsp1_bnd : 544 ≤ sp1.toNat)
    (hrem : B.fmtInnerStack ≤ remStack)
    (hrb_sp : rb.sp = sp1 - 544#64) (hrb_x29 : rb.x29 = sp1)
    (hrb_x19 : rb.x19 = sretPtr) (hrb_x23 : rb.x23 = (sp1 - 544#64) + 0xe8#64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (htail40 : tail40.length = 40) (hpa1 : B.fmtInnerPhys ≤ pa1) (hsa1 :
      B.fmtInnerSlots ≤ sa1)
    (hfmt_bnd : match err with
      | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
      | _ => True) :
    let sp := sp1 - 544#64
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x1ec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (sp1 - 544#64) remStack ∗
        ptsToUninit sp 0x50 ∗ ptsToU64 (sp + 0x50#64) .full remoteAddrPtr ∗
        ptsToUninit (sp + 0x58#64) 0x90 ∗ ptsToU64 (sp + 0xe8#64) .full
          vecNoneNicheWord ∗
        SpqrErrorOwn (sp + 0xf0#64) .full err ∗ ptsTo (sp + 0x108#64) .full tail40
          ∗
        ptsToUninit (sp + 0x130#64) 0xf0 ∗ ptsToUninit sretPtr 120 ∗ m.Heap pa1
          sa1)
      (fun pc' =>
        ⌜pc' = pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64⌝ ∗
        ∃ₛ rb2 : MachineRegs, ∃ₛ pa2 sa2 : Nat,
          ⌜rb2.sp = sp1 ∧ SimdCalleeSavedPreserved rb rb2 ∧
            pa1 - B.fmtInnerPhys ≤ pa2 ∧ sa1 - B.fmtInnerSlots ≤ sa2⌝ ∗
          regsOwn rb2 ∗ StackBelow sp1 (remStack + 544) ∗
          SignalMessageResultOwn m.Block sretPtr .full (.error .invalidState) ∗
            m.Heap pa2 sa2) := by
  dsimp only
  have hsp_al : (sp1 - 544#64).toNat % 16 = 0 := by bv_omega
  have hrb_eq : rb = { rb with
      sp := sp1 - 544#64, x29 := sp1, x19 := sretPtr, x23 := (sp1 - 544#64) +
        0xe8#64 } := by
    cases rb; dsimp only at hrb_sp hrb_x29 hrb_x19 hrb_x23 ⊢; subst_vars; rfl
  rw [hrb_eq]
  have hcode : ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl := ctx_otr_encrypt_code
    hctx
  have hven220 := hpl.no_veneers otrEncryptCoinsAtom.id 0x220
  refine reaches_unpack_spqrError ((sp1 - 544#64) + 0xf0#64) err (by
    sep_frame;
    exact Entails.rfl) ?_
  intro c0 c1 hc0 hc1
  sym_steps to 0x220
  have herr_pack := spqrErrorOwn_of_chunks ((sp1 - 544#64) + 0xb0#64) err c0 c1 (by
    bv_omega) hc0 hc1
  refine Reaches.mono_pre (by
    rw [leBytes128_word128_exact hc0, leBytes64_word64_exact hc1,
      show sp1 - 0xc0#64 = (sp1 - 544#64) + 0x160#64 by bv_omega,
      show (sp1 - 544#64) + 0xc0#64 = ((sp1 - 544#64) + 0xb0#64) + 16#64 by
        bv_omega]
    sep_rw [herr_pack]; exact Entails.rfl) ?_
  sym_call (hext.fmt_inner_err_ok
    (pl.atomAddr str1_1_off567Atom.id) ((sp1 - 544#64) + 0x160#64)
    ((sp1 - 544#64) + 0xb0#64) ((sp1 - 544#64) + 0x60#64)
    .full err pa1 sa1 rfl (by
      cases err with | invalidParams _ => exact hfmt_bnd | _ =>
      trivial))
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rb)
    hcs
  sym_open_inv [RustVecU8Own] as ⟨fmtBytes, pa2, sa2, fmtCap, fmtPtr⟩
  refine reaches_spqrError_to_raw24 ((sp1 - 544#64) + 0xb0#64) err (by
    sep_frame;
    exact Entails.rfl) ?_
  intro errBs herrBs
  refine Reaches.mono_pre (by
    rw [show ((sp1 - 544#64) + 0x60#64) + 16#64 = (sp1 - 544#64) + 0x70#64 by
      bv_omega]
    sep_rw [merge_u64_pair ((sp1 - 544#64) + 0x60#64) (BitVec.ofNat 64 fmtCap)
      fmtPtr]
    exact Entails.rfl) ?_
  sym_steps to 0x350
  sym_stack_free
  refine reaches_materialize_pull (sretPtr + 0x38#64) 64 (by
    sep_frame; exact
    Entails.rfl) ?_
  intro tail64 htail64
  sym_bind_regs rb2
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  let encPtr := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom.id
  let tail16 := leBytes64 encPtr ++ leBytes64 7#64
  have hs0 := (merge_u64_pair sretPtr vecNoneNicheWord 0x8000000000000001#64).symm
  have hs10 := (merge_u64_pair (sretPtr + 0x10#64) (BitVec.ofNat 64 fmtCap)
    fmtPtr).symm
  have hs20 := (merge_u64_pair (sretPtr + 0x20#64) (BitVec.ofNat 64 fmtBytes.length)
    encPtr).symm
  have hs28 := merge_u64_pair (sretPtr + 0x28#64) encPtr 7#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs10 hs20 hs28
  have hfmtOwn :
      (ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 fmtCap) ∗
        ptsToU64 (sretPtr + 0x18#64) .full fmtPtr ∗
        ptsToU64 (sretPtr + 0x20#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
        (if fmtCap = 0 then emp
         else ptsTo fmtPtr .full fmtBytes ∗
           ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap -
             fmtBytes.length) ∗
           m.Block fmtPtr fmtCap)) ⊢
      RustVecU8Own m.Block (sretPtr + 0x10#64) .full fmtBytes := by
    unfold RustVecU8Own; simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ fmtCap)
    refine Entails.trans ?_ (sepExists_intro _ fmtPtr)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨by bv_omega, ‹_›, ‹_›, ‹_›,
      ‹_›⟩ Entails.rfl
  have herrRes := signalMessageResultOwn_error_invalidState m.Block sretPtr fmtBytes
    tail16 tail64
    hsret_bnd (by simp [tail16]) htail64
  refine Entails.trans ?_ (sepExists_intro _ rb2)
  refine Entails.trans ?_ (sepExists_intro _ pa2)
  refine Entails.trans ?_ (sepExists_intro _ sa2)
  dsimp only [vecNoneNicheWord] at hs0
  simp only [↓reduceIte]
  rw [AtomSep.Pure.leBytes128_append fmtPtr (BitVec.ofNat 64 fmtCap),
    show BitVec.zeroExtend 64 (BitVec.truncate 32 7#64) = 7#64 from rfl]
  sep_rw [hs0, hs10, hs20, hs28, hfmtOwn, herrRes]
  refine pure_sepConj_intro_left
    ⟨rfl, by rw [← hrb_eq]; exact simdCalleeSavedPreserved_finish rb2 hsimd1,
      by omega, by omega⟩ ?_
  sep_cancel

end PrivateSteps
set_option maxHeartbeats 400000 in
/-- Point-wise `AbiCallOk` contract for `<OutgoingTripleRatchet>::encrypt::<Coins>`
(`otrEncryptCoinsAtom`), assuming `spqrSendCoinsAtom` satisfies `spqrSendCoinsSpec`
  at `otr.pqrState`
for every stack `sret` slot `sretS`. -/
theorem otr_encrypt_mutant_ok_of_send
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m F K B ops)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8))
    (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs
      addrOwn)
    (hsmDom_of : ∀ (s : Send) pqrKey,
      (spqrV1 F K).send otr.pqrState (coinsTapePad tape) =
        some (s.state, pqrKey, s.msg) →
      let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      ops.smDom otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey
        otr.senderChainKey.index otr.previousCounter ctext otr.localIdentityKey
          otr.remoteIdentityKey s.msg)
    (hsend_ok :
      ∀ sretS : BitVec 64,
        AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
          (spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full
            dqTape
            otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed
              sendStackNeed)) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpecOf ops pl K m.Heap m.Block sretPtr selfPtr ptPtr
        localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
        physAvail slotsAvail
        (otrEncryptPhysNeed B sendPhysNeed ptext.length)
        (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
        (otrEncryptStackNeed B m sendStackNeed)) := by
  have hcode := ctx_otr_encrypt_code hctx
  have hven44 := hpl.no_veneers otrEncryptCoinsAtom.id 0x44
  sym_open_inv [OutgoingTripleRatchetOwn] as ⟨pad7_otr⟩
  have hx0 : rb0.x0 = sretPtr := ‹_›; have hx1 : rb0.x1 = selfPtr := ‹_›;
    have hx2 : rb0.x2 = ptPtr := ‹_›
  have hx3 : rb0.x3 = BitVec.ofNat 64 ptext.length := ‹_›; have hx4 : rb0.x4 =
    localAddrOptPtr := ‹_›; have hx5 : rb0.x5 = remoteAddrPtr := ‹_›
  have hrb0_eq : rb0 = { rb0 with
      x0 := sretPtr, x1 := selfPtr, x2 := ptPtr,
      x3 := BitVec.ofNat 64 ptext.length, x4 := localAddrOptPtr, x5 := remoteAddrPtr
        } := by
    cases rb0; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 ⊢; subst_vars; rfl
  conv in regsOwn rb0 => rw [hrb0_eq]
  have hsret_al : sretPtr.toNat % 8 = 0 := (by omega)
  have hsret_bnd : sretPtr.toNat + 120 ≤ 2 ^ 64 := (by omega)
  have hself_al : selfPtr.toNat % 8 = 0 := (by omega)
  have hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64 := (by omega)
  have hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64 := (by omega)
  have hpt_len : ptext.length < 2 ^ 30 := (by omega)
  have hpqr_len : otr.pqrState.length ≤ 300000 := (by omega)
  have htight : TopStateTight F K otr.pqrState := ‹_›
  have hidx : otr.senderChainKey.index ≠ BitVec.allOnes 32 := ‹_›
  have hterm : SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape) :=
    ‹_›
  have hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad
    tape) = false := ‹_›
  have hphys_in : otrEncryptPhysNeed B sendPhysNeed ptext.length ≤ physAvail :=
    (by omega)
  have hslots_in : otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤ slotsAvail :=
    (by omega)
  have hpad7 : pad7_otr.length = 7 := (by omega)
  have hnp_pure := sendPanicsPureB_of_sendPanicsB hnp
  have hsn640 : 640 ≤ otrEncryptStackNeed B m sendStackNeed := by
    unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
  have hsendPhysOk : sendPhysNeed ≤ physAvail := by
    unfold otrEncryptPhysNeed at hphys_in
    simp only [Nat.max_eq_max] at hphys_in; omega
  have hsendSlotsOk : sendSlotsNeed ≤ slotsAvail := by
    unfold otrEncryptSlotsNeed at hslots_in
    simp only [Nat.max_eq_max] at hslots_in; omega
  have hself24 : selfPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  sym_stack_alloc 96; have hsp96 : 96 ≤ rb0.sp.toNat := by omega
  sym_steps to 0x01c; sym_stack_alloc 544
  have hsp544 : 544 ≤ (rb0.sp - 96#64).toNat := by omega
  have hsp1_al : (rb0.sp - 96#64).toNat % 16 = 0 := by bv_omega
  sym_steps to 0x044
  have hsretS_al : (((rb0.sp - 96#64) - 544#64) + 0xe8#64).toNat % 8 = 0 := by
    bv_omega
  have hsretS_bnd : (((rb0.sp - 96#64) - 544#64) + 0xe8#64).toNat + 0x48 ≤ 2 ^ 64 := by
    bv_omega
  have hsendStackOk : sendStackNeed ≤ otrEncryptStackNeed B m sendStackNeed - 96 -
    544 := by
    unfold otrEncryptStackNeed; simp only [Nat.max_eq_max]; omega
  have hmlkem_ok : LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.SpqrSendMlKemOk F
      True otr.pqrState := Or.inl trivial
  sym_call (hsend_ok (((rb0.sp - 96#64) - 544#64) + 0xe8#64))
  have hsimd_send := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl
    rb0) hcs
  sym_open_inv as ⟨pa1, sa1⟩
  have hpa1_sub : physAvail - sendPhysNeed ≤ pa1 := (by omega)
  have hsa1_sub : slotsAvail - sendSlotsNeed ≤ sa1 := (by omega)
  let sp1 := rb0.sp - 96#64; let remStack := otrEncryptStackNeed B m sendStackNeed -
    96 - 544
  rcases spqrSend_dichotomy hnp with
    ⟨err, hsend_err, hspqr_none⟩ | ⟨s, pqrKey, hsend_ok_eq, _, hskey,
      hspqr_some, hmsg_len⟩
  · -- Error branch: `(send ...).1 = .error (.err err)`
    refine Reaches.mono_pre (by
      rw [hsend_err]; dsimp only [SendResultOwn]; exact
      Entails.rfl) ?_
    sym_open_inv as ⟨tail40⟩; have htail40 : tail40.length = 40 := by omega
    refine Reaches.mono_pre (by
      rw [show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 8#64 = ((rb0.sp - 96#64) -
        544#64) + 0xf0#64 by rw [BitVec.add_assoc]; rfl,
        show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 0x20#64 = ((rb0.sp - 96#64) -
          544#64) + 0x108#64 by rw [BitVec.add_assoc]; rfl]
      exact Entails.rfl) ?_
    sym_steps to 0x050; sym_branch hbr; sym_bind_regs rbErr
    have hrem_fmt : B.fmtInnerStack ≤ remStack := by
      dsimp only [remStack]; unfold otrEncryptStackNeed
      simp only [Nat.max_eq_max]; omega
    have hpa1_fmt : B.fmtInnerPhys ≤ pa1 := by
      unfold otrEncryptPhysNeed at hphys_in
      simp only [Nat.max_eq_max] at hphys_in; omega
    have hsa1_fmt : B.fmtInnerSlots ≤ sa1 := by
      unfold otrEncryptSlotsNeed at hslots_in
      simp only [Nat.max_eq_max] at hslots_in; omega
    refine reaches_trans_ctx_frame (by sep_frame; exact Entails.rfl)
      (otr_encrypt_err_step hpl hctx hext rbErr sp1 sretPtr remoteAddrPtr err tail40
        pa1 sa1 remStack
        hsp1_al hsp544 hrem_fmt rfl rfl rfl rfl hsret_al hsret_bnd htail40 hpa1_fmt
          hsa1_fmt
        (by
          have h := spqrSend_fmt_bounded F K otr.pqrState (coinsTapePad tape)
            hsend_err
          cases err with | invalidParams _ => exact h | _ => trivial))
      fun pc1 => ?_
    sym_open_inv [AesHwStorageInv] as ⟨rb2, pa2, sa2, aesSt⟩; subst ‹pc1 =
      _›
    have hrb2_sp : rb2.sp = rb0.sp - 96#64 := ‹_›; have hsimd_err :
      SimdCalleeSavedPreserved rbErr rb2 := ‹_›
    have haes_or : aesSt = 0xff#8 ∨ aesSt = 1#8 := ‹_›
    have hotr_repack : (RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
      KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
        IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
          IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
        ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗ ptsToU32
          (selfPtr + 0xbc#64) .full otr.previousCounter ∗
        ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion ∗ ptsTo (selfPtr +
          0xc1#64) .full pad7_otr) ⊢
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr := by
      unfold OutgoingTripleRatchetOwn; refine Entails.trans ?_ (sepExists_intro _
        pad7_otr)
      exact pure_sepConj_intro_left ⟨hself_bnd, hpad7⟩ Entails.rfl
    have hpa_fin : physAvail - otrEncryptPhysNeed B sendPhysNeed ptext.length ≤
      pa2 := by unfold otrEncryptPhysNeed; simp only [Nat.max_eq_max]; omega
    have hsa_fin : slotsAvail - otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤
      sa2 := by unfold otrEncryptSlotsNeed; simp only [Nat.max_eq_max]; omega
    have hpost_pack : (SignalMessageResultOwn m.Block sretPtr .full (.error
      .invalidState) ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗ ptsTo ptPtr dqPt
          ptext ∗ addrOwn ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
          (spqrSendTapeAfter F K otr.pqrState tape) ∗
        ptsToU8 (pl.symAddr featuresAesStorageSym) .full aesSt ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa2 sa2) ⊢
        (otrEncryptCoinsSpecOf ops pl K m.Heap m.Block sretPtr selfPtr ptPtr
          localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape
          otr ptext addrOwn serializedAddrs tape physAvail slotsAvail
          (otrEncryptPhysNeed B sendPhysNeed ptext.length) (otrEncryptSlotsNeed B
            sendSlotsNeed ptext.length)
          (otrEncryptStackNeed B m sendStackNeed)).post rb0 rb0 := by
      dsimp only [otrEncryptCoinsSpecOf]; unfold otrEncryptPureOf
      rw [hspqr_none]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pa2); refine Entails.trans ?_
        (sepExists_intro _ sa2)
      refine Entails.trans ?_ (sepExists_intro _ aesSt)
      exact pure_sepConj_intro_left ⟨hpa_fin, hsa_fin, haes_or⟩ (by sep_cancel)
    refine Reaches.mono_pre ?_
      (otr_encrypt_epilogue_step hctx rb0 rb2 (otrEncryptStackNeed B m
        sendStackNeed) hsp hsp96 hsn640 hrb2_sp
        (simdCalleeSavedPreserved_trans (simdCalleeSavedPreserved_finish rbErr
          hsimd_send) hsimd_err))
    sep_rw [hotr_repack, hpost_pack]; dsimp only [otrEncryptCoinsSpecOf]; sep_cancel
  · -- Success branch: `(send ...).1 = .ok s`
    refine Reaches.mono_pre (by
      rw [hsend_ok_eq]; dsimp only [SendResultOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrOptByteVecOwn]; exact Entails.rfl)
      ?_
    refine reaches_open_single_vec m.Block (((rb0.sp - 96#64) - 544#64) + 0xe8#64)
      s.state (by sep_frame; exact Entails.rfl) ?_
    intro stCap stPtr _ hst_le hst_lt63 hst_ne hst_bnd
    refine Reaches.mono_pre (by
      rw [show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 8#64 = ((rb0.sp - 96#64) -
        544#64) + 0xf0#64 by rw [BitVec.add_assoc]; rfl,
        show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 16#64 = ((rb0.sp - 96#64) -
          544#64) + 0xf8#64 by rw [BitVec.add_assoc]; rfl,
        show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 0x18#64 = ((rb0.sp - 96#64) -
          544#64) + 0x100#64 by rw [BitVec.add_assoc]; rfl,
        show (((rb0.sp - 96#64) - 544#64) + 0xe8#64) + 0x30#64 = ((rb0.sp - 96#64) -
          544#64) + 0x118#64 by rw [BitVec.add_assoc]; rfl]
      exact Entails.rfl) ?_
    sym_steps to 0x050; sym_branch hbr
    · rw [cmn1_ne_zero_of_lt_pow63 hst_lt63] at hbr; cases hbr
    · sym_bind_regs rbOk
      have hrem_ckmk : B.ckMessageKeysStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed
        simp only [Nat.max_eq_max]; omega
      have hrem_mkg : B.mkgGenerateKeysStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed
        simp only [Nat.max_eq_max]; omega
      have hrem_aes : 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack)
        ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed
        simp only [Nat.max_eq_max]; omega
      have hrem_sm : B.signalMsgNewStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed
        simp only [Nat.max_eq_max]; omega
      have hrem_nextck : B.ckNextChainKeyStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed
        simp only [Nat.max_eq_max]; omega
      have hrem_free : m.freeStackNeed ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed
        simp only [Nat.max_eq_max]; omega
      have hpa1_ok : mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) *
        16) +
          maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) ≤
            pa1 := by
        unfold otrEncryptPhysNeed at hphys_in
        simp only [Nat.max_eq_max] at hphys_in; omega
      have hsa1_ok : mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) *
        16) +
          maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) ≤
            sa1 := by
        unfold otrEncryptSlotsNeed at hslots_in
        simp only [Nat.max_eq_max] at hslots_in; omega
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (otr_encrypt_054_to_0c4 hpl hctx hext rbOk sp1 sretPtr selfPtr ptPtr
          localAddrOptPtr remoteAddrPtr stPtr
          dqPt otr ptext s pqrKey stCap pa1 sa1 remStack hsp1_al hsp544 hrem_ckmk
            hrem_mkg hrem_aes
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpt_bnd hpt_len hskey (by omega)
            (by omega)
          fun rbM outPtr msgPtr msgCap pa3 sa3 hspM hx29M hx19M hx20M hx21M hx22M
            hx23M hx24M hx25M hx27M hx28M
              hsimdM houtNe houtBnd hmsgNe hmsgLe hmsgLt63 hmsgBnd hpa3 hsa3 =>
            Reaches.mono_pre (by sep_frame; exact Entails.rfl)
              (otr_encrypt_0c4_to_15c hpl hctx hext rbM sp1 sretPtr selfPtr
                localAddrOptPtr remoteAddrPtr outPtr msgPtr stPtr
                otr ptext addrOwn serializedAddrs s pqrKey stCap msgCap pa3 sa3
                  remStack hsp1_al hsp544 hrem_sm
                hspM hx29M hx19M hx20M hx21M hx22M hx23M hx24M hx25M hx27M hx28M
                hself_bnd hpt_len hmsg_len houtNe houtBnd hmsgNe hmsgLe hmsgBnd (by
                  omega) (by omega) haddr (hsmDom_of _ _ hspqr_some)
                fun rbPreCk smCap pa4 sa4 c0 c1 c2 c3 c4 c5 c6 hspP hx29P hx8P hx0P
                  hx19P hx21P hx23P hx24P hx25P hx26P hx27P
                    hsimdP hc0 hc1 hc2 hc3 hc4 hc5 hc6 hpa4 hsa4 =>
                  Reaches.mono_pre (by sep_frame; exact Entails.rfl)
                    (otr_encrypt_15c_to_350 hpl hctx hmctx hrctx hext rbPreCk sp1
                      sretPtr selfPtr outPtr msgPtr stPtr remoteAddrPtr
                      otr pad7_otr ptext serializedAddrs s pqrKey stCap msgCap smCap
                        pa4 sa4 remStack c0 c1 c2 c3 c4 c5 c6
                      hsp1_al hsp544 hrem_nextck hrem_free hspP hx29P hx8P hx0P
                        hx19P hx21P hx23P hx24P hx25P hx26P hx27P
                      hsret_bnd hself_bnd hpad7 hpt_len hidx houtNe hmsgNe hmsgLe
                        hmsgLt63 hst_le hst_lt63 hst_ne hst_bnd
                      hc0 hc1 hc2 hc3 hc4 hc5 hc6 fun rb2 hrb2_sp hsimd2 => ?_)))
      have hpa_fin : physAvail - otrEncryptPhysNeed B sendPhysNeed ptext.length ≤
        pa4 := by
        unfold otrEncryptPhysNeed; simp only [Nat.max_eq_max]; omega
      have hsa_fin : slotsAvail - otrEncryptSlotsNeed B sendSlotsNeed ptext.length
        ≤ sa4 := by
        unfold otrEncryptSlotsNeed; simp only [Nat.max_eq_max]; omega
      let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      let sm := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
          ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg).1
      let outAddrs := (ops.smNew otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
          ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg).2
      let nextCk : ChainKey := ops.ckNextChainKey otr.senderChainKey
      let otr' : OutgoingTripleRatchet (List (BitVec 8)) := { otr with
        senderChainKey := nextCk, pqrState := s.state }
      have hpost_pack : (SignalMessageResultOwn m.Block sretPtr .full (.ok (sm,
        outAddrs)) ∗
          OutgoingTripleRatchetOwn m.Block selfPtr .full otr' ∗ ptsTo ptPtr dqPt
            ptext ∗ addrOwn ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
            (spqrSendTapeAfter F K otr.pqrState tape) ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
            SpqrOnceStorageInv pl ∗ m.Heap pa4 sa4) ⊢
          (otrEncryptCoinsSpecOf ops pl K m.Heap m.Block sretPtr selfPtr ptPtr
            localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape
            otr ptext addrOwn serializedAddrs tape physAvail slotsAvail
            (otrEncryptPhysNeed B sendPhysNeed ptext.length) (otrEncryptSlotsNeed B
              sendSlotsNeed ptext.length)
            (otrEncryptStackNeed B m sendStackNeed)).post rb0 rb0 := by
        dsimp only [otrEncryptCoinsSpecOf]; unfold otrEncryptPureOf
        rw [hspqr_some]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pa4); refine Entails.trans ?_
          (sepExists_intro _ sa4)
        refine Entails.trans ?_ (sepExists_intro _ 1#8)
        exact pure_sepConj_intro_left ⟨hpa_fin, hsa_fin, Or.inr rfl⟩ (by
          sep_cancel)
      have hsimd_all : SimdCalleeSavedPreserved rb0 rb2 :=
        simdCalleeSavedPreserved_trans (simdCalleeSavedPreserved_finish rbOk
          hsimd_send)
          (simdCalleeSavedPreserved_trans hsimdM (simdCalleeSavedPreserved_trans
            hsimdP hsimd2))
      refine Reaches.mono_pre ?_
        (otr_encrypt_epilogue_step hctx rb0 rb2 (otrEncryptStackNeed B m
          sendStackNeed) hsp hsp96 hsn640 hrb2_sp hsimd_all)
      sep_rw [hpost_pack]; dsimp only [otrEncryptCoinsSpecOf]; sep_cancel

/-- Headline `AbiCallOk` contract for `<OutgoingTripleRatchet>::encrypt::<Coins>`
(`otrEncryptCoinsAtom`), parameterized over universally quantified
  `spqrSendCoinsAtom` correctness. -/
theorem otr_encrypt_mutant_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}
    (hpl : CliSpqrSendPlacement pl)
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m F K B ops)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8))
    (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs
      addrOwn)
    (hsmDom_of : ∀ (s : Send) pqrKey,
      (spqrV1 F K).send otr.pqrState (coinsTapePad tape) =
        some (s.state, pqrKey, s.msg) →
      let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      ops.smDom otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey
        otr.senderChainKey.index otr.previousCounter ctext otr.localIdentityKey
          otr.remoteIdentityKey s.msg)
    (hsend_ok :
      ∀ (sretS stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
        (stateBs tape : List (BitVec 8)) (pa sa : Nat),
        AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
          (spqrSendCoinsSpec pl F K m.Heap m.Block sretS stateHdrPtr nextPtr dqState
            dqTape
            stateBs tape pa sa sendPhysNeed sendSlotsNeed sendStackNeed)) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpecOf ops pl K m.Heap m.Block sretPtr selfPtr ptPtr
        localAddrOptPtr
        remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape
        physAvail slotsAvail
        (otrEncryptPhysNeed B sendPhysNeed ptext.length)
        (otrEncryptSlotsNeed B sendSlotsNeed ptext.length)
        (otrEncryptStackNeed B m sendStackNeed)) :=
  otr_encrypt_mutant_ok_of_send hpl hctx hmctx hrctx hext
    sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape otr
      ptext
    addrOwn serializedAddrs tape physAvail slotsAvail sendPhysNeed sendSlotsNeed
      sendStackNeed haddr hsmDom_of
    fun sretS => hsend_ok sretS selfPtr nextPtr .full dqTape otr.pqrState tape
      physAvail slotsAvail

/-! ## 4. Stuck & Panic Propagation for `OtrEncryptMutant` -/

private theorem reaches_frame_absorb {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P Keep Frame : SepProp} {post : BitVec 64 → SepProp}
    (habsorb : ∀ (F : SepProp) (pc' : BitVec 64), (post pc' ∗ F) ⊢ post pc')
    (hcall : Reaches onExit pc Keep post) (hsplit : P ⊢ Keep ∗ Frame) :
    Reaches onExit pc P post :=
  Reaches.mono_post (habsorb Frame) (Reaches.mono_pre hsplit (Reaches.frame Frame hcall))

private theorem otr_encrypt_enter_spqr_send
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb : MachineRegs) (sretPtr selfPtr ptPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn R_extra : SepProp)
    (tape : List (BitVec 8)) (physAvail slotsAvail sendStack cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 640 + sendStack ≤ cap)
    (hx1 : rb.x1 = selfPtr)
    (_hself_al : selfPtr.toNat % 8 = 0)
    (_hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (habsorb : ∀ (Frame : SepProp) (pc' : BitVec 64),
      (post pc' ∗ Frame) ⊢ post pc')
    (hsend : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = selfPtr →
      sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
        (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp sendStack ∗
          ptsToUninit sretS 0x48 ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
          CoinsState pl dqTape nextPtr tape ∗
          m.Heap physAvail slotsAvail ∗ R_extra) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
        CoinsState pl dqTape nextPtr tape ∗ AesHwStorageInv pl ∗
        m.Heap physAvail slotsAvail ∗ R_extra) post := by
  have hcode := ctx_otr_encrypt_code hctx
  sym_open_inv [OutgoingTripleRatchetOwn]
  sym_stack_alloc 640; sym_steps to 0x044; sym_bind_regs rbCall
  let sp := rb.sp - 640#64; let sretS := sp + 0xe8#64
  have hsp_sub : sp.toNat = rb.sp.toNat - 640 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 640 ≤ rb.sp.toNat; omega)]
    rfl
  have hspS_al : rbCall.sp.toNat % 16 = 0 := by
    have hspEq : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
    rw [hspEq, hsp_sub]; omega
  refine step_atom_call26_enter (atom := otrEncryptCoinsAtom) (off := 0x44)
    (r := { offset := 0x44, kind := .call26,
            target := .atom spqrSendCoinsAtom.id 0, addend := 0 })
    hcode (by decide) rfl rfl rfl
    (hpl.no_veneers otrEncryptCoinsAtom.id 0x44) (by decide) (by decide) ?_
  have htb : pl.targetBase (.atom spqrSendCoinsAtom.id 0) =
      pl.atomAddr spqrSendCoinsAtom.id := by
    simp [AtomSep.ObjLink.LinkPlacement.targetBase]
  dsimp only; rw [htb]
  let rbS : MachineRegs :=
    { rbCall with x30 := (pl.atomAddr otrEncryptCoinsAtom.id + BitVec.ofNat 64 0x44) + 4#64 }
  have hcall := hsend rbS sretS hspS_al
    (by dsimp [rbS, rbCall, sretS, sp]; bv_omega)
    (by dsimp [rbS, rbCall]; exact hx1)
    (by dsimp [sretS, sp]; bv_omega)
    (by dsimp [sretS, sp]; bv_omega)
  have hspCall : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
  have hsret_carve :
      ptsToUninit (rb.sp - 640#64 + 88#64) 456 ⊢ ptsToUninit sretS 72 ∗ emp := by
    have h1 := ptsToUninit_add (addr := rb.sp - 640#64 + 88#64) (m := 144) (n := 312) (by decide)
    have h2 := ptsToUninit_add (addr := sretS) (m := 72) (n := 240) (by decide)
    have ha : (rb.sp - 640#64 + 88#64) + 144#64 = sretS := by dsimp [sretS, sp]; bv_omega
    rw [show (456 : Nat) = 144 + 312 from rfl, h1, ha,
      show (312 : Nat) = 72 + 240 from rfl, h2, AtomSep.sepConj_emp]
    sep_cancel
  exact reaches_frame_absorb habsorb hcall (by
    dsimp only [rbS]; rw [hspCall]
    sep_rw [Entails.trans hsret_carve (by rw [AtomSep.sepConj_emp]; exact Entails.rfl),
      AtomSep.stackBelow_shrink (sp := sp) (need := sendStack) (cap := cap - 640) (by omega)]
    sep_cancel; exact Entails.rfl)

/-- `SampleNTT` divergence propagation for `<OutgoingTripleRatchet>::encrypt::<Coins>`
parameterized over a `spqr::send::<Coins>` stuckness proof. -/
theorem otr_encrypt_mutant_stuck
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {B : CliSpqrSendBudgets}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (rb : MachineRegs) (sretPtr selfPtr ptPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp) (tape : List (BitVec 8))
    (physAvail slotsAvail sendStack cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : otrEncryptStackNeed B m sendStack ≤ cap)
    (hx1 : rb.x1 = selfPtr)
    (hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hsend_stuck : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = selfPtr →
      sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
        (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp sendStack ∗
          ptsToUninit sretS 0x48 ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
          CoinsState pl dqTape nextPtr tape ∗ m.Heap physAvail slotsAvail)
        (SampleNttStuckPost pl)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
        CoinsState pl dqTape nextPtr tape ∗
        (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap physAvail slotsAvail) (SampleNttStuckPost pl) := by
  have hcap640 : 640 + sendStack ≤ cap := by
    unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
  refine Reaches.mono_pre (by sep_perm)
    (otr_encrypt_enter_spqr_send (m := m) hpl hctx rb sretPtr selfPtr ptPtr nextPtr
      dqPt dqTape otr ptext addrOwn (SpqrOnceStorageInv pl) tape physAvail slotsAvail
      sendStack cap hsp hcap640 hx1 hself_al hself_bnd
      (fun Frame pc' => sampleNttStuckPost_absorb pl pc' Frame)
      fun rbS sretS hspS hx0S hx1S hsretS_al hsretS_bnd =>
        Reaches.mono_post (fun pc' => sampleNttStuckPost_absorb pl pc' (SpqrOnceStorageInv pl))
          (Reaches.mono_pre (by sep_perm)
            (Reaches.frame (SpqrOnceStorageInv pl)
              (hsend_stuck rbS sretS hspS hx0S hx1S hsretS_al hsretS_bnd))))

set_option maxHeartbeats 400000 in
/-- Panic path when `spqr::send` succeeds with `Some` while
`senderChainKey.index = 0xffff_ffff`, parameterized by `OtrMutOps F`. -/
theorem otr_encrypt_mutant_index_max_panic
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}
    {abortPre : SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m F K B ops)
    (hck_panic : ∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
        (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre pa sa
          B.ckNextChainKeyStack))
    (rb : MachineRegs)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed cap : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hsmDom_of : ∀ (s : Send) pqrKey,
      (spqrV1 F K).send otr.pqrState (coinsTapePad tape) =
        some (s.state, pqrKey, s.msg) →
      let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      ops.smDom otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey
        otr.senderChainKey.index otr.previousCounter ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : otrEncryptStackNeed B m sendStackNeed ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = ptPtr)
    (hx3 : rb.x3 = BitVec.ofNat 64 ptext.length)
    (hx4 : rb.x4 = localAddrOptPtr) (hx5 : rb.x5 = remoteAddrPtr)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (hpt_len : ptext.length < 2 ^ 30)
    (hpqr_len : otr.pqrState.length ≤ 300000)
    (htight : TopStateTight F K otr.pqrState)
    (hterm : SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape))
    (hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false)
    (hsome : ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true)
    (hidx_max : otr.senderChainKey.index = BitVec.allOnes 32)
    (hpa : otrEncryptPhysNeed B sendPhysNeed ptext.length ≤ physAvail)
    (hsa : otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤ slotsAvail)
    (hsend_ok : ∀ sretS : BitVec 64,
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
        (spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full dqTape
          otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
        CoinsState pl dqTape nextPtr tape ∗
        (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap physAvail slotsAvail ∗ abortPre) (fun _ => ⌜False⌝) := by
  simp only [sepConj_assoc]
  have hnp_pure := sendPanicsPureB_of_sendPanicsB hnp
  have hcode := ctx_otr_encrypt_code hctx
  have hven44 := hpl.no_veneers otrEncryptCoinsAtom.id 0x44
  have hven15c := hpl.no_veneers otrEncryptCoinsAtom.id 0x15c
  have hrb_eq : rb = { rb with
      x0 := sretPtr, x1 := selfPtr, x2 := ptPtr,
      x3 := BitVec.ofNat 64 ptext.length, x4 := localAddrOptPtr, x5 := remoteAddrPtr } := by
    cases rb; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 ⊢; subst_vars; rfl
  conv in regsOwn rb => rw [hrb_eq]
  have hself24 : selfPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hsendPhysOk : sendPhysNeed ≤ physAvail := by
    unfold otrEncryptPhysNeed at hpa; simp only [Nat.max_eq_max] at hpa; omega
  have hsendSlotsOk : sendSlotsNeed ≤ slotsAvail := by
    unfold otrEncryptSlotsNeed at hsa; simp only [Nat.max_eq_max] at hsa; omega
  have hsn640 : 640 ≤ cap := by
    unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
  refine Reaches.mono_pre
    ((by sep_rw [stackBelow_sp_bound rb.sp cap]; sep_frame; exact Entails.rfl) :
      _ ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ _)
    (Reaches.pure_left fun hsp_cap => ?_)
  sym_open_inv [OutgoingTripleRatchetOwn] as ⟨pad7_otr⟩
  sym_stack_alloc 96; sym_steps to 0x01c; sym_stack_alloc 544
  have hsp544 : 544 ≤ (rb.sp - 96#64).toNat := by bv_omega
  have hsp1_al : (rb.sp - 96#64).toNat % 16 = 0 := by bv_omega
  sym_steps to 0x044
  have hsretS_al : (((rb.sp - 96#64) - 544#64) + 0xe8#64).toNat % 8 = 0 := by bv_omega
  have hsretS_bnd : (((rb.sp - 96#64) - 544#64) + 0xe8#64).toNat + 0x48 ≤ 2 ^ 64 := by bv_omega
  have hsendStackOk : sendStackNeed ≤ cap - 96 - 544 := by
    unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
  have hmlkem_ok : LibsignalBinary.Proofs.Cli.SpqrSendExtDeps.SpqrSendMlKemOk F
      True otr.pqrState := Or.inl trivial
  sym_call (hsend_ok (((rb.sp - 96#64) - 544#64) + 0xe8#64))
  sym_open_inv as ⟨pa1, sa1⟩
  have hpa1_sub : physAvail - sendPhysNeed ≤ pa1 := (by omega)
  have hsa1_sub : slotsAvail - sendSlotsNeed ≤ sa1 := (by omega)
  let sp1 := rb.sp - 96#64; let remStack := cap - 96 - 544
  rcases spqrSend_dichotomy hnp with
      ⟨_, _, hspqr_none⟩ | ⟨s, pqrKey, hsend_ok_eq, _, hskey, hspqr_some, hmsg_len⟩
  · rw [hspqr_none] at hsome; cases hsome
  · refine Reaches.mono_pre (by
      rw [hsend_ok_eq]
      dsimp only [SendResultOwn, LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn,
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrOptByteVecOwn]
      exact Entails.rfl) ?_
    refine reaches_open_single_vec m.Block (((rb.sp - 96#64) - 544#64) + 0xe8#64)
      s.state (by sep_frame; exact Entails.rfl) ?_
    intro stCap stPtr _ _ hst_lt63 _ _
    refine Reaches.mono_pre (by
      rw [show (((rb.sp - 96#64) - 544#64) + 0xe8#64) + 8#64 =
            ((rb.sp - 96#64) - 544#64) + 0xf0#64 by rw [BitVec.add_assoc]; rfl,
          show (((rb.sp - 96#64) - 544#64) + 0xe8#64) + 16#64 =
            ((rb.sp - 96#64) - 544#64) + 0xf8#64 by rw [BitVec.add_assoc]; rfl,
          show (((rb.sp - 96#64) - 544#64) + 0xe8#64) + 0x18#64 =
            ((rb.sp - 96#64) - 544#64) + 0x100#64 by rw [BitVec.add_assoc]; rfl,
          show (((rb.sp - 96#64) - 544#64) + 0xe8#64) + 0x30#64 =
            ((rb.sp - 96#64) - 544#64) + 0x118#64 by rw [BitVec.add_assoc]; rfl]
      exact Entails.rfl) ?_
    sym_steps to 0x050; sym_branch hbr
    · rw [cmn1_ne_zero_of_lt_pow63 hst_lt63] at hbr; cases hbr
    · sym_bind_regs rbOk
      have hrem_ckmk : B.ckMessageKeysStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
      have hrem_mkg : B.mkgGenerateKeysStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
      have hrem_aes : 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack) ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap ⊢; omega
      have hrem_sm : B.signalMsgNewStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
      have hrem_nextck : B.ckNextChainKeyStack ≤ remStack := by
        dsimp only [remStack]; unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
      have hpa1_ok : mallocPhysCost 32 + mallocPhysCost ((ptext.length / 16 + 1) * 16) +
          maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptext.length / 16 + 1) * 16)) ≤ pa1 := by
        unfold otrEncryptPhysNeed at hpa; simp only [Nat.max_eq_max] at hpa; omega
      have hsa1_ok : mallocSlotsCost 32 + mallocSlotsCost ((ptext.length / 16 + 1) * 16) +
          maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptext.length / 16 + 1) * 16)) ≤ sa1 := by
        unfold otrEncryptSlotsNeed at hsa; simp only [Nat.max_eq_max] at hsa; omega
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (otr_encrypt_054_to_0c4 hpl hctx hext rbOk sp1 sretPtr selfPtr ptPtr
          localAddrOptPtr remoteAddrPtr stPtr dqPt otr ptext s pqrKey stCap pa1 sa1
          remStack hsp1_al hsp544 hrem_ckmk hrem_mkg hrem_aes
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpt_bnd hpt_len hskey (by omega) (by omega)
          fun rbM outPtr msgPtr msgCap pa3 sa3 hspM hx29M hx19M hx20M hx21M hx22M
              hx23M hx24M hx25M hx27M hx28M _ houtNe houtBnd hmsgNe hmsgLe _ hmsgBnd hpa3 hsa3 =>
            Reaches.mono_pre (by sep_frame; exact Entails.rfl)
              (otr_encrypt_0c4_to_15c hpl hctx hext rbM sp1 sretPtr selfPtr
                localAddrOptPtr remoteAddrPtr outPtr msgPtr stPtr
                otr ptext addrOwn serializedAddrs s pqrKey stCap msgCap pa3 sa3
                remStack hsp1_al hsp544 hrem_sm
                hspM hx29M hx19M hx20M hx21M hx22M hx23M hx24M hx25M hx27M hx28M
                hself_bnd hpt_len hmsg_len houtNe houtBnd hmsgNe hmsgLe hmsgBnd
                (by omega) (by omega) haddr (hsmDom_of _ _ hspqr_some)
                fun rbPreCk _ pa4 sa4 _ _ _ _ _ _ _ hspP _ hx8P hx0P
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_))
      have hspP_al : (sp1 - 544#64).toNat % 16 = 0 := by dsimp only [sp1]; bv_omega
      have hspP_e8_bnd : ((sp1 - 544#64) + 0xe8#64).toNat + 36 ≤ 2 ^ 64 := by
        dsimp only [sp1]; bv_omega
      have hrbP_eq : rbPreCk = { rbPreCk with
          sp := sp1 - 544#64, x8 := (sp1 - 544#64) + 0xe8#64, x0 := selfPtr + 0x98#64 } := by
        cases rbPreCk; dsimp only at hspP hx8P hx0P ⊢; subst_vars; rfl
      rw [hrbP_eq]
      refine Reaches.mono_pre
        ((by rw [show (120 : Nat) = 36 + 84 from rfl, ptsToUninit_add (by decide)]; sep_cancel) :
          _ ⊢ ctx ∗ regsOwn { rbPreCk with
                sp := sp1 - 544#64, x8 := (sp1 - 544#64) + 0xe8#64,
                x0 := selfPtr + 0x98#64 } ∗
            StackBelow (sp1 - 544#64) remStack ∗
            ptsToUninit ((sp1 - 544#64) + 0xe8#64) 36 ∗
            ChainKeyAt (selfPtr + 0x98#64) .full otr.senderChainKey ∗
            m.Heap pa4 sa4 ∗ abortPre) ?_
      sym_call (hck_panic (selfPtr + 0x98#64) ((sp1 - 544#64) + 0xe8#64) .full
        otr.senderChainKey pa4 sa4)
      exact reaches_false_elim

/-- Combined panic contract for `<OutgoingTripleRatchet>::encrypt::<Coins>`
parameterized by `OtrMutOps F` (handles both `spqr::send` panic and
`senderChainKey.index = u32::MAX`). -/
theorem otr_encrypt_mutant_panic
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}
    {abortPre : SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m F K B ops)
    (hck_panic : ∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
        (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre pa sa
          B.ckNextChainKeyStack))
    (rb : MachineRegs)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed cap : Nat)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hsmDom_of : ∀ (s : Send) pqrKey,
      (spqrV1 F K).send otr.pqrState (coinsTapePad tape) =
        some (s.state, pqrKey, s.msg) →
      let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
      let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
      ops.smDom otr.sessionVersion mks.macKey serializedAddrs
        otr.senderRatchetKey.publicKey
        otr.senderChainKey.index otr.previousCounter ctext
        otr.localIdentityKey otr.remoteIdentityKey s.msg)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : otrEncryptStackNeed B m sendStackNeed ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = ptPtr)
    (hx3 : rb.x3 = BitVec.ofNat 64 ptext.length)
    (hx4 : rb.x4 = localAddrOptPtr) (hx5 : rb.x5 = remoteAddrPtr)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64) (hpt_len : ptext.length < 2 ^ 30)
    (hpqr_len : otr.pqrState.length ≤ 300000)
    (htight : TopStateTight F K otr.pqrState)
    (hterm : SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape))
    (hpan : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧
        otr.senderChainKey.index = BitVec.allOnes 32))
    (hpa : otrEncryptPhysNeed B sendPhysNeed ptext.length ≤ physAvail)
    (hsa : otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤ slotsAvail)
    (hsend_ok : ∀ sretS : BitVec 64,
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
        (spqrSendCoinsSpec pl F K m.Heap m.Block sretS selfPtr nextPtr .full dqTape
          otr.pqrState tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed))
    (hsend_panic : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = selfPtr →
      sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      CryptoVerification.LibsignalSpqrV1.sendPanicsPureB (spqrDeps F K)
        (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
        (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp sendStackNeed ∗
          ptsToUninit sretS 0x48 ∗
          RustVecU8Own m.Block selfPtr .full otr.pqrState ∗
          CoinsState pl dqTape nextPtr tape ∗ m.Heap physAvail slotsAvail ∗
          SpqrOnceStorageInv pl ∗ abortPre) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
        CoinsState pl dqTape nextPtr tape ∗
        (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap physAvail slotsAvail ∗ abortPre) (fun _ => ⌜False⌝) := by
  by_cases hpan_b :
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true
  · have hpan_pure :
        CryptoVerification.LibsignalSpqrV1.sendPanicsPureB (spqrDeps F K)
          (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true := by
      rwa [← LibsignalBinary.Proofs.Cli.SpqrSendPanic.sendPanicsB_eq_sendPanicsPureB]
    have hcap640 : 640 + sendStackNeed ≤ cap := by
      unfold otrEncryptStackNeed at hcap; simp only [Nat.max_eq_max] at hcap; omega
    exact Reaches.mono_pre (by sep_perm)
      (otr_encrypt_enter_spqr_send (m := m) hpl hctx rb sretPtr selfPtr ptPtr nextPtr
        dqPt dqTape otr ptext addrOwn (SpqrOnceStorageInv pl ∗ abortPre) tape
        physAvail slotsAvail sendStackNeed cap hsp hcap640 hx1 hself_al hself_bnd
        (fun _ _ => pure_sepConj_elim_left False.elim)
        fun rbS sretS hspS hx0S hx1S hsretS_al hsretS_bnd =>
          Reaches.mono_pre (by sep_perm)
            (hsend_panic rbS sretS hspS hx0S hx1S hsretS_al hsretS_bnd hpan_pure))
  · have hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState
        (coinsTapePad tape) = false := Bool.eq_false_iff.mpr hpan_b
    obtain ⟨hsome, hidx_max⟩ := hpan.resolve_left hpan_b
    exact otr_encrypt_mutant_index_max_panic hpl hctx hext hck_panic rb sretPtr selfPtr
      ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn
      serializedAddrs tape physAvail slotsAvail sendPhysNeed sendSlotsNeed sendStackNeed
      cap haddr hsmDom_of hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hself_al hself_bnd hpt_bnd
      hpt_len hpqr_len htight hterm hnp hsome hidx_max hpa hsa hsend_ok


end BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
