/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.AllocGrow

/-!
# External `Protocol`, `Crypto`, & `Spqr` Contract Bundle (`Cli.ExtDepsProtocol`)

Combines all `Protocol`, `Wire`, `Crypto`, and `Spqr` external callee contracts (`CliProtocolModelOps`
and `CliExtProtocol`) consumed by `Cli/Handshake*.lean`, `Cli/Ratchet*.lean`, and `Cli/Main*.lean` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsProtocol

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec Dfrac SepProp SepPersistent Entails AbiCallOk Reaches StackBelow RODataAtomLoaded
  emp regsOwn ptsTo ptsToU64 ptsToUninit ptsTo_nil emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress SignalProtocolError PublicKey PrivateKey IdentityKey KeyPair ChainKey
  MessageType RatchetState SignalMessage OutgoingTripleRatchet TripleRatchet
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem spqrDeps spqrHkdfWith recv
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn RustVecU8Own KeyPairAt ProtocolAddressOwn ProtoSessionData
  ProstDecodeErrorInnerOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  MaxLogOffCtx ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_message_key_fresh_sym_ok grow_one_message_key_grow_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcDecryptSym aes256CbcDecryptSpec aesDecFailedErrAtom aesDecBadLenErrAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttStuckPost SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (RecipientParamsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  serializeProtocolAddresses
  publicKeyEqSym publicKeyDeserializeSym publicKeySerializeSym publicKeyVerifySigSym
  privateKeyDerivePubBytesSym privateKeyCalculateAgreementSym
  curveKeyPairSerdeFromPubPrivSym kemKeyPairSerdeFromPubPrivSym kemCiphertextSerializeSym
  identityKeyDecodeSym identityKeyIsSameAccountSym preKeyRecordKeyPairSym
  signalMessageTryFromSym signalMessageVerifyMacSym pksmTryFromSym pksmNewSym
  sessionStateNewSym sessionStateWithSenderChainSym sessionStateWithReceiverChainSym
  sessionStateLocalIkSym sessionStateRemoteIkSym sessionStateSetUnackPreKeyMsgSym
  sessionStateSetUnackKyberIdSym sessionStateSetKyberCtSym sessionStateClearUnackSym
  sessionStateUnackItemsSym
  sessionRecordSetSessionStateSym sessionRecordPromoteStateSym
  sessionRecordPromoteOldSessionSym sessionRecordPromoteMatchingSym
  handshakeKeysDeriveSym spqrChainParamsSym initializeBobSessionSym
  rootKeyCreateChainSym chainKeyToPbSym mkgGenerateKeysSym
  ratchetFindRecvChainKeySym ratchetConsumeMessageKeySym
  otrFromSessionStateSym otrApplyToSessionStateSym
  trFromSessionStateSym trApplyToSessionStateSym
  growOneProtoChainSym growOneProtoMessageKeySym growOneSpeSym allocFormatInnerSym
  kyber1024EncapsulateSym x25519StaticSecretDropSym spqrInitialStateSym spqrRecvSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  publicKeyEqSpec publicKeyDeserializeSpec publicKeySerializeSpec publicKeyVerifySigSpec
  privateKeyDerivePubBytesSpec privateKeyCalculateAgreementSpec
  curveKeyPairSerdeFromPubPrivSpec kemKeyPairFromPubPrivSpec kemCiphertextSerializeSpec
  identityKeyDecodeSpec identityKeyIsSameAccountSpec preKeyRecordKeyPairSpec
  signalMessageTryFromSpec signalMessageTryFrom_ser_len signalMessageVerifyMacSpec
  pksmTryFromSpec pksmNewSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateNewSpec sessionStateWithReceiverChainSpec sessionStateWithSenderChainSpec
  sessionStateLocalIkSpec sessionStateRemoteIkSpec sessionStateSetUnackPreKeyMsgSpec
  setUnackKyberPreKeyIdSpec setKyberCiphertextSpec clearUnackPreKeyMsgSpec
  sessionStateUnackItemsSpec
  setSessionStateRawSpec sessionRecordPromoteStateSpec
  sessionRecordPromoteOldSessionSpec sessionRecordPromoteMatchingSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec spqrChainParamsSpec initializeBobSessionSpec
  rootKeyCreateChainSpec chainKeyToPbSpec mkgGenerateKeysSpec
  ratchetFindRecvChainKeySpec ratchetConsumeMessageKeySpec
  otrFromSessionStateSpec otrApplyToSessionStateSpec
  trFromSessionStateSpec trApplyToSessionStateSpec
  rawVecGrowOneSpec allocFmtFormatInnerErrSpec allocFmtFormatInnerStrSpec
  kyber1024EncapsulateSpec kyber1024EncapsStuckSpec x25519Drop32CallSpec
  spqrInitialStateSpec spqrRecvSpec
)
open LibsignalBinary.Generated.Cli (
  str1_1_off3d5Atom str1_1_off89Atom str1_1_off2faAtom
)

@[expose] def rawVecGrowOnePhys (elemSize cap : Nat) : Nat :=
  if cap = 0 then mallocPhysCost (elemSize * 4)
  else reallocPhysCost (elemSize * max 4 (2 * cap))

@[expose] def rawVecGrowOneSlots (elemSize cap : Nat) : Nat :=
  if cap = 0 then mallocSlotsCost (elemSize * 4)
  else reallocSlotsCost (elemSize * max 4 (2 * cap))

/-- Exact-doubling `RawVec<T>::grow_one(hdrPtr @ x0)` (`newCap = max 4 (2 * cap)`). -/
@[expose] def rawVecGrowOneExactSpec (elemSize : Nat)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr oldBufPtr : BitVec 64) (cap : Nat) (usedBytes : List (BitVec 8))
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat % 8 = 0 ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ elemSize ∧ (cap ≠ 0 → oldBufPtr ≠ 0#64) ∧
      usedBytes.length ≤ elemSize * cap ∧ elemSize * max 4 (2 * cap) ≤ MAX_MALLOC_REQ ∧
      rawVecGrowOnePhys elemSize cap ≤ physAvail ∧
      rawVecGrowOneSlots elemSize cap ≤ slotsAvail⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full oldBufPtr ∗
    (if cap = 0 then emp
     else ptsTo oldBufPtr .full usedBytes ∗
       ptsToUninit (oldBufPtr + BitVec.ofNat 64 usedBytes.length) (elemSize * cap - usedBytes.length) ∗
       block oldBufPtr (elemSize * cap)) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newCap := max 4 (2 * cap)
    ∃ₛ newBufPtr : BitVec 64, ∃ₛ pa sa : Nat,
      ⌜newBufPtr ≠ 0#64 ∧ newBufPtr.toNat % 8 = 0 ∧ newBufPtr.toNat + elemSize * newCap ≤ 2 ^ 64 ∧
        physAvail - rawVecGrowOnePhys elemSize cap ≤ pa ∧
        slotsAvail - rawVecGrowOneSlots elemSize cap ≤ sa⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newBufPtr ∗
      ptsTo newBufPtr .full usedBytes ∗
      ptsToUninit (newBufPtr + BitVec.ofNat 64 usedBytes.length) (elemSize * newCap - usedBytes.length) ∗
      block newBufPtr (elemSize * newCap) ∗ heap pa sa

#derive_abi_frames rawVecGrowOneExactSpec

/-- Pure operation hooks and heap/stack budgets for `Protocol`, `Crypto`, and `Spqr` callees. -/
structure CliProtocolModelOps where
  sigVerify : PublicKey → List (BitVec 8) → List (BitVec 8) → Bool
  pksmBuild : BitVec 8 → BitVec 32 → Option (BitVec 32) → BitVec 32 →
    Option KyberPayload → PublicKey → IdentityKey → SignalMessage →
    Except SignalProtocolError PreKeySignalMessage
  unackEval : ProtoSessionData → Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
    BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32))
  promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8))
  promoteOld : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8))
  promoteMatch : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (BitVec 8) →
    Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData)
  archiveCurrBounded : Option ProtoSessionData → Prop
  promoteMatchingBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop
  deriveKeys : List (BitVec 8) → List (BitVec 8) × ChainKey × List (BitVec 8)
  bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → Option KeyPair → Bool
  bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
    List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
    Except SignalProtocolError ProtoSessionData
  createChainEval : List (BitVec 8) → PublicKey → PrivateKey →
    Except SignalProtocolError (List (BitVec 8) × ChainKey)
  otrExtract : ProtoSessionData → Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8)))
  trExtract : ProtoSessionData → Bool → Except SignalProtocolError (TripleRatchet (List (BitVec 8)))
  otrSessionAfter : ProtoSessionData → ProtoSessionData
  trSessionAfter : ProtoSessionData → ProtoSessionData
  kyberEncaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8) × List (BitVec 8)
  trPqrValid : List (BitVec 8) → Prop := fun _ => True
  spqrRecvTerminates : List (BitVec 8) → List (BitVec 8) → Prop
  tryFromPhys : Nat
  tryFromSlots : Nat
  consumeMkPhys : Nat
  consumeMkSlots : Nat
  spqrRecvPhys : Nat
  spqrRecvSlots : Nat
  callPhys : Nat
  callSlots : Nat
  callStack : Nat
  consumeMkEval : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState →
    Except SignalProtocolError CryptoGames.LibsignalSession.MessageKeyGenerator × RatchetState :=
    RatchetState.consumeMessageKey
  consumeMk_seed_len_lt :
    ∀ (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
      (msgType : MessageType) {rs rs' : RatchetState}
      {mkg : CryptoGames.LibsignalSession.MessageKeyGenerator},
      (∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61) →
      consumeMkEval F theirEk ck counter msgType rs = (.ok mkg, rs') →
      mkg.seed.length < 2 ^ 61 := by
    exact fun F theirEk ck counter msgType _ _ _ hseed hok =>
      ExtDepsProtocol3.consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok
  allowSampleNttExcuse : Prop := True
  allowSignalMsgVerifyMac : Prop := True
  verifyMacEval : ShaCompress → SignalMessage → Option (List (BitVec 8)) →
      IdentityKey → IdentityKey → BitVec 256 → Bool :=
    fun F sm ser sIk rIk mk => sm.verifyMacWithAddresses F ser sIk rIk mk
  dhRatchetEvict : Bool := true
  commitSpqrState : Bool := true
  allowAllocFormat : Prop := True
  allowSetSessionState : Prop := True
  tryDecryptPred : ProtoSessionData → SignalMessage → MessageType →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 → List (BitVec 8) → Prop :=
    fun _ _ _ _ _ _ _ _ => True
  allowConsumeMk : Prop := True
  consumeMkDom : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState → Prop :=
    fun _ _ _ _ _ => True
  bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop :=
    fun _ _ _ _ _ _ _ => True
  signalMsgTryFromDom : List (BitVec 8) → Prop := fun _ => True
  signalMsgTryFromEval : List (BitVec 8) → Except SignalProtocolError SignalMessage :=
    SignalMessage.tryFrom protoSignalCodec
  signalMsgTryFrom_ser_len :
    ∀ bs sm, signalMsgTryFromDom bs → signalMsgTryFromEval bs = .ok sm →
      sm.serialized.length = bs.length := by
    exact fun _ _ _ h =>
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageTryFrom_ser_len h
  allowPksmTryFrom : Prop := True
  allowSetUnack : Prop := True
  allowMlKem : Prop := True

/-- External `Protocol`, `Wire`, `Crypto`, and `Spqr` contracts consumed by `Cli/Handshake*` and `Cli/Ratchet*`. -/
structure CliExtProtocol (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (ops : CliProtocolModelOps)
    (abortPre : SepProp := emp) : Prop where
  wire : ProtocolExtWire onExit pl ctx m
  maxLogOff : ctx ⊢ MaxLogOffCtx pl
  excuseCtx : ops.allowSampleNttExcuse → (ctx ⊢ SampleNttExcuseCtx onExit pl)
  aesDecFailedErr : ctx ⊢ RODataAtomLoaded aesDecFailedErrAtom pl
  aesDecBadLenErr : ctx ⊢ RODataAtomLoaded aesDecBadLenErrAtom pl
  archiveCurrBounded_none : ops.archiveCurrBounded none
  promoteMatchingBounded_nil :
    ∀ curr, ops.archiveCurrBounded curr → ops.promoteMatchingBounded [] curr
  encaps_len : ∀ pk c, pk.length = 1568 → c.length = 32 →
    (ops.kyberEncaps pk c).1.length = 1568 ∧ (ops.kyberEncaps pk c).2.length = 32
  public_key_eq_ok : ∀ ptrA ptrB dqA dqB pkA pkB,
    AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB)
  public_key_deserialize_ok : ∀ sretPtr slicePtr dq bs,
    AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dq bs)
  public_key_serialize_ok : ∀ pkPtr dq pk pa sa,
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeSpec m pkPtr dq pk pa sa)
  public_key_verify_sig_ok : ∀ pkPtr msgPtr sigPtr dqPk dqM dqS pk msgBs sigBs pa sa,
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigSym) ctx
      (publicKeyVerifySigSpec ops.sigVerify m.Heap pkPtr msgPtr sigPtr dqPk dqM dqS pk msgBs sigBs pa sa ops.callStack)
  private_key_derive_pub_ok : ∀ sretPtr skPtr dq skBs,
    AbiCallOk onExit (pl.symAddr privateKeyDerivePubBytesSym) ctx
      (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs ops.callStack)
  private_key_calc_agr_ok : ∀ sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa,
    AbiCallOk onExit (pl.symAddr privateKeyCalculateAgreementSym) ctx
      (privateKeyCalculateAgreementSpec m sretPtr skPtr pkPtr dqSk dqPk sk pk pa sa)
  curve_kp_serde_ok : ∀ sretPtr pubPtr privPtr dqP dqS pubBs privBs,
    AbiCallOk onExit (pl.symAddr curveKeyPairSerdeFromPubPrivSym) ctx
      (curveKeyPairSerdeFromPubPrivSpec m.Block sretPtr pubPtr privPtr dqP dqS pubBs privBs)
  kem_kp_serde_ok : ∀ sretPtr pubPtr privPtr dqP dqS pubBs privBs pa sa,
    AbiCallOk onExit (pl.symAddr kemKeyPairSerdeFromPubPrivSym) ctx
      (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqP dqS pubBs privBs pa sa)
  kem_ct_serialize_ok : ∀ selfPtr dq ct pa sa,
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx
      (kemCiphertextSerializeSpec m selfPtr dq ct pa sa)
  identity_key_decode_ok : ∀ sretPtr slicePtr dq bs,
    AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) ctx
      (identityKeyDecodeSpec m.Block sretPtr slicePtr dq bs)
  identity_key_same_account_ok : ∀ ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB,
    AbiCallOk onExit (pl.symAddr identityKeyIsSameAccountSym) ctx
      (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB)
  pre_key_record_kp_ok : ∀ sretPtr recPtr dq pubBs privBs id,
    AbiCallOk onExit (pl.symAddr preKeyRecordKeyPairSym) ctx
      (preKeyRecordKeyPairSpec m.Block sretPtr recPtr dq pubBs privBs id ops.callStack)
  signal_msg_try_from_ok : ∀ sretPtr slicePtr dq bs pa sa,
    ops.signalMsgTryFromDom bs →
    AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa
        ops.tryFromPhys ops.tryFromSlots ops.callStack ops.signalMsgTryFromEval)
  signal_msg_verify_mac_ok :
    ops.allowSignalMsgVerifyMac →
    ∀ sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa,
      ((serA ≠ none ∨ sm.addresses ≠ none) →
        ∃ dqSa dqRa sName rName sDev rDev,
          serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
          addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                     ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) →
      AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) ctx
        (signalMessageVerifyMacSpec F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa ops.callPhys ops.callSlots ops.callStack
          ops.verifyMacEval)
  pksm_try_from_ok : ops.allowPksmTryFrom →
    ∀ sretPtr slicePtr dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dq bs pa sa ops.tryFromPhys ops.tryFromSlots ops.callStack)
  pksm_new_ok : ∀ sretPtr kyberPtr bkPtr ikPtr smPtr dqBk dqIk ver regId opkId spkId kyberOpt bk ik sm addrs pa sa,
    AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
      (pksmNewSpec m.Heap m.Block ops.pksmBuild sretPtr kyberPtr bkPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt bk ik sm addrs pa sa ops.callPhys ops.callSlots ops.callStack)
  session_state_new_ok : ∀ sretPtr oIk tIk rk bk pq dqO dqT dqR dqB ver ourIk theirIk rkBs baseKey pqSt pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateNewSym) ctx
      (sessionStateNewSpec m.Heap m.Block sretPtr oIk tIk rk bk pq dqO dqT dqR dqB
        ver ourIk theirIk rkBs baseKey pqSt pa sa ops.callPhys ops.callSlots ops.callStack)
  session_state_with_recv_ok : ∀ sretPtr selfPtr ekPtr ckPtr dqEk dqCk sd ek ck pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateWithReceiverChainSym) ctx
      (sessionStateWithReceiverChainSpec m.Heap m.Block sretPtr selfPtr ekPtr ckPtr dqEk dqCk
        sd ek ck pa sa ops.callPhys ops.callSlots ops.callStack)
  session_state_with_send_ok : ∀ sretPtr selfPtr kpPtr ckPtr dqKp dqCk sd kp ck pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) ctx
      (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr kpPtr ckPtr dqKp dqCk
        sd kp ck pa sa ops.callPhys ops.callSlots ops.callStack)
  session_state_local_ik_ok : ∀ sretPtr selfPtr dq sd,
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd ops.callStack)
  session_state_remote_ik_ok : ∀ sretPtr selfPtr dq sd,
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd ops.callStack)
  session_state_set_unack_prekey_ok : ops.allowSetUnack →
    ∀ selfPtr bkPtr dqBk sd opkId spkId bk tvSec tvNsec pa sa,
      tvSec * 1000#64 + (tvNsec / 1000000#32).zeroExtend 64 = tvSec →
      AbiCallOk onExit (pl.symAddr sessionStateSetUnackPreKeyMsgSym) ctx
        (sessionStateSetUnackPreKeyMsgSpec m.Heap m.Block selfPtr bkPtr dqBk sd opkId spkId bk
          tvSec tvNsec pa sa ops.callPhys ops.callSlots ops.callStack)
  session_state_set_unack_kyber_ok : ops.allowSetUnack →
    ∀ selfPtr sd p id,
      AbiCallOk onExit (pl.symAddr sessionStateSetUnackKyberIdSym) ctx
        (setUnackKyberPreKeyIdSpec m.Block selfPtr sd p id)
  session_state_set_kyber_ct_ok : ∀ selfPtr sd ct pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateSetKyberCtSym) ctx
      (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct pa sa m.freeStackNeed)
  session_state_clear_unack_ok : ∀ selfPtr sd pa sa,
    AbiCallOk onExit (pl.symAddr sessionStateClearUnackSym) ctx
      (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
  session_state_unack_items_ok : ∀ sretPtr selfPtr dq sd,
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsSpec m.Block ops.unackEval sretPtr selfPtr dq sd ops.callStack)
  session_record_set_state_ok : ops.allowSetSessionState →
    ∀ recPtr srcPtr prev curr newSd pa sa,
      AbiCallOk onExit (pl.symAddr sessionRecordSetSessionStateSym) ctx
        (setSessionStateRawSpec m.Heap m.Block recPtr srcPtr prev curr newSd pa sa m.freeStackNeed)
  session_record_promote_state_ok : ∀ recPtr srcPtr prev curr newSd pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteStateSym) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block ops.promotePrev ops.archiveCurrBounded
        recPtr srcPtr prev curr newSd pa sa ops.callPhys ops.callSlots ops.callStack)
  session_record_promote_old_ok : ∀ recPtr srcPtr prev curr idx newSd pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteOldSessionSym) ctx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block ops.promoteOld ops.archiveCurrBounded
        recPtr srcPtr prev curr idx newSd pa sa ops.callPhys ops.callSlots ops.callStack)
  session_record_promote_matching_ok : ∀ sretPtr recPtr bkPtr dqBk prev curr ver bkBs pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteMatchingSym) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block ops.promoteMatch ops.promoteMatchingBounded
        sretPtr recPtr bkPtr dqBk prev curr ver bkBs pa sa ops.callPhys ops.callSlots ops.callStack)
  handshake_keys_derive_ok : ∀ sretPtr secPtr dq secBs pa sa,
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec ops.deriveKeys m.Heap sretPtr secPtr dq secBs pa sa ops.callStack)
  spqr_chain_params_ok : ∀ selfConn,
    AbiCallOk onExit (pl.symAddr spqrChainParamsSym) ctx (spqrChainParamsSpec selfConn)
  initialize_bob_session_ok : ops.allowMlKem →
    ∀ sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa,
      AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
        (initializeBobSessionSpec m.Heap m.Block ops.bobPreDecapsOk ops.bobEval
          sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp
          pa sa ops.callPhys ops.callSlots ops.callStack ops.bobPre)
  initialize_bob_session_stuck : ops.allowSampleNttExcuse →
    ∀ rb sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa cap,
      rb.sp.toNat % 16 = 0 → ops.callStack ≤ cap →
      rb.x8 = sretPtr → rb.x0 = pPtr → rb.x1 = rKpPtr →
      sretPtr.toNat % 8 = 0 → sretPtr.toNat + 344 ≤ 2 ^ 64 →
      ops.bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true →
      ¬ Kyber1024DecapsTerminates kSec →
      ops.callPhys ≤ pa → ops.callSlots ≤ sa →
      Reaches onExit (pl.symAddr initializeBobSessionSym)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 344 ∗
          RecipientParamsOwn m.Block pPtr ctBoxPtr dqP oIk oSk oSpk tIk tEk kPub kSec oOpk selfS ∗
          RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
          KeyPairAt rKpPtr dqRkp rKp ∗
          m.Heap pa sa)
        (SampleNttStuckPost pl)
  root_key_create_chain_ok : ∀ sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa,
    AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
      (rootKeyCreateChainSpec m.Heap m.Block ops.createChainEval sretPtr rkPtr tRkPtr oPrivPtr
        dqRk dqT dqP rk tRk oPriv pa sa ops.callPhys ops.callSlots ops.callStack)
  chain_key_to_pb_ok : ∀ sretPtr ckPtr dq ck pa sa,
    AbiCallOk onExit (pl.symAddr chainKeyToPbSym) ctx
      (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa m.mallocStackNeed)
  mkg_generate_keys_ok : ops.allowSignalMsgVerifyMac →
    ∀ selfPtr pqOptPtr sretPtr v pqKey salt pa sa,
      AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
        (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa ops.callStack)
  ratchet_find_recv_ck_ok : ∀ sretPtr rsPtr ekPtr dqRs dqEk rs ek,
    AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) ctx
      (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek ops.callStack)
  ratchet_consume_mk_ok : ops.allowConsumeMk →
    ∀ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa,
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
        (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre sretPtr rsPtr ekPtr ckPtr addrPtr
          dqEk dqCk dqA rs ek ck ctr mt addr pa sa ops.consumeMkPhys ops.consumeMkSlots ops.callStack
          ops.consumeMkEval ops.consumeMkDom)
  otr_from_session_ok : ∀ sretPtr stPtr sd pa sa,
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block ops.otrExtract ops.otrSessionAfter sretPtr stPtr sd
        pa sa ops.callPhys ops.callSlots ops.callStack)
  otr_apply_to_session_ok : ∀ otrPtr stPtr otr sd pa sa,
    AbiCallOk onExit (pl.symAddr otrApplyToSessionStateSym) ctx
      (otrApplyToSessionStateSpec m.Heap m.Block otrPtr stPtr otr sd pa sa m.mallocStackNeed m.freeStackNeed)
  tr_from_session_ok : ∀ sretPtr stPtr sd selfS pa sa,
    ((∃ tr, ops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List CryptoGames.LibsignalSession.ReceiverChain,
        sd.receiverChains = rcs.map .ofReceiverChain) →
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block ops.trExtract ops.trSessionAfter sretPtr stPtr sd selfS
        pa sa ops.callPhys ops.callSlots ops.callStack)
  tr_apply_to_session_ok : ∀ trPtr stPtr tr sd pa sa,
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa ops.callPhys ops.callSlots ops.callStack)
  otr_session_after_eq : ∀ sd,
    ops.otrSessionAfter sd = sd ∨ ops.otrSessionAfter sd = { sd with pqRatchetState := [] }
  tr_session_after_eq : ∀ sd,
    ops.trSessionAfter sd = { sd with receiverChains := [] } ∨
    ops.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] }
  unackEval_clear_pqr : ∀ sd,
    ops.unackEval { sd with pqRatchetState := [] } = ops.unackEval sd
  grow_one_chain_ok : ∀ hdrPtr oldBuf cap used pa sa,
    cap ≤ 1000 →
    AbiCallOk onExit (pl.symAddr growOneProtoChainSym) ctx
      (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa ops.callPhys ops.callSlots ops.callStack)
  grow_one_mk_ok : ∀ hdrPtr oldBuf cap used pa sa,
    rawVecGrowOnePhys 104 cap ≤ ops.callPhys →
    AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) ctx
      (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa ops.callPhys ops.callSlots ops.callStack)
  grow_one_spe_ok : ∀ hdrPtr oldBuf cap used pa sa,
    cap ≤ 1000 →
    AbiCallOk onExit (pl.symAddr growOneSpeSym) ctx
      (rawVecGrowOneSpec 48 m.Heap m.Block hdrPtr oldBuf cap used pa sa ops.callPhys ops.callSlots ops.callStack)
  alloc_format_inner_err_ok : ops.allowAllocFormat →
    ∀ piecesPtr argsPtr errPtr sretPtr dqErr err pa sa,
      (piecesPtr = pl.atomAddr str1_1_off3d5Atom.id ∨ piecesPtr = pl.atomAddr str1_1_off2faAtom.id) →
      (match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True) →
      AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
        (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
          pa sa ops.callPhys ops.callSlots ops.callStack)
  alloc_format_inner_str_ok : ops.allowAllocFormat →
    ∀ piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr dqVal dqStr strBs pa sa,
      piecesPtr = pl.atomAddr str1_1_off89Atom.id →
      AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
        (allocFmtFormatInnerStrSpec pl m.Heap m.Block piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr
          dqVal dqStr strBs pa sa ops.callPhys ops.callSlots ops.callStack)
  kyber_encaps_ok : ops.allowMlKem →
    ∀ sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs,
      AbiCallOk onExit (pl.symAddr kyber1024EncapsulateSym) ctx
        (kyber1024EncapsulateSpec ops.kyberEncaps sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs ops.callStack)
  kyber_encaps_stuck_ok : ops.allowSampleNttExcuse →
    ∀ sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs,
      AbiCallOk onExit (pl.symAddr kyber1024EncapsulateSym) ctx
        (kyber1024EncapsStuckSpec sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs ops.callStack)
  x25519_static_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx
      (x25519Drop32CallSpec ops.callStack ptr bs)
  aes256_cbc_decrypt_ok : ∀ sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa,
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv
        MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed ops.callStack)
  spqr_initial_state_ok : ∀ paramsPtr authKeyPtr sretPtr dqP dqK params ePre pa sa,
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateSpec F K m.Heap m.Block paramsPtr authKeyPtr sretPtr dqP dqK params
        ePre ePre pa sa ops.callPhys ops.callSlots ops.callStack)
  spqr_recv_ok : ops.allowMlKem →
    ∀ stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa,
      AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
        (spqrRecvSpec F K ops.trPqrValid ops.spqrRecvTerminates m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
          stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa ops.spqrRecvPhys ops.spqrRecvSlots ops.callStack)
  spqr_recv_stuck : ops.allowSampleNttExcuse →
    ∀ rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap,
      rb.sp.toNat % 16 = 0 → ops.callStack ≤ cap →
      rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
      stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 0x30 ≤ 2 ^ 64 →
      stBs.length ≤ 300000 → ops.trPqrValid stBs → msgBs.length ≤ 2097152 →
      ¬ ops.spqrRecvTerminates stBs msgBs →
      ops.spqrRecvPhys ≤ pa → ops.spqrRecvSlots ≤ sa →
      Reaches onExit (pl.symAddr spqrRecvSym)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 0x30 ∗
          RustVecU8Own m.Block stPtr dqSt stBs ∗
          RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
          SpqrOnceStorageInv pl ∗ m.Heap pa sa)
        (SampleNttStuckPost pl)
  grow_one_mk_iface_ok :
    ∀ (m' : MallocngIface onExit pl), (ctx ⊢ m'.Ctx) →
      ∀ hdrPtr oldBuf cap used pa sa,
        AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) ctx
          (rawVecGrowOneExactSpec 104 m'.Heap m'.Block hdrPtr oldBuf cap used pa sa
            (112 + Nat.max 64 (Nat.max m'.mallocStackNeed m'.reallocStackNeed)))
  decode_varint_slow_iface_ok :
    ∀ (m' : MallocngIface onExit pl), (ctx ⊢ m'.Ctx) → 64 ≤ m'.reallocStackNeed →
      ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
        AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
          (decodeVarintSlowCallSpec (96 + m'.mallocStackNeed) outerPtr sliceCellPtr dataPtr
            dqOuter dqData bs
            (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
              m'.Heap physAvail slotsAvail)
            (fun kindBs boxPtr =>
              ProstDecodeErrorInnerOwn m'.Block boxPtr kindBs 0 [] ∗
              m'.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))

/-- Turnkey instantiation of `CliExtProtocol.grow_one_mk_iface_ok` from `Protocol.AllocGrow`. -/
theorem grow_one_mk_iface_of_protocol {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : ProtocolPlacementCore pl)
    (hctx : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (m' : MallocngIface onExit pl) (hm' : ctx ⊢ m'.Ctx)
    (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr growOneProtoMessageKeySym) ctx
      (rawVecGrowOneExactSpec 104 m'.Heap m'.Block hdrPtr oldBuf cap used pa sa
        (112 + Nat.max 64 (Nat.max m'.mallocStackNeed m'.reallocStackNeed))) := by
  by_cases hc0 : cap = 0
  · subst hc0
    by_cases hu : used = []
    · subst hu
      have hok := grow_one_message_key_fresh_sym_ok m' hdrPtr oldBuf pa sa hpl hctx hrt hm'
      refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hok
      · dsimp only [rawVecGrowOneFreshSpec, rawVecGrowOneExactSpec]
        have : m'.mallocStackNeed ≤ Nat.max 64 (Nat.max m'.mallocStackNeed m'.reallocStackNeed) :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _)
        omega
      · dsimp only [rawVecGrowOneFreshSpec, rawVecGrowOneExactSpec, rawVecGrowOnePhys, rawVecGrowOneSlots]
        refine pure_sepConj_elim_left fun ⟨hx0, _, h16, _, _, _, hmax, hp, hs⟩ => ?_
        simp only [↓reduceIte, emp_sepConj] at hmax hp hs ⊢
        exact pure_sepConj_intro_left ⟨hx0, h16, hmax, hp, hs⟩ Entails.rfl
      · dsimp only [rawVecGrowOneFreshSpec, rawVecGrowOneExactSpec, rawVecGrowOnePhys, rawVecGrowOneSlots]
        refine sepExists_elim fun newPtr =>
          pure_sepConj_elim_left fun ⟨hnz, hal16, _, hbnd⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 416))
        refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 416))
        simp only [↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero,
          ptsTo_nil newPtr .full, emp_sepConj]
        exact pure_sepConj_intro_left
          ⟨hnz, by omega, hbnd, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
    · apply AbiCallOk.of_exact_stack; intro rb _
      dsimp only [rawVecGrowOneExactSpec]
      refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) ?_ (Reaches.pure_left False.elim)
      refine Entails.trans
        (by sep_perm : _ ⊢ ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat % 8 = 0 ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧
          1 ≤ 104 ∧ (0 ≠ 0 → oldBuf ≠ 0#64) ∧ used.length ≤ 104 * 0 ∧
          104 * max 4 (2 * 0) ≤ MAX_MALLOC_REQ ∧
          rawVecGrowOnePhys 104 0 ≤ pa ∧ rawVecGrowOneSlots 104 0 ≤ sa⌝ ∗
          (ctx ∗ regsOwn rb ∗
            StackBelow rb.sp (112 + Nat.max 64 (Nat.max m'.mallocStackNeed m'.reallocStackNeed)) ∗
            ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full oldBuf ∗
            (if (0 : Nat) = 0 then emp else
              ptsTo oldBuf .full used ∗
                ptsToUninit (oldBuf + BitVec.ofNat 64 used.length) (104 * 0 - used.length) ∗
                m'.Block oldBuf (104 * 0)) ∗
            m'.Heap pa sa)) ?_
      exact pure_sepConj_elim_left fun ⟨_, _, _, _, _, hlen0, _, _, _⟩ =>
        False.elim (hu (List.eq_nil_of_length_eq_zero (by omega)))
  · have hok := grow_one_message_key_grow_sym_ok m' hdrPtr oldBuf cap used pa sa hpl hctx hrt hm'
    have hcap_eq : rawVecGrowOneCap cap = max 4 (2 * cap) := Nat.max_comm (2 * cap) 4
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hok
    · dsimp only [rawVecGrowOneGrowSpec, rawVecGrowOneExactSpec]
      have h1 : 64 ≤ Nat.max 64 (Nat.max m'.mallocStackNeed m'.reallocStackNeed) := Nat.le_max_left _ _
      have h2 : m'.reallocStackNeed ≤ Nat.max 64 (Nat.max m'.mallocStackNeed m'.reallocStackNeed) :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _)
      exact Nat.add_le_add_left (Nat.max_le.mpr ⟨h1, h2⟩) 112
    · dsimp only [rawVecGrowOneGrowSpec, rawVecGrowOneExactSpec, rawVecGrowOnePhys, rawVecGrowOneSlots]
      rw [hcap_eq]
      refine pure_sepConj_elim_left fun ⟨hx0, _, h16, _, hne, hlen, hmax, hp, hs⟩ => ?_
      simp only [hc0, ↓reduceIte] at hp hs ⊢
      exact pure_sepConj_intro_left ⟨hx0, h16, by omega, hne hc0, hlen, hmax, hp, hs⟩ (by sep_perm)
    · dsimp only [rawVecGrowOneGrowSpec, rawVecGrowOneExactSpec, rawVecGrowOnePhys, rawVecGrowOneSlots]
      rw [hcap_eq]
      refine sepExists_elim fun newPtr =>
        pure_sepConj_elim_left fun ⟨hnz, hal16, _, hbnd⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_
        (sepExists_intro _ (pa - reallocPhysCost (104 * max 4 (2 * cap)) + freePhysRefund (104 * cap)))
      refine Entails.trans ?_
        (sepExists_intro _ (sa - reallocSlotsCost (104 * max 4 (2 * cap))))
      simp only [hc0, ↓reduceIte]
      exact pure_sepConj_intro_left
        ⟨hnz, by omega, hbnd, Nat.le_add_right _ _, Nat.le_refl _⟩ Entails.rfl

end LibsignalBinary.Proofs.Cli.ExtDepsProtocol
