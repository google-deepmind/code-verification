/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import ProofLib.VDec.V2
public import ProofLib.IPM
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.AllocShims
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.StoresDrop1
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeClone0
public import LibsignalBinary.Proofs.Cli.HandshakeDrops2
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
public import GeneratedLean.VDec.CliHandshakeTryDecryptDecomp
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# MAC-Failure `try_decrypt_with_state<Coins>` V2 Helper Blocks (`WeakStateTryDecryptErr1`)

Slices the VDec V2 infrastructure, epilogue blocks (upgraded to return
`MacFailSpeOwn`, preserving tag `24 ≠ 23`), and Stages 1–2a of
`try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`) for the
`Historical/WeakState` first-attempt decryption failure path.
-/

set_option autoImplicit false

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  Reaches regsOwn StackBelow
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_left_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepImp_intro sepImp_mp ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToUninit_add
  ptsTo_va_bound ptsToUninit_va_bound extract_pers
  pers_dup pers_dup_box pers_eq_self affine_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt RegLoc AbiVal
  fnSpecAt_of_abiCallOk fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt
  AtomVeneersLoaded atomVeneersLoaded_of_noVeneers GotSlotsLoaded
)
open AtomSep.IPM (
  ptsToUninit_merge ptsToUninit_merge_at ptsToUninit_slice0 ptsToUninit_slice
  ptsTo_reclaim ptsTo_reclaim_len ptsToU8_to_uninit ptsToU16_to_uninit ptsToU32_to_uninit
  ptsToU64_to_uninit ptsToU128_to_uninit
)
open VerifiedLibraries.MuslRust (
  memmoveAtom memcpyUninitSpec memmoveInBufSpec memmove_in_buf_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeys MessageKeyGenerator SignalProtocolError
  aesCbcDecrypt
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Recv Error spqrDeps spqrHkdfWith recv recvKeyToSalt? recv_key_valid
)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_5AtomId
  lanon_f338034f43cf1bed19add95adef97012_10Atom lanon_f338034f43cf1bed19add95adef97012_54Atom
  lanon_f338034f43cf1bed19add95adef97012_115Atom
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  str1_1_off3d5Atom str1_1_off2faAtom str1_1_off89Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  AesCbcDecResultOwn aes256CbcDecryptSpec aesDecFailedErrAtom aesDecBadLenErrAtom
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte speTagBaseWord vecNoneNicheWord isSpeCopyTag isSpeStringTag
  ResultNeg2AnyErrOwn RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt ChainKeyAt OptSenderChainAt
  ProtoMessageKeyData ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsState coinsDraw coinsFillUninitSpec coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliTryDecryptCodeCtx SampleNttExcuseCtx reaches_of_sampleNttStuck
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses
  publicKeySerializeSym privateKeyDerivePubBytesSym identityKeyIsSameAccountSym
  signalMessageVerifyMacSym sessionStateLocalIkSym sessionStateRemoteIkSym sessionStateClearUnackSym
  rootKeyCreateChainSym chainKeyToPbSym mkgGenerateKeysSym
  ratchetFindRecvChainKeySym ratchetConsumeMessageKeySym
  trFromSessionStateSym trApplyToSessionStateSym
  growOneProtoChainSym allocFormatInnerSym x25519StaticSecretDropSym
  spqrRecvSym spqrErrorFmtSym BoxSliceRegsOwn
  LocalIkResultOwn RemoteIkResultOwn FindRecvChainKeyResultOwn CreateChainResultOwn
  MessageKeysAt MessageKeyGenValOwn ConsumeMessageKeyResultOwn SpqrErrorBytesMatch SpqrErrorOwn SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool publicKeySerializeSpec privateKeyDerivePubBytesSpec identityKeyIsSameAccountSpec
  signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto
  rootKeyCreateChainSpec chainKeyToPbSpec mkgGenerateKeysSpec
  ratchetFindRecvChainKeySpec ratchetConsumeMessageKeySpec
  trFromSessionStateSpec trApplyToSessionStateSpec rawVecGrowOneSpec
  allocFmtFormatInnerErrSpec allocFmtFormatInnerStrSpec x25519Drop32CallSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliStoresSpqrOps CliExtStoresSpqr protocolAddressFmtSpec protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom handshakeDropGlueChainAtom pers_pair
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ptsToU64_pair_eq
  RelocAt reloc_ptsTo reloc_pair reloc_vecU8 reloc_vecMk reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (
  dropGlueChainSpec handshake_drop_glue_chain_of_code
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalIsSelfSend evalDhRatchetStep evalTryDecryptWithState
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed TryDecryptWithStateBounded
  tryDecryptWithStateSpec serializeProtocolAddresses_isSome dhRatchetStep_seed_len_lt
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx hrm_ctx_try_decrypt_loaded
  td_ctx_code td_ctx_drop_chain td_ctx_memcpy td_ctx_memmove td_ctx_coins td_ctx_rodata5
  td_memcpy_uninit_ok speOwn_word0_ne_neg2 leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (
  ProtocolAddrFmtOk SpqrRecvPanicOk
)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (
  spqrRecv_not_invalidParams serviceIdParse_length_le_1048576
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok allocasUninit)
open VDec.Lift (FrameLayout)
open GeneratedLean.VDec.CliHandshakeTryDecryptDecomp (
  cliHandshakeTryDecryptMachCFG cliHandshakeTryDecryptHints
  cliHandshakeTryDecryptIR cliHandshakeTryDecrypt_decompiled cliHandshakeTryDecrypt_all64
)


/-! ## 0. `MacFailSpeOwn` & `TryDecryptMacFailPath` Spec -/

/-- Exact ownership of the tag-24 (`InvalidMessage`) string error returned by
`try_decrypt_with_state` when `verifyMac` fails (`tag = 24 ≠ 23 DuplicatedMessage`). -/
def MacFailSpeOwn (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) : SepProp :=
  ∃ₛ (strBs tail16 : List (BitVec 8)),
    SignalProtocolErrorValOwn block sretPtr .full (.withString 24 strBs tail16)

/-- Straight-line pure witness predicate characterizing the `Historical/WeakState`
first-attempt MAC-failure path through `try_decrypt_with_state`. -/
def TryDecryptMacFailPath (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) : Prop :=
  ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (h32 : (tape.take 32).length = 32)
    (rk2 : List (BitVec 8)) (sendCk : ChainKey)
    (rs' : RatchetState) (mkg : MessageKeyGenerator) (rs2 : RatchetState)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt),
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr ∧
    tr.ratchet.receiverChains.length < 5 ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
    tr.ratchet.senderChain = some oldSc ∧
    pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
    pops.createChainEval rk1 sm.senderRatchetKey
      ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk) ∧
    evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
    pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rs' = (.ok mkg, rs2) ∧
    recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
    pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
    recvKeyToSalt? spqrOut.key = some salt ∧
    pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false

/-- Strengthened `AbiSpec` for `try_decrypt_with_state<Coins>` on the MAC-failure
path: preserves `MacFailSpeOwn` (`tag = 24 ≠ 23`) instead of erasing the error
tag into `PollReadyVecResultOwn ... none`. -/
def tryDecryptMacFailSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := tryDecryptStackNeed m pops
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = statePtr ∧ rb.x2 = senderPtr ∧ rb.x3 = receiverPtr ∧
      rb.x4 = smPtr ∧ rb.x5.truncate 8 = messageTypeByte msgType ∧ rb.x6 = sessType ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      statePtr ≠ 0#64 ∧ statePtr.toNat % 8 = 0 ∧
      senderPtr ≠ 0#64 ∧ senderPtr.toNat % 8 = 0 ∧
      receiverPtr ≠ 0#64 ∧ receiverPtr.toNat % 8 = 0 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      smAddrs = sm.addresses ∧
      TryDecryptWithStateBounded F K pops sd sm senderName recipientName tape ∧
      TryDecryptMacFailPath F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape ∧
      tryDecryptPhysCost pops sm.ciphertext.length ≤ physAvail ∧
      tryDecryptSlotsCost pops sm.ciphertext.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionStructureOwn m.Block statePtr .full sd ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ (pa sa : Nat) (sdErr : ProtoSessionData) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
        slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
      MacFailSpeOwn m.Block sretPtr ∗
      SessionStructureOwn m.Block statePtr .full sdErr ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CoinsState pl dqTape np' tp' ∗
      CliHwStorageInv pl ∗
      m.Heap pa sa

/-! ## 1. V2 Infrastructure: `CallCfg`, O(1) V1→V2 `FnSpecAt` Bridge, & Mod-16 Soundness Wrapper -/

def tdMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

abbrev tdCfg {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl cliHandshakeTryDecryptMachCFG cliHandshakeTryDecryptHints (tdMcs m pops)

abbrev tdCfg0 : VDec.V2.CallCfg where
  symAddr        := fun _ => 0#64
  symSig?        := VDec.V2.symSigOfSigs cliHandshakeTryDecryptMachCFG.symSigs
  maxCalleeStack := 0
  sretSyms       := cliHandshakeTryDecryptMachCFG.sretSyms
  flavor         := .sysv
  retCount       := cliHandshakeTryDecryptHints.retRegs.length
  symSimdSig     := VDec.Lift.symSimdSigOf cliHandshakeTryDecryptMachCFG.symSimdSigs
  vretCount      := cliHandshakeTryDecryptHints.retVRegs.length

abbrev cLocs : Nat → List RegLoc
  | 0 => []
  | 1 => [.x 0]
  | 2 => [.x 0, .x 1]
  | 3 => [.x 0, .x 1, .x 2]
  | 4 => [.x 0, .x 1, .x 2, .x 3]
  | 5 => [.x 0, .x 1, .x 2, .x 3, .x 4]
  | 6 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5]
  | 7 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6]
  | n => RegLoc.gprs n

abbrev v1Sig (nArgs nRets stackNeed : Nat) : CallSig where
  argLocs   := cLocs nArgs
  retLocs   := cLocs nRets
  stackNeed := stackNeed
  flavor    := .sysv

abbrev v1SigSret (nArgs nRets stackNeed : Nat) : CallSig where
  argLocs   := .sret :: cLocs nArgs
  retLocs   := cLocs nRets
  stackNeed := stackNeed
  flavor    := .sysv

def v1CallSpec (nArgs nRets maxStack : Nat) (abi : AbiSpec) : CallSpec where
  sig  := v1Sig nArgs nRets maxStack
  pre  := fun args => abi.pre (CallSig.regsOfVals (cLocs nArgs) args)
  post := fun args rets => abi.post (CallSig.regsOfVals (cLocs nArgs) args) (CallSig.regsOfVals (cLocs nRets) rets)

def v1CallSpecSret (nArgs nRets maxStack : Nat) (abi : AbiSpec) : CallSpec where
  sig  := v1SigSret nArgs nRets maxStack
  pre  := fun args => abi.pre (CallSig.regsOfVals (.sret :: cLocs nArgs) args)
  post := fun args rets => abi.post (CallSig.regsOfVals (.sret :: cLocs nArgs) args) (CallSig.regsOfVals (cLocs nRets) rets)

theorem fnSpecAt_v1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (nArgs nRets maxStack : Nat) {abi : AbiSpec}
    (hstack : abi.stackNeed ≤ maxStack)
    (hok : AbiCallOk onExit entry ctx abi)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs nArgs) ((cLocs nArgs).map (RegLoc.read rb))) = abi.pre rb := by
      intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (cLocs nArgs) ((cLocs nArgs).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs nRets) ((cLocs nRets).map (RegLoc.read rb'))) := by
      intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit entry (v1CallSpec nArgs nRets maxStack abi) :=
  fnSpecAt_of_abiCallOk_conseq hstack
    (fun rb => Entails.of_eq (hpre rb))
    (fun rb rb' _ => Entails.of_eq (hpost rb rb')) hok

theorem fnSpecAt_v1Sret {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (nArgs nRets maxStack : Nat) {abi : AbiSpec}
    (hstack : abi.stackNeed ≤ maxStack)
    (hok : AbiCallOk onExit entry ctx abi)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (.sret :: cLocs nArgs) ((.sret :: cLocs nArgs).map (RegLoc.read rb))) = abi.pre rb := by
      intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (.sret :: cLocs nArgs) ((.sret :: cLocs nArgs).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs nRets) ((cLocs nRets).map (RegLoc.read rb'))) := by
      intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit entry (v1CallSpecSret nArgs nRets maxStack abi) :=
  fnSpecAt_of_abiCallOk_conseq hstack
    (fun rb => Entails.of_eq (hpre rb))
    (fun rb rb' _ => Entails.of_eq (hpost rb rb')) hok

theorem td_checkCall {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (sym : VDec.IR.SymId) (nArgs nRets : Nat) (abi : AbiSpec)
    (h0 : VDec.V2.CallCfg.checkCall tdCfg0 (some sym) nArgs nRets (v1Sig nArgs nRets 0)
        false (tdCfg0.symSimdSig sym).1 0 = true) :
    VDec.V2.CallCfg.checkCall (tdCfg pl m pops) (some sym) nArgs nRets
        (v1CallSpec nArgs nRets (tdMcs m pops) abi).sig
        false ((tdCfg pl m pops).symSimdSig sym).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.checkCall, tdCfg, tdCfg0, VDec.V2.CallCfg.ofFn, CallSig.fitsCall,
    v1CallSpec, v1Sig] at h0 ⊢
  simpa using h0

theorem td_checkCallSret {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (sym : VDec.IR.SymId) (nArgs nRets : Nat) (abi : AbiSpec)
    (h0 : VDec.V2.CallCfg.checkCall tdCfg0 (some sym) (nArgs + 1) nRets (v1SigSret nArgs nRets 0)
        false (tdCfg0.symSimdSig sym).1 0 = true) :
    VDec.V2.CallCfg.checkCall (tdCfg pl m pops) (some sym) (nArgs + 1) nRets
        (v1CallSpecSret nArgs nRets (tdMcs m pops) abi).sig
        false ((tdCfg pl m pops).symSimdSig sym).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.checkCall, tdCfg, tdCfg0, VDec.V2.CallCfg.ofFn, CallSig.fitsCall,
    v1CallSpecSret, v1SigSret] at h0 ⊢
  simpa using h0

set_option hygiene false in
local macro "td_call" sym:num "," nArgs:num "," nRets:num "," abi:term : tactic => do
  match nRets.getNat with
  | 0 => `(tactic| (
      iApply (VDec.V2.wpOpsG_call_0 (A := VDec.V2.arm64V2Arch)
        (v1CallSpec $nArgs 0 (tdMcs m pops) $abi)
        (td_checkCall pl m pops $sym $nArgs 0 $abi (by decide +kernel)))
      iSplit; · iAssumption))
  | 1 => `(tactic| (
      iApply (VDec.V2.wpOpsG_call_1 (A := VDec.V2.arm64V2Arch)
        (v1CallSpec $nArgs 1 (tdMcs m pops) $abi)
        (td_checkCall pl m pops $sym $nArgs 1 $abi (by decide +kernel)))
      iSplit; · iAssumption))
  | 2 => `(tactic| (
      iApply (VDec.V2.wpOpsG_call_2 (A := VDec.V2.arm64V2Arch)
        (v1CallSpec $nArgs 2 (tdMcs m pops) $abi)
        (td_checkCall pl m pops $sym $nArgs 2 $abi (by decide +kernel)))
      iSplit; · iAssumption))
  | _ => Lean.Macro.throwUnsupported

set_option hygiene false in
local macro "td_call_sret" sym:num "," nArgs:num "," nRets:num "," abi:term : tactic =>
  `(tactic| (
    iApply (VDec.V2.wpOpsG_call_0 (A := VDec.V2.arm64V2Arch)
      (v1CallSpecSret $nArgs $nRets (tdMcs m pops) $abi)
      (td_checkCallSret pl m pops $sym $nArgs $nRets $abi (by decide +kernel)))
    iSplit; · iAssumption))

local macro "td_call_dsimp" spec:ident : tactic =>
  `(tactic| dsimp only [v1CallSpec, v1CallSpecSret, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as128, List.getD,
    List.map, Option.getD, CallSig.regsOfVals, cLocs, RegLoc.write, AtomSep.ABI.V2.writeGpr8, AbiVal.as64, $spec:ident])

local macro "td_jump" irBlk:ident : tactic =>
  `(tactic| (unfold $irBlk; wp_jump))

local macro "td_ret" irBlk:ident : tactic =>
  `(tactic| (unfold $irBlk; wp_ret))

theorem td_loadPairQ {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (dq : Dfrac) (p1 p2 : BitVec 64) {bs1 bs2 : List (BitVec 8)}
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64)
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    (ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2 ∗
      ((ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest
          (.v128 (word128OfBytesLE bs2 0) :: .v128 (word128OfBytesLE bs1 0) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.loadPairQ addrIdx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) h1 h2

theorem td_loadPair64 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (dq : Dfrac) (p1 p2 : BitVec 64) {bs1 bs2 : List (BitVec 8)}
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64)
    (h1 : bs1.length = 8) (h2 : bs2.length = 8) :
    (ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2 ∗
      ((ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest
          (.i64 (word64OfBytesLE bs2 0) :: .i64 (word64OfBytesLE bs1 0) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.loadPair64 addrIdx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_loadPair64 (A := VDec.V2.arm64V2Arch) h1 h2

theorem td_storePairQ_uninit {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64) :
    (ptsToUninit p1 32 ∗
      ((ptsTo p1 .full (leBytes128 (VDec.IR.envGet env val1Idx).as128) ∗
        ptsTo p2 .full (leBytes128 (VDec.IR.envGet env val2Idx).as128)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePairQ_uninit (A := VDec.V2.arm64V2Arch)

theorem td_storePairQ_split {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64) :
    (ptsToUninit p1 16 ∗ ptsToUninit p2 16 ∗
      ((ptsTo p1 .full (leBytes128 (VDec.IR.envGet env val1Idx).as128) ∗
        ptsTo p2 .full (leBytes128 (VDec.IR.envGet env val2Idx).as128)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePairQ_split_uninit (A := VDec.V2.arm64V2Arch)

theorem td_storePair64_uninit {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64) :
    (ptsToUninit p1 16 ∗
      ((ptsTo p1 .full (leBytes64 (VDec.IR.envGet env val1Idx).as64) ∗
        ptsTo p2 .full (leBytes64 (VDec.IR.envGet env val2Idx).as64)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch)

theorem td_storePair64_split {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64) :
    (ptsToUninit p1 8 ∗ ptsToUninit p2 8 ∗
      ((ptsTo p1 .full (leBytes64 (VDec.IR.envGet env val1Idx).as64) ∗
        ptsTo p2 .full (leBytes64 (VDec.IR.envGet env val2Idx).as64)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePair64_split_uninit (A := VDec.V2.arm64V2Arch)

/-- V2 soundness lift for `tryDecryptWithStateAtom` supplying `AllocaBaseBoundsMod16Ok` (needed for
    its `28:1380` alloca whose base is `12 mod 16`) directly into `AbiCallOk`. -/
theorem td_lift_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (abi : AbiSpec)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded tryDecryptWithStateAtom pl)
    (hstack : abi.stackNeed = cliHandshakeTryDecryptHints.layout.frameSize + tdMcs m pops)
    (hpre_eq : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs 7) ((cLocs 7).map (RegLoc.read rb))) = abi.pre rb)
    (hpost_eq : ∀ rb rb', abi.post (CallSig.regsOfVals (cLocs 7) ((cLocs 7).map (RegLoc.read rb))) {} = abi.post rb rb')
    (hok : ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
        cliHandshakeTryDecryptHints.layout.allocaOffs ab →
      (ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) ∗
        ptsToUninit (ab 0) 1380) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab
        (fun _ =>
          abi.post (CallSig.regsOfVals (cLocs 7)
            [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {} ∗
          ptsToUninit (ab 0) 1380)
        0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {})) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx abi := by
  let mcs := tdMcs m pops
  let hints' : VDec.Lift.FnHints :=
    { cliHandshakeTryDecryptHints with
      layout := { cliHandshakeTryDecryptHints.layout with maxCalleeStack := mcs } }
  let cfg := tdCfg pl m pops
  let callees := VDec.V2.v2CalleeEnv onExit cfg
  let entryBin : VDec.Lift.FnBlockInHint :=
    { spOff := 0
      symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
                  (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
                  (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
                  (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
                  (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
                  (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64),
                  (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)]
      hasFlags := false }
  let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
    { pre  := fun args =>
        ⌜∃ a0 a1 a2 a3 a4 a5 a6, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]⌝ ∗
        ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7) (VDec.V2.abiValsOfVals args))
      post := fun args rv =>
        if rv = [] then abi.post (CallSig.regsOfVals (cLocs 7) (VDec.V2.abiValsOfVals args)) {}
        else ∃ₛ R : SepProp, R }
  let bridgeAbi : AbiSpec :=
    { stackNeed := abi.stackNeed
      pre  := fun rb => ctx ∗ abi.pre rb
      post := fun rb rb' => abi.post rb rb' }
  have hdec' : VDec.Lift.checkFnDecompiledGotAt tryDecryptWithStateAtom
      cliHandshakeTryDecryptMachCFG hints' cliHandshakeTryDecryptIR .sysv = true :=
    VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled
      (VDec.Lift.checkFnDecompiled_withMaxCalleeStack mcs cliHandshakeTryDecrypt_decompiled) rfl
  have hweak : ∀ p ∈ cliHandshakeTryDecryptMachCFG.symSigs, pl.isUndefWeakTarget p.1 = false :=
    VDec.V2.allSigsStrong_ok (by decide)
  have hnoGot : cliHandshakeTryDecryptMachCFG.gotTargets = [] := by decide
  have hgotOk : VDec.Lift.GotSlotsOk cliHandshakeTryDecryptMachCFG pl ctx := by
    intro t ht; rw [hnoGot] at ht; cases ht
  have hcallees : ∀ sp0 : BitVec 64,
      VDec.Lift.CalleeAbiEnvTailSpOn onExit tryDecryptWithStateAtom pl ctx mcs
        (hints'.layout.frameSize + mcs)
        (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
        cliHandshakeTryDecryptMachCFG.symSigs callees
        (· ∈ cliHandshakeTryDecryptMachCFG.liveCallOffsets)
        cliHandshakeTryDecryptMachCFG.sretSyms .sysv
        cliHandshakeTryDecryptMachCFG.symSimdSigs :=
    VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn hven hweak
  have hentry' : hints'.blockIns[cliHandshakeTryDecryptMachCFG.entry]? = some entryBin := by
    change cliHandshakeTryDecryptHints.blockIns[0]? = some entryBin
    decide
  have hbridge : VDec.Lift.FnAbiBridgeSp hints' entryBin irSpec bridgeAbi .sysv := by
    refine { stackEq := ?_, pre_ok := ?_, post_ok := ?_ }
    · exact hstack
    · intro rb0
      let args : List VDec.IR.Val :=
        [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3, .i64 rb0.x4, .i64 rb0.x5, .i64 rb0.x6]
      refine Entails.trans ?_
        (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a) args)
      refine pure_sepConj_intro_left ?_ ?_
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      · dsimp only [irSpec, bridgeAbi]
        refine pure_sepConj_intro_left ⟨rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rfl⟩ ?_
        have hvals : VDec.V2.abiValsOfVals args = (cLocs 7).map (RegLoc.read rb0) := rfl
        rw [hvals, hpre_eq rb0]; exact Entails.rfl
    · intro rb0 rb' args retVals _ hvm hret
      rcases args with _ | ⟨v0, r1⟩; · exact False.elim hvm
      cases v0 <;> try exact False.elim hvm
      rcases hvm with ⟨h0, hvm⟩
      rcases r1 with _ | ⟨v1, r2⟩; · exact False.elim hvm
      cases v1 <;> try exact False.elim hvm
      rcases hvm with ⟨h1, hvm⟩
      rcases r2 with _ | ⟨v2, r3⟩; · exact False.elim hvm
      cases v2 <;> try exact False.elim hvm
      rcases hvm with ⟨h2, hvm⟩
      rcases r3 with _ | ⟨v3, r4⟩; · exact False.elim hvm
      cases v3 <;> try exact False.elim hvm
      rcases hvm with ⟨h3, hvm⟩
      rcases r4 with _ | ⟨v4, r5⟩; · exact False.elim hvm
      cases v4 <;> try exact False.elim hvm
      rcases hvm with ⟨h4, hvm⟩
      rcases r5 with _ | ⟨v5, r6⟩; · exact False.elim hvm
      cases v5 <;> try exact False.elim hvm
      rcases hvm with ⟨h5, hvm⟩
      rcases r6 with _ | ⟨v6, r7⟩; · exact False.elim hvm
      cases v6 <;> try exact False.elim hvm
      rcases hvm with ⟨h6, hvm⟩
      rcases r7 with _ | ⟨_, _⟩; swap; · exact False.elim hvm
      cases retVals with
      | cons _ _ => exact False.elim hret
      | nil =>
        subst h0 h1 h2 h3 h4 h5 h6
        dsimp only [irSpec, bridgeAbi, ↓reduceIte]
        have hvals : VDec.V2.abiValsOfVals
            [.i64 (rb0.readReg64 (.gpr 0#5)), .i64 (rb0.readReg64 (.gpr 1#5)),
             .i64 (rb0.readReg64 (.gpr 2#5)), .i64 (rb0.readReg64 (.gpr 3#5)),
             .i64 (rb0.readReg64 (.gpr 4#5)), .i64 (rb0.readReg64 (.gpr 5#5)),
             .i64 (rb0.readReg64 (.gpr 6#5))] = (cLocs 7).map (RegLoc.read rb0) := rfl
        rw [hvals, hpost_eq rb0 rb']; exact Entails.rfl
  have hnonnull : hints'.layout.allAllocasNonNull = true :=
    FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs, tdMcs]; omega)
  have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
      hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
        (VDec.Lift.allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs
        (VDec.Lift.allocaBaseOf hints'.layout sp0) := by
    intro sp0 hvalid hcap halign hva
    refine ⟨?_, VDec.Lift.allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) halign⟩
    intro i sz hi
    have hi' : hints'.layout.allocaSizes[i]? = some sz := hi
    exact ⟨(VDec.Lift.allocaBaseOf_nonNull hvalid hnonnull hcap hi').2, hva i sz hi'⟩
  have hirOk : ∀ sp0 : BitVec 64,
      VDec.IR.IRFnOkWith
        (AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs)
        cliHandshakeTryDecryptIR callees (irSpec sp0) := by
    intro sp0 ab args hab
    dsimp only [irSpec, VDec.IR.IRReaches]
    rw [sepConj_assoc]
    refine VDec.IR.IRReaches.pure_left fun ⟨a0, a1, a2, a3, a4, a5, a6, hargs⟩ => ?_
    subst hargs
    have hall : allocasUninit ab cliHandshakeTryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1380 := by
      simp [cliHandshakeTryDecryptIR, allocasUninit, sepConj_emp]
    rw [hall]
    have hwp := hok ab a0 a1 a2 a3 a4 a5 a6 hab
    have hir := VDec.V2.wpBlock_sound hwp
    dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, cliHandshakeTryDecryptIR] at hir ⊢
    rw [sepConj_assoc]
    refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hrv : rv = []
      · subst hrv; simp only [↓reduceIte]; exact Entails.rfl
      · simp only [hrv, ↓reduceIte]
        exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
    · by_cases hrv : rv = []
      · subst hrv; simp only [↓reduceIte]; exact Entails.rfl
      · simp only [hrv, ↓reduceIte]
        exact sepExists_intro (fun R : SepProp => R) _
  have hcallAddr : ∀ _ : BitVec 64,
      VDec.Lift.CalleeAddrOk onExit ctx mcs callees.hasCallAddr .sysv :=
    fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk
  have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs)
    tryDecryptWithStateAtom cliHandshakeTryDecryptMachCFG hints' cliHandshakeTryDecryptIR
    (fun _ => callees) irSpec bridgeAbi entryBin
    hcode hgotOk hdec' cliHandshakeTryDecrypt_all64 hentry' hcallees hbridge hinv hirOk hcallAddr
  rw [show BitVec.ofNat 64 cliHandshakeTryDecryptMachCFG.entryOff = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  have hdup : ctx ⊢ (ctx ∗ ctx) := Entails.of_eq (pers_dup ctx)
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  dsimp only [bridgeAbi]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
  exact Entails.rfl

def tdAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (req align physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

theorem td_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (tdAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [tdAllocSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by
    rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
        mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

theorem td_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [VerifiedLibraries.Mallocng.freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem td_memmove_in_buf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  AbiCallOk.mono_ctx (pers_pair (td_ctx_memmove hctx) (td_ctx_memcpy hctx))
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff hpl.sym_memmove hpl.sym_memcpy
      hndef_mc (hpl.no_veneers memmoveAtom.id 0x68))

/-- Bundled external proof context for `try_decrypt_with_state<Coins>` V2 helpers. -/
structure TdEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) where
  hpl         : CliHrmPlacement pl
  hndef_mc    : pl.undefWeak "memcpy" = false
  hctx        : ctx ⊢ TryDecryptLoadedCtx pl
  hrt         : ctx ⊢ RuntimeLoadedCtx pl
  hm          : ctx ⊢ m.Ctx
  pext        : CliExtProtocol onExit pl ctx m F K pops abortPre
  hfmt_ok     : ProtocolAddrFmtOk onExit pl ctx m pops
  hmlkem      : pops.allowMlKem

theorem TdEnv.maxLogOff {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := E.pext.maxLogOff

theorem TdEnv.rodata5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes :=
  Entails.trans (td_ctx_rodata5 E.hctx)
    (roDataAtomLoaded_noRelocs (atom := lanon_f338034f43cf1bed19add95adef97012_5Atom) (pl := pl) (by decide))

theorem TdEnv.aesBadLen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ ptsTo (pl.atomAddr aesDecBadLenErrAtom.id) .discarded aesDecBadLenErrAtom.bytes :=
  Entails.trans E.pext.aesDecBadLenErr
    (roDataAtomLoaded_noRelocs (atom := aesDecBadLenErrAtom) (pl := pl) (by decide))

theorem TdEnv.aesFailed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ ptsTo (pl.atomAddr aesDecFailedErrAtom.id) .discarded aesDecFailedErrAtom.bytes :=
  Entails.trans E.pext.aesDecFailedErr
    (roDataAtomLoaded_noRelocs (atom := aesDecFailedErrAtom) (pl := pl) (by decide))

theorem TdEnv.deallocFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ptr : BitVec 64) (req pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 1)
      (v1CallSpec 3 0 (tdMcs m pops) (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) :=
  fnSpecAt_v1 3 0 (tdMcs m pops) (by dsimp [freeBlockNoRefundSpec, tdMcs]; omega)
    (td_dealloc_no_refund_ok m ptr req pa sa E.hpl E.hrt E.hm)

theorem TdEnv.allocFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (req align pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 0)
      (v1CallSpec 2 1 (tdMcs m pops) (tdAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed)) :=
  fnSpecAt_v1 2 1 (tdMcs m pops) (by dsimp [tdAllocSpec, tdMcs]; omega)
    (td_alloc_ok m req align pa sa E.hpl E.hrt E.hm)

theorem TdEnv.noAllocShimFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 2)
      (v1CallSpec 0 0 (tdMcs m pops) rustNoAllocShimSpec) :=
  fnSpecAt_v1 0 0 (tdMcs m pops) (by dsimp [rustNoAllocShimSpec, tdMcs]; omega)
    (rust_no_alloc_shim_in_runtime_ctx E.hpl.runtime E.hrt)

theorem TdEnv.memcpyFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 24)
      (v1CallSpec 3 1 (tdMcs m pops) (memcpyUninitSpec dq srcBs)) :=
  fnSpecAt_v1 3 1 (tdMcs m pops) (by dsimp [memcpyUninitSpec, tdMcs]; omega)
    (td_memcpy_uninit_ok dq srcBs E.hpl E.hctx)

theorem TdEnv.memmoveFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 25)
      (v1CallSpec 3 1 (tdMcs m pops) (memmoveInBufSpec base bufBs dstOff srcOff)) :=
  fnSpecAt_v1 3 1 (tdMcs m pops) (by dsimp [memmoveInBufSpec, tdMcs]; omega)
    (td_memmove_in_buf_ok base bufBs dstOff srcOff E.hpl E.hndef_mc E.hctx)

theorem TdEnv.dropChainFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ptr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 27)
      (v1CallSpec 1 0 (tdMcs m pops) (dropGlueChainSpec m.Heap m.Block ptr ch pa sa m.freeStackNeed)) := by
  have h : (tdCfg pl m pops).symAddr 27 = pl.atomAddr handshakeDropGlueChainAtom.id := by
    change pl.atomAddr _ + 0#64 = _; exact BitVec.add_zero _
  rw [h]
  exact fnSpecAt_v1 1 0 (tdMcs m pops) (by dsimp [dropGlueChainSpec, tdMcs]; omega)
    (handshake_drop_glue_chain_of_code m ptr ch pa sa E.hpl (td_ctx_drop_chain E.hctx) E.hrt E.hm)

theorem TdEnv.coinsFillFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 26)
      (v1CallSpec 2 1 (tdMcs m pops) (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape)) :=
  fnSpecAt_v1 2 1 (tdMcs m pops) (by dsimp [coinsFillUninitSpec, tdMcs]; omega)
    (AbiCallOk.mono_ctx (td_ctx_coins E.hctx)
      (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape E.hpl.coins Entails.rfl))

theorem TdEnv.trApplyFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (trPtr stPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 16)
      (v1CallSpec 2 0 (tdMcs m pops)
        (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1 2 0 (tdMcs m pops) (by dsimp [trApplyToSessionStateSpec, tdMcs]; omega)
    (E.pext.tr_apply_to_session_ok trPtr stPtr tr sd pa sa)

theorem TdEnv.clearUnackFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 11)
      (v1CallSpec 1 1 (tdMcs m pops)
        (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)) :=
  fnSpecAt_v1 1 1 (tdMcs m pops) (by dsimp [clearUnackPreKeyMsgSpec, tdMcs]; omega)
    (E.pext.session_state_clear_unack_ok selfPtr sd pa sa)

theorem TdEnv.localIkFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 9)
      (v1CallSpecSret 1 0 (tdMcs m pops)
        (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  fnSpecAt_v1Sret 1 0 (tdMcs m pops) (by dsimp [sessionStateLocalIkSpec, tdMcs]; omega)
    (E.pext.session_state_local_ik_ok sretPtr selfPtr dq sd)

theorem TdEnv.remoteIkFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 10)
      (v1CallSpecSret 1 0 (tdMcs m pops)
        (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  fnSpecAt_v1Sret 1 0 (tdMcs m pops) (by dsimp [sessionStateRemoteIkSpec, tdMcs]; omega)
    (E.pext.session_state_remote_ik_ok sretPtr selfPtr dq sd)

theorem TdEnv.sameAccountFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ikAPtr aAPtr ikBPtr aBPtr : BitVec 64) (dqIa dqAa dqIb dqAb : Dfrac)
    (ikA : IdentityKey) (nmA : List (BitVec 8)) (devA : BitVec 32)
    (ikB : IdentityKey) (nmB : List (BitVec 8)) (devB : BitVec 32) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 4)
      (v1CallSpec 4 1 (tdMcs m pops)
        (identityKeyIsSameAccountSpec m.Block ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB)) :=
  fnSpecAt_v1 4 1 (tdMcs m pops) (by dsimp [identityKeyIsSameAccountSpec, tdMcs]; omega)
    (E.pext.identity_key_same_account_ok ikAPtr aAPtr ikBPtr aBPtr dqIa dqAa dqIb dqAb ikA nmA devA ikB nmB devB)

theorem TdEnv.trFromFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr stPtr : BitVec 64) (sd : ProtoSessionData) (selfS : Bool) (pa sa : Nat)
    (hrc : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 15)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter sretPtr stPtr sd selfS
          pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [trFromSessionStateSpec, tdMcs]; omega)
    (E.pext.tr_from_session_ok sretPtr stPtr sd selfS pa sa hrc)

theorem TdEnv.findRecvCkFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr rsPtr ekPtr : BitVec 64) (dqRs dqEk : Dfrac) (rs : RatchetState) (ek : PublicKey) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 8)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [ratchetFindRecvChainKeySpec, tdMcs]; omega)
    (E.pext.ratchet_find_recv_ck_ok sretPtr rsPtr ekPtr dqRs dqEk rs ek)

theorem TdEnv.createChainFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr rkPtr tRkPtr oPrivPtr : BitVec 64) (dqRk dqT dqP : Dfrac)
    (rk : List (BitVec 8)) (tRk : PublicKey) (oPriv : PrivateKey) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 12)
      (v1CallSpecSret 3 0 (tdMcs m pops)
        (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval sretPtr rkPtr tRkPtr oPrivPtr
          dqRk dqT dqP rk tRk oPriv pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1Sret 3 0 (tdMcs m pops) (by dsimp [rootKeyCreateChainSpec, tdMcs]; omega)
    (E.pext.root_key_create_chain_ok sretPtr rkPtr tRkPtr oPrivPtr dqRk dqT dqP rk tRk oPriv pa sa)

/-! ## 3. Pure, Alloca-Bounds, & Reclaim Helpers -/

theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem ptsTo_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsTo (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq bs ⊢ ptsTo (base + BitVec.ofNat 64 c) dq bs :=
  Entails.of_eq (congrArg (fun p => ptsTo p dq bs) (ab_add base h))

theorem ptsToU32_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 32}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU32 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢ ptsToU32 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU32 p dq v) (ab_add base h))

theorem ptsToU64_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 64}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢ ptsToU64 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU64 p dq v) (ab_add base h))

theorem ptsTo_of_w128 {p : BitVec 64} {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ⊢ ptsTo p .full bs :=
  Entails.of_eq (congrArg (ptsTo p .full) (leBytes128_word128_exact h16))

theorem hide_hyp {Q : SepProp} : Q ⊢ ∃ₛ K : SepProp, ⌜K ⊢ Q⌝ ∗ K :=
  Entails.trans (pure_sepConj_intro_left Entails.rfl Entails.rfl) (sepExists_intro (fun K => ⌜K ⊢ Q⌝ ∗ K) Q)

theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem expose_spqrErrorOwn_to (p q : BitVec 64) (err : Error) (hq24 : q.toNat + 0x18 ≤ 2 ^ 64) :
    SpqrErrorOwn p .full err ⊢ ∃ₛ (bs16 hi8 : List (BitVec 8)), ⌜bs16.length = 16 ∧ hi8.length = 8⌝ ∗
      ptsTo p .full bs16 ∗ ptsTo (p + 16#64) .full hi8 ∗
      ((ptsTo q .full bs16 ∗ ptsTo (q + 16#64) .full hi8) -∗ SpqrErrorOwn q .full err) := by
  dsimp only [SpqrErrorOwn, SpqrErrorBytesMatch]
  iStart as ⟨%bs, [%hp [hbs herr]]⟩
  have hlen : bs.length = 24 := hp.2.1
  let bs16 := bs.take 16; let hi8 := bs.drop 16
  have hb16 : bs16.length = 16 := by simp [bs16, hlen]
  have hh8 : hi8.length = 8 := by simp [hi8, hlen]
  have sp := ptsTo_append (addr := p) (dq := .full) (bs1 := bs16) (bs2 := hi8) (by simp [hb16, hh8])
  have sq := ptsTo_append (addr := q) (dq := .full) (bs1 := bs16) (bs2 := hi8) (by simp [hb16, hh8])
  rw [hb16, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl, List.take_append_drop] at sp
  rw [hb16, show q + BitVec.ofNat 64 16 = q + 16#64 from rfl, List.take_append_drop] at sq
  rw [sp]; iDestruct hbs as [h16 h8]
  iExists bs16, hi8
  iSplitL []; · iPureIntro; exact ⟨hb16, hh8⟩
  iSplitL [h16]; · iExact h16
  iSplitL [h8]; · iExact h8
  iIntros [hq16 hq8]
  iExists bs
  iSplitL []; · iPureIntro; exact ⟨hq24, hp.2⟩
  iSplitR [herr]
  · rw [sq]; iFrame
  · iExact herr

theorem spe_copy_wand (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (tail40 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeCopyTag tag = true) (ht40 : tail40.length = 40) :
    emp ⊢ ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) := by
  iStart; iIntros [hw ht]
  dsimp only [SignalProtocolErrorAnyOwn]
  iExists (.copy tag tail40); dsimp only [SignalProtocolErrorValOwn]; iFrame!

theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab) :
    (ab 0).toNat + 1380 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 1380 rfl).2 (by decide)

theorem ab0_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab) :
    ab 0 ≠ 0#64 :=
  (hab.toBoundsOk 0 1380 rfl).1

theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1380) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1380 := ab0_bound hab
  by_cases hlen0 : len = 0
  · subst hlen0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hle : off < 1380) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1380 := ab0_bound hab
  have hnz := ab0_ne_zero hab
  have hpos : 0 < (ab 0).toNat := by
    by_contra h0; exact hnz (BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega))
  intro heq
  have hto : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)] at hto; omega

theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hmod : off % 8 = 4) (hle : off < 1380) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h1380 := ab0_bound hab
  have hm16 : (ab 0).toNat % 16 = 28 % 16 := hab.toMod16Ok.mod16 (i := 0) (off := 28) rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (ab 0).toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt hlt]; omega

theorem u_split {p q : BitVec 64} {k m n : Nat} (hk : m + n = k) (hq : q = p + BitVec.ofNat 64 m) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit q n := by
  subst hk; subst hq
  simpa [Nat.add_sub_cancel_left] using ptsToUninit_slice0 (base := p) (total := m + n) (len := m) (Nat.le_add_right m n)

theorem u_split3 {p q r : BitVec 64} {k a b c : Nat} (hk : a + b + c = k)
    (hq : q = p + BitVec.ofNat 64 a) (hr : r = p + BitVec.ofNat 64 (a + b)) :
    ptsToUninit p k ⊢ ptsToUninit p a ∗ ptsToUninit q b ∗ ptsToUninit r c := by
  iStart as h
  iDestruct (u_split (m := a) (n := b + c) (by omega) hq) with [h] as [ha hbc]
  iDestruct (u_split (q := r) (m := b) (n := c) rfl (by rw [hq, hr]; bv_omega)) with [hbc] as [hb hc]
  iFrame

theorem u_split4 {p q r s : BitVec 64} {k a b c d : Nat} (hk : a + b + c + d = k)
    (hq : q = p + BitVec.ofNat 64 a) (hr : r = p + BitVec.ofNat 64 (a + b))
    (hs : s = p + BitVec.ofNat 64 (a + b + c)) :
    ptsToUninit p k ⊢ ptsToUninit p a ∗ ptsToUninit q b ∗ ptsToUninit r c ∗ ptsToUninit s d := by
  iStart as h
  iDestruct (u_split (m := a) (n := b + c + d) (by omega) hq) with [h] as [ha hbcd]
  iDestruct (u_split3 (q := r) (r := s) (a := b) (b := c) (c := d) rfl
    (by rw [hq, hr]; bv_omega) (by rw [hq, hs]; bv_omega)) with [hbcd] as [hb [hc hd]]
  iFrame

theorem u_merge {p q : BitVec 64} {m n k : Nat} (hk : m + n = k) (hq : q = p + BitVec.ofNat 64 m) :
    (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p k := by
  subst hk; subst hq; exact ptsToUninit_merge

theorem sepAnd_fst {A B : SepProp} : (A ∧ₛ B) ⊢ A := AtomSep.sepAnd_elim_left A B
theorem sepAnd_snd {A B : SepProp} : (A ∧ₛ B) ⊢ B := AtomSep.sepAnd_elim_right A B
theorem sepAnd3_mid {A B C : SepProp} : (A ∧ₛ (B ∧ₛ C)) ⊢ B :=
  Entails.trans (AtomSep.sepAnd_elim_right A (B ∧ₛ C)) (AtomSep.sepAnd_elim_left B C)
theorem sepAnd3_thd {A B C : SepProp} : (A ∧ₛ (B ∧ₛ C)) ⊢ C :=
  Entails.trans (AtomSep.sepAnd_elim_right A (B ∧ₛ C)) (AtomSep.sepAnd_elim_right B C)

theorem u_split_ab0 {p : BitVec 64} {k m n : Nat}
    (hk : m + n = k := by rfl) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  u_split hk rfl

theorem u_merge_ab0 {p : BitVec 64} {m n k : Nat}
    (hk : m + n = k := by rfl) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p k :=
  u_merge hk rfl

theorem u_split_ab {p : BitVec 64} {off k m n off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    ptsToUninit (p + BitVec.ofNat 64 off) k ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n :=
  u_split hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

theorem u_merge_ab {p : BitVec 64} {off m n k off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    (ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n) ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) k :=
  u_merge hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

theorem u_reclaim1 (p : BitVec 64) (b : BitVec 8) :
    ptsTo p .full [b] ⊢ |==> ptsToUninit p 1 :=
  ptsTo_reclaim_len 1 rfl

theorem u_reclaim2 (p : BitVec 64) (w : BitVec 16) :
    ptsTo p .full (leBytes16 w) ⊢ |==> ptsToUninit p 2 :=
  ptsTo_reclaim_len 2 (by simp [leBytes16])

theorem u_reclaim4 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 :=
  ptsTo_reclaim_len 4 (by simp [leBytes32])

theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  ptsTo_reclaim_len 8 (by simp [leBytes64])

theorem u_reclaim16 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  ptsTo_reclaim_len 16 (by simp [leBytes128])

theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

theorem reclaim_vec_backing
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  iStart as [hbs hun]
  iMod (ptsTo_reclaim (addr := buf) (bs := bs)) with [hbs] as hu1
  iDestruct (ptsToUninit_merge (addr := buf) (m := bs.length) (n := cap - bs.length)) with [hu1 hun] as hall
  rw [Nat.add_sub_of_le hle]; iModIntro; iExact hall

theorem reclaim_optSenderChain (p : BitVec 64) (sc : Option SenderChain) :
    OptSenderChainAt p .full sc ⊢ |==> ptsToUninit p 104 := by
  cases sc with
  | none =>
    dsimp only [OptSenderChainAt]
    iStart as ⟨%pad100, [%hp [htag hpad]]⟩
    rcases hp with ⟨_, h100⟩
    iMod (ptsToU32_to_uninit p 0#32) with [htag] as hu1
    iMod (ptsTo_reclaim_len 100 h100) with [hpad] as hu2
    iDestruct (ptsToUninit_merge (addr := p) (m := 4) (n := 100)) with [hu1 hu2] as hall
    iModIntro; iExact hall
  | some s =>
    dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
    iStart as [%_h0 [htag [[%_h1 [[%_h2 hpk] [%_h3 hsk]]] [%_h4 [hck hidx]]]]]
    iMod (ptsToU32_to_uninit p 1#32) with [htag] as hu0
    iMod (ptsTo_reclaim_len 32 s.ratchetKey.publicKey.bytes.toList_length) with [hpk] as hu1
    iMod (ptsTo_reclaim_len 32 s.ratchetKey.privateKey.bytes.toList_length) with [hsk] as hu2
    iMod (ptsTo_reclaim_len (bs := keyToBytes32 s.chainKey.key) 32 (by simp [keyToBytes32])) with [hck] as hu3
    iMod (ptsToU32_to_uninit (p + 68#64 + 32#64) s.chainKey.index) with [hidx] as hu4
    iDestruct (u_merge (m := 4) (n := 32) rfl (by bv_omega)) with [hu0 hu1] as ha1
    iDestruct (u_merge (m := 36) (n := 32) rfl (by bv_omega)) with [ha1 hu2] as ha2
    iDestruct (u_merge (m := 68) (n := 32) rfl (by bv_omega)) with [ha2 hu3] as ha3
    iDestruct (u_merge (m := 100) (n := 4) rfl (by bv_omega)) with [ha3 hu4] as hall
    iModIntro; iExact hall

theorem reclaim_tr_to_err_slots (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) :
    TripleRatchetOwn block (ab 0 + 28#64) .full tr ⊢
      |==> (VecProtoChainOwn block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 52#64) 152 ∗
        RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 228#64) 64) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, IdentityKeyAt, PublicKeyAt]
  iStart as [%_h0 [⟨%pad, [%hp [hrcs [hosc [hrk [hmfj [hpc hpadP]]]]]]⟩ [hpqr [[%_h2 hlik] [%_h3 hrik]]]]]
  rcases hp with ⟨_, hpad⟩
  iMod (reclaim_optSenderChain (ab 0 + 28#64 + 24#64) tr.ratchet.senderChain) with [hosc] as huSc
  iMod (ptsTo_reclaim_len (bs := keyToBytes32 tr.ratchet.rootKey) 32 (by simp [keyToBytes32])) with [hrk] as huRk
  iMod (ptsToU64_to_uninit (ab 0 + 28#64 + 160#64) (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) with [hmfj] as huMfj
  iMod (ptsToU32_to_uninit (ab 0 + 28#64 + 168#64) tr.ratchet.previousCounter) with [hpc] as huPc
  iMod (ptsTo_reclaim_len 4 hpad) with [hpadP] as huPad
  iMod (ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length) with [hlik] as huLik
  iMod (ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length) with [hrik] as huRik
  iDestruct (u_merge (m := 104) (n := 32) rfl (by bv_omega)) with [huSc huRk] as ha1
  iDestruct (u_merge (m := 136) (n := 8) rfl (by bv_omega)) with [ha1 huMfj] as ha2
  iDestruct (u_merge (m := 144) (n := 4) rfl (by bv_omega)) with [ha2 huPc] as ha3
  iDestruct (u_merge (m := 148) (n := 4) rfl (by bv_omega)) with [ha3 huPad] as hu152
  iDestruct (u_merge (m := 32) (n := 32) rfl (by bv_omega)) with [huLik huRik] as hu64
  rw [show ab 0 + 28#64 + 24#64 = ab 0 + 52#64 by bv_omega,
      show ab 0 + 28#64 + 176#64 = ab 0 + 204#64 by bv_omega,
      show ab 0 + 28#64 + 200#64 = ab 0 + 228#64 by bv_omega]
  iModIntro; iFrame

theorem list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

theorem trunc8_zext32 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 x) = x := by bv_omega
theorem trunc16_zext32 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by bv_omega
theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega

theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  simp only [word16OfBytesLE, leBytes16, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  simp only [word32OfBytesLE, leBytes32, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and]
    split_ifs <;> try omega
    all_goals try rfl
    all_goals try (congr 1; omega)

theorem word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b22) ++ word64OfBytesLE r3 0) >>> 8) =
      word64OfBytesLE (r3.drop 1 ++ [b22]) 0 := by
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  all_goals first
    | (congr 1; omega)
    | (simp [show 8 + i - 64 = i - 32 - 8 - 8 - 8 by omega,
         show i - 32 - 8 - 8 - 8 < 64 by omega, show i - 32 - 8 - 8 - 8 < 32 by omega])

theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

abbrev SmUnpacked (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (pad : List (BitVec 8)) : SepProp :=
  RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
  RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
  PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
  OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
  ptsTo (smPtr + 0x71#64) dqSm pad

theorem reloc_tripleRatchet_word0 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (src dst : BitVec 64) (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (w0 : BitVec 64) (tail256 : List (BitVec 8)),
        ⌜w0 ≠ vecNoneNicheWord ∧ tail256.length = 256⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗ TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, VecProtoChainOwn]
  iStart as [%_hsrc [hrs [hpqr [hlik hrik]]]]
  iDestruct hrs as ⟨%pad, [%hpadP [hvec [hsc [hrk [hmfj [hpc hpad]]]]]]⟩
  iDestruct hvec as ⟨%cap, %bp, [%hvecP [hcap [hbp [hlen hback]]]]⟩
  rcases hpadP with ⟨_, hpad⟩
  rcases hvecP with ⟨_, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by dsimp only [vecNoneNicheWord]; bv_omega
  let chs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  let hdr16 := leBytes64 bp ++ leBytes64 (BitVec.ofNat 64 chs.length)
  have hr16 := reloc_ptsTo .full hdr16
  rw [show hdr16.length = 16 from rfl] at hr16
  have hr_rk := reloc_ptsTo .full (keyToBytes32 tr.ratchet.rootKey)
  rw [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] at hr_rk
  have hr_mfj := reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  rw [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 from rfl] at hr_mfj
  have hr_pc := reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter)
  rw [show (leBytes32 tr.ratchet.previousCounter).length = 4 from rfl] at hr_pc
  have hr_pad := reloc_ptsTo .full pad
  rw [hpad] at hr_pad
  have hr256 := reloc_pair hr16
    (reloc_pair (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.localIdentityKey.publicKey)
            (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr256
  have heq_f : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (OptSenderChainAt ((p + 8#64) + 16#64) .full tr.ratchet.senderChain ∗
          (ptsTo (((p + 8#64) + 16#64) + 104#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
            (ptsTo ((((p + 8#64) + 16#64) + 104#64) + 32#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
              (ptsTo (((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) .full (leBytes32 tr.ratchet.previousCounter) ∗
                (ptsTo ((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) .full pad ∗
                  (RustVecU8Own block (((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) .full tr.pqrState ∗
                    (PublicKeyAt ((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) .full tr.localIdentityKey.publicKey ∗
                      PublicKeyAt (((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64) .full tr.remoteIdentityKey.publicKey)))))))) =
      (ptsToU64 (p + 8#64) .full bp ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        OptSenderChainAt (p + 24#64) .full tr.ratchet.senderChain ∗
        ptsTo (p + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (p + 168#64) .full tr.ratchet.previousCounter ∗
        ptsTo (p + 172#64) .full pad ∗
        RustVecU8Own block (p + 176#64) .full tr.pqrState ∗
        IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) := by
    intro p; dsimp only [IdentityKeyAt, ptsToU64, ptsToU32, hdr16]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 bp).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [heq_f src, heq_f dst] at hr256
  simp only [Nat.reduceAdd] at hr256
  have hr256L := Entails.trans
    (by simp only [sepConj_assoc]; exact Entails.rfl :
      (((((((((ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 chs.length)) ∗
        OptSenderChainAt (src + 24#64) .full tr.ratchet.senderChain) ∗
        ptsTo (src + 128#64) .full (keyToBytes32 tr.ratchet.rootKey)) ∗
        ptsToU64 (src + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
        ptsToU32 (src + 168#64) .full tr.ratchet.previousCounter) ∗
        ptsTo (src + 172#64) .full pad) ∗
        RustVecU8Own block (src + 176#64) .full tr.pqrState) ∗
        IdentityKeyAt (src + 200#64) .full tr.localIdentityKey) ∗
        IdentityKeyAt (src + 232#64) .full tr.remoteIdentityKey) ⊢ _) hr256
  iCombine hbp hlen hsc hrk hmfj hpc hpad hpqr hlik hrik as htail
  iDestruct (hr256L) with [htail] as ⟨%raw, [%hraw [hsrc256 hwand256]]⟩
  iExists (BitVec.ofNat 64 cap), raw
  iSplitL []; · iPureIntro; exact ⟨hw0_ne, hraw⟩
  iSplitL [hcap]; · iExact hcap
  iSplitL [hsrc256]; · iExact hsrc256
  iIntros [hdst0 hdst256]
  iApplyWand hwand256 hdst256 as hd256
  iDestruct hd256 as [hdbp [hdlen [hdsc [hdrk [hdmfj [hdpc [hdpad [hdpqr [hdlik hdrik]]]]]]]]]
  iSplitL []; · iPureIntro; exact hdst
  iSplitR [hdpqr hdlik hdrik]
  · iExists pad; iSplitL []; · iPureIntro; exact ⟨by omega, hpad⟩
    iSplitL [hdst0 hdbp hdlen hback]
    · iExists cap, bp; iSplitL []; · iPureIntro; exact ⟨by omega, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
      iFrame
    · iFrame
  · iFrame

theorem unfold_tr_someSc_ab0 (block : BitVec 64 → Nat → SepProp) (b : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (hsc : tr.ratchet.senderChain = some oldSc) :
    TripleRatchetOwn block (b + 28#64) .full tr ⊢
      ∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗
        VecProtoChainOwn block (b + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsTo (b + 52#64) .full (leBytes32 1#32) ∗
        PublicKeyAt (b + 56#64) .full oldSc.ratchetKey.publicKey ∗
        ptsTo (b + 88#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.take 16) ∗
        ptsTo (b + 104#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.drop 16) ∗
        ChainKeyAt (b + 120#64) .full oldSc.chainKey ∗
        ptsTo (b + 156#64) .full ((keyToBytes32 tr.ratchet.rootKey).take 16) ∗
        ptsTo (b + 172#64) .full ((keyToBytes32 tr.ratchet.rootKey).drop 16) ∗
        ptsToU64 (b + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (b + 196#64) .full tr.ratchet.previousCounter ∗
        ptsTo (b + 200#64) .full pad ∗
        RustVecU8Own block (b + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (b + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (b + 260#64) .full tr.remoteIdentityKey := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  iStart as [%_hb264 [hrs [hpqr [hlik hrik]]]]
  iDestruct hrs as ⟨%pad, [%hpadP [hrcs [hosc [hrk [hmfj [hpc hpad]]]]]]⟩
  rcases hpadP with ⟨_, hpad⟩
  rw [hsc]; dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
  iDestruct hosc as [%_hb104 [htag [[%_hb64 [hpk [%_hb32 hsk]]] hck]]]
  rw [ab_add b (a := 28) (b := 24) (c := 52), ab_add b (a := 52) (b := 4) (c := 56),
      ab_add b (a := 56) (b := 32) (c := 88), ab_add b (a := 52) (b := 68) (c := 120),
      ab_add b (a := 28) (b := 128) (c := 156), ab_add b (a := 28) (b := 160) (c := 188),
      ab_add b (a := 28) (b := 168) (c := 196), ab_add b (a := 28) (b := 172) (c := 200),
      ab_add b (a := 28) (b := 176) (c := 204), ab_add b (a := 28) (b := 200) (c := 228),
      ab_add b (a := 28) (b := 232) (c := 260)]
  have hsk32 : oldSc.ratchetKey.privateKey.bytes.toList.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  rw [ptsTo_split2 (p := b + 88#64) (bs := oldSc.ratchetKey.privateKey.bytes.toList) (n := 16) (by omega) (by omega),
      ptsTo_split2 (p := b + 156#64) (bs := keyToBytes32 tr.ratchet.rootKey) (n := 16) (by omega) (by omega),
      ab_add b (a := 88) (b := 16) (c := 104), ab_add b (a := 156) (b := 16) (c := 172)]
  iExists pad
  iSplitL []; · iPureIntro; exact hpad
  iFrame

theorem ptsTo_split_208_16 (p : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo p .full (bs.drop 48) =
      (ptsTo p .full ((bs.drop 48).take 16) ∗
        ptsTo (p + 16#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 80).take 16) ∗
        ptsTo (p + 48#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (p + 64#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (p + 80#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (p + 96#64) .full ((bs.drop 144).take 16) ∗
        ptsTo (p + 112#64) .full ((bs.drop 160).take 16) ∗
        ptsTo (p + 128#64) .full ((bs.drop 176).take 16) ∗
        ptsTo (p + 144#64) .full ((bs.drop 192).take 16) ∗
        ptsTo (p + 160#64) .full ((bs.drop 208).take 16) ∗
        ptsTo (p + 176#64) .full ((bs.drop 224).take 16) ∗
        ptsTo (p + 192#64) .full (bs.drop 240)) := by
  rw [ptsTo_split2 (bs := bs.drop 48) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := (bs.drop 48).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := ((bs.drop 48).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := (((bs.drop 48).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := ((((bs.drop 48).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := (((((bs.drop 48).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := ((((((bs.drop 48).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := (((((((bs.drop 48).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := ((((((((bs.drop 48).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := (((((((((bs.drop 48).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := ((((((((((bs.drop 48).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := (((((((((((bs.drop 48).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_join_256_16L (p : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    (((((((((((((((ptsTo p .full (bs.take 16) ∗
      ptsTo (p + 16#64) .full ((bs.drop 16).take 16)) ∗
      ptsTo (p + 32#64) .full ((bs.drop 32).take 16)) ∗
      ptsTo (p + 48#64) .full ((bs.drop 48).take 16)) ∗
      ptsTo (p + 64#64) .full ((bs.drop 64).take 16)) ∗
      ptsTo (p + 80#64) .full ((bs.drop 80).take 16)) ∗
      ptsTo (p + 96#64) .full ((bs.drop 96).take 16)) ∗
      ptsTo (p + 112#64) .full ((bs.drop 112).take 16)) ∗
      ptsTo (p + 128#64) .full ((bs.drop 128).take 16)) ∗
      ptsTo (p + 144#64) .full ((bs.drop 144).take 16)) ∗
      ptsTo (p + 160#64) .full ((bs.drop 160).take 16)) ∗
      ptsTo (p + 176#64) .full ((bs.drop 176).take 16)) ∗
      ptsTo (p + 192#64) .full ((bs.drop 192).take 16)) ∗
      ptsTo (p + 208#64) .full ((bs.drop 208).take 16)) ∗
      ptsTo (p + 224#64) .full ((bs.drop 224).take 16)) ∗
      ptsTo (p + 240#64) .full (bs.drop 240)) = ptsTo p .full bs := by
  simp only [sepConj_assoc]; symm
  rw [ptsTo_split2 (bs := bs) (n := 16) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
      ptsTo_split2 (bs := (bs.drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsTo_split_208_16 (p + 48#64) bs h256]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_split_208_16_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo (b + 428#64) .full (bs.drop 48) ⊢
      ptsTo (b + 428#64) .full ((bs.drop 48).take 16) ∗
        ptsTo (b + 444#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (b + 460#64) .full ((bs.drop 80).take 16) ∗
        ptsTo (b + 476#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (b + 492#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (b + 508#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (b + 524#64) .full ((bs.drop 144).take 16) ∗
        ptsTo (b + 540#64) .full ((bs.drop 160).take 16) ∗
        ptsTo (b + 556#64) .full ((bs.drop 176).take 16) ∗
        ptsTo (b + 572#64) .full ((bs.drop 192).take 16) ∗
        ptsTo (b + 588#64) .full ((bs.drop 208).take 16) ∗
        ptsTo (b + 604#64) .full ((bs.drop 224).take 16) ∗
        ptsTo (b + 620#64) .full (bs.drop 240) :=
  Entails.of_eq (by
    rw [ptsTo_split_208_16 (b + 428#64) bs h256]
    rw [ab_add b (a := 428) (b := 16) (c := 444), ab_add b (a := 428) (b := 32) (c := 460),
        ab_add b (a := 428) (b := 48) (c := 476), ab_add b (a := 428) (b := 64) (c := 492),
        ab_add b (a := 428) (b := 80) (c := 508), ab_add b (a := 428) (b := 96) (c := 524),
        ab_add b (a := 428) (b := 112) (c := 540), ab_add b (a := 428) (b := 128) (c := 556),
        ab_add b (a := 428) (b := 144) (c := 572), ab_add b (a := 428) (b := 160) (c := 588),
        ab_add b (a := 428) (b := 176) (c := 604), ab_add b (a := 428) (b := 192) (c := 620)])

theorem ptsTo_join_256_16L_w128_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    (((((((((((((((ptsTo (b + 36#64) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (b + 52#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0))) ∗
      ptsTo (b + 68#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0))) ∗
      ptsTo (b + 84#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0))) ∗
      ptsTo (b + 100#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0))) ∗
      ptsTo (b + 116#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0))) ∗
      ptsTo (b + 132#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0))) ∗
      ptsTo (b + 148#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0))) ∗
      ptsTo (b + 164#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0))) ∗
      ptsTo (b + 180#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0))) ∗
      ptsTo (b + 196#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0))) ∗
      ptsTo (b + 212#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0))) ∗
      ptsTo (b + 228#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0))) ∗
      ptsTo (b + 244#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 208).take 16) 0))) ∗
      ptsTo (b + 260#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 224).take 16) 0))) ∗
      ptsTo (b + 276#64) .full (leBytes128 (word128OfBytesLE (bs.drop 240) 0))) ⊢
      ptsTo (b + 36#64) .full bs :=
  Entails.of_eq (by
    have hcl : ∀ k, k + 16 ≤ 256 → ((bs.drop k).take 16).length = 16 := fun k hk => by simp [h256]; omega
    rw [leBytes128_word128_exact (by simp [h256]), leBytes128_word128_exact (hcl 16 (by decide)),
        leBytes128_word128_exact (hcl 32 (by decide)), leBytes128_word128_exact (hcl 48 (by decide)),
        leBytes128_word128_exact (hcl 64 (by decide)), leBytes128_word128_exact (hcl 80 (by decide)),
        leBytes128_word128_exact (hcl 96 (by decide)), leBytes128_word128_exact (hcl 112 (by decide)),
        leBytes128_word128_exact (hcl 128 (by decide)), leBytes128_word128_exact (hcl 144 (by decide)),
        leBytes128_word128_exact (hcl 160 (by decide)), leBytes128_word128_exact (hcl 176 (by decide)),
        leBytes128_word128_exact (hcl 192 (by decide)), leBytes128_word128_exact (hcl 208 (by decide)),
        leBytes128_word128_exact (hcl 224 (by decide)), leBytes128_word128_exact (by simp [h256]),
        show b + 52#64 = (b + 36#64) + 16#64 from (ab_add b (a := 36) (b := 16) (c := 52)).symm,
        show b + 68#64 = (b + 36#64) + 32#64 from (ab_add b (a := 36) (b := 32) (c := 68)).symm,
        show b + 84#64 = (b + 36#64) + 48#64 from (ab_add b (a := 36) (b := 48) (c := 84)).symm,
        show b + 100#64 = (b + 36#64) + 64#64 from (ab_add b (a := 36) (b := 64) (c := 100)).symm,
        show b + 116#64 = (b + 36#64) + 80#64 from (ab_add b (a := 36) (b := 80) (c := 116)).symm,
        show b + 132#64 = (b + 36#64) + 96#64 from (ab_add b (a := 36) (b := 96) (c := 132)).symm,
        show b + 148#64 = (b + 36#64) + 112#64 from (ab_add b (a := 36) (b := 112) (c := 148)).symm,
        show b + 164#64 = (b + 36#64) + 128#64 from (ab_add b (a := 36) (b := 128) (c := 164)).symm,
        show b + 180#64 = (b + 36#64) + 144#64 from (ab_add b (a := 36) (b := 144) (c := 180)).symm,
        show b + 196#64 = (b + 36#64) + 160#64 from (ab_add b (a := 36) (b := 160) (c := 196)).symm,
        show b + 212#64 = (b + 36#64) + 176#64 from (ab_add b (a := 36) (b := 176) (c := 212)).symm,
        show b + 228#64 = (b + 36#64) + 192#64 from (ab_add b (a := 36) (b := 192) (c := 228)).symm,
        show b + 244#64 = (b + 36#64) + 208#64 from (ab_add b (a := 36) (b := 208) (c := 244)).symm,
        show b + 260#64 = (b + 36#64) + 224#64 from (ab_add b (a := 36) (b := 224) (c := 260)).symm,
        show b + 276#64 = (b + 36#64) + 240#64 from (ab_add b (a := 36) (b := 240) (c := 276)).symm]
    exact ptsTo_join_256_16L (b + 36#64) bs h256)

theorem u_split_28_for_blk9 (b : BitVec 64) :
    ptsToUninit (b + 28#64) 344 ⊢
      ptsToUninit (b + 28#64) 8 ∗ ptsToUninit (b + 36#64) 16 ∗ ptsToUninit (b + 52#64) 16 ∗
        ptsToUninit (b + 68#64) 16 ∗ ptsToUninit (b + 84#64) 16 ∗ ptsToUninit (b + 100#64) 16 ∗
        ptsToUninit (b + 116#64) 16 ∗ ptsToUninit (b + 132#64) 16 ∗ ptsToUninit (b + 148#64) 16 ∗
        ptsToUninit (b + 164#64) 16 ∗ ptsToUninit (b + 180#64) 16 ∗ ptsToUninit (b + 196#64) 16 ∗
        ptsToUninit (b + 212#64) 16 ∗ ptsToUninit (b + 228#64) 16 ∗ ptsToUninit (b + 244#64) 16 ∗
        ptsToUninit (b + 260#64) 16 ∗ ptsToUninit (b + 276#64) 16 ∗ ptsToUninit (b + 292#64) 80 := by
  iStart as hu28
  iDestruct (u_split_ab (m := 8) (n := 336) (off2 := 36)) with [hu28] as [hd28 hu36r]
  iDestruct (u_split_ab (m := 16) (n := 320) (off2 := 52)) with [hu36r] as [hd36 hu52r]
  iDestruct (u_split_ab (m := 16) (n := 304) (off2 := 68)) with [hu52r] as [hd52 hu68r]
  iDestruct (u_split_ab (m := 16) (n := 288) (off2 := 84)) with [hu68r] as [hd68 hu84r]
  iDestruct (u_split_ab (m := 16) (n := 272) (off2 := 100)) with [hu84r] as [hd84 hu100r]
  iDestruct (u_split_ab (m := 16) (n := 256) (off2 := 116)) with [hu100r] as [hd100 hu116r]
  iDestruct (u_split_ab (m := 16) (n := 240) (off2 := 132)) with [hu116r] as [hd116 hu132r]
  iDestruct (u_split_ab (m := 16) (n := 224) (off2 := 148)) with [hu132r] as [hd132 hu148r]
  iDestruct (u_split_ab (m := 16) (n := 208) (off2 := 164)) with [hu148r] as [hd148 hu164r]
  iDestruct (u_split_ab (m := 16) (n := 192) (off2 := 180)) with [hu164r] as [hd164 hu180r]
  iDestruct (u_split_ab (m := 16) (n := 176) (off2 := 196)) with [hu180r] as [hd180 hu196r]
  iDestruct (u_split_ab (m := 16) (n := 160) (off2 := 212)) with [hu196r] as [hd196 hu212r]
  iDestruct (u_split_ab (m := 16) (n := 144) (off2 := 228)) with [hu212r] as [hd212 hu228r]
  iDestruct (u_split_ab (m := 16) (n := 128) (off2 := 244)) with [hu228r] as [hd228 hu244r]
  iDestruct (u_split_ab (m := 16) (n := 112) (off2 := 260)) with [hu244r] as [hd244 hu260r]
  iDestruct (u_split_ab (m := 16) (n := 96) (off2 := 276)) with [hu260r] as [hd260 hu276r]
  iDestruct (u_split_ab (m := 16) (n := 80) (off2 := 292)) with [hu276r] as [hd276 hu292]
  iFrame

theorem reclaim_blk9_scratch (b : BitVec 64) (tr256 : List (BitVec 8)) (h256 : tr256.length = 256)
    (v644 : BitVec 64) (v656 : BitVec 8) :
    (((((((((((((((((((((ptsToUninit (b + 412#64) 16 ∗
      ptsTo (b + 428#64) .full ((tr256.drop 48).take 16)) ∗
      ptsTo (b + 444#64) .full ((tr256.drop 64).take 16)) ∗
      ptsTo (b + 460#64) .full ((tr256.drop 80).take 16)) ∗
      ptsTo (b + 476#64) .full ((tr256.drop 96).take 16)) ∗
      ptsTo (b + 492#64) .full ((tr256.drop 112).take 16)) ∗
      ptsTo (b + 508#64) .full ((tr256.drop 128).take 16)) ∗
      ptsTo (b + 524#64) .full ((tr256.drop 144).take 16)) ∗
      ptsTo (b + 540#64) .full ((tr256.drop 160).take 16)) ∗
      ptsTo (b + 556#64) .full ((tr256.drop 176).take 16)) ∗
      ptsTo (b + 572#64) .full ((tr256.drop 192).take 16)) ∗
      ptsTo (b + 588#64) .full ((tr256.drop 208).take 16)) ∗
      ptsTo (b + 604#64) .full ((tr256.drop 224).take 16)) ∗
      ptsTo (b + 620#64) .full (tr256.drop 240)) ∗
      ptsToUninit (b + 636#64) 8) ∗
      ptsTo (b + 644#64) .full (leBytes64 v644)) ∗
      ptsToUninit (b + 652#64) 4) ∗
      ptsTo (b + 656#64) .full [v656]) ∗
      ptsToUninit (b + 657#64) 595) ∗
      ptsTo (b + 1252#64) .full (tr256.take 16)) ∗
      ptsTo (b + 1268#64) .full ((tr256.drop 16).take 16)) ∗
      ptsTo (b + 1284#64) .full ((tr256.drop 32).take 16)) ∗
      ptsToUninit (b + 1300#64) 80 ⊢
    |==> ptsToUninit (b + 412#64) 968 := by
  have hcl : ∀ k, k + 16 ≤ 256 → ((tr256.drop k).take 16).length = 16 := fun k hk => by simp [h256]; omega
  iStart as [[[[[[[[[[[[[[[[[[[[[[hu412 hc3p] hc4p] hc5p] hc6p] hc7p] hc8p] hc9p] hc10p] hc11p] hc12p] hc13p] hc14p] hc15p] hu636a] hu644] hu652] hu656] hu657] hc0p] hc1p] hc2p] hu1300]
  iMod (ptsTo_reclaim_len 16 (hcl 48 (by decide))) with [hc3p] as hr428
  iMod (ptsTo_reclaim_len 16 (hcl 64 (by decide))) with [hc4p] as hr444
  iMod (ptsTo_reclaim_len 16 (hcl 80 (by decide))) with [hc5p] as hr460
  iMod (ptsTo_reclaim_len 16 (hcl 96 (by decide))) with [hc6p] as hr476
  iMod (ptsTo_reclaim_len 16 (hcl 112 (by decide))) with [hc7p] as hr492
  iMod (ptsTo_reclaim_len 16 (hcl 128 (by decide))) with [hc8p] as hr508
  iMod (ptsTo_reclaim_len 16 (hcl 144 (by decide))) with [hc9p] as hr524
  iMod (ptsTo_reclaim_len 16 (hcl 160 (by decide))) with [hc10p] as hr540
  iMod (ptsTo_reclaim_len 16 (hcl 176 (by decide))) with [hc11p] as hr556
  iMod (ptsTo_reclaim_len 16 (hcl 192 (by decide))) with [hc12p] as hr572
  iMod (ptsTo_reclaim_len 16 (hcl 208 (by decide))) with [hc13p] as hr588
  iMod (ptsTo_reclaim_len 16 (hcl 224 (by decide))) with [hc14p] as hr604
  iMod (ptsTo_reclaim_len 16 (by simp [h256] : (tr256.drop 240).length = 16)) with [hc15p] as hr620
  iMod (u_reclaim8 _ _) with [hu644] as hr644
  iMod (u_reclaim1 _ _) with [hu656] as hr656
  iMod (ptsTo_reclaim_len 16 (by simp [h256] : (tr256.take 16).length = 16)) with [hc0p] as hr1252
  iMod (ptsTo_reclaim_len 16 (hcl 16 (by decide))) with [hc1p] as hr1268
  iMod (ptsTo_reclaim_len 16 (hcl 32 (by decide))) with [hc2p] as hr1284
  iDestruct (u_merge_ab (k := 32)) with [hu412 hr428] as hm1
  iDestruct (u_merge_ab (k := 48)) with [hm1 hr444] as hm2
  iDestruct (u_merge_ab (k := 64)) with [hm2 hr460] as hm3
  iDestruct (u_merge_ab (k := 80)) with [hm3 hr476] as hm4
  iDestruct (u_merge_ab (k := 96)) with [hm4 hr492] as hm5
  iDestruct (u_merge_ab (k := 112)) with [hm5 hr508] as hm6
  iDestruct (u_merge_ab (k := 128)) with [hm6 hr524] as hm7
  iDestruct (u_merge_ab (k := 144)) with [hm7 hr540] as hm8
  iDestruct (u_merge_ab (k := 160)) with [hm8 hr556] as hm9
  iDestruct (u_merge_ab (k := 176)) with [hm9 hr572] as hm10
  iDestruct (u_merge_ab (k := 192)) with [hm10 hr588] as hm11
  iDestruct (u_merge_ab (k := 208)) with [hm11 hr604] as hm12
  iDestruct (u_merge_ab (k := 224)) with [hm12 hr620] as hm13
  iDestruct (u_merge_ab (k := 232)) with [hm13 hu636a] as hm14
  iDestruct (u_merge_ab (k := 240)) with [hm14 hr644] as hm15
  iDestruct (u_merge_ab (k := 244)) with [hm15 hu652] as hm16
  iDestruct (u_merge_ab (k := 245)) with [hm16 hr656] as hm17
  iDestruct (u_merge_ab (k := 840)) with [hm17 hu657] as hm18
  iDestruct (u_merge_ab (k := 856)) with [hm18 hr1252] as hm19
  iDestruct (u_merge_ab (k := 872)) with [hm19 hr1268] as hm20
  iDestruct (u_merge_ab (k := 888)) with [hm20 hr1284] as hm21
  iDestruct (u_merge_ab (k := 968)) with [hm21 hu1300] as hu412_968
  iModIntro; iExact hu412_968

theorem td_wpOps_append {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} (ops1 ops2 : List VDec.IR.Op) {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} :
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops1 env
      (fun env' => VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops2 env' K) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (ops1 ++ ops2) env K := by
  induction ops1 generalizing env with
  | nil =>
    dsimp only [List.nil_append, VDec.V2.wpOpsG, VDec.V2.wpModalG]
    iStart as h
    iSpecialize h with (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops2 env K)
    iApply h
    iSplit
    · exact ⟨AtomSep.IPM.ElimBupd.elim_bupd, fun addr len P hP => AtomSep.IPM.ElimUninit.elim_uninit addr len P hP⟩
    · iIntros x; iExact x
  | cons op rest ih =>
    dsimp only [List.cons_append, VDec.V2.wpOpsG]
    exact VDec.V2.wpOpG_mono (A := VDec.V2.arm64V2Arch) (fun env' => ih)

def blk9_ops_a : List VDec.IR.Op :=
  GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.ops.take 40

def blk9_ops_b : List VDec.IR.Op :=
  (GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.ops.drop 40).take 50

def blk9_ops_c : List VDec.IR.Op :=
  GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.ops.drop 90

theorem blk9_ops_split :
    GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.ops =
      blk9_ops_a ++ (blk9_ops_b ++ blk9_ops_c) := by decide +kernel

abbrev blk9_env1 (ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (c3 c12 c13 c14 c15 : BitVec 128) : List VDec.IR.Val :=
  [.i64 (ab0 + BitVec.ofNat 64 (28 + 232)), .i64 232#64, .i64 (ab0 + 28#64), .v128 c15,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 248)), .i64 248#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 216)), .i64 216#64, .i64 (ab0 + 28#64),
   .i64 (smPtr + 56#64), .i64 56#64, .v128 c14,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 232)), .i64 232#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 200)), .i64 200#64, .i64 (ab0 + 28#64),
   .i64 smPtr, .i64 0#64, .v128 c3,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 56)), .i64 56#64, .i64 (ab0 + 372#64),
   .i64 senderPtr, .i64 (ab0 + 20#64), .v128 c13,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 216)), .i64 216#64, .i64 (ab0 + 372#64),
   .v128 c12, .i64 (ab0 + BitVec.ofNat 64 (372 + 200)), .i64 200#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + 28#64), .i64 statePtr, .i64 sretPtr, .i64 msgType32, .i64 receiverPtr,
   .i64 sessType32, .i64 smPtr, .i64 w0]

abbrev blk9_env2 (ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (c3 c4 c5 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 128) (smCnt : BitVec 32) : List VDec.IR.Val :=
  [.i64 (ab0 + 100#64), .i32 smCnt, .i64 (smPtr + 104#64), .i64 104#64, .i64 (ab0 + 644#64),
   .v128 c5, .i64 (ab0 + BitVec.ofNat 64 (372 + 88)), .i64 88#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 184)), .i64 184#64, .i64 (ab0 + 28#64),
   .v128 c4, .i64 (ab0 + BitVec.ofNat 64 (372 + 72)), .i64 72#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 168)), .i64 168#64, .i64 (ab0 + 28#64),
   .v128 c11, .i64 (ab0 + BitVec.ofNat 64 (372 + 184)), .i64 184#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 152)), .i64 152#64, .i64 (ab0 + 28#64),
   .v128 c10, .i64 (ab0 + BitVec.ofNat 64 (372 + 168)), .i64 168#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 136)), .i64 136#64, .i64 (ab0 + 28#64),
   .v128 c9, .i64 (ab0 + BitVec.ofNat 64 (372 + 152)), .i64 152#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 248)), .i64 248#64, .i64 (ab0 + 28#64),
   .v128 c8, .i64 (ab0 + BitVec.ofNat 64 (372 + 136)), .i64 136#64, .i64 (ab0 + 372#64)] ++
  blk9_env1 ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr c3 c12 c13 c14 c15

theorem TdEnv.derivePubFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr skPtr : BitVec 64) (dq : Dfrac) (skBs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 5)
      (v1CallSpecSret 1 0 (tdMcs m pops)
        (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs pops.callStack)) :=
  fnSpecAt_v1Sret 1 0 (tdMcs m pops) (by dsimp [privateKeyDerivePubBytesSpec, tdMcs]; omega)
    (E.pext.private_key_derive_pub_ok sretPtr skPtr dq skBs)

theorem TdEnv.x25519DropFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 22)
      (v1CallSpec 1 0 (tdMcs m pops) (x25519Drop32CallSpec pops.callStack ptr bs)) :=
  fnSpecAt_v1 1 0 (tdMcs m pops) (by dsimp [x25519Drop32CallSpec, tdMcs]; omega)
    (E.pext.x25519_static_drop_ok ptr bs)

theorem TdEnv.pkSerFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 13)
      (v1CallSpec 1 2 (tdMcs m pops) (publicKeySerializeSpec m pkPtr dq pk pa sa)) :=
  fnSpecAt_v1 1 2 (tdMcs m pops) (by dsimp [publicKeySerializeSpec, tdMcs]; omega)
    (E.pext.public_key_serialize_ok pkPtr dq pk pa sa)

theorem TdEnv.ckToPbFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 6)
      (v1CallSpecSret 1 0 (tdMcs m pops)
        (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa m.mallocStackNeed)) :=
  fnSpecAt_v1Sret 1 0 (tdMcs m pops) (by dsimp [chainKeyToPbSpec, tdMcs]; omega)
    (E.pext.chain_key_to_pb_ok sretPtr ckPtr dq ck pa sa)

theorem TdEnv.growChainFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8)) (pa sa : Nat) (hcap_le : cap ≤ 1000) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 14)
      (v1CallSpec 1 0 (tdMcs m pops)
        (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
          pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1 1 0 (tdMcs m pops) (by dsimp [rawVecGrowOneSpec, tdMcs]; omega)
    (E.pext.grow_one_chain_ok hdrPtr oldBuf cap used pa sa hcap_le)

theorem ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full [bs.getD 0 0#8] ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
        ptsTo (p + 31#64) .full [bs.getD 31 0#8]) := by
  rw [ptsTo_split2 (bs := bs) (n := 1) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 1) (n := 30) (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 1 = [bs.getD 0 0#8] := by simpa using list_take1_drop bs 0 0#8 (by omega)
  have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h32])]
    exact list_take1_drop bs 31 0#8 (by omega)
  rw [h0, h31]

theorem and32_0xf8_clamp (b : BitVec 8) :
    (BitVec.zeroExtend 32 b &&& 0xf8#32).truncate 8 = b &&& 0xf8#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem bfm32_0_5_clamp (b : BitVec 8) :
    (Arm64.evalBitfield .W32 .BFM ((0x40#32).zeroExtend 64)
        ((BitVec.zeroExtend 32 b).zeroExtend 64) 0 5).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield]

theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8)) (h32 : raw.length = 32) :
    ((ptsTo p .full [raw.getD 0 0#8 &&& 0xf8#8] ∗
      ptsTo (p + 1#64) .full ((raw.drop 1).take 30)) ∗
      ptsTo (p + 31#64) .full [(raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8]) =
    ptsTo p .full (clampScalar ⟨raw, h32⟩).toList := by
  rw [ptsTo_join_step (by simp) (by simp [h32]),
      ptsTo_join_step (by simp [h32]) (by simp [h32])]
  congr 1
  apply List.ext_getElem (by simp [h32, (clampScalar ⟨raw, h32⟩).toList_length])
  intro i hi1 hi2
  have hi32 : i < 32 := by simp [(clampScalar ⟨raw, h32⟩).toList_length] at hi2; exact hi2
  unfold clampScalar
  simp only [List.Vector.toList_set, List.Vector.get, List.getElem_append, List.length_append,
    List.length_cons, List.length_nil, List.length_take, List.length_drop, h32, List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD, h32, List.Vector.set, List.Vector.toList]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD, h32]
    · simp only [show ¬(i < 1) by omega, show i < 0 + 1 + min 30 (32 - 1) by omega,
        ↓reduceDIte, List.getElem_take,
        List.getElem_drop, show 1 + (i - 1) = i by omega, List.Vector.set, List.Vector.toList,
        List.getElem_set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem prevCtr_csinc_eq (idx : BitVec 32) :
    idx - (if Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) then 0#32 else 0#32 + 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32
  · subst hz; decide
  · have hf : Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) = false := by
      simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry]; bv_omega
    rw [hf, beq_eq_false_iff_ne.mpr hz]; simp

theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

theorem writeSlice_shift_left (headBs tailBs : List (BitVec 8)) :
    AtomSep.Pure.writeSlice (headBs ++ tailBs) 0
      (AtomSep.Pure.readSlice (headBs ++ tailBs) headBs.length tailBs.length) =
    tailBs ++ (headBs ++ tailBs).drop tailBs.length := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  simp [List.drop_append_of_le_length (Nat.le_refl headBs.length)]

theorem split_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    ptsTo p .full rk ⊢
      ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
      ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0)) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16) ∗
      ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0)) :=
  Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hrk]), leBytes64_word64_exact (by simp [hrk]),
        leBytes32_word32_exact (by simp [hrk])]
    rw [ptsTo_split2 (bs := rk) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := rk.drop 4) (n := 8) (by simp [hrk]) (by simp [hrk]),
        ptsTo_split2 (bs := (rk.drop 4).drop 8) (n := 16) (by simp [hrk]) (by simp [hrk])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd])

theorem join_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    (((ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
       ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0))) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16)) ∗
     ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0))) ⊢
    ptsTo p .full rk :=
  Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hrk]), leBytes64_word64_exact (by simp [hrk]),
        leBytes32_word32_exact (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk])]
    congr 1
    rw [List.append_assoc, List.append_assoc,
        show rk.drop 28 = (rk.drop 12).drop 16 by rw [List.drop_drop], List.take_append_drop,
        show rk.drop 12 = (rk.drop 4).drop 8 by rw [List.drop_drop], List.take_append_drop,
        List.take_append_drop])

theorem split_ck36_at (p : BitVec 64) (ck : ChainKey) :
    (ptsTo p .full (keyToBytes32 ck.key) ∗ ptsTo (p + 32#64) .full (leBytes32 ck.index)) ⊢
      ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)) ∗
      ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) :=
  Entails.of_eq (by
    have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    rw [leBytes32_word32_exact (by simp [hk32]),
        ptsTo_split2 (bs := keyToBytes32 ck.key) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := (keyToBytes32 ck.key).drop 16) (n := 4) (by simp [hk32]) (by simp [hk32]),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32]]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])

theorem pack_ck36_at (p : BitVec 64) (ck : ChainKey) (hb : p.toNat + 36 ≤ 2 ^ 64) :
    ((ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0))) ∗
     ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index)) ⊢
    ChainKeyAt p .full ck := by
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  dsimp only [ChainKeyAt, ptsToU32]
  refine pure_sepConj_intro_left hb (Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hk32]),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32],
        show (p + 20#64) + 12#64 = p + 32#64 by bv_omega,
        ← sepConj_assoc,
        ptsTo_join_step (by simp [hk32]) (by simp [hk32]),
        ptsTo_join_step (by simp [hk32]) (by simp [hk32])]
    have hcat : (keyToBytes32 ck.key).take 16 ++ ((keyToBytes32 ck.key).drop 16).take 4 ++
        (keyToBytes32 ck.key).drop 20 = keyToBytes32 ck.key := by
      rw [List.append_assoc, show (keyToBytes32 ck.key).drop 20 = ((keyToBytes32 ck.key).drop 16).drop 4 by rw [List.drop_drop],
          List.take_append_drop, List.take_append_drop]
    rw [hcat]))

def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src; iStart as h; iExists bs, emp
  iSplit; · exact ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩
  iFrame

theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : IndepReloc P n) :
    IndepReloc Q n := by
  intro src; rw [← heq src]
  iStart as hp; iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => heq dst ▸ hP.2 dst hd⟩
  iFrame

theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only; iStart as [%_h hp]
  iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => pure_sepConj_intro_left hd (hP.2 dst hd)⟩
  iFrame

theorem ireloc_frame_r {n : Nat} {P : BitVec 64 → SepProp} (H : SepProp) (h : IndepReloc P n) :
    IndepReloc (fun p => P p ∗ H) n := by
  intro src; dsimp only; iStart as [hp hH]
  iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, (B ∗ H)
  iSplit; · exact ⟨hP.1, fun dst hd => by rw [← sepConj_assoc]; exact sepConj_mono_left H (hP.2 dst hd)⟩
  iFrame

theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, IndepReloc (F x) n) :
    IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only; iStart as ⟨%x, hx⟩
  iDestruct (h x src) with [hx] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => Entails.trans (hP.2 dst hd) (sepExists_intro (fun y => F y dst) x)⟩
  iFrame

theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only; iStart as [hp1 hp2]
  iDestruct (h1 src) with [hp1] as ⟨%bs1, %B1, [%hP1 [hs1 hB1]]⟩
  iDestruct (h2 (src + BitVec.ofNat 64 n1)) with [hp2] as ⟨%bs2, %B2, [%hP2 [hs2 hB2]]⟩
  rcases hP1 with ⟨hl1, hr1⟩; rcases hP2 with ⟨hl2, hr2⟩
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
    intro p; have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
    rwa [hl1] at ha
  iCombine hs1 hs2 as hs12
  iDestruct (Entails.of_eq (hsum_eq src)) with [hs12] as hs12
  iExists (bs1 ++ bs2), (B1 ∗ B2)
  iSplit
  · refine ⟨by simp [hl1, hl2], fun dst hd => ?_⟩
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hsum_eq dst]
    iStart as [[hd1 hd2] [hb1 hb2]]
    iCombine hd1 hb1 as h1in; iDestruct (hr1 dst (by omega)) with [h1in] as h1out
    iCombine hd2 hb2 as h2in; iDestruct (hr2 _ hdst2) with [h2in] as h2out
    iFrame
  · iFrame

theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp) (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1))) (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 := by
  dsimp only [RustVecU8Own]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; iStart as [%hP [h0 [h1 [h2 hback]]]]
  rcases hP with ⟨_, hle, hc63, hne, hbnd⟩
  let H := if cap = 0 then emp else (ptsTo bp .full bs ∗ if Dfrac.full = Dfrac.full then ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap else emp)
  iCombine h1 h2 as h12; iCombine h0 h12 as hhdr
  iDestruct (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length) src) with [hhdr] as
    ⟨%raw, %B, [%hR [hsrc hB]]⟩
  iExists raw, (B ∗ H)
  iSplit
  · refine ⟨hR.1, fun dst hd => ?_⟩
    iStart as [hdst [hb hh]]
    have hR2 := hR.2 dst hd; dsimp only at hR2
    iCombine hdst hb as hin; iDestruct (hR2) with [hin] as [h0 [h1 h2]]
    iSplit; · exact ⟨hd, hle, hc63, hne, hbnd⟩
    iFrame
  · iFrame

theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := by
  dsimp only [VecProtoMessageKeyOwn]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; iStart as [%hP [h0 [h1 [h2 hback]]]]
  rcases hP with ⟨_, h1p, h2p, h3p, h4p, h5p, h6p⟩
  let H := if cap = 0 then emp else (ProtoMessageKeySliceOwn block bp .full mks ∗ if Dfrac.full = Dfrac.full then ptsToUninit (bp + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗ block bp (104 * cap) else emp)
  iCombine h1 h2 as h12; iCombine h0 h12 as hhdr
  iDestruct (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 mks.length) src) with [hhdr] as
    ⟨%raw, %B, [%hR [hsrc hB]]⟩
  iExists raw, (B ∗ H)
  iSplit
  · refine ⟨hR.1, fun dst hd => ?_⟩
    iStart as [hdst [hb hh]]
    have hR2 := hR.2 dst hd; dsimp only at hR2
    iCombine hdst hb as hin; iDestruct (hR2) with [hin] as [h0 [h1 h2]]
    iSplit; · exact ⟨hd, h1p, h2p, h3p, h4p, h5p, h6p⟩
    iFrame
  · iFrame

theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => ?_
    intro src; dsimp only; iStart as [%hP [hw ht]]
    rcases hP with ⟨_, hlen⟩
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h
    iCombine hw ht as hpair
    iDestruct (h) with [hpair] as ⟨%raw, %B, [%hR [hsrc hB]]⟩
    iExists raw, B
    iSplit; · exact ⟨hR.1, fun dst hd => pure_sepConj_intro_left ⟨hd, hlen⟩ (hR.2 dst hd)⟩
    iFrame
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => ?_
    intro src; dsimp only; iStart as [%hP [hv [hi hp]]]
    rcases hP with ⟨_, hpad⟩
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index)) (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗ ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗ ptsTo ((p + 24#64) + 4#64) .full pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    iCombine hi hp as hip; iCombine hv hip as hin
    iDestruct (Entails.of_eq (heq src)) with [hin] as hin
    iDestruct (h32) with [hin] as ⟨%raw, %B, [%hR [hsrc hB]]⟩
    iExists raw, B
    iSplit; · exact ⟨hR.1, fun dst hd => pure_sepConj_intro_left ⟨hd, hpad⟩ (Entails.trans (hR.2 dst hd) (Entails.of_eq (heq dst).symm))⟩
    iFrame

theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := ireloc_pure (ireloc_pair (by decide)
    (ireloc_pair (by decide) (ireloc_pair (by decide) (ireloc_vecU8 block ch.senderRatchetKey) (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
      (ireloc_vecMk block ch.messageKeys)) (ireloc_optChainKey block ch.chainKey))
  refine ireloc_congr (fun p => ?_) h104; simp only [Nat.reduceAdd, sepConj_assoc]

theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (hbnd : 104 * chs.length ≤ 2 ^ 64) :
    IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  induction chs with
  | nil =>
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    iStart; iExists [], emp
    iSplit; · exact ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
    rw [ptsTo_nil]; iFrame
  | cons ch rest ih =>
    simp only [List.length_cons] at hbnd ⊢
    rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
    exact ireloc_pair (by omega) (ireloc_protoChain block ch) (ih (by omega))

theorem protoChainSlice_append_singleton (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (basePtr : BitVec 64) (ch : ProtoChainData)
    (hlen : 104 * (chs.length + 1) < 2 ^ 64) :
    (ProtoChainSliceOwn block basePtr .full chs ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * chs.length)) .full ch) ⊢
    ProtoChainSliceOwn block basePtr .full (chs ++ [ch]) := by
  induction chs generalizing basePtr with
  | nil =>
    dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, List.nil_append]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj, sepConj_emp]; exact Entails.rfl
  | cons c rest ih =>
    simp only [List.length_cons, List.cons_append, ProtoChainSliceOwn] at hlen ⊢
    have haddr : basePtr + BitVec.ofNat 64 (104 * (rest.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr, sepConj_assoc]; exact sepConj_mono_right _ (ih (basePtr + 104#64) (by omega))

local macro "u_split_l" p:term "," off:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat)
  let rec build (cur : Nat) (rem : List Nat) : Lean.MacroM Lean.Term :=
    match rem with
    | [] | [_] => `(Entails.rfl)
    | n :: rest => do
      let total := n + rest.foldl (· + ·) 0
      let next := cur + n
      let sub ← build next rest
      let curLit := Lean.Syntax.mkNumLit (toString cur)
      let totLit := Lean.Syntax.mkNumLit (toString total)
      let nLit := Lean.Syntax.mkNumLit (toString n)
      let restLit := Lean.Syntax.mkNumLit (toString (total - n))
      let nextLit := Lean.Syntax.mkNumLit (toString next)
      `(Entails.trans
          (u_split_ab (p := $p) (off := $curLit) (k := $totLit) (m := $nLit) (n := $restLit) (off2 := $nextLit) rfl rfl)
          (sepConj_mono_right _ $sub))
  build off.getNat nums.toList

local macro "u_merge_l" p:term "," off:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat) |>.toList
  match nums with
  | [] | [_] => `(Entails.rfl)
  | n0 :: rest => do
    let base := off.getNat
    let baseLit := Lean.Syntax.mkNumLit (toString base)
    let rec go (accLen : Nat) (accTerm : Lean.Term) (rem : List Nat) : Lean.MacroM Lean.Term :=
      match rem with
      | [] => return accTerm
      | n :: rs => do
        let nextOff := base + accLen
        let newLen := accLen + n
        let mLit := Lean.Syntax.mkNumLit (toString accLen)
        let nLit := Lean.Syntax.mkNumLit (toString n)
        let kLit := Lean.Syntax.mkNumLit (toString newLen)
        let off2Lit := Lean.Syntax.mkNumLit (toString nextOff)
        let step ← `(Entails.trans (sepConj_mono_left _ $accTerm)
          (u_merge_ab (p := $p) (off := $baseLit) (m := $mLit) (n := $nLit) (k := $kLit) (off2 := $off2Lit) rfl rfl))
        go newLen step rs
    go n0 (← `(Entails.rfl)) rest

local macro "u_merge_l0" p:term "," n0:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat) |>.toList
  let rec go (accLen : Nat) (accTerm : Lean.Term) (rem : List Nat) : Lean.MacroM Lean.Term :=
    match rem with
    | [] => return accTerm
    | n :: rs => do
      let newLen := accLen + n
      let mLit := Lean.Syntax.mkNumLit (toString accLen)
      let nLit := Lean.Syntax.mkNumLit (toString n)
      let kLit := Lean.Syntax.mkNumLit (toString newLen)
      let step ← `(Entails.trans (sepConj_mono_left _ $accTerm)
        (u_merge_ab0 (p := $p) (m := $mLit) (n := $nLit) (k := $kLit) rfl))
      go newLen step rs
  go n0.getNat (← `(Entails.rfl)) nums

def spqrErrLenOk : Error → Prop
  | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
  | _ => True

theorem ptsTo_ab_pair64 (p : BitVec 64) {a b : Nat} (v0 v1 : BitVec 64) (hab : a + 8 = b) :
    (ptsTo (p + BitVec.ofNat 64 a) .full (leBytes64 v0) ∗ ptsTo (p + BitVec.ofNat 64 b) .full (leBytes64 v1)) =
      ptsTo (p + BitVec.ofNat 64 a) .full (leBytes64 v0 ++ leBytes64 v1) := by
  rw [← ab_add p (a := a) (b := 8) (c := b) (congrArg (BitVec.ofNat 64) hab)]
  exact ptsToU64_pair_eq (p + BitVec.ofNat 64 a) v0 v1

theorem TdEnv.spqrRecvFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 3)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
          (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [spqrRecvSpec, tdMcs]; omega)
    (E.pext.spqr_recv_ok E.hmlkem stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)

theorem TdEnv.consumeMkFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr rsPtr ekPtr ckPtr addrPtr : BitVec 64) (dqEk dqCk dqA : Dfrac)
    (rs : RatchetState) (ek : PublicKey) (ck : ChainKey) (ctr : BitVec 32) (mt : MessageType)
    (addr : List (BitVec 8)) (pa sa : Nat) (hcmk : pops.allowConsumeMk) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 7)
      (v1CallSpecSret 7 0 (tdMcs m pops)
        (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre sretPtr rsPtr ekPtr ckPtr addrPtr
          dqEk dqCk dqA rs ek ck ctr mt addr pa sa pops.consumeMkPhys pops.consumeMkSlots pops.callStack
          pops.consumeMkEval pops.consumeMkDom)) :=
  fnSpecAt_v1Sret 7 0 (tdMcs m pops) (by dsimp [ratchetConsumeMessageKeySpec, tdMcs]; omega)
    (E.pext.ratchet_consume_mk_ok hcmk sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr pa sa)

theorem TdEnv.verifyMacFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr smPtr sAddr rAddr sIk rIk mPtr : BitVec 64) (dqSm dqS dqR dqM : Dfrac)
    (sm : SignalMessage) (smA : Option (List (BitVec 8))) (addrOwn : SepProp) (serA : Option (List (BitVec 8)))
    (sik rik : IdentityKey) (mk : BitVec 256) (pa sa : Nat)
    (hvm : pops.allowSignalMsgVerifyMac)
    (ha : (serA ≠ none ∨ sm.addresses ≠ none) →
      ∃ dqSa dqRa sName rName sDev rDev,
        serA = serializeProtocolAddresses uuidTryParse sName sDev rName rDev ∧
        addrOwn = (ProtocolAddressOwn m.Block sAddr dqSa sName sDev ∗
                   ProtocolAddressOwn m.Block rAddr dqRa rName rDev)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 17)
      (v1CallSpecSret 7 0 (tdMcs m pops)
        (signalMessageVerifyMacSpec F m.Heap m.Block sretPtr smPtr sAddr rAddr sIk rIk mPtr
          dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa pops.callPhys pops.callSlots pops.callStack
          pops.verifyMacEval)) :=
  fnSpecAt_v1Sret 7 0 (tdMcs m pops) (by dsimp [signalMessageVerifyMacSpec, tdMcs]; omega)
    (E.pext.signal_msg_verify_mac_ok hvm sretPtr smPtr sAddr rAddr sIk rIk mPtr dqSm dqS dqR dqM sm smA addrOwn serA sik rik mk pa sa ha)

theorem TdEnv.mkgGenFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (selfPtr pqOptPtr sretPtr : BitVec 64) (v : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : CryptoGames.HKDF.Salt) (pa sa : Nat)
    (hvm : pops.allowSignalMsgVerifyMac) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 18)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [mkgGenerateKeysSpec, tdMcs]; omega)
    (E.pext.mkg_generate_keys_ok hvm selfPtr pqOptPtr sretPtr v pqKey salt pa sa)

theorem TdEnv.addrFmtFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac) (nameBytes : List (BitVec 8))
    (dev32 : BitVec 32) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 23)
      (v1CallSpec 2 1 (tdMcs m pops)
        (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
          nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1 2 1 (tdMcs m pops) (by dsimp [protocolAddressFmtSpec, tdMcs]; omega)
    (E.hfmt_ok addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa)

theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) =
    (ptsTo buf .full bs ∗
      if cap = 0 then emp
      else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  by_cases h0 : cap = 0
  · subst h0; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil]; simp
  · simp [h0]

theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p .full opt) .full 24 := by
  cases opt with
  | none =>
    intro src dst hdst; dsimp only [OptVecU8Own]
    refine sepExists_elim fun t16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hr := reloc_pair (reloc_ptsTo .full (leBytes64 vecNoneNicheWord)) (reloc_ptsTo .full t16) src dst
      (by simp [leBytes64, ht16]; omega)
    dsimp only at hr; rw [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at hr
    refine Entails.trans (by dsimp only [ptsToU64]; exact Entails.rfl)
      (Entails.trans hr (sepExists_mono fun raw => ?_))
    rw [show 8 + t16.length = 24 by omega]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t16))
    refine pure_sepConj_intro_left ⟨hdst, ht16⟩ ?_; dsimp only [ptsToU64]; exact Entails.rfl
  | some bs => exact reloc_vecU8 block .full bs

theorem reclaim_tr_from_parts (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) :
    (((RatchetStateOwn block (ab 0 + 28#64) .full rs2 ∗
       RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState) ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey) ∗
     IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
      |==> (VecProtoChainOwn block (ab 0 + 28#64) .full (rs2.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 52#64) 152 ∗ RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 228#64) 64) := by
  refine Entails.trans ?_ (reclaim_tr_to_err_slots block ab { tr with ratchet := rs2 })
  dsimp only [TripleRatchetOwn]
  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 264) (by omega)) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem pack_rustVecU8_at (block : BitVec 64 → Nat → SepProp)
    (p bp : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hbnz : bp ≠ 0#64) (hbbnd : cap ≠ 0 → bp.toNat + cap ≤ 2 ^ 64) :
    (((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
       ptsTo (p + 8#64) .full (leBytes64 bp)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ∗
     (if cap = 0 then emp else ptsTo bp .full bs ∗
       ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap)) ⊢
      RustVecU8Own block p .full bs := by
  iStart as [[[h0 h1] h2] hback]
  dsimp only [RustVecU8Own, ptsToU64]
  iExists cap, bp
  iSplit; · exact ⟨hp24, hle, hc63, hbnz, if hc : cap = 0 then hc ▸ Nat.le_of_lt bp.isLt else hbbnd hc⟩
  iFrame


theorem spe_macFail_wand (block : BitVec 64 → Nat → SepProp)
    (src sretPtr : BitVec 64) (strBs tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (ht16 : tail16.length = 16) :
    (RustVecU8Own block src .full strBs ∗ ptsTo (src + 24#64) .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo src .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          MacFailSpeOwn block sretPtr) := by
  have hr := reloc_vecU8 block .full strBs src (sretPtr + 8#64) (by bv_omega)
  refine Entails.trans (sepConj_mono_left _ hr) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun v24 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv24 => ?_
  refine Entails.trans ?_ (sepExists_intro _ (v24 ++ tail16))
  refine pure_sepConj_intro_left (by simp [hv24, ht16]) ?_
  have hj_src : (ptsTo src .full v24 ∗ ptsTo (src + 24#64) .full tail16) = ptsTo src .full (v24 ++ tail16) :=
    ptsTo_join_step (by rw [hv24]) (by omega)
  refine Entails.trans (by rw [← hj_src]; sep_perm : _ ⊢ ptsTo src .full (v24 ++ tail16) ∗
    (ptsTo (sretPtr + 8#64) .full v24 -∗ RustVecU8Own block (sretPtr + 8#64) .full strBs)) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have hj_dst : ptsTo (sretPtr + 8#64) .full (v24 ++ tail16) =
      (ptsTo (sretPtr + 8#64) .full v24 ∗ ptsTo (sretPtr + 32#64) .full tail16) :=
    (ptsTo_join_step (q := sretPtr + 32#64) (by rw [hv24]; bv_omega) (by omega)).symm
  rw [hj_dst]; dsimp only [MacFailSpeOwn]
  refine Entails.trans ?_ (sepExists_intro _ strBs)
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  dsimp only [SignalProtocolErrorValOwn]
  refine pure_sepConj_intro_left ⟨hsret48, by decide, ht16⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗
    ((ptsTo (sretPtr + 8#64) .full v24 -∗ RustVecU8Own block (sretPtr + 8#64) .full strBs) ∗
      ptsTo (sretPtr + 8#64) .full v24) ∗ ptsTo (sretPtr + 32#64) .full tail16) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))


/-! ## 4. Epilogue Blocks (`MacFailSpeOwn`) -/

theorem td_blk21_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp) :
    (ctx ∗ retPost []) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 21 [] tailPost := by
  iStart as [#hctx hret]
  wp_ret

theorem td_blk18_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (pqrBs : List (BitVec 8)) (pa sa : Nat) :
    (ctx ∗ ptsToUninit (ab 0) 204 ∗ RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 18 [] tailPost := by
  iStart as [#hctx [hu0 [hpqr [hu1 [hheap hret]]]]]
  dsimp only [RustVecU8Own]
  iDestruct hpqr as ⟨%pqrCap, %pqrBuf, [%hp [hcap [hbuf [hlen hback]]]]⟩
  rcases hp with ⟨_, hle, hc63, hbnz, _⟩
  dsimp only [ptsToU64]
  wp_steps; wp_branch hz
  · have hc0 : pqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hc0; simp only [↓reduceIte]
    iClear hback
    iMod (u_reclaim8 _ _) with [hcap] as hr0
    iMod (u_reclaim8 _ _) with [hbuf] as hr1
    iMod (u_reclaim8 _ _) with [hlen] as hr2
    iDestruct (u_merge (m := 204) (n := 8) rfl (by bv_omega)) with [hu0 hr0] as ha1
    iDestruct (u_merge (m := 212) (n := 8) rfl (by bv_omega)) with [ha1 hr1] as ha2
    iDestruct (u_merge (m := 220) (n := 8) rfl (by bv_omega)) with [ha2 hr2] as ha3
    iDestruct (u_merge (m := 228) (n := 1152) rfl (by bv_omega)) with [ha3 hu1] as hall
    wp_ret; iApply hret; iFrame
  · have hcnz : pqrCap ≠ 0 := by intro h0; subst h0; simp at hz
    simp only [hcnz, ↓reduceIte]
    iDestruct hback as [hbp [hbu hblk]]
    wp_steps
    iMod (reclaim_vec_backing hle) with [hbp hbu] as hbuAll
    iDestruct (E.deallocFn pqrBuf pqrCap pa sa) with [#hctx] as #hfree
    td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block pqrBuf pqrCap pa sa m.freeStackNeed)
    iSplitL [hbuAll hblk hheap]
    · td_call_dsimp freeBlockNoRefundSpec
      iSplitL []; · iPureIntro; exact ⟨rfl, hbnz⟩
      iFrame
    · iClear hfree; td_call_dsimp freeBlockNoRefundSpec
      iIntros hheap
      wp_steps
      iMod (u_reclaim8 _ _) with [hcap] as hr0
      iMod (u_reclaim8 _ _) with [hbuf] as hr1
      iMod (u_reclaim8 _ _) with [hlen] as hr2
      iDestruct (u_merge (m := 204) (n := 8) rfl (by bv_omega)) with [hu0 hr0] as ha1
      iDestruct (u_merge (m := 212) (n := 8) rfl (by bv_omega)) with [ha1 hr1] as ha2
      iDestruct (u_merge (m := 220) (n := 8) rfl (by bv_omega)) with [ha2 hr2] as ha3
      iDestruct (u_merge (m := 228) (n := 1152) rfl (by bv_omega)) with [ha3 hu1] as hall
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_19
      iApply (td_blk21_ok (ctx := ctx) m pops ab retPost tailPost)
      iSplitL []; · iExact #hctx
      iApply hret; iFrame

theorem td_blk16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (rcCap : Nat) (rcBuf : BitVec 64) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hrc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hbnz : rcBuf ≠ 0#64) :
    (ctx ∗ ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToUninit (ab 0 + 36#64) 168 ∗
      (if rcCap = 0 then emp else ptsToUninit rcBuf (104 * rcCap) ∗ m.Block rcBuf (104 * rcCap)) ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 16 [.i64 rcBuf] tailPost := by
  iStart as [#hctx [hu0 [hcap [hu1 [hback [hpqr [hu2 [hheap hret]]]]]]]]
  dsimp only [ptsToU64]
  wp_steps; wp_branch hz
  · have hc0 : rcCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hc0; simp only [↓reduceIte]; iClear hback
    iMod (u_reclaim8 _ _) with [hcap] as hr0
    iDestruct (u_merge (m := 28) (n := 8) rfl (by bv_omega)) with [hu0 hr0] as ha1
    iDestruct (u_merge (m := 36) (n := 168) rfl (by bv_omega)) with [ha1 hu1] as hu204
    iApply (td_blk18_ok E ab retPost tailPost pqrBs pa sa); iFrame!
  · have hcnz : rcCap ≠ 0 := by intro h0; subst h0; simp at hz
    simp only [hcnz, ↓reduceIte]
    iDestruct hback as [hbu hblk]
    wp_steps
    have hmul : BitVec.ofNat 64 rcCap * BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 (104 * rcCap) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (BitVec.zeroExtend 64 104#32).toNat = 104 from rfl,
          ofNat64_toNat (by omega), ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmul]
    iDestruct (E.deallocFn rcBuf (104 * rcCap) pa sa) with [#hctx] as #hfree
    td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block rcBuf (104 * rcCap) pa sa m.freeStackNeed)
    iSplitL [hbu hblk hheap]
    · td_call_dsimp freeBlockNoRefundSpec
      iSplitL []; · iPureIntro; exact ⟨rfl, hbnz⟩
      iFrame
    · iClear hfree; td_call_dsimp freeBlockNoRefundSpec
      iIntros hheap
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_17
      iMod (u_reclaim8 _ _) with [hcap] as hr0
      iDestruct (u_merge (m := 28) (n := 8) rfl (by bv_omega)) with [hu0 hr0] as ha1
      iDestruct (u_merge (m := 36) (n := 168) rfl (by bv_omega)) with [ha1 hu1] as hu204
      iApply (td_blk18_ok E ab retPost tailPost pqrBs pa sa); iFrame!

theorem td_blk15_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (rcCap : Nat) (rcBuf : BitVec 64) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hrc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hbnz : rcBuf ≠ 0#64)
    (chs : List ProtoChainData) (doneN : Nat) (hsum : doneN + chs.length ≤ rcCap)
    (hcnz : chs ≠ []) (hcap_nz : rcCap ≠ 0) :
    (ctx ∗ ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToUninit (ab 0 + 36#64) 168 ∗
      ptsToUninit rcBuf (104 * doneN) ∗
      ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * doneN)) .full chs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (doneN + chs.length))) (104 * (rcCap - (doneN + chs.length))) ∗
      m.Block rcBuf (104 * rcCap) ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 15
      [.i64 (rcBuf + BitVec.ofNat 64 (104 * doneN)), .i64 (BitVec.ofNat 64 chs.length), .i64 rcBuf] tailPost := by
  induction chs generalizing doneN with
  | nil => exact absurd rfl hcnz
  | cons ch rest ih =>
    simp only [List.length_cons, ProtoChainSliceOwn] at hsum ⊢
    iStart as [#hctx [hu0 [hcap [hu1 [hdone [[hch hrest] [hrem [hblk [hpqr [hu2 [hheap hret]]]]]]]]]]]
    wp_steps
    iDestruct (E.dropChainFn (rcBuf + BitVec.ofNat 64 (104 * doneN)) ch pa sa) with [#hctx] as #hdrop
    td_call 27, 1, 0, (dropGlueChainSpec m.Heap m.Block (rcBuf + BitVec.ofNat 64 (104 * doneN)) ch pa sa m.freeStackNeed)
    iSplitL [hch hheap]
    · td_call_dsimp dropGlueChainSpec
      iSplitL []; · iPureIntro; rfl
      iFrame
    · iClear hdrop; td_call_dsimp dropGlueChainSpec
      iIntros [hchu hheap]
      wp_steps
      iDestruct (u_merge (m := 104 * doneN) (n := 104) (k := 104 * (doneN + 1)) (by omega) rfl) with [hdone hchu] as hdone'
      have hsub : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      wp_branch hne
      · cases rest with
        | nil => simp at hne
        | cons ch2 rest2 =>
          rw [hsub, show 104 * doneN + 104 = 104 * (doneN + 1) by omega]
          have hsum' : doneN + 1 + (ch2 :: rest2).length = doneN + ((ch2 :: rest2).length + 1) := by simp; omega
          rw [← hsum']
          iApply (ih (doneN + 1) (by simp at hsum ⊢; omega) (by simp))
          iFrame!
      · have hnil : rest = [] := by
          have h1 : BitVec.ofNat 64 (rest.length + 1) = 1#64 := by simpa [bne_eq_false_iff_eq] using hne
          have hlen1 := congrArg BitVec.toNat h1
          simp only [BitVec.toNat_ofNat] at hlen1
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.zero_add]; iClear hrest
        iDestruct (u_merge (m := 104 * (doneN + 1)) (n := 104 * (rcCap - (doneN + 1)))
          (k := 104 * rcCap) (by omega) rfl) with [hdone' hrem] as hfull
        iApply (td_blk16_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz)
        simp only [hcap_nz, ↓reduceIte]; iFrame!

theorem td_blk13_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr w0 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        MacFailSpeOwn m.Block sretPtr) ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 104 ∗
      ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗
      m.Heap pa sa ∗
      ((MacFailSpeOwn m.Block sretPtr ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 13 [.i64 sretPtr, .i64 w0] tailPost := by
  let b0 := tail40.take 16; let b1 := (tail40.drop 16).take 8; let b2 := tail40.drop 24
  have hb0 : b0.length = 16 := by simp [b0, ht40]
  have hb1 : b1.length = 8 := by simp [b1, ht40]
  have hb2 : b2.length = 16 := by simp [b2, ht40]
  have hsplit : tail40 = b0 ++ b1 ++ b2 := by
    dsimp only [b0, b1, b2]
    rw [List.append_assoc, show tail40.drop 24 = (tail40.drop 16).drop 8 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  have ht_sp : ptsTo (ab 0 + 332#64) .full tail40 =
      (ptsTo (ab 0 + 332#64) .full b0 ∗ ptsTo (ab 0 + 348#64) .full (leBytes64 (word64OfBytesLE b1 0)) ∗
        ptsTo (ab 0 + 356#64) .full b2) := by
    rw [leBytes64_word64_exact hb1]
    conv_lhs => rw [hsplit]
    rw [← ptsTo_join_step (q := ab 0 + 356#64) (by simp [hb0, hb1]) (by simp [hb0, hb1, hb2]),
        ← ptsTo_join_step (q := ab 0 + 348#64) (by rw [hb0]; bv_omega) (by simp [hb0, hb1])]
    sep_perm
  have hsret_t40 : ((ptsTo (sretPtr + 8#64) .full b0 ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE b1 0))) ∗
      ptsTo (sretPtr + 32#64) .full b2) = ptsTo (sretPtr + 8#64) .full tail40 := by
    rw [leBytes64_word64_exact hb1, hsplit]
    rw [ptsTo_join_step (by rw [hb0]; bv_omega) (by simp [hb0, hb1]),
        ptsTo_join_step (by simp [hb0, hb1]) (by simp [hb0, hb1, hb2])]
  iStart as [#hctx [hsret [hwand [hu0 [hrcs [hu52 [hpqr [hu228 [ht40p [hu372 [hheap hret]]]]]]]]]]]
  dsimp only [VecProtoChainOwn]
  iDestruct hrcs as ⟨%rcCap, %rcBuf, [%hp [hcap [hbuf [hlen hback]]]]⟩
  rcases hp with ⟨_, hrc_le, hrc63, h104, hbnz, _, _⟩
  rw [ht_sp]; iDestruct ht40p as [hb0p [hb1p hb2p]]
  dsimp only [ptsToU64]
  iDestruct (u_split4 (q := sretPtr + 8#64) (r := sretPtr + 24#64) (s := sretPtr + 32#64)
    (a := 8) (b := 16) (c := 8) (d := 16) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hsret] as [hs0 [hs1 [hs2 hs3]]]
  iDestruct (u_split4 (q := ab 0 + 292#64) (r := ab 0 + 308#64) (s := ab 0 + 316#64)
    (a := 64) (b := 16) (c := 8) (d := 16) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu228] as [hu228a [hu292 [hu308 hu316]]]
  rw [show ab 0 + 28#64 + 8#64 = ab 0 + 36#64 by bv_omega,
      show ab 0 + 28#64 + 16#64 = ab 0 + 44#64 by bv_omega]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 36#64) (ab 0 + 44#64)
    (bs1 := leBytes64 rcBuf) (bs2 := leBytes64 (BitVec.ofNat 64 chs.length))
    rfl (by bv_omega) (by simp [leBytes64]) (by simp [leBytes64]))
  iSplitL [hbuf]; · iExact hbuf
  iSplitL [hlen]; · iExact hlen
  iIntros [hbuf hlen]
  wp_steps
  rw [leBytes128_word128_exact hb0, leBytes128_word128_exact hb2]
  iCombine hs1 hs2 hs3 as hsTail
  rw [hsret_t40]
  iCombine hs0 hsTail as hsErrIn
  iApplyWand hwand hsErrIn as herr
  iMod (u_reclaim8 _ _) with [hbuf] as hrbuf
  iMod (u_reclaim8 _ _) with [hlen] as hrlen
  iDestruct (u_merge (m := 8) (n := 8) rfl (by bv_omega)) with [hrbuf hrlen] as hu36_16
  iDestruct (u_merge (m := 16) (n := 152) rfl (by bv_omega)) with [hu36_16 hu52] as hu36
  iMod (ptsTo_reclaim_len 16 hb0) with [hu292] as hr292
  iMod (u_reclaim8 _ _) with [hu308] as hr308
  iMod (ptsTo_reclaim_len 16 hb0) with [hb0p] as hrb0
  iMod (u_reclaim8 _ _) with [hb1p] as hrb1
  iMod (ptsTo_reclaim_len 16 hb2) with [hb2p] as hrb2
  iDestruct (u_merge (m := 64) (n := 16) rfl (by bv_omega)) with [hu228a hr292] as hm1
  iDestruct (u_merge (m := 80) (n := 8) rfl (by bv_omega)) with [hm1 hr308] as hm2
  iDestruct (u_merge (m := 88) (n := 16) rfl (by bv_omega)) with [hm2 hu316] as hm3
  iDestruct (u_merge (m := 104) (n := 16) rfl (by bv_omega)) with [hm3 hrb0] as hm4
  iDestruct (u_merge (m := 120) (n := 8) rfl (by bv_omega)) with [hm4 hrb1] as hm5
  iDestruct (u_merge (m := 128) (n := 16) rfl (by bv_omega)) with [hm5 hrb2] as hm6
  iDestruct (u_merge (m := 144) (n := 1008) rfl (by bv_omega)) with [hm6 hu372] as hu228All
  wp_branch hlen0
  · have hnil : chs = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hlen0))
    subst hnil; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    iApply (td_blk16_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz)
    iSplitL []; · iExact #hctx
    iSplitL [hu0]; · iExact hu0
    iSplitL [hcap]; · dsimp only [ptsToU64]; iExact hcap
    iSplitL [hu36]; · iExact hu36
    iSplitL [hback]; · by_cases h0 : rcCap = 0 <;> simp [h0] <;> iExact hback
    iSplitL [hpqr]; · iExact hpqr
    iSplitL [hu228All]; · iExact hu228All
    iSplitL [hheap]; · iExact hheap
    iIntros [hh hall]; iApply hret; iFrame
  · have hcnz : chs ≠ [] := by intro h0; subst h0; simp at hlen0
    have hcap_nz : rcCap ≠ 0 := by
      cases chs with
      | nil => exact absurd rfl hcnz
      | cons _ _ => simp at hrc_le; omega
    simp only [hcap_nz, ↓reduceIte]
    iDestruct hback as [hsl [hrem hblk]]
    wp_steps
    td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_14
    have h0 : rcBuf + BitVec.ofNat 64 (104 * 0) = rcBuf := by
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have h0u : ptsToUninit rcBuf (104 * 0) = emp := by rw [Nat.mul_zero]; exact AtomSep.ptsToUninit_zero rcBuf
    have hloop := td_blk15_loop_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz
      chs 0 (by omega) hcnz hcap_nz
    rw [h0, h0u, Nat.zero_add] at hloop
    iApply (hloop)
    iSplitL []; · iExact #hctx
    iSplitL [hu0]; · iExact hu0
    iSplitL [hcap]; · dsimp only [ptsToU64]; iExact hcap
    iSplitL [hu36]; · iExact hu36
    iSplitL []; · iFrame
    iSplitL [hsl]; · iExact hsl
    iSplitL [hrem]; · iExact hrem
    iSplitL [hblk]; · iExact hblk
    iSplitL [hpqr]; · iExact hpqr
    iSplitL [hu228All]; · iExact hu228All
    iSplitL [hheap]; · iExact hheap
    iIntros [hh hall]; iApply hret; iFrame

theorem td_blk63_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr w0 bufPtr : BitVec 64) (bufCap : Nat) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) (hbuf_nz : bufPtr ≠ 0#64) :
    (ctx ∗ ptsToUninit bufPtr bufCap ∗ m.Block bufPtr bufCap ∗
      ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        MacFailSpeOwn m.Block sretPtr) ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 104 ∗
      ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗
      m.Heap pa sa ∗
      ((MacFailSpeOwn m.Block sretPtr ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 63
      [.i64 bufPtr, .i64 (BitVec.ofNat 64 bufCap), .i64 sretPtr, .i64 w0] tailPost := by
  iStart as [#hctx [hbu [hblk [hsret [hwand [hu0 [hrcs [hu52 [hpqr [hu228 [ht40p [hu372 [hheap hret]]]]]]]]]]]]]
  wp_steps
  iDestruct (E.deallocFn bufPtr bufCap pa sa) with [#hctx] as #hfree
  td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block bufPtr bufCap pa sa m.freeStackNeed)
  iSplitL [hbu hblk hheap]
  · td_call_dsimp freeBlockNoRefundSpec
    iSplitL []; · iPureIntro; exact ⟨rfl, hbuf_nz⟩
    iFrame
  · iClear hfree; td_call_dsimp freeBlockNoRefundSpec
    iIntros hheap
    wp_steps
    td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_63
    iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40); iFrame!

theorem td_blk58_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr w0 bufPtr : BitVec 64) (bufCap : Nat) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) (hbuf_nz : bufPtr ≠ 0#64) :
    (ctx ∗ ptsToUninit bufPtr bufCap ∗ m.Block bufPtr bufCap ∗
      ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        MacFailSpeOwn m.Block sretPtr) ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full bufPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 104 ∗
      ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗
      m.Heap pa sa ∗
      ((MacFailSpeOwn m.Block sretPtr ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 58
      [.i64 (BitVec.ofNat 64 bufCap), .i64 sretPtr, .i64 w0] tailPost := by
  iStart as [#hctx [hbu [hblk [hsret [hwand [hu0 [hptr [hu20 [hrcs [hu52 [hpqr [hu228 [ht40p [hu372 [hheap hret]]]]]]]]]]]]]]]
  dsimp only [ptsToU64]
  wp_steps
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_58
  iMod (u_reclaim8 _ _) with [hptr] as hr12
  iDestruct (u_merge (m := 12) (n := 8) rfl (by bv_omega)) with [hu0 hr12] as hm1
  iDestruct (u_merge (m := 20) (n := 8) rfl (by bv_omega)) with [hm1 hu20] as hu28
  iApply (td_blk63_ok E ab retPost tailPost sretPtr w0 bufPtr bufCap tail40 chs pqrBs pa sa ht40 hbuf_nz); iFrame!

theorem td_spqr_err_finish {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (sretPtr spqrPtr w0 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (spqrState t40 : List (BitVec 8)) (spqrCap paE saE : Nat)
    (ht40 : t40.length = 40) (hspqr_le : spqrState.length ≤ spqrCap)
    (hspqr_nz : spqrPtr ≠ 0#64) (_hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full t40) -∗
        MacFailSpeOwn m.Block sretPtr) ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 40 ∗ ptsTo (ab 0 + 332#64) .full t40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗
      m.Heap paE saE ∗
      ((MacFailSpeOwn m.Block sretPtr ∗ m.Heap paE saE ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    if spqrCap = 0 then
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 13 [.i64 sretPtr, .i64 w0] tailPost
    else
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 58
        [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr, .i64 w0] tailPost := by
  iStart as [#hctx [hsret [hwand [hu0 [hspP [hu20 [hrs2 [hpqr [hlik [hrik [hu292 [ht40p [hu372 [hspBack [hheap hret]]]]]]]]]]]]]]]
  by_cases hsz : spqrCap = 0
  · simp only [hsz, ↓reduceIte]
    iCombine hrs2 hpqr hlik hrik as htrP
    iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs [hu52 [hpqr hu228_64]]]
    iCombine hu228_64 hu292 as hu228_104
    iDestruct (u_merge_l (ab 0), 228, [64, 40]) with [hu228_104] as hu228_104
    iMod (ptsToU64_to_uninit (ab 0 + 12#64) spqrPtr) with [hspP] as hr12
    iCombine hu0 hr12 hu20 as hu0_28
    iDestruct (u_merge_l0 (ab 0), 12, [8, 8]) with [hu0_28] as hu0_28
    iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 t40 (rs2.receiverChains.map .ofReceiverChain) tr.pqrState paE saE ht40)
    iFrame
  · simp only [hsz, ↓reduceIte]
    iCombine hrs2 hpqr hlik hrik as htrP
    iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs [hu52 [hpqr hu228_64]]]
    iCombine hu228_64 hu292 as hu228_104
    iDestruct (u_merge_l (ab 0), 228, [64, 40]) with [hu228_104] as hu228_104
    iDestruct hspBack as [hspBs [hspUn hspBlk]]
    iCombine hspBs hspUn as hspAll
    iMod (reclaim_vec_backing hspqr_le) with [hspAll] as hspUnAll
    iApply (td_blk58_ok E ab retPost tailPost sretPtr w0 spqrPtr spqrCap t40
      (rs2.receiverChains.map .ofReceiverChain) tr.pqrState paE saE ht40 hspqr_nz)
    iFrame

/-! ## 5. Stage 1 & 2a (Straight-Line Path to `blk 45`) -/

theorem td_blk6_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqS dqR : Dfrac) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 344 ∗
      RemoteIkResultOwn m.Block (ab 0 + 372#64) .full (.ok (some remoteIk)) ∗
      ptsToUninit (ab 0 + 428#64) 824 ∗
      IdentityKeyAt (ab 0 + 1252#64) .full localIk ∗
      ptsToUninit (ab 0 + 1284#64) 96 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = isSameAccountBool localIk recipientName remoteIk senderName⌝ -∗
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) -∗
        VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 8
          [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 6
      [.i64 receiverPtr, .i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 msgType32] tailPost := by
  iStart as [#hctx [hu0 [hsender [hu28 [hrem [hu428 [hlik [hu1284 [hsAddr [hrAddr hk8]]]]]]]]]]
  iDestruct (hide_hyp) with [hk8] as ⟨%K8, [%hK8 hk8]⟩
  dsimp only [RemoteIkResultOwn]
  iDestruct hrem as ⟨%pad22, [%hp22 [ht0 [ht1 [hrik hpad22]]]]⟩
  rcases hp22 with ⟨_, h22⟩
  dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU8]
  iDestruct hrik as [%_hrikB hrikP]
  let rb := remoteIk.publicKey.bytes.toList
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  let r0 := rb.take 4; let r1 := (rb.drop 4).take 2; let r2 := (rb.drop 6).take 8
  let r3 := (rb.drop 14).take 8; let r4 := rb.getD 22 0#8; let r5 := (rb.drop 23).take 8
  let r6 := rb.getD 31 0#8
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  have hsp32 : ptsTo (ab 0 + 372#64 + 2#64) .full remoteIk.publicKey.bytes.toList ⊢
      (ptsTo (ab 0 + 374#64) .full r0 ∗ ptsTo (ab 0 + 378#64) .full r1 ∗
        ptsTo (ab 0 + 380#64) .full r2 ∗ ptsTo (ab 0 + 388#64) .full r3 ∗
        ptsTo (ab 0 + 396#64) .full [r4] ∗ ptsTo (ab 0 + 397#64) .full r5 ∗
        ptsTo (ab 0 + 405#64) .full [r6]) := Entails.of_eq (by
    rw [ab_add (ab 0) (a := 372) (b := 2) (c := 374), show remoteIk.publicKey.bytes.toList = rb from rfl]
    rw [ptsTo_split2 (bs := rb) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := rb.drop 4) (n := 2) (by simp [hrb32]) (by simp [hrb32]),
        ptsTo_split2 (bs := (rb.drop 4).drop 2) (n := 8) (by simp [hrb32]) (by simp [hrb32]),
        ptsTo_split2 (bs := ((rb.drop 4).drop 2).drop 8) (n := 8) (by simp [hrb32]) (by simp [hrb32]),
        ptsTo_split2 (bs := (((rb.drop 4).drop 2).drop 8).drop 8) (n := 1) (by simp [hrb32]) (by simp [hrb32]),
        ptsTo_split2 (bs := ((((rb.drop 4).drop 2).drop 8).drop 8).drop 1) (n := 8) (by simp [hrb32]) (by simp [hrb32])]
    have hb22 : (rb.drop 22).take 1 = [r4] := list_take1_drop rb 22 0#8 (by omega)
    have hb31 : rb.drop 31 = [r6] := by
      rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
      exact list_take1_drop rb 31 0#8 (by omega)
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb22, hb31]; rfl)
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 1) (c := 373)) with [ht1] as ht1
  iDestruct (hsp32) with [hrikP] as [hr0p [hr1p [hr2p [hr3p [hr4p [hr5p hr6p]]]]]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 34) (c := 406)) with [hpad22] as hpad22
  iDestruct (u_split_ab (m := 296) (n := 48) (off2 := 324)) with [hu28] as [hu28a hu324r]
  iDestruct (u_split_ab (m := 8) (n := 40) (off2 := 332)) with [hu324r] as [hu324 hu332r]
  iDestruct (u_split_ab (m := 1) (n := 39) (off2 := 333)) with [hu332r] as [hu332 hu333]
  iDestruct (u_split_ab (m := 520) (n := 304) (off2 := 948)) with [hu428] as [hu428a hu948r]
  iDestruct (u_split_ab (m := 4) (n := 300) (off2 := 952)) with [hu948r] as [hu948 hu952r]
  iDestruct (u_split_ab (m := 2) (n := 298) (off2 := 954)) with [hu952r] as [hu952 hu954]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 380#64) (ab 0 + 388#64) (bs1 := r2) (bs2 := r3) rfl (by bv_omega) hr2 hr3)
  iFrame [hr2p hr3p]
  iIntros [hr2p hr3p]
  wp_steps; wp_branch hbit
  · exfalso; revert hbit; decide
  · iMod (u_reclaim1 _ _) with [ht0] as hm372
    iMod (u_reclaim1 _ _) with [ht1] as hm373
    iMod (ptsTo_reclaim_len 4 hr0) with [hr0p] as hm374
    iMod (ptsTo_reclaim_len 2 hr1) with [hr1p] as hm378
    iMod (ptsTo_reclaim_len 8 hr2) with [hr2p] as hm380
    iMod (ptsTo_reclaim_len 8 hr3) with [hr3p] as hm388
    iMod (u_reclaim1 _ _) with [hr4p] as hm396
    iMod (ptsTo_reclaim_len 8 hr5) with [hr5p] as hm397
    iMod (u_reclaim1 _ _) with [hr6p] as hm405
    iMod (ptsTo_reclaim_len 22 h22) with [hpad22] as hm406
    iDestruct (u_merge_ab (k := 2)) with [hm372 hm373] as ha1
    iDestruct (u_merge_ab (k := 6)) with [ha1 hm374] as ha2
    iDestruct (u_merge_ab (k := 8)) with [ha2 hm378] as ha3
    iDestruct (u_merge_ab (k := 16)) with [ha3 hm380] as ha4
    iDestruct (u_merge_ab (k := 24)) with [ha4 hm388] as ha5
    iDestruct (u_merge_ab (k := 25)) with [ha5 hm396] as ha6
    iDestruct (u_merge_ab (k := 33)) with [ha6 hm397] as ha7
    iDestruct (u_merge_ab (k := 34)) with [ha7 hm405] as ha8
    iDestruct (u_merge_ab (k := 56)) with [ha8 hm406] as hu372All
    iDestruct (u_split_ab (m := 8) (n := 48) (off2 := 380)) with [hu372All] as [hu372a hu380r]
    iDestruct (u_split_ab (m := 1) (n := 47) (off2 := 381)) with [hu380r] as [hu380 hu381]
    iDestruct (u_split_ab (m := 4) (n := 292) (off2 := 32)) with [hu28a] as [hu28_4 hu32r]
    iDestruct (u_split_ab (m := 2) (n := 290) (off2 := 34)) with [hu32r] as [hu32 hu34r]
    iDestruct (u_split_ab (m := 1) (n := 289) (off2 := 35)) with [hu34r] as [hu34 hu35r]
    iDestruct (u_split_ab (m := 8) (n := 281) (off2 := 43)) with [hu35r] as [hu35_8 hu43r]
    iDestruct (u_split_ab (m := 8) (n := 273) (off2 := 51)) with [hu43r] as [hu43 hu51r]
    iDestruct (u_split_ab (m := 8) (n := 265) (off2 := 59)) with [hu51r] as [hu51 hu59r]
    iDestruct (u_split_ab (m := 1) (n := 264) (off2 := 60)) with [hu59r] as [hu59_1 hu60]
    dsimp only [ptsToU64]
    wp_steps
    have h372_resplit :
        (ptsTo (ab 0 + 372#64) .full (leBytes64 (word64OfBytesLE r2 0)) ∗
          ptsTo (ab 0 + 380#64) .full [(word64OfBytesLE r3 0).truncate 8]) =
        (ptsTo (ab 0 + 372#64) .full [r2.getD 0 0#8] ∗
          ptsTo (ab 0 + 373#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0))) := by
      rw [leBytes64_word64_exact hr2, word64_trunc8 hr3, leBytes64_word64_exact (by simp [hr2])]
      have hr2_eq : r2 = [r2.getD 0 0#8] ++ r2.drop 1 := by
        conv_lhs => rw [← List.take_append_drop 1 r2]
        congr 1; simpa using list_take1_drop r2 0 0#8 (by omega)
      rw [ptsTo_join_step (by rw [hr2]; bv_omega) (by simp [hr2]),
          show r2 ++ [r3.getD 0 0#8] = [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) by
            rw [← List.append_assoc, ← hr2_eq],
          ptsTo_append (by simp [hr2])]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    iCombine hu372a hu380 as h372_9
    iDestruct (Entails.of_eq h372_resplit) with [h372_9] as [h372_1 h373_8]
    wp_steps
    have hpack_rik :
        ((((((ptsTo (ab 0 + 28#64) .full (leBytes32 (word32OfBytesLE r0 0)) ∗
          ptsTo (ab 0 + 32#64) .full (leBytes16 ((BitVec.zeroExtend 32 ((BitVec.zeroExtend 32 (word16OfBytesLE r1 0)).truncate 16)).truncate 16))) ∗
          ptsTo (ab 0 + 34#64) .full [(word64OfBytesLE r2 0).truncate 8]) ∗
          ptsTo (ab 0 + 35#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3[0]?.getD 0#8]) 0))) ∗
          ptsTo (ab 0 + 43#64) .full (leBytes64 (BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 r4) ++ word64OfBytesLE r3 0) >>> 8)))) ∗
          ptsTo (ab 0 + 51#64) .full (leBytes64 (word64OfBytesLE r5 0))) ∗
          ptsTo (ab 0 + 59#64) .full [r6]) ⊢
        IdentityKeyAt (ab 0 + 28#64) .full remoteIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt]
      rw [trunc16_zext32, trunc16_zext32, word64_trunc8 hr2, extr64_8_bytes hr3, leBytes32_word32_exact hr0, leBytes16_word16_exact hr1,
          leBytes64_word64_exact (by simp [hr2]), leBytes64_word64_exact (by simp [hr3]),
          leBytes64_word64_exact hr5]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 32) (by omega)) ?_
      have hcat : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb := by
        have hr2c : [r2.getD 0 0#8] ++ r2.drop 1 = r2 := by
          conv_rhs => rw [← List.take_append_drop 1 r2]
          congr 1; simpa using (list_take1_drop r2 0 0#8 (by omega)).symm
        have hr3c : [r3.getD 0 0#8] ++ r3.drop 1 = r3 := by
          conv_rhs => rw [← List.take_append_drop 1 r3]
          congr 1; simpa using (list_take1_drop r3 0 0#8 (by omega)).symm
        have hb22 : [r4] = (rb.drop 22).take 1 := (list_take1_drop rb 22 0#8 (by omega)).symm
        have hb31 : [r6] = rb.drop 31 := by
          rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
          exact (list_take1_drop rb 31 0#8 (by omega)).symm
        have heq1 : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] =
            r0 ++ (r1 ++ (r2 ++ (r3 ++ ([r4] ++ (r5 ++ [r6]))))) := by
          simp only [List.append_assoc]; rw [← List.append_assoc [r2.getD 0 0#8], hr2c,
            ← List.append_assoc [r3.getD 0 0#8], hr3c]
        rw [heq1, hb22, hb31]; dsimp only [r0, r1, r2, r3, r5]
        rw [show rb.drop 31 = (rb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 23 = (rb.drop 22).drop 1 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 22 = (rb.drop 14).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 14 = (rb.drop 6).drop 8 by simp [List.drop_drop], List.take_append_drop,
            show rb.drop 6 = (rb.drop 4).drop 2 by simp [List.drop_drop], List.take_append_drop,
            List.take_append_drop]
      have hcat' : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3[0]?.getD 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb := hcat
      rw [ptsTo_join_step (by rw [hr0]; bv_omega) (by simp [hr0, hr1]),
          ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1]),
          ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1, hr2]),
          ptsTo_join_step (by simp [hr0, hr1, hr2]) (by simp [hr0, hr1, hr2, hr3]),
          ptsTo_join_step (by simp [hr0, hr1, hr2, hr3]) (by simp [hr0, hr1, hr2, hr3, hr5]),
          ptsTo_join_step (by simp [hr0, hr1, hr2, hr3, hr5]) (by simp [hr0, hr1, hr2, hr3, hr5]), hcat']
      exact Entails.rfl
    iCombine hu28_4 hu32 hu34 hu35_8 hu43 hu51 hu59_1 as hrikParts
    iDestruct (hpack_rik) with [hrikParts] as hrikAt28
    iCombine hu0 hsender hu60 hu324 hu332 hu333 h372_1 h373_8 hu381 hu428a hu948 hu952 hu954 hu1284 hk8 as hFrm6
    iDestruct (hide_hyp) with [hFrm6] as ⟨%F6, [%hF6 hFrm6]⟩
    iDestruct (E.sameAccountFn (ab 0 + 1252#64) receiverPtr (ab 0 + 28#64) senderPtr
        .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32) with [#hctx] as #hsa
    td_call 4, 4, 1, (identityKeyIsSameAccountSpec m.Block (ab 0 + 1252#64) receiverPtr (ab 0 + 28#64) senderPtr
      .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32)
    iSplitL [hlik hrAddr hrikAt28 hsAddr]
    · td_call_dsimp identityKeyIsSameAccountSpec
      iSplit; · exact ⟨rfl, rfl, rfl, rfl⟩
      iSplitL [hlik]; · dsimp only [IdentityKeyAt, PublicKeyAt]; iExact hlik
      iFrame
    · iClear hsa; td_call_dsimp identityKeyIsSameAccountSpec
      iIntros %resW [%hresW [hlik [hrAddr [hrikAt28 hsAddr]]]]
      change resW = _ at hresW
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_7
      iDestruct (hF6) with [hFrm6] as [[[[[[[[[[[[[[hu0 hsender] hu60] hu324] hu332] hu333] h372_1] h373_8] hu381] hu428a] hu948] hu952] hu954] hu1284] hk8]
      dsimp only [IdentityKeyAt, PublicKeyAt]
      iDestruct hlik as [%_h1 hlikP]
      iDestruct hrikAt28 as [%_h2 hrikP]
      iMod (ptsTo_reclaim_len 32 remoteIk.publicKey.bytes.toList_length) with [hrikP] as hr28
      iMod (u_reclaim8 _ _) with [hu324] as hr324
      iMod (u_reclaim1 _ _) with [hu332] as hr332
      iMod (u_reclaim1 _ _) with [h372_1] as hr372
      iMod (u_reclaim8 _ _) with [h373_8] as hr373
      iMod (u_reclaim4 _ _) with [hu948] as hr948
      iMod (u_reclaim2 _ _) with [hu952] as hr952
      iMod (ptsTo_reclaim_len 32 localIk.publicKey.bytes.toList_length) with [hlikP] as hr1252
      iDestruct (u_merge_ab (k := 296)) with [hr28 hu60] as hm1
      iDestruct (u_merge_ab (k := 304)) with [hm1 hr324] as hm2
      iDestruct (u_merge_ab (k := 305)) with [hm2 hr332] as hm3
      iDestruct (u_merge_ab (k := 344)) with [hm3 hu333] as hm4
      iDestruct (u_merge_ab (k := 345)) with [hm4 hr372] as hm5
      iDestruct (u_merge_ab (k := 353)) with [hm5 hr373] as hm6
      iDestruct (u_merge_ab (k := 400)) with [hm6 hu381] as hm7
      iDestruct (u_merge_ab (k := 920)) with [hm7 hu428a] as hm8
      iDestruct (u_merge_ab (k := 924)) with [hm8 hr948] as hm9
      iDestruct (u_merge_ab (k := 926)) with [hm9 hr952] as hm10
      iDestruct (u_merge_ab (k := 1224)) with [hm10 hu954] as hm11
      iDestruct (u_merge_ab (k := 1256)) with [hm11 hr1252] as hm12
      iDestruct (u_merge_ab (k := 1352)) with [hm12 hu1284] as hu28All
      have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
          isSameAccountBool localIk recipientName remoteIk senderName := by
        rw [zext64_trunc32, hresW]
        cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
      iDestruct (hK8) with [hk8] as hk8
      iSpecialize hk8 with (BitVec.zeroExtend 64 (resW.truncate 32))
      iApply hk8
      iSplitL []; · iPureIntro; exact hres_bool
      iFrame

theorem td_blk0_to_8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63)
    (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hloc_ok : ∃ lik, decodeIdentityKey sd.localIdentityPublic = .ok lik)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrem_ok : ∃ rik, decodeIdentityKey sd.remoteIdentityPublic = .ok rik) :
    (ctx ∗ ptsToUninit (ab 0) 1380 ∗
      SessionStructureOwn m.Block statePtr .full sd ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName⌝ -∗
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352 ∗
          SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) -∗
        VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 8
          [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
           .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)), .i64 receiverPtr,
           .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32))] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType] tailPost := by
  iStart as [#hctx [huAll [hstate [hsAddr [hrAddr hk8]]]]]
  iDestruct (u_split4 (q := ab 0 + 20#64) (r := ab 0 + 28#64) (s := ab 0 + 372#64)
    (a := 20) (b := 8) (c := 344) (d := 1008) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [huAll] as [hu0 [hu20 [hu28 hu372]]]
  iDestruct (u_split (q := ab 0 + 428#64) (m := 56) (n := 952) rfl (by bv_omega)) with [hu372] as [hu372_56 hu428]
  wp_steps
  iDestruct (E.localIkFn (ab 0 + 372#64) statePtr .full sd) with [#hctx] as #hlikFn
  td_call_sret 9, 1, 0, (sessionStateLocalIkSpec m.Block (ab 0 + 372#64) statePtr .full sd pops.callStack)
  iSplitL [hu372_56 hstate]
  · td_call_dsimp sessionStateLocalIkSpec
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 56) (by omega), hlik_len⟩
    iFrame
  · iClear hlikFn; td_call_dsimp sessionStateLocalIkSpec
    iIntros [hlikRes hstate]
    cases hlik : decodeIdentityKey sd.localIdentityPublic with
    | error err =>
      rcases hloc_ok with ⟨_, hl⟩; rw [hlik] at hl; cases hl
    | ok localIk =>
      dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt, ptsToU8]
      iDestruct hlikRes as ⟨%pad23, [%hp23 [htag [[%_hlikB hlikP] hpad23]]]⟩
      rcases hp23 with ⟨_, h23⟩
      wp_steps; wp_branch heq
      · exfalso; revert heq; decide
      · let lb := localIk.publicKey.bytes.toList
        have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
        let l0 := lb.take 4; let l1 := (lb.drop 4).take 3; let l2 := (lb.drop 7).take 8
        let l3 := (lb.drop 15).take 8; let l4 := (lb.drop 23).take 8; let l5 := lb.getD 31 0#8
        have hl0 : l0.length = 4 := by simp [l0, hlb32]
        have hl1 : l1.length = 3 := by simp [l1, hlb32]
        have hl2 : l2.length = 8 := by simp [l2, hlb32]
        have hl3 : l3.length = 8 := by simp [l3, hlb32]
        have hl4 : l4.length = 8 := by simp [l4, hlb32]
        have hsp_l : ptsTo (ab 0 + 373#64) .full lb =
            (ptsTo (ab 0 + 373#64) .full l0 ∗
              ptsTo (ab 0 + 377#64) .full l1 ∗
              ptsTo (ab 0 + 380#64) .full l2 ∗
              ptsTo (ab 0 + 388#64) .full l3 ∗
              ptsTo (ab 0 + 396#64) .full l4 ∗
              ptsTo (ab 0 + 404#64) .full [l5]) := by
          rw [ptsTo_split2 (bs := lb) (n := 4) (by omega) (by omega),
              ptsTo_split2 (bs := lb.drop 4) (n := 3) (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_split2 (bs := (lb.drop 4).drop 3) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_split2 (bs := ((lb.drop 4).drop 3).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_split2 (bs := (((lb.drop 4).drop 3).drop 8).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32])]
          have hb31 : lb.drop 31 = [l5] := by
            rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
            exact list_take1_drop lb 31 0#8 (by omega)
          simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb31]; rfl
        rw [show BitVec.ofNat 64 (372 + 1) = 373#64 from rfl,
            show BitVec.ofNat 64 (372 + 33) = 405#64 from rfl,
            show localIk.publicKey.bytes.toList = lb from rfl, hsp_l]
        iDestruct hlikP as [hl0p [hl1p [hl2p [hl3p [hl4p hl5p]]]]]
        iDestruct (u_split4 (q := ab 0 + 1076#64) (r := ab 0 + 1084#64) (s := ab 0 + 1085#64)
          (a := 648) (b := 8) (c := 1) (d := 295) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu428] as [hu428a [hu1076 [hu1084 hu1085]]]
        iDestruct (u_split4 (q := ab 0 + 1252#64) (r := ab 0 + 1256#64) (s := ab 0 + 1259#64)
          (a := 167) (b := 4) (c := 3) (d := 121) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu1085] as [hu1085a [hu1252 [hu1256 hu1259]]]
        iDestruct (u_split4 (q := ab 0 + 1267#64) (r := ab 0 + 1275#64) (s := ab 0 + 1283#64)
          (a := 8) (b := 8) (c := 8) (d := 97) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu1259] as [hu1259_8 [hu1267 [hu1275 hu1283]]]
        iDestruct (u_split (q := ab 0 + 1284#64) (m := 1) (n := 96) rfl (by bv_omega)) with [hu1283] as [hu1283_1 hu1284]
        wp_steps
        -- Re-split A373 (l0, 4B) + A377 (l1, 3B) into A373 (lb.take 3, 3B) + A376 ((lb.drop 3).take 4, 4B)
        have h373_re : (ptsTo (ab 0 + 373#64) .full l0 ∗ ptsTo (ab 0 + 377#64) .full l1) =
            (ptsTo (ab 0 + 373#64) .full (lb.take 3) ∗
              ptsTo (ab 0 + 376#64) .full ((lb.drop 3).take 4)) := by
          rw [ptsTo_join_step (by rw [hl0]; bv_omega) (by simp [hl0, hl1]),
              show l0 ++ l1 = lb.take 3 ++ (lb.drop 3).take 4 by
                dsimp only [l0, l1]
                have h7 : lb.take 7 = lb.take 4 ++ (lb.drop 4).take 3 := by
                  rw [← List.take_append_drop 4 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
                have h7' : lb.take 7 = lb.take 3 ++ (lb.drop 3).take 4 := by
                  rw [← List.take_append_drop 3 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
                rw [← h7, h7'],
              ptsTo_append (by simp [hlb32])]
          simp [hlb32]
        iCombine hl0p hl1p as h373_7
        rw [h373_re]; iDestruct h373_7 as [h373_3 h376_4]
        wp_steps
        iApply (td_loadPair64 .full (ab 0 + 388#64) (ab 0 + 396#64) (bs1 := l3) (bs2 := l4)
          rfl (by bv_omega) hl3 hl4)
        iFrame [hl3p hl4p]
        iIntros [hl3p hl4p]
        wp_steps
        -- Overlapping store at ab 0 + 1255#64 (4B): normalize 1380 - 128 = 1252, step store at 1252, then split 4B -> 3B + 1B
        rw [show BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64 from rfl]
        wp_steps
        have h1252_sp : ptsTo (ab 0 + 1252#64) .full (leBytes32 (word32OfBytesLE l0 0)) =
            (ptsTo (ab 0 + 1252#64) .full (lb.take 3) ∗ ptsTo (ab 0 + 1255#64) .full (l0.drop 3)) := by
          rw [leBytes32_word32_exact hl0, ptsTo_split2 (bs := l0) (n := 3) (by omega) (by omega),
              show l0.take 3 = lb.take 3 by simp [l0, List.take_take]]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [h1252_sp]
        iDestruct hu1252 as [h1252_3 h1255_1]
        have hl0d : (l0.drop 3).length = 1 := by simp [hl0]
        iMod (ptsTo_reclaim_len 1 hl0d) with [h1255_1] as hr1255_1
        iDestruct (u_merge_ab (k := 4)) with [hr1255_1 hu1256] as hu1255_4
        wp_steps
        rw [show BitVec.ofNat 64 (1380 + 18446744073709551519) = 1283#64 from rfl]
        wp_steps
        -- Reclaim 372..428 (56B) & 428..1252 (824B) and pack IdentityKeyAt (ab 0 + 1252#64)
        have hlb_t3 : (lb.take 3).length = 3 := by simp [hlb32]
        have hlb_m4 : ((lb.drop 3).take 4).length = 4 := by simp [hlb32]
        iMod (u_reclaim1 _ _) with [htag] as hr372
        iMod (ptsTo_reclaim_len 3 hlb_t3) with [h373_3] as hr373
        iMod (ptsTo_reclaim_len 4 hlb_m4) with [h376_4] as hr376
        iMod (ptsTo_reclaim_len 8 hl2) with [hl2p] as hr380
        iMod (ptsTo_reclaim_len 8 hl3) with [hl3p] as hr388
        iMod (ptsTo_reclaim_len 8 hl4) with [hl4p] as hr396
        iMod (u_reclaim1 _ _) with [hl5p] as hr404
        iMod (ptsTo_reclaim_len 23 h23) with [hpad23] as hr405
        iDestruct (u_merge_ab (k := 4)) with [hr372 hr373] as ha1
        iDestruct (u_merge_ab (k := 8)) with [ha1 hr376] as ha2
        iDestruct (u_merge_ab (k := 16)) with [ha2 hr380] as ha3
        iDestruct (u_merge_ab (k := 24)) with [ha3 hr388] as ha4
        iDestruct (u_merge_ab (k := 32)) with [ha4 hr396] as ha5
        iDestruct (u_merge_ab (k := 33)) with [ha5 hr404] as ha6
        iDestruct (u_merge_ab (k := 56)) with [ha6 hr405] as hu372_56
        iMod (u_reclaim8 _ _) with [hu1076] as hr1076
        iMod (u_reclaim1 _ _) with [hu1084] as hr1084
        iDestruct (u_merge_ab (k := 656)) with [hu428a hr1076] as hb1
        iDestruct (u_merge_ab (k := 657)) with [hb1 hr1084] as hb2
        iDestruct (u_merge_ab (k := 824)) with [hb2 hu1085a] as hu428_824
        have hpack_lik :
            (((((ptsTo (ab 0 + 1252#64) .full (lb.take 3) ∗
              ptsTo (ab 0 + 1255#64) .full (leBytes32 (word32OfBytesLE ((lb.drop 3).take 4) 0))) ∗
              ptsTo (ab 0 + 1259#64) .full (leBytes64 (word64OfBytesLE l2 0))) ∗
              ptsTo (ab 0 + 1267#64) .full (leBytes64 (word64OfBytesLE l3 0))) ∗
              ptsTo (ab 0 + 1275#64) .full (leBytes64 (word64OfBytesLE l4 0))) ∗
              ptsTo (ab 0 + 1283#64) .full [l5]) ⊢
            IdentityKeyAt (ab 0 + 1252#64) .full localIk := by
          dsimp only [IdentityKeyAt, PublicKeyAt]
          rw [leBytes32_word32_exact (by simp [hlb32]), leBytes64_word64_exact hl2,
              leBytes64_word64_exact hl3, leBytes64_word64_exact hl4]
          refine pure_sepConj_intro_left (ab0_off_bound hab (off := 1252) (len := 32) (by omega)) ?_
          have hb31 : [l5] = lb.drop 31 := by
            rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
            exact (list_take1_drop lb 31 0#8 (by omega)).symm
          have hcat : lb.take 3 ++ (lb.drop 3).take 4 ++ l2 ++ l3 ++ l4 ++ [l5] = lb := by
            rw [hb31]; dsimp only [l2, l3, l4]
            simp only [List.append_assoc]
            rw [show lb.drop 31 = (lb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
                show lb.drop 23 = (lb.drop 15).drop 8 by simp [List.drop_drop], List.take_append_drop,
                show lb.drop 15 = (lb.drop 7).drop 8 by simp [List.drop_drop], List.take_append_drop,
                show lb.drop 7 = (lb.drop 3).drop 4 by simp [List.drop_drop], List.take_append_drop,
                List.take_append_drop]
          rw [ptsTo_join_step (by simp [hlb32]) (by simp [hlb32]),
              ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl2]),
              ptsTo_join_step (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3]),
              ptsTo_join_step (by simp [hlb32, hl2, hl3]) (by simp [hlb32, hl2, hl3, hl4]),
              ptsTo_join_step (by simp [hlb32, hl2, hl3, hl4]) (by simp [hlb32, hl2, hl3, hl4]), hcat]
          exact Entails.rfl
        rw [show BitVec.ofNat 64 (1252 + 3) = 1255#64 from rfl,
            show BitVec.ofNat 64 (1252 + 7) = 1259#64 from rfl,
            show BitVec.ofNat 64 (1252 + 15) = 1267#64 from rfl,
            show BitVec.ofNat 64 (1252 + 23) = 1275#64 from rfl]
        iCombine h1252_3 hu1255_4 hu1259_8 hu1267 hu1275 hu1283_1 as hlikParts
        iDestruct (hpack_lik) with [hlikParts] as hlikAt1252
        iDestruct (E.remoteIkFn (ab 0 + 372#64) statePtr .full sd) with [#hctx] as #hrikFn
        td_call_sret 10, 1, 0, (sessionStateRemoteIkSpec m.Block (ab 0 + 372#64) statePtr .full sd pops.callStack)
        iSplitL [hu372_56 hstate]
        · td_call_dsimp sessionStateRemoteIkSpec
          iSplitL []; · iPureIntro; exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
            ab0_off_bound hab (off := 372) (len := 56) (by omega), hrik_len⟩
          iFrame
        · iClear hrikFn; td_call_dsimp sessionStateRemoteIkSpec
          iIntros [hremRes hstate]
          cases hrem : (if sd.remoteIdentityPublic.isEmpty then Except.ok none
                else (decodeIdentityKey sd.remoteIdentityPublic).map some) with
          | error err =>
            rcases hrem_ok with ⟨_, hr⟩; simp [hrem_ne, hr, Except.map] at hrem
          | ok optRemote =>
            cases optRemote with
            | none =>
              rcases hrem_ok with ⟨_, hr⟩; simp [hrem_ne, hr, Except.map] at hrem
            | some rik =>
              have heval_eq : evalIsSelfSend sd recipientName senderName =
                  isSameAccountBool localIk recipientName rik senderName := by
                unfold evalIsSelfSend; rw [hlik]; dsimp only
                by_cases hemp : sd.remoteIdentityPublic.isEmpty = true
                · simp [hemp] at hrem
                · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
                  cases hd : decodeIdentityKey sd.remoteIdentityPublic with
                  | error _ => simp [hd, Except.map] at hrem
                  | ok r => simp [hd, Except.map] at hrem; subst hrem; rfl
              dsimp only [RemoteIkResultOwn]
              iDestruct hremRes as ⟨%pad22, [%hp22 [ht0 [ht1 [hrik hpad22]]]]⟩
              rcases hp22 with ⟨hb56, h22⟩
              dsimp only [ptsToU8]
              wp_steps; wp_branch hne
              · iApply (td_blk6_some_ok E ab retPost tailPost hab statePtr sretPtr smPtr
                  (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
                  (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr dqS dqR localIk rik
                  senderName senderDev32 recipientName recipientDev32)
                iSplitL []; · iExact #hctx
                iSplitL [hu0]; · iExact hu0
                iSplitL [hu20]; · dsimp only [ptsToU64]; iExact hu20
                iSplitL [hu28]; · iExact hu28
                iSplitL [ht0 ht1 hrik hpad22]
                · dsimp only [RemoteIkResultOwn, ptsToU8]
                  iExists pad22; iSplitL []; · iPureIntro; exact ⟨hb56, h22⟩
                  rw [show ab 0 + 372#64 + 1#64 = ab 0 + BitVec.ofNat 64 (372 + 1) by bv_omega,
                      show ab 0 + 372#64 + 2#64 = ab 0 + BitVec.ofNat 64 (372 + 2) by bv_omega,
                      show ab 0 + 372#64 + 34#64 = ab 0 + BitVec.ofNat 64 (372 + 34) by bv_omega]
                  iFrame
                iSplitL [hu428_824]; · iExact hu428_824
                iSplitL [hlikAt1252]; · iExact hlikAt1252
                iSplitL [hu1284]; · iExact hu1284
                iSplitL [hsAddr]; · iExact hsAddr
                iSplitL [hrAddr]; · iExact hrAddr
                iIntros %sw %hsw [hu0 [hsender [hu28All [hsAddr hrAddr]]]]
                iSpecialize hk8 with sw
                iApply hk8
                iSplitL []; · iPureIntro; rw [heval_eq]; exact hsw
                iFrame
              · exfalso; revert hne; decide

theorem td_blk30_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (sretPtr statePtr smPtr msgType32 ckMid4 receiverPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (sm : SignalMessage) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (_hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hcc1_ok : ∃ p, pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok p) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 1088 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜(pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
          ⌜pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
            OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
            ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
            ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
            ptsToUninit (ab 0 + 200#64) 4 ∗
            RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
            ptsToUninit (ab 0 + 292#64) 80 ∗
            CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
            ptsToUninit (ab 0 + 444#64) 936 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa1 sa1) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 45
            [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 30
      [.i64 smPtr, .i64 msgType32, .i64 ckMid4, .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [hsmPk [hheap hk]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K30, [%hK30 hk]⟩
  iDestruct (unfold_tr_someSc_ab0 m.Block (ab 0) tr oldSc hsc) with [htr] as
    ⟨%pad, [%hpad [hrcs [htag [hpk [hsk0 [hsk1 [hck [hrk0 [hrk1 [hmfj [hpc [hpad [hpqr [hlik hrik]]]]]]]]]]]]]]⟩
  wp_steps; wp_branch hne
  · exfalso; revert hne; decide
  · let skBs := oldSc.ratchetKey.privateKey.bytes.toList
    let rkBs := keyToBytes32 tr.ratchet.rootKey
    have hsk32 : skBs.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
    have hrk32 : rkBs.length = 32 := by simp [rkBs, keyToBytes32]
    have hsk_t : (skBs.take 16).length = 16 := by simp [hsk32]
    have hsk_d : (skBs.drop 16).length = 16 := by simp [hsk32]
    have hrk_t : (rkBs.take 16).length = 16 := by simp [hrk32]
    have hrk_d : (rkBs.drop 16).length = 16 := by simp [hrk32]
    iDestruct (u_split_ab (m := 80) (n := 1008) (off2 := 372)) with [hu292] as [hu292a hu372r]
    iDestruct (u_split_ab (m := 72) (n := 936) (off2 := 444)) with [hu372r] as [hu372_72 hu444r]
    iDestruct (u_split_ab (m := 440) (n := 496) (off2 := 884)) with [hu444r] as [hu444_440 hu884r]
    iDestruct (u_split_ab (m := 16) (n := 480) (off2 := 900)) with [hu884r] as [hu884 hu900r]
    iDestruct (u_split_ab (m := 16) (n := 464) (off2 := 916)) with [hu900r] as [hu900 hu916r]
    iDestruct (u_split_ab (m := 16) (n := 448) (off2 := 932)) with [hu916r] as [hu916 hu932r]
    iDestruct (u_split_ab (m := 16) (n := 432) (off2 := 948)) with [hu932r] as [hu932 hu948]
    wp_steps
    iApply (td_storePairQ_split (ab 0 + 884#64) (ab 0 + 900#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]) (ab_add (ab 0) (a := 884) (b := 16) (c := 900)).symm)
    iFrame [hu884 hu900]
    iIntros [hu884 hu900]
    wp_steps
    iApply (td_storePairQ_split (ab 0 + 916#64) (ab 0 + 932#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]) (ab_add (ab 0) (a := 916) (b := 16) (c := 932)).symm)
    iFrame [hu916 hu932]
    iIntros [hu916 hu932]
    wp_steps
    have h884_join : (ptsTo (ab 0 + 884#64) .full (leBytes128 (word128OfBytesLE (skBs.take 16) 0)) ∗
        ptsTo (ab 0 + 900#64) .full (leBytes128 (word128OfBytesLE (skBs.drop 16) 0))) ⊢
        PrivateKeyAt (ab 0 + 884#64) .full oldSc.ratchetKey.privateKey := by
      dsimp only [PrivateKeyAt]
      rw [leBytes128_word128_exact hsk_t, leBytes128_word128_exact hsk_d,
          ptsTo_join_step (by rw [hsk_t]; bv_omega) (by omega), List.take_append_drop]
      exact pure_sepConj_intro_left (ab0_off_bound hab (off := 884) (len := 32) (by omega)) Entails.rfl
    have h916_join : (ptsTo (ab 0 + 916#64) .full (leBytes128 (word128OfBytesLE (rkBs.take 16) 0)) ∗
        ptsTo (ab 0 + 932#64) .full (leBytes128 (word128OfBytesLE (rkBs.drop 16) 0))) ⊢
        ptsTo (ab 0 + 916#64) .full rkBs := by
      rw [leBytes128_word128_exact hrk_t, leBytes128_word128_exact hrk_d,
          ptsTo_join_step (by rw [hrk_t]; bv_omega) (by omega), List.take_append_drop]
      exact Entails.rfl
    iCombine hu884 hu900 as h884_32
    iCombine hu916 hu932 as h916_32
    iDestruct (h884_join) with [h884_32] as h884_priv
    iDestruct (h916_join) with [h916_32] as h916_32
    iCombine hsret hu0 hrecv hcnt hu16 hsender hrcs htag hpk hsk0 hsk1 hck hrk0 hrk1 hmfj hpc hpad hpqr hlik hrik hu292a hu444_440 hu948 hk as hFrm30
    iDestruct (E.createChainFn (ab 0 + 372#64) (ab 0 + 916#64) (smPtr + 0x38#64) (ab 0 + 884#64)
      .full dqSm .full rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey pa sa) with [#hctx] as #hccFn
    td_call_sret 12, 3, 0, (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval
      (ab 0 + 372#64) (ab 0 + 916#64) (smPtr + 0x38#64) (ab 0 + 884#64)
      .full dqSm .full rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey pa sa
      pops.callPhys pops.callSlots pops.callStack)
    iSplitL [hu372_72 h916_32 hsmPk h884_priv hheap]
    · td_call_dsimp rootKeyCreateChainSpec
      iSplitL []
      · iPureIntro
        exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 916) (by omega), hrk32,
          ab0_off_bound hab (off := 916) (len := 32) (by omega),
          by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
          ab0_off_bound hab (off := 372) (len := 72) (by omega), hpa, hsa⟩
      iFrame
    · iClear hccFn; td_call_dsimp rootKeyCreateChainSpec
      iIntros ⟨%pa1, %sa1, [%hpa1s [hccRes [h916_32 [hsmPk [h884_priv hheap]]]]]⟩
      rcases hpa1s with ⟨hpa1, hsa1⟩
      iDestruct hFrm30 as [[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hrecv] hcnt] hu16] hsender] hrcs] htag] hpk] hsk0] hsk1] hck] hrk0] hrk1] hmfj] hpc] hpad] hpqr] hlik] hrik] hu292a] hu444_440] hu948] hk]
      dsimp only [PrivateKeyAt]
      iDestruct h884_priv as [%_h884b h884_32]
      iMod (ptsTo_reclaim_len 32 hsk32) with [h884_32] as hr884
      iMod (ptsTo_reclaim_len 32 hrk32) with [h916_32] as hr916
      iDestruct (u_merge_ab (k := 472)) with [hu444_440 hr884] as hm1
      iDestruct (u_merge_ab (k := 504)) with [hm1 hr916] as hm2
      iDestruct (u_merge_ab (k := 936)) with [hm2 hu948] as hu444_936
      cases hcc : pops.createChainEval rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey with
      | ok pair =>
        rcases pair with ⟨rk1, recvCk⟩
        dsimp only [CreateChainResultOwn, ptsToU32]
        iDestruct hccRes as [%hccP [hcct [hcrk hcck]]]
        wp_steps; wp_branch hbit
        · have hrepack_osc :
              ((((ptsTo (ab 0 + 52#64) .full (leBytes32 1#32) ∗
                PublicKeyAt (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey) ∗
                ptsTo (ab 0 + 88#64) .full (skBs.take 16)) ∗
                ptsTo (ab 0 + 104#64) .full (skBs.drop 16)) ∗
                ChainKeyAt (ab 0 + 120#64) .full oldSc.chainKey) ⊢
              OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) := by
            dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
            rw [ab_add (ab 0) (a := 52) (b := 4) (c := 56), ab_add (ab 0) (a := 56) (b := 32) (c := 88),
                ab_add (ab 0) (a := 52) (b := 68) (c := 120)]
            iStart as [[[[htag hpk] hsk0] hsk1] hck]
            iSplitL []; · iPureIntro; exact ab0_off_bound hab (off := 52) (len := 104) (by omega)
            iSplitL [htag]; · iExact htag
            iSplitR [hck]
            · iSplitL []; · iPureIntro; exact ab0_off_bound hab (off := 56) (len := 64) (by omega)
              iSplitL [hpk]; · iExact hpk
              iSplitL []; · iPureIntro; exact ab0_off_bound hab (off := 88) (len := 32) (by omega)
              iCombine hsk0 hsk1 as hskAll
              rw [ptsTo_join_step (by rw [hsk_t]; bv_omega) (by omega), List.take_append_drop]
              iExact hskAll
            · iExact hck
          have hz32 : (ptsTo (ab 0 + 156#64) .full (leBytes128 0#128) ∗
              ptsTo (ab 0 + 172#64) .full (leBytes128 0#128)) ⊢
              ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) :=
            Entails.of_eq (by rw [ptsTo_join_step (by simp [leBytes128, leBytes64]) (by decide)]; rfl)
          iCombine htag hpk hsk0 hsk1 hck as hoscIn
          iDestruct (hrepack_osc) with [hoscIn] as hosc
          iCombine hrk0 hrk1 as hz32p
          iDestruct (hz32) with [hz32p] as hz32p
          iMod (ptsTo_reclaim_len 4 hpad) with [hpad] as hu200
          iDestruct (Entails.trans hK30 sepAnd_snd) with [hk] as hk45
          iSpecialize hk45 with rk1
          iSpecialize hk45 with recvCk
          iSpecialize hk45 with pa1
          iSpecialize hk45 with sa1
          have hrepack_cc :
              ((ptsTo (ab 0 + 372#64) .full (leBytes32 0#32) ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (372 + 4)) .full rk1) ∗
                ChainKeyAt (ab 0 + BitVec.ofNat 64 (372 + 36)) .full recvCk) ⊢
              CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) := by
            dsimp only [CreateChainResultOwn, ptsToU32]
            rw [ab_add (ab 0) (a := 372) (b := 4) (c := 376), ab_add (ab 0) (a := 372) (b := 36) (c := 408),
                show BitVec.ofNat 64 (372 + 4) = 376#64 from rfl,
                show BitVec.ofNat 64 (372 + 36) = 408#64 from rfl]
            iStart as [[ht [hrk]] hck]
            iSplit; · exact hccP
            iFrame
          iCombine hcct hcrk hcck as hccIn
          iDestruct (hrepack_cc) with [hccIn] as hccOut
          iApply hk45
          iSplit; · exact ⟨hcc, hpa1, hsa1⟩
          dsimp only [ptsToU32, ptsToU64]
          iFrame
        · exfalso; revert hbit; decide
      | error err =>
        rcases hcc1_ok with ⟨_, hok⟩; rw [hcc] at hok; cases hok


theorem td_blk22_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (receiverPtr smPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (tail36 : List (BitVec 8)) (pa sa : Nat)
    (ht36 : tail36.length = 36) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hsc_ok : ∃ oldSc p, tr.ratchet.senderChain = some oldSc ∧
      pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok p) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
      ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsToU32 (ab 0 + 372#64) .full 0#32 ∗
      ptsTo (ab 0 + 376#64) .full tail36 ∗
      ptsToUninit (ab 0 + 412#64) 968 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜(tr.ratchet.senderChain = none ∨
            ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
              (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none) ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
          ⌜tr.ratchet.senderChain = some oldSc ∧
            pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
            OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
            ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
            ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
            ptsToUninit (ab 0 + 200#64) 4 ∗
            RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
            ptsToUninit (ab 0 + 292#64) 80 ∗
            CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
            ptsToUninit (ab 0 + 444#64) 936 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa1 sa1) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 45
            [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 22
      [.i64 receiverPtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 smPtr, .i64 msgType32,
       .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hu0_12 [hu12 [hu16 [hsender [htr [hu292 [htag [htail36 [hu412_968 [hsmPk [hheap hk]]]]]]]]]]]]]
  dsimp only [ptsToU32]
  iDestruct (u_split_ab0 (m := 4) (n := 8)) with [hu0_12] as [hu0_4 hu4_8]
  iDestruct (u_split_ab (m := 456) (n := 512) (off2 := 868)) with [hu412_968] as [hu412a hu868r]
  iDestruct (u_split_ab (m := 16) (n := 496) (off2 := 884)) with [hu868r] as [hu868 hu884]
  let t0 := tail36.take 4; let t1 := (tail36.drop 4).take 8
  let t2 := (tail36.drop 12).take 4; let t3 := (tail36.drop 16).take 4
  let t4 := tail36.drop 20
  have ht0 : t0.length = 4 := by simp [t0, ht36]
  have ht1 : t1.length = 8 := by simp [t1, ht36]
  have ht2 : t2.length = 4 := by simp [t2, ht36]
  have ht3 : t3.length = 4 := by simp [t3, ht36]
  have ht4 : t4.length = 16 := by simp [t4, ht36]
  have hsp36 : ptsTo (ab 0 + 376#64) .full tail36 =
      (ptsTo (ab 0 + 376#64) .full t0 ∗ ptsTo (ab 0 + 380#64) .full t1 ∗
        ptsTo (ab 0 + 388#64) .full t2 ∗ ptsTo (ab 0 + 392#64) .full t3 ∗
        ptsTo (ab 0 + 396#64) .full t4) := by
    rw [ptsTo_split2 (bs := tail36) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := tail36.drop 4) (n := 8) (by simp [ht36]) (by simp [ht36]),
        ptsTo_split2 (bs := (tail36.drop 4).drop 8) (n := 4) (by simp [ht36]) (by simp [ht36]),
        ptsTo_split2 (bs := ((tail36.drop 4).drop 8).drop 4) (n := 4) (by simp [ht36]) (by simp [ht36])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; rfl
  rw [hsp36]
  iDestruct htail36 as [ht0p [ht1p [ht2p [ht3p ht4p]]]]
  wp_steps; wp_branch hne1
  · iMod (u_reclaim4 _ _) with [htag] as hr372
    iMod (ptsTo_reclaim_len 4 ht0) with [ht0p] as hr376
    iMod (ptsTo_reclaim_len 8 ht1) with [ht1p] as hr380
    iMod (ptsTo_reclaim_len 4 ht2) with [ht2p] as hr388
    iMod (ptsTo_reclaim_len 4 ht3) with [ht3p] as hr392
    iMod (ptsTo_reclaim_len 16 ht4) with [ht4p] as hr396
    iMod (u_reclaim16 _ _) with [hu868] as hr868
    iDestruct (u_merge_ab (k := 84)) with [hu292 hr372] as ha1
    iDestruct (u_merge_ab (k := 88)) with [ha1 hr376] as ha2
    iDestruct (u_merge_ab (k := 96)) with [ha2 hr380] as ha3
    iDestruct (u_merge_ab (k := 100)) with [ha3 hr388] as ha4
    iDestruct (u_merge_ab (k := 104)) with [ha4 hr392] as ha5
    iDestruct (u_merge_ab (k := 120)) with [ha5 hr396] as ha6
    iDestruct (u_merge_ab (k := 576)) with [ha6 hu412a] as ha7
    iDestruct (u_merge_ab (k := 592)) with [ha7 hr868] as ha8
    iDestruct (u_merge_ab (k := 1088)) with [ha8 hu884] as hu292_1088
    cases hsc : tr.ratchet.senderChain with
    | none =>
      rcases hsc_ok with ⟨_, _, hsc', _⟩; rw [hsc] at hsc'; cases hsc'
    | some oldSc =>
      iApply (td_blk30_some_ok E ab retPost tailPost hab sretPtr statePtr smPtr msgType32
        (BitVec.zeroExtend 64 (word32OfBytesLE t3 0)) receiverPtr senderPtr dqSm tr oldSc sm pa sa
        hsc hsret48 hpa hsa (by rcases hsc_ok with ⟨os, p, hos, hp⟩; rw [hsc] at hos; injection hos with hos; subst hos; exact ⟨p, hp⟩))
      iSplitL []; · iExact #hctx
      iSplitL [hsret]; · iExact hsret
      iSplitL [hu0_4]; · iExact hu0_4
      iSplitL [hu4_8]; · dsimp only [ptsToU64]; iExact hu4_8
      iSplitL [hu12]; · dsimp only [ptsToU32]; iExact hu12
      iSplitL [hu16]; · iExact hu16
      iSplitL [hsender]; · iExact hsender
      iSplitL [htr]; · iExact htr
      iSplitL [hu292_1088]; · iExact hu292_1088
      iSplitL [hsmPk]; · iExact hsmPk
      iSplitL [hheap]; · iExact hheap
      iSplit
      · iIntros %pa' %sa' %h30 [hpoll [hsmPk [hheap hall]]]
        iDestruct (sepAnd_fst) with [hk] as hret_err
        iSpecialize hret_err with pa'
        iSpecialize hret_err with sa'
        iApply hret_err
        iSplitL []; · iPureIntro; exact ⟨Or.inr ⟨oldSc, rfl, h30.1⟩, h30.2.1, h30.2.2⟩
        iFrame
      · iIntros %rk1 %recvCk %pa1 %sa1 %hcc hpre45
        iDestruct (sepAnd_snd) with [hk] as hk45
        iSpecialize hk45 with oldSc
        iSpecialize hk45 with rk1
        iSpecialize hk45 with recvCk
        iSpecialize hk45 with pa1
        iSpecialize hk45 with sa1
        iApply hk45
        iSplitL []; · iPureIntro; exact ⟨rfl, hcc.1, hcc.2.1, hcc.2.2⟩
        dsimp only [ptsToU32]; iExact hpre45
  · exfalso; revert hne1; decide

theorem td_blk9_part1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64)
    (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (b3 b12 b13 b14 b15 : List (BitVec 8))
    (h3 : b3.length = 16) (h12 : b12.length = 16) (h13 : b13.length = 16)
    (h14 : b14.length = 16) (h15 : b15.length = 16)
    {K : List VDec.IR.Val → SepProp} :
    (ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗
      ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 228#64) 16 ∗
      ptsToUninit (ab 0 + 244#64) 16 ∗ ptsToUninit (ab 0 + 260#64) 16 ∗
      ptsTo (ab 0 + 428#64) .full b3 ∗ ptsTo (ab 0 + 572#64) .full b12 ∗
      ptsTo (ab 0 + 588#64) .full b13 ∗ ptsTo (ab 0 + 604#64) .full b14 ∗
      ptsTo (ab 0 + 620#64) .full b15 ∗
      ((ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗
        ptsTo (ab 0 + 28#64) .full (leBytes64 w0) ∗
        ptsTo (ab 0 + 228#64) .full (leBytes128 (word128OfBytesLE b12 0)) ∗
        ptsTo (ab 0 + 244#64) .full (leBytes128 (word128OfBytesLE b13 0)) ∗
        ptsTo (ab 0 + 260#64) .full (leBytes128 (word128OfBytesLE b14 0)) ∗
        ptsTo (ab 0 + 428#64) .full b3 ∗ ptsTo (ab 0 + 572#64) .full b12 ∗
        ptsTo (ab 0 + 588#64) .full b13 ∗ ptsTo (ab 0 + 604#64) .full b14 ∗
        ptsTo (ab 0 + 620#64) .full b15) -∗
       K (blk9_env1 (ab 0) w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
         (word128OfBytesLE b3 0) (word128OfBytesLE b12 0) (word128OfBytesLE b13 0)
         (word128OfBytesLE b14 0) (word128OfBytesLE b15 0)))) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab blk9_ops_a
      [.i64 statePtr, .i64 sretPtr, .i64 msgType32, .i64 receiverPtr, .i64 sessType32, .i64 smPtr, .i64 w0] K := by
  iStart as [hsender [hd28 [hd228 [hd244 [hd260 [hc3p [hc12p [hc13p [hc14p [hc15p hK]]]]]]]]]]
  iDestruct (hide_hyp) with [hK] as ⟨%K1, [%hK1 hK]⟩
  unfold blk9_ops_a
  wp_steps
  iDestruct (hK1) with [hK] as hK
  iApply hK
  iFrame

theorem td_blk9_part2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64)
    (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (smCnt : BitVec 32)
    (c3 c12 c13 c14 c15 : BitVec 128)
    (b4 b5 b8 b9 b10 b11 : List (BitVec 8))
    (h4 : b4.length = 16) (h5 : b5.length = 16) (h8 : b8.length = 16)
    (h9 : b9.length = 16) (h10 : b10.length = 16) (h11 : b11.length = 16)
    {K : List VDec.IR.Val → SepProp} :
    (ptsToUninit (ab 0 + 164#64) 16 ∗ ptsToUninit (ab 0 + 180#64) 16 ∗
      ptsToUninit (ab 0 + 196#64) 16 ∗ ptsToUninit (ab 0 + 212#64) 16 ∗
      ptsToUninit (ab 0 + 276#64) 16 ∗
      ptsTo (ab 0 + 444#64) .full b4 ∗ ptsTo (ab 0 + 460#64) .full b5 ∗
      ptsTo (ab 0 + 508#64) .full b8 ∗ ptsTo (ab 0 + 524#64) .full b9 ∗
      ptsTo (ab 0 + 540#64) .full b10 ∗ ptsTo (ab 0 + 556#64) .full b11 ∗
      ptsToUninit (ab 0 + 644#64) 8 ∗ ptsTo (smPtr + 0x68#64) dqSm (leBytes32 smCnt) ∗
      ((ptsTo (ab 0 + 164#64) .full (leBytes128 (word128OfBytesLE b8 0)) ∗
        ptsTo (ab 0 + 180#64) .full (leBytes128 (word128OfBytesLE b9 0)) ∗
        ptsTo (ab 0 + 196#64) .full (leBytes128 (word128OfBytesLE b10 0)) ∗
        ptsTo (ab 0 + 212#64) .full (leBytes128 (word128OfBytesLE b11 0)) ∗
        ptsTo (ab 0 + 276#64) .full (leBytes128 c15) ∗
        ptsTo (ab 0 + 444#64) .full b4 ∗ ptsTo (ab 0 + 460#64) .full b5 ∗
        ptsTo (ab 0 + 508#64) .full b8 ∗ ptsTo (ab 0 + 524#64) .full b9 ∗
        ptsTo (ab 0 + 540#64) .full b10 ∗ ptsTo (ab 0 + 556#64) .full b11 ∗
        ptsTo (ab 0 + 644#64) .full (leBytes64 senderPtr) ∗
        ptsTo (smPtr + 0x68#64) dqSm (leBytes32 smCnt)) -∗
       K (blk9_env2 (ab 0) w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
         c3 (word128OfBytesLE b4 0) (word128OfBytesLE b5 0)
         (word128OfBytesLE b8 0) (word128OfBytesLE b9 0) (word128OfBytesLE b10 0) (word128OfBytesLE b11 0)
         c12 c13 c14 c15 smCnt))) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab blk9_ops_b
      (blk9_env1 (ab 0) w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
        c3 c12 c13 c14 c15) K := by
  iStart as [hd164 [hd180 [hd196 [hd212 [hd276 [hc4p [hc5p [hc8p [hc9p [hc10p [hc11p [hu644 [hsmCnt hK]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hK] as ⟨%K2, [%hK2 hK]⟩
  unfold blk9_ops_b
  wp_steps
  iDestruct (hK2) with [hK] as hK
  dsimp only [blk9_env2, List.cons_append, List.nil_append]
  iApply hK
  iFrame

theorem td_blk9_part3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (tr256 : List (BitVec 8))
    (sm : SignalMessage) (pa sa : Nat)
    (htr256 : tr256.length = 256) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hfind_none : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc_ok : ∃ oldSc p, tr.ratchet.senderChain = some oldSc ∧
      pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok p) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗
      ptsTo (ab 0 + 28#64) .full (leBytes64 w0) ∗
      ptsToUninit (ab 0 + 36#64) 16 ∗ ptsToUninit (ab 0 + 52#64) 16 ∗
      ptsToUninit (ab 0 + 68#64) 16 ∗ ptsToUninit (ab 0 + 84#64) 16 ∗
      ptsToUninit (ab 0 + 100#64) 16 ∗ ptsToUninit (ab 0 + 116#64) 16 ∗
      ptsToUninit (ab 0 + 132#64) 16 ∗ ptsToUninit (ab 0 + 148#64) 16 ∗
      ptsTo (ab 0 + 164#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 128).take 16) 0)) ∗
      ptsTo (ab 0 + 180#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 144).take 16) 0)) ∗
      ptsTo (ab 0 + 196#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 160).take 16) 0)) ∗
      ptsTo (ab 0 + 212#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 176).take 16) 0)) ∗
      ptsTo (ab 0 + 228#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 192).take 16) 0)) ∗
      ptsTo (ab 0 + 244#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 208).take 16) 0)) ∗
      ptsTo (ab 0 + 260#64) .full (leBytes128 (word128OfBytesLE ((tr256.drop 224).take 16) 0)) ∗
      ptsTo (ab 0 + 276#64) .full (leBytes128 (word128OfBytesLE (tr256.drop 240) 0)) ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 56 ∗
      ptsTo (ab 0 + 428#64) .full ((tr256.drop 48).take 16) ∗
      ptsTo (ab 0 + 444#64) .full ((tr256.drop 64).take 16) ∗
      ptsTo (ab 0 + 460#64) .full ((tr256.drop 80).take 16) ∗
      ptsTo (ab 0 + 476#64) .full ((tr256.drop 96).take 16) ∗
      ptsTo (ab 0 + 492#64) .full ((tr256.drop 112).take 16) ∗
      ptsTo (ab 0 + 508#64) .full ((tr256.drop 128).take 16) ∗
      ptsTo (ab 0 + 524#64) .full ((tr256.drop 144).take 16) ∗
      ptsTo (ab 0 + 540#64) .full ((tr256.drop 160).take 16) ∗
      ptsTo (ab 0 + 556#64) .full ((tr256.drop 176).take 16) ∗
      ptsTo (ab 0 + 572#64) .full ((tr256.drop 192).take 16) ∗
      ptsTo (ab 0 + 588#64) .full ((tr256.drop 208).take 16) ∗
      ptsTo (ab 0 + 604#64) .full ((tr256.drop 224).take 16) ∗
      ptsTo (ab 0 + 620#64) .full (tr256.drop 240) ∗
      ptsToUninit (ab 0 + 636#64) 8 ∗ ptsTo (ab 0 + 644#64) .full (leBytes64 senderPtr) ∗
      ptsToUninit (ab 0 + 652#64) 4 ∗ ptsToUninit (ab 0 + 656#64) 1 ∗ ptsToUninit (ab 0 + 657#64) 595 ∗
      ptsTo (ab 0 + 1252#64) .full (tr256.take 16) ∗
      ptsTo (ab 0 + 1268#64) .full ((tr256.drop 16).take 16) ∗
      ptsTo (ab 0 + 1284#64) .full ((tr256.drop 32).take 16) ∗
      ptsToUninit (ab 0 + 1300#64) 80 ∗
      ((ptsTo (ab 0 + 28#64) .full (leBytes64 w0) ∗ ptsTo (ab 0 + 36#64) .full tr256) -∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr) ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      ptsTo (smPtr + 0x68#64) dqSm (leBytes32 sm.counter) ∗
      m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = none ∨
            ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
             (tr.ratchet.senderChain = none ∨
              ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
                (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none))) ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (ck : ChainKey),
          ⌜(tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck)⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
            ptsToUninit (ab 0 + 292#64) 368 ∗
            ptsTo (ab 0 + 660#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) ∗
            ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
            ptsToUninit (ab 0 + 692#64) 688 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa sa) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
            [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
             .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] tailPost) ∧ₛ
       (∀ₛ (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
          ⌜(tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
            tr.ratchet.senderChain = some oldSc ∧
            pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
            OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
            ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
            ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
            ptsToUninit (ab 0 + 200#64) 4 ∗
            RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
            ptsToUninit (ab 0 + 292#64) 80 ∗
            CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
            ptsToUninit (ab 0 + 444#64) 936 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa1 sa1) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 45
            [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab blk9_ops_c
      (blk9_env2 (ab 0) w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
        (word128OfBytesLE ((tr256.drop 48).take 16) 0) (word128OfBytesLE ((tr256.drop 64).take 16) 0)
        (word128OfBytesLE ((tr256.drop 80).take 16) 0) (word128OfBytesLE ((tr256.drop 128).take 16) 0)
        (word128OfBytesLE ((tr256.drop 144).take 16) 0) (word128OfBytesLE ((tr256.drop 160).take 16) 0)
        (word128OfBytesLE ((tr256.drop 176).take 16) 0) (word128OfBytesLE ((tr256.drop 192).take 16) 0)
        (word128OfBytesLE ((tr256.drop 208).take 16) 0) (word128OfBytesLE ((tr256.drop 224).take 16) 0)
        (word128OfBytesLE (tr256.drop 240) 0) sm.counter)
      (fun env' =>
        VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops)
          (fun b as_ => VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost b as_ tailPost)
          retPost GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.term env'
          cliHandshakeTryDecryptIR.allocas ab tailPost) := by
  iStart as [#hctx [hsret [hu0_12 [hu12 [hu16 [hsender [hd28 [hd36 [hd52 [hd68 [hd84 [hd100 [hd116 [hd132 [hd148 [hd164 [hd180 [hd196 [hd212 [hd228 [hd244 [hd260 [hd276 [hu292 [hu372 [hc3p [hc4p [hc5p [hc6p [hc7p [hc8p [hc9p [hc10p [hc11p [hc12p [hc13p [hc14p [hc15p [hu636a [hu644 [hu652 [hu656 [hu657 [hc0p [hc1p [hc2p [hu1300 [hwandTr [hsmPk [hsmCnt [hheap hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K9, [%hK9 hk]⟩
  have hcl : ∀ k, k + 16 ≤ 256 → ((tr256.drop k).take 16).length = 16 := fun k hk => by simp [htr256]; omega
  have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
  have hc1l := hcl 16 (by decide); have hc2l := hcl 32 (by decide)
  have hc6l := hcl 96 (by decide); have hc7l := hcl 112 (by decide)
  iCombine hsret hu0_12 hu16 hsender hd28 hd164 hd180 hd196 hd212 hd228 hd244 hd260 hd276 hu292 hu372 hc3p hc4p hc5p hc8p hc9p hc10p hc11p hc12p hc13p hc14p hc15p hu636a hu644 hu652 hu657 hu1300 hwandTr hsmPk hsmCnt hheap hk as hSave9
  iDestruct (hide_hyp) with [hSave9] as ⟨%S9, [%hS9 hSave9]⟩
  unfold blk9_ops_c
  dsimp only [blk9_env2, List.cons_append, List.nil_append]
  iApply (td_storePairQ_split (ab 0 + 100#64) (ab 0 + 116#64) (by rfl) (ab_add (ab 0) (a := 100) (b := 16) (c := 116) rfl).symm)
  iFrame [hd100 hd116]
  iIntros [hd100 hd116]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 132#64) (ab 0 + 148#64) (by rfl) (ab_add (ab 0) (a := 132) (b := 16) (c := 148) rfl).symm)
  iFrame [hd132 hd148]
  iIntros [hd132 hd148]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm hc0l hc1l)
  iFrame [hc0p hc1p]
  iIntros [hc0p hc1p]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 36#64) (ab 0 + 52#64) (by rfl) (ab_add (ab 0) (a := 36) (b := 16) (c := 52) rfl).symm)
  iFrame [hd36 hd52]
  iIntros [hd36 hd52]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 68#64) (ab 0 + 84#64) (by rfl) (ab_add (ab 0) (a := 68) (b := 16) (c := 84) rfl).symm)
  iFrame [hd68 hd84]
  iIntros [hd68 hd84]
  wp_steps
  iDestruct (hS9) with [hSave9] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hu0_12] hu16] hsender] hd28] hd164] hd180] hd196] hd212] hd228] hd244] hd260] hd276] hu292] hu372] hc3p] hc4p] hc5p] hc8p] hc9p] hc10p] hc11p] hc12p] hc13p] hc14p] hc15p] hu636a] hu644] hu652] hu657] hu1300] hwandTr] hsmPk] hsmCnt] hheap] hk]
  iCombine hd36 hd52 hd68 hd84 hd100 hd116 hd132 hd148 hd164 hd180 hd196 hd212 hd228 hd244 hd260 hd276 as h256p
  iDestruct (ptsTo_join_256_16L_w128_ab0 (ab 0) tr256 htr256) with [h256p] as h256p
  iCombine hd28 h256p as htrIn
  iApplyWand hwandTr htrIn as htr
  iDestruct (u_split_ab (p := ab 0) (off := 372) (k := 56) (m := 40) (n := 16) (off2 := 412) rfl rfl) with [hu372] as [hu372_40 hu412_16]
  iCombine hu412_16 hc3p hc4p hc5p hc6p hc7p hc8p hc9p hc10p hc11p hc12p hc13p hc14p hc15p hu636a hu644 hu652 hu656 hu657 hc0p hc1p hc2p hu1300 as hscr9
  iMod (reclaim_blk9_scratch (ab 0) tr256 htr256 _ _) with [hscr9] as hu412_968
  dsimp only [TripleRatchetOwn]
  iDestruct htr as [%hb264 [hrs [hpqr [hlik hrik]]]]
  iCombine hsret hu0_12 hu12 hu16 hsender hu292 hu412_968 hpqr hlik hrik hsmCnt hheap hk as hFrm9
  iDestruct (E.findRecvCkFn (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64) .full dqSm
    tr.ratchet sm.senderRatchetKey) with [#hctx] as #hfindFn
  td_call_sret 8, 2, 0, (ratchetFindRecvChainKeySpec m.Block (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64)
    .full dqSm tr.ratchet sm.senderRatchetKey pops.callStack)
  iSplitL [hu372_40 hrs hsmPk]
  · td_call_dsimp ratchetFindRecvChainKeySpec
    iSplit; · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 40) (by omega)⟩
    iFrame
  · iClear hfindFn; td_call_dsimp ratchetFindRecvChainKeySpec
    iIntros [hfindRes [hrs hsmPk]]
    iDestruct hFrm9 as [[[[[[[[[[[[hsret hu0_12] hu12] hu16] hsender] hu292] hu412_968] hpqr] hlik] hrik] hsmCnt] hheap] hk]
    have hrepack_tr : (((RatchetStateOwn m.Block (ab 0 + 28#64) .full tr.ratchet ∗
        RustVecU8Own m.Block (ab 0 + 28#64 + 176#64) .full tr.pqrState) ∗
        IdentityKeyAt (ab 0 + 28#64 + 200#64) .full tr.localIdentityKey) ∗
        IdentityKeyAt (ab 0 + 28#64 + 232#64) .full tr.remoteIdentityKey) ⊢
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr := by
      dsimp only [TripleRatchetOwn]; simp only [sepConj_assoc]; exact pure_sepConj_intro_left hb264 Entails.rfl
    iCombine hrs hpqr hlik hrik as htrParts
    iDestruct (hrepack_tr) with [htrParts] as htr
    cases hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
    | none =>
      rw [hfind_none] at hfind; cases hfind
    | some optCk =>
      cases optCk with
      | none =>
        dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
        iDestruct hfindRes as ⟨%tail36, [%ht36P [htag htail36]]⟩
        rcases ht36P with ⟨_, ht36⟩
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [htail36] as htail36
        wp_steps; wp_branch hne
        · iApply (td_blk22_none_ok E ab retPost tailPost hab receiverPtr smPtr msgType32 sretPtr statePtr
            senderPtr dqSm tr sm tail36 pa sa ht36 hsret48 hpa hsa hsc_ok)
          dsimp only [ptsToU32, ptsToU64]; iFrame
          iSplit
          · iIntros %pa' %sa' %h22 [hpoll [hsmPk [hheap hall]]]
            iDestruct (Entails.trans hK9 sepAnd_fst) with [hk] as hret_err
            iSpecialize hret_err with pa'
            iSpecialize hret_err with sa'
            iApply hret_err
            iSplit; · exact ⟨Or.inr ⟨hfind, h22.1⟩, h22.2.1, h22.2.2⟩
            dsimp only [ptsToU32]; iFrame
          · iIntros %oldSc %rk1 %recvCk %pa1 %sa1 %hcc
              [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc [hu444 [hsmPk hheap]]]]]]]]]]]]]]]]]]]
            iDestruct (Entails.trans hK9 sepAnd3_thd) with [hk] as hk45
            iSpecialize hk45 with oldSc
            iSpecialize hk45 with rk1
            iSpecialize hk45 with recvCk
            iSpecialize hk45 with pa1
            iSpecialize hk45 with sa1
            iApply hk45
            iSplit; · exact ⟨hfind, hcc.1, hcc.2.1, hcc.2.2.1, hcc.2.2.2⟩
            dsimp only [ptsToU32]; iFrame
        · exfalso; revert hne; decide
      | some ck =>
        rw [hfind_none] at hfind; cases hfind


theorem td_blk9_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (tr256 : List (BitVec 8))
    (sm : SignalMessage) (pa sa : Nat)
    (htr256 : tr256.length = 256) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hfind_none : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc_ok : ∃ oldSc p, tr.ratchet.senderChain = some oldSc ∧
      pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok p) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 344 ∗
      ptsToUninit (ab 0 + 372#64) 56 ∗
      ptsTo (ab 0 + 428#64) .full (tr256.drop 48) ∗
      ptsToUninit (ab 0 + 636#64) 616 ∗
      ptsTo (ab 0 + 1252#64) .full (tr256.take 16) ∗
      ptsTo (ab 0 + 1268#64) .full ((tr256.drop 16).take 16) ∗
      ptsTo (ab 0 + 1284#64) .full ((tr256.drop 32).take 16) ∗
      ptsToUninit (ab 0 + 1300#64) 80 ∗
      ((ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + 36#64) .full tr256) -∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr) ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
      m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = none ∨
            ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
             (tr.ratchet.senderChain = none ∨
              ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
                (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none))) ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (ck : ChainKey),
          ⌜(tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck)⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
            ptsToUninit (ab 0 + 292#64) 368 ∗
            ptsTo (ab 0 + 660#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) ∗
            ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
            ptsToUninit (ab 0 + 692#64) 688 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa sa) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
            [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
             .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] tailPost) ∧ₛ
       (∀ₛ (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (pa1 sa1 : Nat),
          ⌜(tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
            tr.ratchet.senderChain = some oldSc ∧
            pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
            OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
            ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
            ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
            ptsToUninit (ab 0 + 200#64) 4 ∗
            RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
            ptsToUninit (ab 0 + 292#64) 80 ∗
            CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
            ptsToUninit (ab 0 + 444#64) 936 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa1 sa1) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 45
            [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 9
      [.i64 w0, .i64 smPtr, .i64 sessType32, .i64 receiverPtr, .i64 msgType32,
       .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hsender [hu28 [hu372 [h428 [hu636 [hc0p [hc1p [hc2p [hu1300 [hwandTr [hsmPk [hsmCnt [hheap hk]]]]]]]]]]]]]]]]
  iDestruct (ptsTo_split_208_16_ab0 (ab 0) tr256 htr256) with [h428] as
    [hc3p [hc4p [hc5p [hc6p [hc7p [hc8p [hc9p [hc10p [hc11p [hc12p [hc13p [hc14p hc15p]]]]]]]]]]]]
  dsimp only [ptsToU64, ptsToU32]
  iDestruct (u_split_ab0 (p := ab 0) (k := 20) (m := 12) (n := 8) rfl) with [hu0] as [hu0_12 hu12r]
  iDestruct (u_split_ab (p := ab 0) (off := 12) (k := 8) (m := 4) (n := 4) (off2 := 16) rfl rfl) with [hu12r] as [hu12 hu16]
  iDestruct (u_split_28_for_blk9 (ab 0)) with [hu28] as
    [hd28 [hd36 [hd52 [hd68 [hd84 [hd100 [hd116 [hd132 [hd148 [hd164 [hd180 [hd196 [hd212 [hd228 [hd244 [hd260 [hd276 hu292]]]]]]]]]]]]]]]]]
  iDestruct (u_split_ab (p := ab 0) (off := 636) (k := 616) (m := 8) (n := 608) (off2 := 644) rfl rfl) with [hu636] as [hu636a hu644r]
  iDestruct (u_split_ab (p := ab 0) (off := 644) (k := 608) (m := 8) (n := 600) (off2 := 652) rfl rfl) with [hu644r] as [hu644 hu652r]
  iDestruct (u_split_ab (p := ab 0) (off := 652) (k := 600) (m := 4) (n := 596) (off2 := 656) rfl rfl) with [hu652r] as [hu652 hu656r]
  iDestruct (u_split_ab (p := ab 0) (off := 656) (k := 596) (m := 1) (n := 595) (off2 := 657) rfl rfl) with [hu656r] as [hu656 hu657]
  have hcl : ∀ k, k + 16 ≤ 256 → ((tr256.drop k).take 16).length = 16 := fun k hk => by simp [htr256]; omega
  wp_block
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (Entails.of_eq (congrArg (fun ops =>
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab ops _ _) blk9_ops_split.symm)) ?_
  iApply (td_wpOps_append blk9_ops_a (blk9_ops_b ++ blk9_ops_c))
  iApply (td_blk9_part1 m pops ab w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
    ((tr256.drop 48).take 16) ((tr256.drop 192).take 16) ((tr256.drop 208).take 16)
    ((tr256.drop 224).take 16) (tr256.drop 240)
    (hcl 48 (by decide)) (hcl 192 (by decide)) (hcl 208 (by decide))
    (hcl 224 (by decide)) (by simp [htr256]))
  iFrame
  iIntros [hsender [hd28 [hd228 [hd244 [hd260 [hc3p [hc12p [hc13p [hc14p hc15p]]]]]]]]]
  iApply (td_wpOps_append blk9_ops_b blk9_ops_c)
  iApply (td_blk9_part2 m pops ab w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
    dqSm sm.counter
    (word128OfBytesLE ((tr256.drop 48).take 16) 0) (word128OfBytesLE ((tr256.drop 192).take 16) 0)
    (word128OfBytesLE ((tr256.drop 208).take 16) 0) (word128OfBytesLE ((tr256.drop 224).take 16) 0)
    (word128OfBytesLE (tr256.drop 240) 0)
    ((tr256.drop 64).take 16) ((tr256.drop 80).take 16) ((tr256.drop 128).take 16)
    ((tr256.drop 144).take 16) ((tr256.drop 160).take 16) ((tr256.drop 176).take 16)
    (hcl 64 (by decide)) (hcl 80 (by decide)) (hcl 128 (by decide))
    (hcl 144 (by decide)) (hcl 160 (by decide)) (hcl 176 (by decide)))
  iFrame
  iIntros [hd164 [hd180 [hd196 [hd212 [hd276 [hc4p [hc5p [hc8p [hc9p [hc10p [hc11p [hu644 hsmCnt]]]]]]]]]]]]
  iApply (td_blk9_part3 E ab retPost tailPost hab w0 smPtr sessType32 receiverPtr msgType32 sretPtr
    statePtr senderPtr dqSm tr tr256 sm pa sa htr256 hsret48 hpa hsa hfind_none hsc_ok)
  dsimp only [ptsToU32]; iFrame

theorem td_blk8_to_24_45_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (statePtr selfW sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (sm : SignalMessage) (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hrc_ex : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (htr_path : ∃ tr oldSc p, pops.trExtract sd selfS = .ok tr ∧
      (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
      tr.ratchet.senderChain = some oldSc ∧
      pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok p) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 1352 ∗
      SessionStructureOwn m.Block statePtr .full sd ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
      m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜((pops.trExtract sd selfS).toOption = none ∨
            ∃ tr, pops.trExtract sd selfS = .ok tr ∧
              ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = none ∨
               ((tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
                (tr.ratchet.senderChain = none ∨
                 ∃ oldSc, tr.ratchet.senderChain = some oldSc ∧
                   (pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey).toOption = none)))) ∧
            pa - 2 * pops.callPhys ≤ pa' ∧ sa - 2 * pops.callSlots ≤ sa'⌝ -∗
          (MacFailSpeOwn m.Block sretPtr ∗
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (pa1 sa1 : Nat),
          ⌜pops.trExtract sd selfS = .ok tr ∧
            (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
            ptsToUninit (ab 0 + 292#64) 368 ∗
            ptsTo (ab 0 + 660#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) ∗
            ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
            ptsToUninit (ab 0 + 692#64) 688 ∗
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa1 sa1) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
            [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
             .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] tailPost) ∧ₛ
       (∀ₛ (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (rk1 : List (BitVec 8))
           (recvCk : ChainKey) (pa2 sa2 : Nat),
          ⌜pops.trExtract sd selfS = .ok tr ∧
            (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
            tr.ratchet.senderChain = some oldSc ∧
            pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
            pa - 2 * pops.callPhys ≤ pa2 ∧ sa - 2 * pops.callSlots ≤ sa2⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
            OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
            ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
            ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
            ptsToUninit (ab 0 + 200#64) 4 ∗
            RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
            IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
            ptsToUninit (ab 0 + 292#64) 80 ∗
            CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
            ptsToUninit (ab 0 + 444#64) 936 ∗
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
            m.Heap pa2 sa2) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 45
            [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 8
      [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
       .i64 sessType32, .i64 receiverPtr, .i64 msgType32] tailPost := by
  iStart as [#hctx [hsret [hu0 [hsender [hu28 [hstate [hsmPk [hsmCnt [hheap hk]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K8b, [%hK8b hk]⟩
  iDestruct (u_split_ab (m := 344) (n := 1008) (off2 := 372)) with [hu28] as [hu28_344 hu372r]
  iDestruct (u_split_ab (m := 264) (n := 744) (off2 := 636)) with [hu372r] as [hu372_264 hu636r]
  iDestruct (u_split_ab (m := 616) (n := 128) (off2 := 1252)) with [hu636r] as [hu636 hu1252r]
  iDestruct (u_split_ab (m := 16) (n := 112) (off2 := 1268)) with [hu1252r] as [hu1252 hu1268r]
  iDestruct (u_split_ab (m := 16) (n := 96) (off2 := 1284)) with [hu1268r] as [hu1268 hu1284r]
  iDestruct (u_split_ab (m := 16) (n := 80) (off2 := 1300)) with [hu1284r] as [hu1284 hu1300]
  wp_steps
  iDestruct (E.trFromFn (ab 0 + 372#64) statePtr sd selfS pa sa hrc_ex) with [#hctx] as #htrFromFn
  td_call_sret 15, 2, 0, (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
    (ab 0 + 372#64) statePtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)
  iSplitL [hu372_264 hstate hheap]
  · td_call_dsimp trFromSessionStateSpec
    iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 264) (by omega), by omega, by omega⟩
    iFrame
  · iClear htrFromFn; td_call_dsimp trFromSessionStateSpec
    iIntros ⟨%pa1, %sa1, [%hpa1s [htrRes [hstate hheap]]]⟩
    rcases hpa1s with ⟨hpa1, hsa1⟩
    cases htr : pops.trExtract sd selfS with
    | error err =>
      rcases htr_path with ⟨_, _, _, htr', _⟩; rw [htr] at htr'; cases htr'
    | ok tr =>
      dsimp only [TripleRatchetResultOwn]
      iDestruct (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 372#64) (ab 0 + 28#64)
        (ab0_off_bound hab (off := 28) (len := 264) (by omega))) with [htrRes] as
        ⟨%w0, %tr256, [%htrP [hw0 [htr256p hwandTr]]]⟩
      rcases htrP with ⟨hw0_ne, htr256⟩
      have hsp48 : ptsTo (ab 0 + 380#64) .full tr256 =
          (ptsTo (ab 0 + 380#64) .full (tr256.take 16) ∗
            ptsTo (ab 0 + 396#64) .full ((tr256.drop 16).take 16) ∗
            ptsTo (ab 0 + 412#64) .full ((tr256.drop 32).take 16) ∗
            ptsTo (ab 0 + 428#64) .full (tr256.drop 48)) := by
        rw [ptsTo_split2 (bs := tr256) (n := 16) (by omega) (by omega),
            ptsTo_split2 (bs := tr256.drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
            ptsTo_split2 (bs := (tr256.drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256])]
        simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
      iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 8) (c := 380)) with [htr256p] as htr256p
      iDestruct (Entails.of_eq hsp48) with [htr256p] as [hc0p [hc1p [hc2p h428]]]
      have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
      have hc1l : ((tr256.drop 16).take 16).length = 16 := by simp [htr256]
      have hc2l : ((tr256.drop 32).take 16).length = 16 := by simp [htr256]
      dsimp only [ptsToU64]
      wp_steps
      iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268)).symm)
      iFrame [hu1252 hu1268]
      iIntros [hu1252 hu1268]
      wp_steps
      iDestruct (ptsTo_of_w128 hc0l) with [hu1252] as hu1252
      iDestruct (ptsTo_of_w128 hc1l) with [hu1268] as hu1268
      iDestruct (ptsTo_of_w128 hc2l) with [hu1284] as hu1284
      wp_branch heq
      · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at heq
        exact hw0_ne (by dsimp only [vecNoneNicheWord]; bv_omega)
      · iMod (u_reclaim8 _ _) with [hw0] as hr372
        iMod (ptsTo_reclaim_len 16 hc0l) with [hc0p] as hr380
        iMod (ptsTo_reclaim_len 16 hc1l) with [hc1p] as hr396
        iMod (ptsTo_reclaim_len 16 hc2l) with [hc2p] as hr412
        iDestruct (u_merge_ab (k := 24)) with [hr372 hr380] as hb1
        iDestruct (u_merge_ab (k := 40)) with [hb1 hr396] as hb2
        iDestruct (u_merge_ab (k := 56)) with [hb2 hr412] as hu372_56
        iApply (td_blk9_ok E ab retPost tailPost hab w0 smPtr sessType32 receiverPtr msgType32 sretPtr
          statePtr senderPtr dqSm tr tr256 sm pa1 sa1 htr256 hsret48 (by omega) (by omega)
          (by rcases htr_path with ⟨tr', _, _, htr', hf, _⟩; rw [htr] at htr'; injection htr' with htr'; subst htr'; exact hf)
          (by rcases htr_path with ⟨tr', os, p, htr', _, hos, hp⟩; rw [htr] at htr'; injection htr' with htr'; subst htr'; exact ⟨os, p, hos, hp⟩))
        iDestruct (Entails.of_eq (congrArg (fun off =>
            (ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + off) .full tr256) -∗
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr)
          (show BitVec.ofNat 64 (28 + 8) = 36#64 from rfl))) with [hwandTr] as hwandTr
        dsimp only [ptsToU64]
        iFrame
        iSplit
        · iIntros %pa' %sa' %herr9 [hpoll [hsmPk [hsmCnt [hheap hall]]]]
          iDestruct (Entails.trans hK8b sepAnd_fst) with [hk] as hret_err
          iSpecialize hret_err with pa'
          iSpecialize hret_err with sa'
          iApply hret_err
          iSplit; · exact ⟨Or.inr ⟨tr, htr, herr9.1⟩, by omega, by omega⟩
          iFrame
        · iSplit
          · iIntros %ck %hfind [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hsmPk [hsmCnt hheap]]]]]]]]]]]]]
            iDestruct (Entails.trans hK8b sepAnd3_mid) with [hk] as hk24
            iSpecialize hk24 with tr
            iSpecialize hk24 with ck
            iSpecialize hk24 with pa1
            iSpecialize hk24 with sa1
            iApply hk24
            iSplit; · exact ⟨htr, hfind, hpa1, hsa1⟩
            iFrame
          · iIntros %oldSc %rk1 %recvCk %pa2 %sa2 %h45
              [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc [hu444 [hsmPk [hsmCnt hheap]]]]]]]]]]]]]]]]]]]]
            iDestruct (Entails.trans hK8b sepAnd3_thd) with [hk] as hk45
            iSpecialize hk45 with tr
            iSpecialize hk45 with oldSc
            iSpecialize hk45 with rk1
            iSpecialize hk45 with recvCk
            iSpecialize hk45 with pa2
            iSpecialize hk45 with sa2
            iApply hk45
            iSplit; · exact ⟨htr, h45.1, h45.2.1, h45.2.2.1, by omega, by omega⟩
            iFrame

end BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
